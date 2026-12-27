import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2296123 : Store4 := (node (node (node (node (node (lf 286739) (lf 11068532859376786292772) (lf 5704933395) (lf 208915598770268)) (node (lf 11879587985) (lf 132503030833321) (lf 123709890863261) (lf 3408153)) (node (lf 8117414157133615939724) (lf 9298023808193998979228) (lf 7047274569) (lf 3227975)) (node (lf 99517413499013) (lf 1646665) (lf 140203907735787) (lf 3457393))) (node (node (lf 11074117765) (lf 8707709974640019669132) (lf 1827033) (lf 140754603065534)) (node (lf 5704491029) (lf 169328347856932) (lf 17114603743) (lf 3211559)) (node (lf 6509830173) (lf 17114341567) (lf 7315742763) (lf 3227987)) (node (lf 15503581351) (lf 8560262142083443769480) (lf 13577312605488510992464) (lf 3506557))) (node (node (lf 109960827576452) (lf 11745452199) (lf 14832853147) (lf 1157564758318907584)) (node (lf 18790744084) (lf 106115288703145) (lf 9445746397716005191840) (lf 3457325)) (node (lf 2617548835) (lf 141300197744825) (lf 68727060930637) (lf 3244383)) (node (lf 128104447402121) (lf 5167947789) (lf 9445818463007429755056) (lf 1409068))) (node (node (lf 385041) (lf 62126769446957) (lf 68725718556749) (lf 3178761)) (node (lf 1286173) (lf 139101174472891) (lf 1603340847951675428) (lf 3244351)) (node (lf 24741763391493) (lf 5704884293) (lf 1135039063399415980) (lf 3539301)) (node (lf 102816082665643) (lf 53331750363153) (lf 8523800679) (lf 139652204838996)))) (node (node (node (lf 1089541) (lf 11068532859376786243596) (lf 46734814781461) (lf 1153060608667254972)) (node (lf 1812111379) (lf 106114751733905) (lf 9298167940976811344028) (lf 3195163)) (node (lf 4228128799) (lf 69823350956091) (lf 7584161865) (lf 3424585)) (node (lf 56627600613411) (lf 57729259970569) (lf 140203773485287) (lf 3539315))) (node (node (lf 1122313) (lf 3288719399) (lf 15101272277) (lf 141304359002353)) (node (lf 29139004465157) (lf 169328347742228) (lf 53332689952801) (lf 3375401)) (node (lf 4362346513) (lf 140200551866543) (lf 15906726059) (lf 3391829)) (node (lf 26940786663433) (lf 181426532859980) (lf 13577312605488242360368) (lf 3408255))) (node (node (lf 24740957888517) (lf 16040583343) (lf 53332555817045) (lf 3195139)) (node (lf 1269787) (lf 11585104751532957909018) (lf 843875) (lf 3309873)) (node (lf 11208532131) (lf 106115288670369) (lf 8389500973) (lf 3342687)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 974899) (lf 1474612))) (node (node (lf 1187857) (lf 62125695639569) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 10478164982626875817996) (lf 139100906021037) (lf 108203214782563847118798918) (lf 3350935)) (node (lf 2751766533) (lf 112713432342661) (lf 1957999) (lf 3457383)) (node (lf 129205167038635) (lf 12396716465226405969936) (lf 8389615707) (lf 1966192)))) (node (node (node (lf 4630683653) (lf 130303739125925) (lf 1531270608053633044) (lf 14093884496544902529118)) (node (lf 1946329107) (lf 8855234388183685070992) (lf 69825498701915) (lf 3391773)) (node (lf 6375858207) (lf 69823216705567) (lf 132506789404873) (lf 3244363)) (node (lf 1324114368627269666) (lf 12101532530700077023240) (lf 1080995317913796782) (lf 3449251))) (node (node (lf 4899086345) (lf 7449468971) (lf 123159866671304) (lf 141304358904001)) (node (lf 99516339626117) (lf 12819308711) (lf 12986944728738600452128) (lf 3522857)) (node (lf 106113677893777) (lf 35738356162593) (lf 7584194667) (lf 3539285)) (node (lf 10920940892388331929636) (lf 15705260236) (lf 141303419363561) (lf 94568469331996))) (node (node (lf 95117487743109) (lf 35737416622125) (lf 51133398294557) (lf 3293443)) (node (lf 32437673615379) (lf 104466222637226) (lf 6913024035) (lf 3424565)) (node (lf 1351717) (lf 9445602264933595480224) (lf 139104396091627) (lf 3490145)) (node (lf 1400875) (lf 14832738445) (lf 811091) (lf 126456722931776))) (node (node (lf 5436088337) (lf 97318524526761) (lf 123709890977949) (lf 3211535)) (node (lf 103914654638235) (lf 139101174472885) (lf 108203214782563297027211302) (lf 3473729)) (node (lf 3557072901) (lf 112163609419908) (lf 69826572574767) (lf 3309933)) (node (lf 837765199746654370) (lf 132506252353741) (lf 8523833403) (lf 837765199746654370)))) (node (node (node (lf 10000343173) (lf 6936768500368374268044) (lf 14832804037) (lf 14093884494345342271550)) (node (lf 46731190509587) (lf 3959840803) (lf 1576329145255452702) (lf 3359011)) (node (lf 4362346527) (lf 12953575611) (lf 131957033582792) (lf 3178833)) (node (lf 11745435815) (lf 114912455614601) (lf 1974385) (lf 3391869))) (node (node (lf 110510650499205) (lf 11879702699) (lf 6241869851) (lf 141304224555201)) (node (lf 116560313360516) (lf 12752191654) (lf 123710025212065) (lf 3309867)) (node (lf 105563922071696) (lf 1441187619047604256) (lf 68726792478765) (lf 3277149)) (node (lf 10920940892388331913224) (lf 7315529805) (lf 9445818464107210014896) (lf 131952670539816))) (node (node (lf 112711552966797) (lf 35737416605737) (lf 53332555767837) (lf 3482023)) (node (lf 10404369013426501148690) (lf 104466155389082) (lf 1603340847951921220) (lf 3359035)) (node (lf 29140078338083) (lf 5167980613) (lf 139104396091565) (lf 3391845)) (node (lf 58827831894059) (lf 53331750395977) (lf 2072789) (lf 1638472))) (node (node (lf 11879456909) (lf 132503030849705) (lf 123709890928845) (lf 3326223)) (node (lf 121508719730843) (lf 103915996946589) (lf 1071984270166769830) (lf 3178821)) (node (lf 99517413499043) (lf 21878079559) (lf 13503521126143666995246) (lf 3342703)) (node (lf 1417261) (lf 123709085524113) (lf 1711436586065690716) (lf 1417261))))) (node (node (node (node (lf 141839281831940) (lf 90673421184014633310388236) (lf 1522266157712302098) (lf 17249050861)) (node (lf 14027071633) (lf 106114751766673) (lf 139103322218653) (lf 3424537)) (node (lf 8117414155484147122316) (lf 1564735) (lf 7047274537) (lf 3342663)) (node (lf 774711505958748292) (lf 40136939708425) (lf 140203907735783) (lf 3482023))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 1777863) (lf 140754602934462)) (node (lf 3556941829) (lf 169328347856916) (lf 17114587355) (lf 3227943)) (node (lf 35736342732817) (lf 140200686117039) (lf 7449960491) (lf 3277139)) (node (lf 1035923583082487970) (lf 8560262142083443753096) (lf 13577312605488510992432) (lf 3539325))) (node (node (lf 109962438189188) (lf 12819226795) (lf 14967070875) (lf 1157563658807279808)) (node (lf 18790645768) (lf 105565532881064) (lf 9445746397716005126304) (lf 3522861)) (node (lf 2885984291) (lf 141300197744817) (lf 68727060930605) (lf 3277151)) (node (lf 128105521160329) (lf 7315628109) (lf 1007735) (lf 105565196386356))) (node (node (lf 148437157003280) (lf 62125695672337) (lf 51132995575837) (lf 3211529)) (node (lf 15944730714125) (lf 103916399665325) (lf 1892455) (lf 3277119)) (node (lf 3020234789) (lf 5704818693) (lf 1080994218401956012) (lf 3359079)) (node (lf 129204361732267) (lf 62127843385361) (lf 205617131085926) (lf 1835104)))) (node (node (node (lf 2483101701) (lf 97318390292645) (lf 51132995510293) (lf 2089087)) (node (lf 5570256915) (lf 132504104607913) (lf 9298154428528259072156) (lf 3244315)) (node (lf 6375612447) (lf 69823350956079) (lf 7584161833) (lf 3490121)) (node (lf 56628003282983) (lf 57729796874249) (lf 140203773485231) (lf 3228023))) (node (node (lf 2751537157) (lf 4228259887) (lf 14564368585) (lf 141304359002337)) (node (lf 46731190509573) (lf 12416622757) (lf 53332555735073) (lf 3408169)) (node (lf 6509830161) (lf 17114325167) (lf 16040943787) (lf 3424597)) (node (lf 57727649128487) (lf 1794253) (lf 13577312604388730732592) (lf 3441023))) (node (node (lf 42334217805837) (lf 8781505959783715651750) (lf 68725987057755) (lf 3227907)) (node (lf 32437673631771) (lf 11585104751532957843482) (lf 876643) (lf 3326257)) (node (lf 11476967587) (lf 7121298999747529801888) (lf 7315497005) (lf 3375457)) (node (lf 8560118005452542083208) (lf 14832738501) (lf 1007715) (lf 138550545711156))) (node (node (lf 3288473613) (lf 62126769446929) (lf 105181121531399715726917660) (lf 3244301)) (node (lf 10478164982626875768844) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3375425)) (node (lf 29140078338053) (lf 117111478853765) (lf 62129856929895) (lf 3539303)) (node (lf 102816082649251) (lf 123709085556937) (lf 8389615675) (lf 139654083887216)))) (node (node (node (lf 4630814725) (lf 130304812884139) (lf 12544200348022960848916) (lf 14093884496544902529086)) (node (lf 3556941843) (lf 3959857203) (lf 53332690034719) (lf 3440925)) (node (lf 1318945) (lf 11732417495893935505438) (lf 132506789404841) (lf 3260747)) (node (lf 96218610196643) (lf 12101532530700077006856) (lf 1144046262788374702) (lf 3187075))) (node (node (lf 4899282953) (lf 4228243495) (lf 1794139) (lf 141304358772929)) (node (lf 117108525670533) (lf 1564857) (lf 1585320401457250336) (lf 3162411)) (node (lf 123705863938193) (lf 1441187619047604256) (lf 68727060930667) (lf 3359067)) (node (lf 89464347790445215167578120) (lf 1679437) (lf 141303419363505) (lf 1277980))) (node (node (lf 95118293082253) (lf 35737416622121) (lf 68725718605853) (lf 3326211)) (node (lf 50029859659795) (lf 104466222637210) (lf 7047241797) (lf 3473717)) (node (lf 24741763391523) (lf 9445602264933327044768) (lf 132507057873069) (lf 3514795)) (node (lf 32438747504683) (lf 15906480269) (lf 811059) (lf 131954281152576))) (node (node (lf 5436219409) (lf 106114751783085) (lf 139103053766869) (lf 3244303)) (node (lf 121506840682651) (lf 106115557073053) (lf 130857454854342) (lf 3506497)) (node (lf 88253503491431971867082756) (lf 116561655931012) (lf 69826438324327) (lf 3211631)) (node (lf 1053937981860438178) (lf 123709085556881) (lf 8255266875) (lf 1053937981860438178)))) (node (node (node (lf 11074084997) (lf 8707709976289488486564) (lf 14295802005) (lf 115457101795695841518534718)) (node (lf 46732801122323) (lf 3959840787) (lf 1576329145188302878) (lf 3457315)) (node (lf 6509830175) (lf 106115691405487) (lf 131957033337000) (lf 3211601)) (node (lf 127005338443943) (lf 8560262142083443769540) (lf 62129856913457) (lf 3416479))) (node (node (lf 110512261111941) (lf 11879702695) (lf 6376087579) (lf 141303419248833)) (node (lf 2214764553) (lf 12953526453) (lf 141302345474265) (lf 3326251)) (node (lf 123158188531868) (lf 175926222913568) (lf 8389533805) (lf 3342685)) (node (lf 97318121824421) (lf 5436448781) (lf 8892402629997261095088) (lf 1376296))) (node (node (lf 918820095555379332) (lf 26941055115281) (lf 68725987057741) (lf 3514795)) (node (lf 120409073885339) (lf 106115557187765) (lf 1603340847951921188) (lf 3391803)) (node (lf 3020202019) (lf 5704851525) (lf 132507057627309) (lf 3424613)) (node (lf 10994736874783114616866) (lf 62127843418185) (lf 2072757) (lf 139651399532616))) (node (node (lf 10805715081) (lf 132504104607919) (lf 139103322218709) (lf 3358995)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 130857387475110) (lf 3227973)) (node (lf 99517413531813) (lf 21878325319) (lf 13503584177088541573166) (lf 3375473)) (node (lf 59926672416811) (lf 132505178546321) (lf 208915598884972) (lf 59926672416811))))) (node (node (node (node (lf 1335429) (lf 11068532859376786292748) (lf 1744981) (lf 16980484317)) (node (lf 14027202705) (lf 132504104607917) (lf 121510330736797) (lf 3490073)) (node (lf 8117414157133615890572) (lf 35738356244527) (lf 62129454243913) (lf 3375433)) (node (lf 810742502000967812) (lf 44535120453641) (lf 132507192058031) (lf 3359091))) (node (node (lf 13221798021) (lf 1433647) (lf 1827015) (lf 1153061708313116862)) (node (lf 5704425477) (lf 1387137825643986964) (lf 1843297) (lf 3309863)) (node (lf 53328528777233) (lf 12819325103) (lf 109412288176133265261609002) (lf 3342675)) (node (lf 1384489) (lf 876621) (lf 111225344864161882050265136) (lf 3359103))) (node (node (lf 1155085) (lf 16040452267) (lf 122060556427418) (lf 3162371)) (node (lf 18790744072) (lf 1531963) (lf 9445746397715736690848) (lf 3178801)) (node (lf 3422855203) (lf 141300197744801) (lf 62129722466349) (lf 3293535)) (node (lf 6789194545579406164104) (lf 6241755149) (lf 974947) (lf 126455917625396))) (node (node (lf 1433745) (lf 35737416572945) (lf 68725718556701) (lf 3326217)) (node (lf 10477894764999764770828) (lf 103916399665309) (lf 65428391780423) (lf 3309887)) (node (lf 29139809902597) (lf 11953868503918762827780) (lf 1135037413930401964) (lf 3408231)) (node (lf 102815948431523) (lf 62128917192721) (lf 8523849851) (lf 131956831289446)))) (node (node (node (lf 2483134469) (lf 130304007577771) (lf 1531274456545771588) (lf 69826975096895)) (node (lf 10109185075051814354963) (lf 132503030800529) (lf 9298167940976408625308) (lf 3277083)) (node (lf 4228112411) (lf 69823350956063) (lf 7047028777) (lf 3162443)) (node (lf 1324083581899038754) (lf 12101424440460528091144) (lf 140203773452463) (lf 3252619))) (node (node (lf 4899020805) (lf 7449485359) (lf 15101272265) (lf 141304359002305)) (node (lf 46732801187861) (lf 12148056213) (lf 1585320401457348688) (lf 3424553)) (node (lf 6510092321) (lf 1144019871287689390) (lf 130857723322538) (lf 3473749)) (node (lf 26940786647049) (lf 1925325) (lf 141303419363565) (lf 3473791))) (node (node (lf 9887797112474236461060) (lf 1450033) (lf 53332555816989) (lf 3252619)) (node (lf 32437539397651) (lf 11585104749883086422042) (lf 811043) (lf 3375413)) (node (lf 11476983971) (lf 9445602264933595545776) (lf 68726792233005) (lf 3408225)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 1007699) (lf 139650057355316))) (node (node (lf 5435957261) (lf 91882494582086001678942224) (lf 123709890978005) (lf 3326221)) (node (lf 88521223397525) (lf 106115557138605) (lf 108202919607636519910162470) (lf 3408193)) (node (lf 3557138469) (lf 117111747289221) (lf 69826572574827) (lf 3359083)) (node (lf 129205167055019) (lf 132505178579145) (lf 8523833451) (lf 2064508)))) (node (node (node (lf 78582687194285503361908741) (lf 130303739125901) (lf 1531274456545656852) (lf 14093884496544902398014)) (node (lf 5704425491) (lf 3557187619) (lf 69825498701855) (lf 3490077)) (node (lf 2214846493) (lf 11732696719620923834398) (lf 128108608430249) (lf 3293515)) (node (lf 11342766243) (lf 114912455614661) (lf 1144046262788341934) (lf 3219847))) (node (node (lf 9740205152083120300036) (lf 7449468967) (lf 6376104027) (lf 141304224686305)) (node (lf 116558702747780) (lf 1515687) (lf 1585320401323032608) (lf 3195179)) (node (lf 123708011454621) (lf 175926223028272) (lf 8389501035) (lf 3490139)) (node (lf 10920940888539839889416) (lf 5436448837) (lf 141303419347177) (lf 105564391079976))) (node (node (lf 112711552868493) (lf 62125695688745) (lf 53332555767885) (lf 3350935)) (node (lf 50031738740763) (lf 855787295844155546) (lf 7046996005) (lf 3506485)) (node (lf 29139809902627) (lf 9445602263833815416992) (lf 139104127639725) (lf 3539297)) (node (lf 32438613270563) (lf 8707854109071898083468) (lf 679987) (lf 1572928))) (node (node (lf 9731940489) (lf 132503030849709) (lf 121510733455517) (lf 3260687)) (node (lf 86322065875085) (lf 139101174472877) (lf 130857454854310) (lf 3522881)) (node (lf 95119098552483) (lf 116561924366468) (lf 69826438324271) (lf 3285391)) (node (lf 1053944578930204834) (lf 132505178579089) (lf 8255135803) (lf 1053944578930204834)))) (node (node (node (lf 13221568645) (lf 8707655931444491223180) (lf 990910679573102740) (lf 141304358887647)) (node (lf 1946329093) (lf 1482805) (lf 15101321435) (lf 3522851)) (node (lf 2214830097) (lf 140200686117051) (lf 1925227) (lf 3293521)) (node (lf 15503532199) (lf 7969930299079227113608) (lf 62129856716849) (lf 3441021))) (node (node (lf 110512261177481) (lf 12819243183) (lf 104576584825608357357961242) (lf 1157564759124345056)) (node (lf 153933775536136) (lf 12416622761) (lf 9445746397716005191888) (lf 3391789)) (node (lf 123158188531856) (lf 106115691421857) (lf 7584194637) (lf 3162463)) (node (lf 92919941079177) (lf 6241755205) (lf 9445818464107209818288) (lf 138549740404776))) (node (node (lf 918828892453707908) (lf 62125695672361) (lf 53332555702301) (lf 3522821)) (node (lf 14631010459) (lf 106115557187757) (lf 1603338648525766692) (lf 3440955)) (node (lf 3557072931) (lf 46734143692805) (lf 139104127393965) (lf 3457381)) (node (lf 10994736881380318601250) (lf 62128917192781) (lf 1745077) (lf 131955623329876))) (node (node (lf 11879456905) (lf 106114751766697) (lf 123709890928797) (lf 3490067)) (node (lf 8117288054694580748428) (lf 7084401006900703232156) (lf 1908841) (lf 3342661)) (node (lf 95119098552453) (lf 15503794375) (lf 13503584176538450182190) (lf 3408241)) (node (lf 59926403964941) (lf 132506252353681) (lf 208915598884956) (lf 59926403964941))))) (node (node (node (node (lf 1327236) (lf 11068532857727317475340) (lf 51132995625029) (lf 16980484285)) (node (lf 7674638256168252833928) (lf 132503030833297) (lf 139103053652125) (lf 3522841)) (node (lf 2214846491) (lf 35738356244511) (lf 62129454243881) (lf 3408201)) (node (lf 1368103) (lf 57729796874309) (lf 140203907735727) (lf 3391859))) (node (node (lf 7231862348606289805445) (lf 3288719403) (lf 14899937478) (lf 140203706269886)) (node (lf 5704687637) (lf 1387137825643986964) (lf 53332690051153) (lf 3326247)) (node (lf 53330676293661) (lf 17114325179) (lf 16040960235) (lf 3375445)) (node (lf 26940786663461) (lf 876635) (lf 13577312605488510795824) (lf 3383707))) (node (node (lf 24740957921293) (lf 16040452263) (lf 1810525) (lf 3187075)) (node (lf 153933775536136) (lf 11585104751532957909034) (lf 9445746396616225063072) (lf 3244337)) (node (lf 87650737709102135901454371) (lf 141300197728417) (lf 8389501005) (lf 3318163)) (node (lf 8560118009301034123428) (lf 14832771277) (lf 974931) (lf 131953475846196))) (node (node (lf 1425552) (lf 62126769446953) (lf 68725718491165) (lf 3178765)) (node (lf 10478164982626875818004) (lf 103916399599773) (lf 65427854647335) (lf 3326271)) (node (lf 3557105701) (lf 117111747322053) (lf 1135039063399170220) (lf 3424615)) (node (lf 129204227498147) (lf 12396644407632368042000) (lf 8389615723) (lf 1884262)))) (node (node (node (lf 4630618117) (lf 103915460059301) (lf 1531274456545771540) (lf 69826438225983)) (node (lf 1220629) (lf 132504104607889) (lf 1826911) (lf 3326235)) (node (lf 6375596059) (lf 69823216705583) (lf 62129453998121) (lf 3195211)) (node (lf 1324114368627277863) (lf 12101532526851584983048) (lf 1144046262788374758) (lf 3342711))) (node (node (lf 2751602697) (lf 4228243499) (lf 123709622493385) (lf 141304358904033)) (node (lf 46732801122309) (lf 846777897163456660) (lf 1585320401457348640) (lf 3457321)) (node (lf 53330676293649) (lf 1581121) (lf 1941613) (lf 3490133)) (node (lf 10920688686960707141640) (lf 1925339) (lf 132507192107185) (lf 3539327))) (node (node (lf 9887797121270329483268) (lf 26941189365801) (lf 68725718605909) (lf 3285391)) (node (lf 50031738724379) (lf 105015911211163) (lf 7181492323) (lf 3391797)) (node (lf 93469629776035) (lf 9445602264933595545760) (lf 110016824881924623630434348) (lf 3440993)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 1007667) (lf 1523770))) (node (node (lf 3288473609) (lf 91882494649641645491191824) (lf 139103322218715) (lf 3162383)) (node (lf 88521223397517) (lf 106115557138589) (lf 108203214755541699262988326) (lf 3440961)) (node (lf 3020201989) (lf 116561924391109) (lf 69826572574823) (lf 3539307)) (node (lf 129205167022243) (lf 114912724066449) (lf 8523833435) (lf 2080894)))) (node (node (node (lf 9463472261) (lf 130304812884133) (lf 14564368581) (lf 14093884496544365527102)) (node (lf 29139004465171) (lf 3557187603) (lf 1576312652513886238) (lf 3522845)) (node (lf 35736342749213) (lf 11732696719070832476190) (lf 132506789159081) (lf 3342667)) (node (lf 127004935774371) (lf 128107132035271) (lf 1144045712696983726) (lf 3375485))) (node (node (lf 92918464454789) (lf 7449600047) (lf 6241869907) (lf 141304224686273)) (node (lf 116560313417877) (lf 1564839) (lf 141302345490653) (lf 3244331)) (node (lf 123708011454609) (lf 175926223028256) (lf 7315742765) (lf 3244381)) (node (lf 10920940892388331929608) (lf 6241787981) (lf 9445818464107210014928) (lf 126455112319016))) (node (node (lf 95118293049477) (lf 62126769446959) (lf 68725987057749) (lf 3449251)) (node (lf 10404368998033204142098) (lf 103366643761306) (lf 7315431461) (lf 3522869)) (node (lf 2751766563) (lf 1613893) (lf 139104396091597) (lf 3375461)) (node (lf 58827831877675) (lf 1712209) (lf 13651140118577370775602) (lf 139650862661696))) (node (node (lf 10805715085) (lf 106114751783081) (lf 139103053766813) (lf 3293455)) (node (lf 121506572230805) (lf 139101174472861) (lf 127558852591782) (lf 3547567)) (node (lf 99517145063587) (lf 1630279) (lf 69826438291503) (lf 3309935)) (node (lf 1053944579064422562) (lf 132506252353737) (lf 2072701) (lf 1053944579064422562)))) (node (node (node (lf 10000375941) (lf 8707709976289488486540) (lf 14967054535) (lf 140754603065566)) (node (lf 3557007381) (lf 1387137825643986964) (lf 140202833862875) (lf 3309861)) (node (lf 4362346525) (lf 12953575599) (lf 7449976939) (lf 3342673)) (node (lf 15503515811) (lf 8560226109437932765320) (lf 62129722499121) (lf 3473789))) (node (node (lf 92368641532036) (lf 16040468655) (lf 14967087323) (lf 1157564759124213952)) (node (lf 153933775536136) (lf 12953526441) (lf 8302034753247350751392) (lf 3440941)) (node (lf 1335331) (lf 141300197744829) (lf 7584194605) (lf 3211615)) (node (lf 128104447402149) (lf 7315497029) (lf 9445818464106941382832) (lf 139649252048936))) (node (node (lf 253969) (lf 35737416605713) (lf 68725987057693) (lf 3547567)) (node (lf 14631256219) (lf 106115557187741) (lf 1603340847549022244) (lf 3522875)) (node (lf 29140078370853) (lf 4899512325) (lf 1135039063399416012) (lf 3506533)) (node (lf 96218878664867) (lf 62128917192777) (lf 16913170612) (lf 1736788))) (node (node (lf 14026940553) (lf 97318390276241) (lf 139103322218701) (lf 3375385)) (node (lf 8117414157133615939732) (lf 9298010295745849426076) (lf 7584161895) (lf 3211591)) (node (lf 99517145063557) (lf 15436677319) (lf 132507192090855) (lf 3441009)) (node (lf 59926672416805) (lf 6107603027) (lf 1711436586065690716) (lf 59926672416805))))))
set_option maxRecDepth 524288 in
private def p2296123 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9c44d8c27f00cd09d6143827500cd26be06e82d2935b162431048d3815a234a3bac5e50bf91b8e37180628ceb1dd433a4829850a04c441449ab88820b4a414c3fb105126a628885830b7d122e070848a934f16042a985bc934b0a9435781b08813174420484dc9347066415c46d18bca1b424d0c5bf0b820f3c29383b0933f0c0c2b4861291e3145447843c787960f1c1cd499d863e019a4cdc9650cae0a824ccc633064222ba4cbc28904ed265619580669327023c151498f931e137a4c8c2df05a512362fe85cd0819066e0cd858d09e9122624683ab091125de2e485c712ed234e15186d18da2234c2fe498f86ae0e8a4c6c52b03e5262e0ba81e5043126260ba819703ca053a4c3c19b0b0a13d24c2c28d130700f40e6498185260a9a4bfc79d0bf125f62f286148c8b1e4c32280028df71e3437d497b80f6006401f497984fa0d324bbc2a312eb20d420749738bd625c622f85fc92df0b0415747178e2e0ea24b6c1670a1606e23acc79b0eb11b3e06386cf054511ce239844492d711f4217841c92d30bbc157496786320ae24b2c5cf0ba617fc4b1c75d09b525862b5880092bf115c207495d8b9a103a499c35b1265256e15288798baa103a357c8790d5d25662ff8957917e103a4aac18909dd254e2fd8951909616aa4a7c34b129b0a0c13980668d8b1b14031494b8eba13624a4c121096922062fc875d91021d72343c53b0bf51a0e3c886828cbf197c34346718ce2018a4a3c6cf018d251640482a69287037c0804941885a131a32cc6590d5d24fe0c382b8927b018c38c87930cdd24ee15e8939833a0ae2406c80d03711ab63c886ac90a3214425a480d901a1ab249bc3df09691c4638883a89077047c19b472990761ca249ac8730d5524ce26484d892630d6c28484e0925f029c496c12d018124960c38924925713742e884109253099c19d492786b61052492c3030571248e01980c692430df428884f6923f0544152491d814e104248dc5170b8124660ca82b882c305840dc47138e72193e1d4864f0e25245e02c8222922b09040a681f6922714fc10146858ea61a12488c80d0d05243e11e807d00cd195e36886d30cae19643ce875d121b17fc2e584da92170ba40f4822092130a4c41549078a1e0f7c1c8489f913e17ea3ccc81506691d663ac8799120b136c2e585fa920704b442a85fa8e1b0f741f283a9009a1c343c986669203029c15448ff86320b4a47ec44101b923ee03183170dc719d43ba86e291f3020403348f7893a12f247ac49d084d23ce0898336906f236441b86d88f4b1e943d386cc84f309e403348f186fa2102477c58311db0df427948eb833a13d2474c4250739239e147827b00cd23961be842691c7020411f80668c8f191c38683a891c3132426d48df84d623761f285aa91b70b4c221862691b317942fd48d785260a9c46ac8210bf5234e3c8879c91a3029c15185d5082118660c3819d0fce13242f084ea802f072400b80750081185e30c85c30c2d233e2f882c6919b17242e786149197014c45c48c98b96173c463c4dd118b202415048c382ce1f22460c58704f216fa45fc79d0e571e4439548bd84fa22aa45dc5cf0bf922e6033869583c21a5245bc3ff089e104a45ac70f075122ce17182d28d2b0c94168465b8cb61a52458c62b115f128431148ad82ea053a455c175038922a60f282d6914f0c6c03348a585a6224c16b48a38bb61fb2450c3eb098d227e30a889d908e1e5a44dc32300cd226622b84b4912f20d4208489583ca086a449c24300cd2246432833a8d231e6c348488f8676223643282a891170a042ac85c09113160c31048878bca15242fd48858bd617f2441c5cd0bf921de10488770bf522063c1879e832705d41388193039121fe190862090fb202426e487b847a019a43cc6590da51a5e32f869690ef1e7c360c7830d8109de13b806690eb1df4439c79b0eb121c60e781cd02920612437c31d05a521b622f80ea90d711942ff46bd8f361af2434c6d10f221afa433c27d02f60b040e2429f86660a7c432c7f90dd9218e3ca86b490c30fdc1d0485f87ee131a3adc7910eb5217614585be90b71bbc32b868301812166423874a90af018c1d486710f2a1c3a42ac8150675214e25788518de61d463a98750909f12bc426c7990f361d32425c8130ef92126423877a8ecf1e443b348478f4e1e92422c7670f221eaa421c11f067521060ce84f6907f0a8c36bc65f0dad20f606186cf8d9e20ee3cd868090730c8431147858bae17f43c288378f4e1e5a41ac72f0da920ce23285fc90631e142eb466180c600d433787930cc120be02982228cf31c0c32ac0630caa19e2416c45f095d20ae0af82a09053014c043482782da0a82412c13100cd208e14985ff054620863ff879c8e5f196c397481f85260a8a40ec223043e052c0fb4819825a206240dc815066d206619b88178bfa205637688138f361e62408c3fd0985203e160834c8ec71e9c3b1480d8f221bba405c0eb01ce012406680cb0c9b000c03186490f2a19c2325c0030c9a192a404c6d3100f1e0c3ae480585260a8237ac65f0de9200e3cd87289003000c1d4864b0f1a1c423ffc6570da11ff62f585fa8ff70ff414685be8ff31e6c36746c58cde1e4c36247f785ce0b3c10f47f58266019a3f9c513033a073222ec3dd08ba12d23f8c2610669) (ReplayFast.packedGroup 6 0xa4c05386090a5e15642a8855711861f041d882a508661b34369866f0db21b043d98209008a040406482c906060c243ea8a4791ce0d4251eca3b0fbe1f240538a3d0faa099c40f88910ff204b437687e3066a0c0c18488af0fdd28f651d87c905261f7c0538a470fde0c843118621091e15a452482f505ee282415187c10f661b4c0af825d147929261a8824d1491282605382f705461ecc36a8121141129263e486090a5e230c28582a50b461c8c3694a478b3228ec3e482930fbe029c30585f1148e29243e48293014e292c17a82f705461f043d986d302be28f632c89ed05461b4c39188070d82057c285853f09c2136c2d5825b1479292e3e48293014e182429788c30a160a943698659100e1c8c4b689ed09c2136c2d5802f147b0d8426484cd147a0f9c38e86a4948f17c4305859914761f2414987df014e291c524c24d04ba1f0417a860906aa0d442aa8303063e0ac44618593054a1b3436a86d3108e1cbc40389fd13ee1f9c3ec837d09f5291e3ef87c90526029c52387df14761f2414980a70c1214bc461850b054a1b54369872f100e24ac5218a4109b60d8438b84c9099a1a9c51e4a3b8fbe1f240538a3b0fd218dc31a86290faa1f8c50f87ee948f0bdc15187b3148b1b540908a1a947728ec3ef4a3f8172041251dc7c9014e28ec3ea86390fc618b43f782931186142c15286cd0daa1b4c42386850e5e1d4440389ef12560d845218a3f04aa290438b89f10caa046c18884b30b3a185a520c5310996136a51fc2a50daa1a144f786d30e461b34423850b134a28fc38b8a410181290e1ff8449081d290608d8655046615c4254c5a90952185a51fc56d0a62168a51ec2a50da61c8c2d189a5046a064251dc267103e22443fc812d0dda1f8c19a862b06121fba51cc35707a928de251861e946b00cc3ec48499092168a519c865054128c6184883a945f15a43104a2d89ba1d843af86d70e5e0a942ea891c945700cc061466f82be240436986c10daa0824100804b009219ba514c209040201340eb86470ccd03f606f80fc944f25341aa466f814e0a4c0ea81d70e22192c20080cd0cdd289637d866a9447207c1848a1c9443247400783c100992246448881e943f0c2440f812d143b219419b4a1b8d0a030250cc7010ede0de415284e90e421b4a50bc15f111d2856185830d0ca1284e15286d50d0a24b2508c4c90a06136a507c76109b928360b184da9417023c06148e984ce04b44748338941311643a884ae90eb21d42d14a07814211642074a058be227f2474c6f30ea21bbc384868311d1280e1ad84dc9403112422a871687b30f841ec89f093ff1d4425a49fd8bc215bc30949fb8e121dfa4fcc4c909dd27de286835b125527d617a89f38ab218224f8c491092a215a4f7c02f0256031a4f6c0330a1e06e24f5c10513d3015c00344d183aa134433b425b84b6011c10449e78802103a4f2c0b1000d274e05382a2932314344e949078d72076a474c12d0066143c1ef89230726102c25a48d784b20cd245cc033120d19360e9864c916b09742d547a78cf20dea3cdc911018d1e560b181b889e71624279479388be049c073479185ce014c10c478f84ae14cc42b478d85ce20ba3c5c6550e911e2624e84448f0f0c9c16c478391d212fa10ac2150422009a3c0c0db13211dbe14a82970c95070e0e081c305711db619382d08ed300dc0434753899620c23a3c64b0a8e1c423a2c21f0e7b154c1d8473585ce22e2374c5eb11ad194e37486528dcf1ba437346cb8dd21b2a35dc6e90d751a9e37486a68d1f1ba4347466d8dd219b2332c6e90cc90ea63a383a880c71d1c03140038e8e000a38ec7470e391cce3a387448bc71e342f144038f1a100a351c78d0d451c063c687008e4b1e5445a46498f2a1922334c7950cd119763c9865c8d671e4c35946f78f261cf20a3c6f7028d005637b80148d631bdc35846c38dee1b0a384c7910e111a763cd869c8d331d4c34c466f8ea619ba385c7530e1519ce3c186728e471e0c3c047218f061da2292c7a70a4910f63d3843c8cef1e9c33b408d8f4e02322f1c78b0bc51c563c785e28baf1e242eb469d8f0e175a292c76d0a491a6e3b78524887b1ccc21e46998e6a10f2201c721080519f639284028cf71c8c20143a98e2a0ea20a3c69d028d19de34c81468ce71a6c0a3408d8cf60232337c67d0119018e33b80628cbb19bc03146518ce6018a00ac65d0029000e32880028ca7194c00148cb85ce232a4c8c3191321261628b89849217155448549878a26261a4c6c3270c4d23f6122898c81ef03dc47e49e3864218c41a949e18ade132427549df92ba17f24eec4a1098119d633a806291a7119446949db803e021a371c297052a059432543138c26168c12a86110b46044413486e306252766053881e93af110c06f46498c92000a4eac03703891b6e36d879b0f51274e1ad838e8dbf221406487a305921bdc36f46d98f4e1b6243dc08110f527462e984da939f127c31149cd89b6174c15249cb89420fdc21684bc90631e9c41849c983ca0b424e3c1e7029d1c3e1fc84be8d6b0ea42bc870f0f2a1dca344c7950d121ad406b800103b5271634080c090f321e415143d1879e0f4410f49c38bfa270641082a8937f128431349bd8b0e16f24ddc62f115d26e60be81c4936f255c2fe49b585ce26ce0f482d084e3)) (q (ReplayFast.packedGroup 6 0x12ba5aec53502ae2002424c8490c252d6e04a80a50c912d66227885693f716ac4fd839296af27f42b7884896ab112c5a9c5e90bf92d462fe85fb0786112c3884b4f84ca04bc19d4b4d813e047c4a3c94705512d2e15482a11693028c3b74b478ce21944324876f01260a8a5a2c53b02ce25b435587f910e627464e882a0968714ec0b388e0968304c44ce8b2292a325443004975814e25d43d1879d0dae1cac43c4975814e22ec2fe89d30b9a25d259fc35b112d2af62858abc967b1d6c3ce88d89193059c27088c915e52cee285816703612cde185830d10ad14ce2998b369673095c3c78857166f179c2fd4b358ae215b442b484f909e17f2599c84712f9213642685fc966304844164ac7958e14d446c4b2f8bfa2cb650d87a0965714ec28489528dc70a8c37182a89653213430049e189fe2782494c12d12512c9e3fc82a8964b132457a45d78bae20c436b87270f2e0a9c20984d70bfd2c8e4a6834c96332c645464b1f8cba199c02645ed8bda2c7a590c30b04ae0ce258fc5ef10ad2c7601483909637174426f4a1182ce284258cc86505452c5e29f85a2962b197c0624b13825a0ce2588c033018909de587899d04ee0d32587c13105120d52586c16d0551225e05388968b53047c2d4840e961720c436649ed84ce27b2406c80d06750b6616c82d105be0372584c8150bf51bfe2e3840109de192437f8378960f0fb41ea4b058146223c19d800b0f352c061208b00960705c41524b01829a07ca13cc28d04f12bfe0ae817115212bf6050811f138a28b63fc880311a1225e0b38a2d0ba6174444b82a495f7039c075810d009e19a43384a2d82ce28b233cc4eb09d2062c33c83788b5316a43984ad98a6e2b6242ac8550c012be6403879f0c012bde46c884b0b452af629d816712021b4c3fc87ff0e461bb43ce8abc95eb1ca42a48af3900e1e7c2fd4a578bf6212c2d049278a76059c2fd88210541102622b85fd0f3a1d6c395879706b614344938aef15d610342a385350baa171c20084090e2e295c0b4865295bf02842328adf15a52bc641088848e53152450640c388221ca40614aef86b61434576c4d90ba21032347c2c70592148406b868f0e2d248e050811f12452bae1ff844f15ba17f2574c54304ba254a573c45711332b7c2fc484384ce210a095c3e50256226208ac0cb022a039a572c3df02422262571c7090f392b86395875b09c213640a885d1055e023c208481988ae20624a0c63b12812b7e3ce872b08292b763ce872b081920be12c890285070a0c4174ac795622b1a56dc3b50e212b662658a0c95af123c4be4ad1860e2b4419b429b8536100434e4ad5846a08b40d84ad38bd620ca568c10705912b3e11686b4959b160430f4acb8e2213343254ac984b22a5a563cac510ae04641868336958b094c18583349587218c3384ac18a222afe0cf84f4957b099c2d18ab10bf6180419d83350bce17a42308119046e215a552caa506952aee439880306c605a4495426f8ce2018c32486c904de2a6a55cc5350bf52ade364826e956b0b34163810d01ad2ace1ff840c95630994557c12906751c4e3898468955b00cc1c84aab88c215042fc4a85899a2a120efc1df04952aa601880c6954f15ac2744aa5905e2672551c2bb11ce0d520b0c02b02c12a8608c8336953f04a43284a9d805605a40dc4a9b837205040db4a99835a0312291c52303b52a5e096833a952b00bc528c191036d14f65208a510a7a1c92549c2bb06420ae2548c53d0a62135c38b8653080202542084a8f8b4616ac11a893d927a0f9a546c12d066d2a2e1338334951300bc08e80c6950f1dbc3884a8582ae136a541c295052e059453f4a8182ce0aa253fc64b142929f607080b4824b049425a4a7b82920ae253cc127066d29de52f840f077a1ce253ac22d0c2529ce22484ae94e30edc1da84148b53197c060425584aa16a42d5823509ae06c2537c65f12590ef620783bd08211ce6327873908d529b6350819094d70ffc067845114be10f2534c119060e0cda533c253060a0cd2532c73f092d298e2f88a590181298608c80c094bf0ffc21a840e94bb00bc09580c494b70ffc224849108792966084810b0c29295e0ab84cd081220c252ac5f1061e15c43094a5388220d8c3244a51948213841b08724949f19bc3dd4a4d81d610540228357004d292e0538a2294930bd4513466f8cde1fb2522c337147b1bbc34180c494770fa425949f78606184a4e7c005017120ee35181908cdf1f7c3e785db0f92029c1498a3b147a1fa433787ef10760a8c36a8685139e1f544fb82590f82282617d87b3023e03024fbc0a705260a8c3fc86ed11220cd409683031241273e1908623091e2824490c8af0fc520ee3e482930c1215642a8855711861f041d882a50ff21bb441d87d504b2223c46b812d0606273c3f1483b86420d442d786208cdf28f43f48a3b0f920a4c3ef80a70cde248415187f90dda29143ea830904b220ec3e082fb0f65248612687c9014e1824297855911861f0415282590daa1b4c3ea872f100e0d441aa89f705621f644908a110fcd19be51e87e914761f2414987df014e19bc15187f90dda29243ea8309066929263ef8a45814e0a4c15187e913ea1f040af8a450fc61b4c40386d50e5e1fa405389f70fb225061fb8940948b0bdc3d980a7148a0a8a337c5f10f92) (q (ReplayFast.packedGroup 6 0x17e43d1879d0dae1cac4ad4c398f3a174c3ad84da8953232c0f288a905ce30e445484a90aaa1fb25d2c303139116563b6859489531fb40f288cb05ce087c4a687e90faa0b9c0f288cb043e0884168887b0e8a00140bc8a3f05ce0794465821f044205d4168824d02f205443a288a9088e120c24383b10a5a15a418187df0f921eec3f1876d0fde12a43758b128953142c42384a90ffe1cac053895a89531bbc3bf84a90671262e41d8a148e8b17643f682e711520794465898b13121eec6238745174a30ec0a78151043e14bc18187e90eb20c643ea4c4783ca262c61d814f02a22e9418189890f7617644a6827518861f543f48c450eb3142c54587590dd9205e3f585e5102e0cd2621c5d90fd930ee0cf898a974b0b9c4e4498b85ce2e944e4427184e2262a5d2c8cb05ce30ec5d2898a9877177461d88c30f751f2e18181670f961f145b483270f991ee63dc81670f8d30ee61d8c42988b1fa429d87ec98871764486c303064e24323dec7bd0fae30f43e6490d8fde1f9c3f487bd0fd91efe439881312191ef62f289fd0f5221cc5de47b78f7a1ee43df8bc70f6d310623e84be987f1ee43df8b690f6d30f654586ed10e62d0a61dc1e505ce232c4548c3984ea1d122aac55d0aaa0ec23a2c21f0ab61d1261bcc370a06142c3f24c378f7213fc3db4c358a761382619c025000d26a64d482a29863027c08f888e985f1fbc3f1862f0fd130b63fc8813185722ec1514c2981521dba454c2e701b622a2613c06f018d2a460538b0315220a92612c0a7081d2aee0528aba93cf02544f34c238ade21d21e4c5bf079216e2610c16b0edd307e1ad8b96981b115c6064c1d85262f8260dc54902c621da60cc5510c11305e02b8222982b185411b861083db0c6c0f682d0982715241ad8aec9823200c4098b9c981f200c4ad4c0d8a9205b42f58981104217fa605c0db05a5302629482d0921f0d54487834e96672a3459986ea980f151c48bc45b0c01082e48b83f5041530162f28ab911b217f42a3844b10ad2d263fc881305520a845a48be684870ae40a7824306592efe0b281550c9524d649a89308f2b14343ca4b7f925a2c9c340473d8ab61cf25bec0db02052d160f485530afe14b2222c0db08890846317821096830afc5df45a9814216a245ec2bf1179159e2858b448ac315841d68566967309ac59c46ff8ba21bfa12ac50b04a92be62808af894d70bcc5a045f58bea29aa3c1c42d0f0509de15f82769687141c5a148898c522222575c55b16fd296e2f48aea89a30a6426849b984fe26e2499c501126517be2f78a5a85070bcc1414aa78a222df24fac63713e9068e1ff84010ca62a9a0a6c14d03452a9e381871706f22a9a2d4c4650b51300e0f082d08d5f1abc1504c01904218025ffc35f02e213725fec45712e92fee377833884230ff426284bd01022682107c4c90a02136a105c051004a006c107820b04220b4c04383d501e603725fcc42508420e72552c2f315490a26144859c97ef00dc0034bf58166001a5e8c0a713ab0d6c20849b982fa275245ec27d117a001c01d89b8917b24645e888bc97e72f5c0e38175000d1eae3b387ab14092a460ae8a9097e3066419282b897df0bdc243860897db05b429f8bba92f30bd44bc4beb85122fa601b81ce83ef088c10e82dd03ed27e628089f8940714042648a0287c30f842594be795722d425f2c35906be20025f1c53f02da25145dd4aed8bfe1e74395875b15d92f860b682a697bf170c2fd4af988ae2be4499448d9006204c2464bdd86da009a594c3df0242117c59484b497b7066419582b897b314ec5798bbc97af071c00d81cc97872f0c4db4bd58a8623625e9c3d700520e7a5e8c03d13392f3e2f0856f0a7613fc5b485a306061dec15c8763030e2eba5e6c53b08ae168c42585f89797178418585770c252da62f2853b16d12f2629d8af6978f14ec59e8bbc978b0b7c412834a978717545d582a697830c641a64bbf86420ae41a9819910492ef629d8bbb899213fc26d4bb98a5e17025dac53b0bca2ed25dbc5e113c12ed62fc8bb18bc22ec25d9c5270b2d2ec62b787970ec62ebe26484ff09d5167601e81ce8a4b167429241d98e2207643284bad88ae17f21bac01d06e9255e15385d512ae22ea5d5c6d50ffe1cbc3ce89de943b28741544b3f8a1a2cfa0e5c1c700fa072a5d4c5e510312e9e06e82d6974b08f44d84ba388be213a4b8c5e512e12e863fc88130542173c2ff485d8c6e21725cfc5570aa20ec25bdc51516f5217e217885e973b25742fc4b9b8c620c841a64b9982ce0a5c04982a49573179c55c4b978822174426c4a9189ae2a441ff84109597132c5654b9592c6221a5a9c45316a52e4e0b68549054226a62e785fa9113222447389a88df3191437c83649723137426d83bf06c92e3e3518650971b08b411484ea971705740b8876f0c922e2604b82a2970b059c5c24b8782ba192a5c2c16d04d92e0e0b384e09703160c5b94b7f8502245a5bec57f11d92dee1be84f896f310ac2134b7787ee16fa4d4c9a907f6226a5bac32111c70d3c471834c96e71284317861e96e31b5c5a34b6f8bce14e42fd4b6d8e86126a5b5c11306a52da627f8b569107204c40184571106257a5b3c06500812d9636b815d05411e3e13585410f1d2d8e225845b0e492d860968b5f88ae12ba42cc61510b2) (ReplayFast.packedGroup 6 0x46c13746d1807e17843f3865d0fd21b043ec850d053a230c2e285c904aa023c20e8357118d095601982548d8310ac288837d11da13dc2c2819f00ce001c1fd836b073519762e185c9124e185e621803e895717241d3c6d105410d262388444856320d44e942558b9220f4152403f835e17842e385c90faa1f9c3ef80a7074e1fb41a4803f0fc609543e0815f054a1b54369872f100e281c3d982f7167e1f641e587e90c6e14441be88ed09ee1614412835105620d521e5c5c50795095614e88c3035e1f543ef83a70fda029c2e385c9054a1b543978c25088e27d43f487df069200fc3f185c70b92029c15286d50e5e30941de891d0da61c8c40386590d0a142c52080c1148627bc08d84ab04aa215a25cc5c50c1214bc21ac50b09b500fe1d387ed014e17843f381af0faa069414e85c50b9218e421a87c105ea230c1528b3f0da61f64403837d085a00fc21387e90a16136c297860909720d441598a48886b029c2e4843486931f7c05381af0faa17241a487e3129a1f0421ac15f054a0e9c3f681af0faa18e42f087e70da6201c0d285c5167e1f6401f87e9079714fc2858a0c86931f7c1d380a7035e1f540d2829d0b8e17241a487cf086a1f0430b83cb1849185e13987df088e11645278469904a1eca21ac24d074e1fb405381af0faa171c0af890912ee1b54369844708aa116422486850e5e1b044f7891d0f660bdc1b18a290a5e14fc30486370fd10d263ef824d074e1fb405381af0faa171c2e482e106320b440e883490a3a26cc60487c102be0a9436a86d30d0a1cbc36089ef184a281c2238a010c1219b431b8a2112261fa21a4c1af0faa1f7c1d387ed014e0a742e385c906921ecc50383cb8e621b5c46182a486930c6417082d104721e041d88487129a2c040f98967139e0d240338079020900fe1be842d0a222a9c1fb88f5167a0ec41d083690796228403d803e874f171c05385c913a61b54397895f0fc61ffc3ce85f7035e1f542e188d311b21dd43d98447026a311459f89410fb106be2e48925035e2b1c3ef41af8cba1f8c49285c30b9206bc223847d0bfa1ecc3d1809f107d06be49283a70ffe1e740d78774874f0a742e488c3054106be32e87e3053a17843f389250bee172446c83c3086a0e9c047809f0f66230c15088870ffe06bc3e086ef0f6e1f3c39a88cb05ce04cc0824435885200a401987d906fa31142888860874f172415186d50d0a02f40d7c9250ffe1bbc5588ac50da6196436688470cba10140d2832f053a0b0c2f08119023e195439d877908d20e9c21a88c30e3215e430b8303066224fc0d74ac793a61ffc377879d0eea11842278ac6924b1fb44928b118bb21f7a492cb110b8e17244e986d50e5e24941ab891c924b17244e987ff0dde1b4c32c81a5065e0a7416185e10fce19743f18b3f0fb20df459e89250fd12cf628883f7073524961338b3b124a2a2a588c65d0fc610a421687df147f2cfc3ec46af8b921abc0dc465d82ce1972320c6410c1128ce2e1884f0bfa183440d465d825a19744e4c5c914660cea38cc5c30b92249a32ec65d025a172415086d50ffe1d443778a8d0c1a12bc1db84b28cbb09941338253025a172415086d50ffe1a143a886ef151a0c34306865d09661c6458883e8922f310c3ef490d8b8a2e42454c6a3142921d60ae8b46825f04bc40bc26b067504961f281248fd70afc15c469f8126028c329417380061a7c0b9478f88721e3a2a0c541122d1f962a086008fbb0edc42b47d78a8617ea3e9cc29055106465c781908fa30d6c29d840d0f9b22fc2fc47cb82be0aa23e3c48305d618223e2c429084d1f0e24b86108f7b05f460b401f82fa007c11147b982f625ba3dbc309066d1ed612f88568eb31b5c4024745918a136a2cac8690401163e0b388c51421154e29f8bed09fe21d21e8cbf100cd088619a8815110d052662382e703ca232c2a98221174a0522138cc231775088613a855b043d052617388cb03ca09c43b6855307660eb42548745186e163c0a483d102f20864110824d0a5e1fa43f785e516ae1f9a1e8c2e70b2a0f44297821f049a1d643e887d716d21f4a3acc53b0fba1f1c40b8535089e1c4419a86ed0ff20a8415480af0edd165617381510f72086412685950f8a1f0a1e8c5f70f6e0f443ac87e50fd61f1c59e8a1082930c640a443d18fa21ef43e9414983ca0b9c465894d043205e40a4855307a21d14002824b104a28fa2cac24d04ea30fa2a9c2e71152079446583b11392154c10f852d04ea08f462385948aa70b9c46582710f96154c61d87b48aa7232c0f282e70f9a05e410c894d03ca1f340bc814f05ce27244658219049a1f2c2a984a90eda067c15887d7179e1f423e6c8cb03ca1f2c3e687c385ce054410c894d02ce1f0a3e6c5530f960b9c4e483030952079461d8c47121a1f422a9c7cb11520ec42a982e713920c643e947cb91520ec42a987e911520ec42a982e7119609c44e484a90f96311c2fb81e50f9a05443b687b68f9b0c0c0f28219049a1db461f47c58f8a30f45b487cc8f8b059c3e2490d8eda1ef23e5cc4704ce22a41d8855305ce272425485f70f96099c0f282e702f2053c3b682b10fde2f3c3f347cb8f962432625c50b02d20d8c61a4c498da61ffc403879d1209311e0f2819f029e1d140bc84a90bee177a61dc2e7063227224adc0a708ae)))) (q (q (ReplayFast.packedGroup 6 0x138c2fb80170b921c5430b80a30126194c622850902ba0e42279c5c908560df428a842709e6128c33983b10f460d9c1e386d71326107227cc4a3173d046e17582d2807f1eec08d803f09cf005c4cc87ee84ab0fa4256411b8fc6046c51f80a7002e1fbc01f829d0b8e17142e488c3054a1b54369872f100e257c5038c250fda1ecc223862d05ee182429784db1422142c3f488890fcd046e3f1803f053a1f7c2ab87d90066139c461850d04aa028c04985d90fda0cbc2e285c905421abc36a86d30d0a196440381b50e52046a273c7e30fbe155c2ec829d0fb2143c1ef8599006617144618c450a36136c3b0875f0eb61ac4385877f036a22e42d0818706ee139c2b484f90fcd155e3ef80170fde00fc2ec87190fd2155c3f380170fde0c843ef85d90e321fa4281829d118618c43f683810b8a172443f86d10c46160403483fb0b1e0a8425183b10a5e151c2a486d50da60d9c3e0865b100e015426e83d5090a1ecc04f812110da003c0278a2512191c6638c87ec90bf0dac0034837800e0076242801c897310b4472439198920a8201fc4b90fda1eec01f84a50f9a005c38c87e9185e0e440538b3f12ee1f6422389ca872312e43f685c9053a1eec46182a10ffe1e7436988070cb21b54385803f094a005c38c8c2f0fd21f342e288370fb22184019850d0b061abc0da84db049a061c29785bd07ae0e441bb84fa906f1f7c3dd85c5085e0fdc41b87290f82128425e847908da09d44d383b0906f0fdc21787bb0b8a170c27e85030fce20dc29785ff09be111c1ab885f083a25ec1d148618fbe0dfc3e2c4a10f8920fe23f846f076112e62e4829d0f76230c01f87cd0c5617643ef80a7054a1b543978b3f0fb2171c61284470972272c3f448378b0614442db44b98f761f5401f87cd0c560a7446185c90bb21f7c05382a50da6201c2e386d50e5e3094223868507961f0450484b8807f00fc14e85c90f761f543f187df014e230c509403f807e1eea2abc51111dd00fe2ec829d0b861f543f187ed025a155c3ec8033118600fa41acb150f45155e096829d0b8617241c088c3124e2d2415089c90dda1d343ff826504a60cdc3ce85fd1572116c22588570e4a044438d8a3a87db155c1f685b68f9b005c3f742b188ae0ac2368c9950c42161c03346c186fe109a339c5c30d0d19765ba887e87c3098454b436d8b92274c36a8685125d09be0c4867281ab14cc42b403f96921a04062401d81660db420e4017853a17142e485e1007e1eec3f3819d002e0ae400e80d50faa259c4ce89970f9e09bc3f685df08520f8432e87c117c2221c2a4816d011e027c3ce87b30eb611f426f8357083919762f087e7033a1fb415c83030b922fcc1b8851303a2311441b88ce87c317843f3819d05720c0c2e185c90d9a1ffc36c879d058e221c0e887c106e326e4456800681ab007400b85e10fce00fc3dd819d11e21f642e4826f01aa274c15187df011e027c21487b308fa209c20e87c106ae1b443f4851305022fca06ac5e10fce067415c829d0bbe1fb43ff879d11b20cbc2f087e70c1610a432e8c45130e0cb200ec0170bc21f9c01f87bb033a0ae43f183710faa267403489670f9e00743f6830311e21f6430585c50b8617241f087970f461e7436c86d70eb60b1c164881f0146027c04987b30f9a1f042a4816d03aa074c0eb84df0c9219c406a8be487c31f8c3f6860b12e6221c3d987cd0f810dc62f087e7007e1eec0ce8017003a1fb415c83030b8617240968b19151a28cc05180930dda112c4098b4911b22ae40ae8746803b00fc3dd85e10fce23c43ec80170b8e17643ef8bd10e62197c49786c10fa9005e14e826f002e10142ef4017807e1eec13783e10bc21f9c47887d9033a17243ef8429106a1f3c41f82a3100a209c047809f02a21f043d9847d083a0d5c36887e90a26261c140801d06e2005c3fa83ab01f920fe01f87bb057e1f543ef88350f9e0c2413787ed07c212942e185c90d9a1ffc36c86ef0f3a0b2451888d90eea2ae421c85470e2520d61f08429007e1eec13785e10fce172432e82a3104e023c04f87c10f66262423e82e70d2a001c02b873b8fea041232ec7ed0bc21f9c0ce87ff0f3a23643ba8887188a111c3e0851305022624003801d82fa072400e8019083909be01f87bb0bc21f9c47887d90b8e17242ec826f0fbd0f8601f87bb057e1f542f087e711e21f642e387e307c21fb42ec87df014e2f44537873087c300fc3dd82bf0faa17843f388f10fb204b42e185c90e760f84519865d0f9e0a84413845f0146024c0ae87c10f66192c5f387a30dea2a3439a806914291f360ce82f304fa2fcc13b85130c791cee2e185c9025a287c18487b70146024c37586ed0db21fe440982c705920a843ba88d90286148421c874687c304b436a87ff0ea21bbc3ce8a8d06160c3430683e118091b463f685c50b323114284894b11b11b0605385e10fce00fc3dd819d0b8e172447889970fb20d6c5e880c30e6200a436b891f0389197601f87bb057e1f5430bc12d0b9206ba255c80709b10ac63e6895e84df0ac45e8408580fe02140e641af94361b54151403f807e111c30b829d118612aa01fc6170cba1fa414e88c3007e17843f381af0b8a170c36087d90066143436884290fc60954051809315ea172415086d50da61a1432c81b9036a046e1148a5d018a) (q (ReplayFast.packedGroup 6 0x190624a8b348953099c28583390dda1fe443989cc87bf1fe4607411b8fbe046c3f18bfd0fd9046e14e87e30fbe04b40538a4b0f9e243422384590f6612a40a888c302da1eec3e087e3025a046c39a830307be0cdc58c848f0dd6211c46644a98fc6082e0538b7e82371cd417585f7095226d408d82d1000e036c1d8855d0c8209d410549138baa0a5414b8bd10c92198c01a490d8fc61f7c05387fb12171a0449643df80a609fc485878d07be157422283b080df01bc06248ef8d160362476c8270a92300236dc6db119d23ae4138821110d2396338865117161cf20acc1590c91035e04480d691af1e74469c75b0e562c6c20648c7811e0aba460c17b055d02be0578b02839305f40e448bd8ede05641504127824e117c40d48b985f627ca44ac179112922861bb84ee82d305a4450481b90361dd2456c25904411cb62f28aab166912ae39685cb095522ae0a4800691430d8c26e488996c619c243cc5eb10830a4c42047458b9e172c3a241238dea1b5c09147cd82be223446b4123822e1f3414b8b88822f2b1408b833702460cea43ac45f1859218626485030e51217e2488a728e331c643db484d8ae627c2365c4650d95210658588048ff71fe440188788fc30b4415c814d848205323edc25906751f4e56181da8247099450a4117822e048c32847cd977e1cf63e982a08e6f1d7427046b5982a1ad4308471990ca201238ac259142d1b2e05685e511a617544db46c982ee05fc003460d825a170c22b88190c1a213a1cfc2bd033a05dc121401b803600941cf46af8b1a0cac31346a585a20784033465d85be1f3a2a2c54500960822147c28f0b8118ae4b185fa8c2f001c0cf82b88bc71cf43e045df87be1eca279c5c3175913b64dc827f1156001a273c479076111ae0cf84f684231bdc333419b8ce60d6c4a5403f95ba1dd200bc3f30761000e00b84e70005005e00180170fde1284252803f0b8e170c2e484ed0fda066c3ef89d30daa1ffc397879d17a219cc3ec87e9185e10b428b83f7097a111c2ff852f0a92170414087c0833711ac276819b0fce000c00b87ef094200fc202842910c213cc31785870a2e0fdc033821108da12f2235c4ed0fda000c00b87ef0942129401f85c70b92177c3ef89d30daa1ffc397879d17a219cc3ec87e9185e145c23545df89da066c3f38003002e1fbc01f840510c213cc31782790a2e2dda279c7ed000617142e487e9188a13fc33987a30f3a1b5c3ad82a309b2023c04f835712d61eca276c7d50006005c3f784a10b8e170c2e4862b0bb222bc3ef8303064e0cac4ca80a713a61f3c03486cd0daa1ffc36c865b0e5e1bbc16482c717a21f6421683f9098a12f408987f5088e11fc23783330f66104c1d88227022a033c1b0851d10ad11ae31287fb13290766315861e83371f340ec829d0bbe1fb42718003002e066c3ec871508d62e043f4446b8b8a172428486730f461e7436b875b05460a845ff809302ba194a0cdc03f0006005c2e4819b05461ffc3ce867308d5066e28a842f033a023c04f87b3108225ac0cd84f506ce0e543fa85890762127c620446b8a2a12943f48c2f0b060fdc3fd88c100cd076600184ed0c5617dc27184a5002e171c2e185c90bb222bc2f187df06060c9c4ca8737014e274c3e780690d9a1b544bb86d90e5e0b1c16483bd08720764065846a89db005c01f85c70b9217643f089d30daa1cbc4788bd10fb5139643a82a086db044447d400380061f3401f87e30fbe029c1b684e50fa90db600187df06da1f8a272c97708ae11643f687b30c5a09de17b8276890f18b432e43df88ee121c1d841cf8aba0ec2001c4ed00061f3401f87e30fce0afc2ec84f3039e00fc14582bf13c6044c31885c90da204c43d9809f035d073e3f387d90a021fb42e187e9188a14641ef8bd917be2cac52b81510f3a093427281cf0e122c72279c03f057e0c8421584f30c620a2c3688b9b0a2e21fc01e83fb0b820a242c083a3042e0d9c2b244f3807e1fb415f85c30b921fa46228bd917be05b43d187c10dae22f41518199013e1ecc41282f3129d13b600187cd007e067419087ea83bf112c3a340038f9a00fc0d285c30b921f543f1812d188613b42cc81df0fb2185c05180930d4a0a84413815d0006192c3648be70f461bd432f8a97066e08ac27946a58fc61f64096803f034a170c36a87ff0d0a1bbc3ce8a97066e17ec2fe822b0786112c55c85490e2e1b2c279c26d006203120efc599025a00fc0d285c30b92145c279808f0146024c35287ff0542209c0a8815d0f82000c32582810d922f9c3d186f5152e0cdc181822b04da01a435780670076001c0cc858703bd1abe0e482b5039d1a9621585c30f3a17f45f384470c96107409f885e89e704b401f81a50b86172415186d50ffe1a14377879d152e0cdc2fd85fd157208ac1e1854908961c5c3658c2704d913b627987e70f9a1f543f18c430bee04b42e187e90c861abc051809309da1f641ef85050d4a116c2258c4517b205744b08a568d4b170c426893689db1fa42fb812d007e06942e285c30702311427f8bd90ce6057448187970f46000c32982570ec61bd43528703066e06341bc8303145e13b2357c5f70b86172415185a18ffe1e742abcc450bf513ce3e6803f09e6144c2c188eb007d143e5b287a289e71f343ea87e3188600fc3f484f30fb2) (ReplayFast.packedGroup 6 0xb9c49741bb833a06ea00ac35f002921060018840912b0b8c44a47b985da1ee24c5c5d1082525063f886ed0ff22c3204dc09b11a30a5c151473d8dae1a5c39e82a301ca00343b748c182161fb20abc11f1331042e3f488c102ae28cc2f287970f46211c37a897d0c260cdc08585710d452306186830b02ae1a8c62288d88d471e8c3ce86f50dae1cac4e989010d46004c46846a3852a1a8a121ca6114be215a0abc8c10a0e06dc0ab860b065e1f243e087b302f60be44a082bd055e090c4f24941918206dc3e4850702ae0af43cc493f88160302497c14918160b440f081e9000e1fd449783b0918323040ab492f80ae283a460c303034a1f2415e893902821f9a3ccc7b305ca1f0424888c08b371e5c3d188470dea184c2cd8334836f09843cc8bd482af1fb43f487bb125e099c2f28073094a3114285895302ae06da49ecab116b21dd2497c7ed125e1fa249ac4610a8e17e2497c4e3186e248e2b78bc904ce0502454c88702da270240bc35b0a122e5c26c8095014a2b2a3bbc1190eed1a8e3b78b471092205a0a0c56f0a76179446c8bc7127e1e5c13582570ec6211c4f08613028222a20c6c6a3031924460a889cc8abb11fc2ae86088fbb248c4888a308e0b059c48087ff12821bbc3ce830b061a24f45588ab908c22d621c9c0330dd61c143cb8ab114d22b141c9877515721f7242cc2cf01f51ab608f88588d53059c28580a704ce1aa435586ad108e1fe44398b99054a173c2e982950c2605a4325857117f6212608c8a9e8f4f0fe439a46199516219448043e3953629421edc11f08ca272449141b790920ce42b88119025206dc396844f0bf1055e133850b0de21c8c2d586ed10e62a1462586ef0d5a17944248571036e17e42278aab0ada01cc25281570e2e1c94353871b152a0f9a0dbc50b04ce01cc25287a30f3a1e7c37a86b10e561d6c3918339150a16ac08c8129125e06440db41578bca099c28588490ae215b4019835b126a27ec0ab83db07c61e9c2fc844f0e22215c32581190c311e9e3d1879d0dea1c2419c838f02321e9a49ac93513d9254e29d82670bca17ec3d186f506762ac43ce875b0e561ac4186830b0a162a144a9892f131606da497c0bb14e224ba519c53b11b11e6e0948ab1005e1e6a45bc0a7089e22dc4e14a2f87ce169a45bc0a7089e17f43d1879d0dae1cac4e988b7144b004c3b7493d814e17942fe8c2d0f461bb436b8ab113a62a0c480492f805e00cc49e435d92ea11840538a2d06ba206e4098533125d141e08f881a84e3141c1384a21908620544194a0f89020412454c8a9031906ee0cc81bb02df16fc2e085510b2d0056024816f005a00545074a1f8a26067450dc27911ae071a50bc51704f216740cc81c68b3b145c13c859d00cd284e0cc80669413246400349a78a12023c4d349cd8a1227324d3c53b06b617ec3ce872b0eb62e5a0c0c8870a92269a0bcc18102f2001a39bc8870a92058c39b49cd86b614ec5798c34935f17ec4d3c79d0eb624ca4bfc44f0bf924fe2b784ff179124b61d789ae84e3058c29f827091af1b243dd485f8992140c50647b584a21ed242cc46501422cba3bbc1290ce101ce3f1860b065e10144c980730f91186604a89cc80e7228c197860b080a264c03987c8876b27943d9407380e60ed415e87bb025a115c3ba87a30dea197c54c8a9680e717941da8073103112463e084910f6501ce22b830d06160c0c09685e50eea213c3cb87a30f42183c15c87630dea197c3a88a97096a0314039800b035a1eec330838b0c310ed6305832f080a0ed228fc0a5127d12460a489e48487065412143b59326269c3e484910a3e0c24186830b0eee04b43f684570eea1f3c3d187a1057a1bd43a88bf100ce0f8403483b490a30b94157477786120c0c3f687c10f9e05ec17182bd055e023c48c88b313ca032449687b30f261a443404491934e12443dd812d06160c343f684570eea1e8c3d086f50ea22a5c5a78267076b195438f84570bca217c25a83b510ae0fa429a864186b6235c2fc43b58a8e0ed44bf463f88ae179429d850b0bf22f343d0860f0ea22d82248c9a70c7e124228fcba90fd912463dd8491025a2a3437586ed0dde1bcc423880310261ab43a8885f0fda1fa42f284570c2617e44f384b50ad2147c29783d7077216f42db83a90e2e093427e8777153a2b540d885790312194a248c7bb025a099c3f68b130bca115c37586ed10b22144423881309222aac3204a01823e197c4cc49f3803202d24e6c85b0671214613583e510a20ce24d3c5db134d234e53a826c876b0ed41dc88d288ef11dc22249c981421a04341869110061bbc075841506760cdc5628ab1001e0f0412c8afa934f264c3e449998142030212ac65513e21c7c12a499382361f52320c6130c8218523dacb6f0f69261e50a806900cd25de3b78403106125ae59986eb0dda124442387f91026184c46c87750a3e0f0c3888b4b0e2205740b887470ede024c58c49618bca1bac3768847185a184c230857302e224ba40dc465103525062f286cd0ffe211c377879d0c260cdc5628ab111b21dd408c86710786147c2278724919b1bac37688470ff22334152493f8056031a497c7f9185a0a8c2278a86911b09640af888d066524964ec83090ffe1bbc3f846c593a63084480426d8d8a09b248fc3610829243622a83dd0969))) (q (ReplayFast.packedGroup 6 0xc243f688ad0f821f64019850d094a17943ee835b0f66296c17c83930db2211c0858a450226046409481410b92171c164803f0192111c07f808f018505062f2897d0c26125c3a087430e0219d41bd8575071e193a085c35b14b600cc2f289af1796151c29a87250eee2912021c0430fda1f6413a87c9028217143d9810b0fbe11f431f87c105ce052446586950fea2fd4082463f910e05b411087a304a218fc37a8aa082171fb42e287b30006029c085873711521f0239bc35b145a1bb4365c8f30e75050602182750f92000c3f683030b861f040a087e71312001c0be87370f660b9c39e8aeb11821f7c214801c82831fb402182750f92170c3e08303034a12943ec86cb0fbe10a40a087838f66185e0a488370e79050600185011246170c185830d023e027c30b809f023e05044a346cb8006140449187e90b861f042f2835b12ea029c36589af145a296c23087b30a6a1a0439d8b3702262aa239dc14905021cec39e832500ce0ff40298769000d1cf617389b518160ec239dc14905ce2bac0be80068b8b17142ca43c382da0f0a39bc11f013e030434087f909ce0aa22e1c30b061a221c0b687a30c7e1bd436b833b1696212213ac7ed0fb209d439683db857a2fc400f87e903961f9c0c085070f31072e15e81a5033a144c03388d7039509d615e87ed0fb20c0c124c93b0fce1cb42f281810d5a1e62021c7bb0fda1f642e188ad0f8209d43e488c3167e09242ca87df0fd21ecc173847d11961a5439a87f507fa0a1c08280870166010a13ac7bb0fda170c3ec872d115a1f04171801f0a0e0f6c3f487b309220c9413a87f500ce05e402988590f21170e3ec87bb00661434197830306161cdc16187c911860ae42e1818704ca06d450a86ab0ff21a3a39bc3030fb21eec3f6872d07b714341ad83db0e6e1b8a396c5dd0fbd1b8e3e087b309220d7a1c7c3590a8e0e3c57185fa839f1a6c0e746a9899e13a234dc11f013e288a0e7c2930612000c2f286eb0dda1b6442387f910260b244be881f11b22214087843b0126073a348c6f50dae2ac450a868f96962efc04986e28d1302cc082463f910e097c3d186510dae2d2a30cc09f165a25c230bc4e70dda1a0419d80bd006209b2273c15d02e2139a2f6c55b0b8117160ae8171023e027c19b86ed09cf1fe440982a311b22ae45a982970e8d12a629d850911b230e41c841418a0213241e1814106160c342f2802d006209b450a8c31169612a42738c488b8720340dc88490d561fe45a541239862048c13287a316a62cda2cac11f013e2872273c547074d12a60018b4b0ede2c2a1d3c5d507220e9c29a84370e2511de28683590a8e23221e8c549105d0f0e2a48b94873f11b4273433984b209943e942cf82ce09262f2850b124e14ec2e9896311b105062f08140839f0f0c347419b8a062c9206cc4710761011e2a384d8803f03640018047003e1f3c4ec8a4b0be2249414986cd023e046436c8847119e0b2452a86130c2a10ec3bb856d0d11036612487c8808f007c18487ce803f092423b80d9008e09240cd840500e61f243d980a7039e007c4a087c0803f120c1758735003e04cc029827f0202041416780b900461e420e7c19b00e6011c12487c9014e129406c85f70f76099c46181cf067212a437688cd0a621fe440182a50baa29da0e7c19b00e6011c3d9848304921f2405380d90f761f343e0850b04ce1aa44b6889706ae044c0148b3f0fb21e9c3c140d9849211dc18180470336092403987c90f66029c17582d103a203640e7801f0f8205b429f85950551007e1758c0b0e6a05241af89b304fe007a0e7c2eb1816093413087c102920d7c4d9801f800e073c00f40d98f920c0c19787bb0586099c461850b0572061c0a68241134a185c0338295052e00240348a7e808f0e7c05082490f920f4437586ed108e1fe440182a30b9e175402389fd0fce2f4447887d8808f09243e480a107a21bb43fc82a3052a174c2e7809b12021a4437a811f03360b1418180470f820ba416882d303a2032407280e7001a118c22886530e2e15b4298869a808f0c3404d80a1023e1b143458a15008e0394075845101b10f4608f833704920f4423bc0030f910f461868303023e2c84050819b049201cc25287c9067609ac1308a150caa1f043a482e905a6032439e87af11ca1b5432d80e708c611442f68b350f850e7e1cf82490f921eec4618618873f0f4437687f9073e0924050811f0f921eec19686e30d2a261a1e8c8430f750e7e12480a1023e066c174832d8f921eec38a87c08493176c0cd423d893a11da0cdc5991182000c0cd87c8836f14ec3e88461102d066e2cc88c10bc2171c2e285c30c160cbc3f687e7036e1eec0ce82bd05721b241e8839f065a001c124823d16f62f5c62287d909fa066a1e8c2bd033a0f440e585150fb21f4423287b3134e21420dbc59911821fb413381b70f9e0c2419a86ed102631145ef41b78b3223042e187ed14421ecc13385c70b8a0b9431f81b70f8212440a48c450a16001c0bc80570d2a1cd4034873b0fb200e4013835709b21d843ad86f50f3a1dfc19c85f90b460464227872c8e7728843d988e90fa21f8c223873a8c7f099c2cc88c10fda178431f89528d330ffc34c41bb837e06ea00ac09d002909c612e827090f3000c43c41a38b8e068a497c0031431175e00185d686bf) (q (ReplayFast.packedGroup 6 0x1f040858181066e049c37681cf0f662d243e781491186185c1928007056e019c3dd82b31371060608587ed022e1f2409987c100e600fc3f1830306120a7c3c187ce821701cc215802c807f1fb408b87c902661f04001802d00e610bc2f2803f030217143d981230f9e073c1498337066a29a4094810b039e0cd419b813304ae1ddc4318226830300fc3f681170f9204cc3e08003005a01cc21788c3059e16543f487b307ee11f409187cf04ea1c643668113108e2b5c25f412388fa185c0a4832517ea1fd40c0403f8fda045c3e481330f8200b4039842f06060c24186830b0f9e185c3d9811f013e00fc091833b1862139c37641238f7604cc3e087b302461fa4140802d0a2e0fdc04f811f00061794197826d00d201ac0cd87a30f5e1dd446c84470a5e16ec2b48611091e04e425f419b8dae1a5c15482a301d603940b8829708a61dbc477403f8f92230c34887a3007d04ce2e1863e822f1774039c7df0fda045c3f1860d00e5045e3ef87ed022e1f2400187050f76029c454801f0fd200b41fb85e511e21f9c09985070f66088419b83350336046409487cf03961e9440f4221814e000c3768961164d066e3e086cb0f7504ce00187050f76007c3f480a711521f04140802d0a2e1794305830306120c3418587cf03361ecc09982e7136a01642ad821f0b7607842cb419b814e047c41984650f461bd436b869706760bec472413386060c2439e87ce822f1fb408b802d085a1f7c00f87e907ee0da43f385e10992141c3d981330f76145c15e819b0f9e08843e0817b05020be40e382af032a2792110c5e5110e088412887a30dea0cdc1168777089e0ffc1d3419b8f760af41ed82ad142d04ce2f085070992129400f87e90bca00b41c088ad0a0604cc3e7819b0dd61bb43b1887310260a6c0b489350eea2ae422787110e02192c1bc89548337140c2648ab1158a0cd4534819b0f2e2ae41c9419b805a0e0432a870306f21d242f085e50db21d8c423867909de25f42b98189092e0ce421d82ca822f00b421687df003e1fa41fb830306121f3c1b487e7022e1eec15e8a0902fe285a08bc4c90bc2179401683810a06066c371811f106602843cb87a30ec61bd432f833b022e1c041bc80bd035213ba1b4c37d0a2211ac1cd83a1000e0da41ba43db857a0b9436482ae82671f043d983f71196052439a8133050e021c01c8006874f26dc3c2829916b50e4e2f2893512790a7e185830d025a0a7a1b3c1490f9d0bf61b383b085f701ac075429f92e2027c12187a302e2057437a86d70d2e2d1c54b806b10d9090e4b8809f138108f643287da844f0a4c2f280030a761a1c3cb859b0db2211c1138390807f236455c803e844f233c309815d0a45048e2f286870f461b5c37a811f0b8a0cec590830d04d6239201fc547024500c617282e30f6100b601f85d9005a0e4c3e487d9007e182c19787df1326007c05387e90c6a0d6c01887cf061217c414989d90d9a1b5436c872f0592105406484470c121e245cf403187261f24305832f132600fc3ef801f0fd21f641ad8a2d0d0200c40ab87b2806318d43e3823d173d00b601f85d907261f243ec803f0c160cbc3ef8993003e029c1d3802d0f9e0c242f8829313b21b3436a86d30ffe1b6439788070dde0b2416382430f820bec3d9811f01961b3c1998031044e09b2121c7cf094a1f243ef87d90bee07e40eb82fd01c2029c0b6835b17a210542e883ff09be152c39c402d874e00fc1c987c90fbe1f6417482eb0f821ecc08f80a7003e000c0b6835b169a0aa4516802d00621b5436986810f521cbc4038bd1082a244c49585cd0ba20ffc231850109be14dc59b829f04a22b3c121861a874f0e4c3e487df014e1f6401f8033074e1f3c41e89d8874f0ba417587c10f66057c5a643938bb600fa1c7cbf5030109d60b388048493027c4a3422d8bca206419b8335023204a412886750caa1d0c0a08497113d072e4fe8bcb04d906060a482e713d505062a685390e2d010e22783ff136d00fe02181a5007e1f8c3f687d903021f3c1848ba90fbe05040614181808600fc3f1812d0fda17943ec818103961f7c2ee87c9000625ac19b41cb97fa0f6c3e4418180861f6401f87e3025a1fb4305832f060606043e489930b861f0430c87b302920b9c39e8059090a2fd40828007027a01ec0be8bdc83030af412440438fda00fc3f187bb0fb2010c2f28409151a1f7c37687f910262f9c34780c38bba1f22021c7bb006604b451e830b061a00cc0968b4f106a301201fc7d90fda010c3e7803f034a05043e484a501861cb20a0c3090bca000c0e782930c7e1edc53483350252042c29d84a904ae23640b8815d16e21e8a085c26d045a089c36d861281871f641ad801f034a1fb418485e501861f2400181cf0c7e292c5168a69066a04a43d488d28187007c3f481a5057a030c15e87ed0fb20d6c56f87b314b6007c3f481a50612042c5348337066a04a412681410fce067428981cb0fe62f5c5b34141803e17942648501030209b45e588451719042e2f286eb0dda1bbc42388130d0625f4443893515721f04327817b05f21d0c1578497011e2982061c5e1143e1f9a01fc0430f9e12943f687d90f7600fc28683090bca1f2446181cf05262cfc23b869b100a0e9c5348ac5066a0e4436688410a6a1b642668339058d00fe39680430f9e) (ReplayFast.packedGroup 6 0x29c00f8481097e044c08d826b0676224437687cf062e1fe439a86e10d8a1f0208dc0a7003e194447d85eb13b2224445b87ff02131e7459c40d5894208cc053835d12ea07fc37686810efa111c23287b302120ab406a8589076211143e785eb060a1a8c0a040d592ea11943d9835d0efa15a42cc83030fce141406a822504560c142c885a30f9e26d42a187c081ab029c1ae8681021225d4230844f03fe000c00f80d511f6046c42b42ad8466029c0848975089e15a42cc85f707560eb4156822b188a14242d142ad83f61a8c29941098212030208dc5e7099e046a06ac97508c2113c05385d513a61ffc060879d0232035211bc7e9060626ea119c0310f9108163e48bfd0fc507fe4ba8461014e04a41358b050676206c37641418a66029c4ba804308c205020fdc3b10766215a0f5c7f5090220420e7c5330536050642b8b39155d00c601880ed803e1fba018c0310f9e0c1c18283030f9e17ac00f80ed0f66047c0508ad308ca1e8c3d086f50d2e1d4407580e7008a033c0a087e305d212d424d806d0f15050625280f7028207bc2cc88430f7605ec49d82bd17b6019c2c8827f0a4e14ac10e40ed8f9e17ac2fb832f01da1f8c0968457109e17f424787a30f3a188c31386f50cbe1cac32189e70b6216b42d985870b02073c3dd8b4f0a3e2b2432887c10c960be409f89e91039073e15e8a0900ce05fc5f440ed8f9e17ac0e782f9094a17dc00f88af016203dc3178267188a17ec42580ec839f17ac00f8140831f09e40e741418f8212940f780f70ad2150c13085fb0f3e1c8c2d181410a161eea0a0c93b09fe1f9a076c1ef0ad2168c28580b18f76235c15e82af0162282204ac44301b9018646d80dc806300c4096811f06060ab40188331025a04a408c811f003e0c0c0fc81410a860b1418488fb05a60b4411780c90fde01841168b6f053617ec39286470b9a1c6c333818f0d7e1af4395877d01da104404a80a5100204fc47e81ee831f0814100800d0099018611782370a861e8c3ce879f0f421b0c395875b0e46081410085a7001a0eec02686670cd21bdc38d849900c20aac40b414b91fa1882030c061046e28ba076c061046e169c2d1838707cd00c60d4803101da0cec3768813045a2dbc0f5814b0a86007c19d86ed0d7a0c0c18482d103a20814100800d058a1c5c33686e7031e01320f7c9bf0fc507ae230854d10a9063e030805f062d052e076833b0dda204c11686f30ea20c0c00f814108ae2d7c165811116d905063f787e301ef30bc45740ed80620964115825f04c209340fc82c5003e08cc07680f7045a2dbc27985fd0c020c2c2e5854d03fe04445b082e90e961d543a68095014a1d8c32f848d018a050439286650d4e1dcc01a857b07120e0c27481fb031e0b3a07bc7a10ea20db45af40ed86120c0c20287ef0fc60b4c168814b011e03dc1da800503d607bc05a806701b603d407683b107e6021c01480bd0d02200c40985fd0c0217342978a39082508ce18481f90606115c22784610fde052c11982d3011e0b440e880c9018219fc34086bd100615245b7808f0bf6173c2e6808d08220c340078013040d0c36400813f076908ce0fc87ef0296023c596414b86120b44119814b055e0af43dd423386120b4447e8232861708b43da854d0c010c2617287b2846730bc3104031835200c210ac10d00d623ea0d4c6ad0b9a16a2018c303006208cc115822f06761bac37686ef0de61a0c3a881a90f76204c40182ad08ae12d428f85fd091a279c30083b90b96179c26b82ce80630c0c018821502220ab4174c8830e9a2d7a155c5e9089e1a6210ac01f060606a43dd8031058a1e6c47d41a989220852018c0310606023c04a80a5042a1eec1558111055a2d7c3aa86f506762d7c3a6881308ae18043aa865f0e96213c2e585e7091a0b4406281d1035a06a41df82cf845a22ec33b8800855b1b8c3f142ab803e0b1416788fa842b00c415687990f821ecc13f82ab0292302c16880070f1a07a401b8215079a0ec2167c30300d20ab2165c813045a17f4300848d0bce0efc32742ad80621a943e0429f88c20d84246429b88c21f92116c5e912fd089e512890080df01bc13642218532075446741cf807a021a0c0c2bd142d049e02880668217042c56584dd16ba136208dc2931616207a08bc8bd0c95042e2278ab2807f1c9453286b4803f00fc2ec801e805b174c26f401f8fbe007c3f4803f005a182c1978181022e042c3e4811b0c6a0fdc09989010ffe1bbc0e787b3090622e426384bd0f82044c1998127093a2e7a0e7c7df02161f24197860b007e046c00f87e9005a18d41fb813312021ffc37786d3100e1b5434286cd0ec6029c08b8181023e0ccc1b487e7017a132412680030052073c3e085590b8216f427e85170ad213ac0d487ba839f223409387bb0a5e145c4c74127849a09642e085170f75045e016803f0fbe007c3f4818106060c243e7810b0f920cbc305811b014e18d41fb8133024e045c3d941cb86ee0e72093c635024d045e08b83f70c6a1f2408f8c31065a093428b85c1173e11bc47b419b8bb61f220c0c02d0c160cbc08587c9085a046a099c7c9118605b43dd87c10a2e222a093c2eb0f8e302c5cf41178c6a156417489b30aba18244d583b08217176c01f40738142216c19b403f807e1f8c09680730fda179408b87c90266))))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c3f480c50fc6117c2ee87c9013e30b44e240c58fbe031406a837f0b06128451b8acd03fe0ec206ac4a1046e2b341cf40c58f8a1f7a00bc0090fbe17643e0860b0fda07643e4801702da152400487df088e11f4242847517421f8c1d886ed0e9a04b40ac851d152e0cdc476860104be094447d810d0222173c2e985d50f2e1e8c3ce843d09621b5c3ad8b4b15b6137a00bc7c10fda07643e4816d0a92182c00b812d039e056406a86d50ffe312434287510dde1e7454b83370bf62dbc300825f04a223ec08885e908b61c9438d80c509660e2c1f440d5825a05b42a480090fbe209c5c982a901aa174c14a87a30f3a1e8404780a304be094437a865f0eb61d445a3833709be136c0888357083a10ac06284b307161f6200bc7c10fda07643e4816d0a92005c07bc7cf0bd6235440240178fda07643e48009002d03560b6854917262d2c3d186f50d860cec19a8201045e212200bc3270fc61f042a487df01c2182c21484a1115e03dc0f7813301aa15a40f5855302261f9c25f86af0b12005c03342058e2217a45a84159852617ac2fd89030f2e1e8c12f82510db21bd436b8ad1103e201433880a3012605620f5c85506761bb437888130e4617ec29985a70bd20edc38941d980121cb20e7c54907c2098437689030ff2173c41341a98a92063e0b6820e82e305b45ec415782e22e1a099c49f069104a62ce855e81b3040c03b80fe81370524168800703c226c43de40738bf2172c21a4009803e00243f7405f8a922be201ac4310d8100c645187c8801301cc02f80310f92029c00480d90dda1bbc37887f910061a0c3918a8113a6240404d85d5052a05c45e887e90fc62474116812d09ae135433180c711be00d206cca8d0fc50026004805f0f92029c03984a101b212e43f688b1064e1fa43ec87cf06b614244ec86d50da61cbc4038bd112562e5c1ff8afe81b312843e480030fda22c40ec899506560c9c15982b70fd21f9c2b485910f9e132427f852b13b21b3436987630cb2201c2748bed06ee1f042138371085a1eec3ec88c313d901ce00487ed00be1f240398599047e1f8c36880d907f604cc10540d9814e1f8c3ec835b145a242a039c4a10c5e2dcc2c38067159a1f243f680d9107e1ecc11b82ab0fb10026094805f0f9201cc004412980be055c10240b187f6063a02fc5db0fda176c02f80b1006231143f1812d08ae0cdc40a86008163128402f85db188a1fa405881290fce12e43ec835b0a12296c26c85cb0ba21a1c45f81b68253017c3f480b10bb6311425084a512661f64216842706ee13fc26480b109b20d8c1b08bbb02a224cc0f58119025206a437586ed0de21d8c40987230ce6073c54784ee835306a43d98031066a2a2c1308257039e1eec33087c10f460af417c865f14160aba0f5c031066e1bb437788130d0624fc30040b180621d843ad86f50f3a089a02fc1570bb600c43f18287025a115c40c87b3055a0cdc2e785cb0bce17a42f5848f0dd61bb43e788031026017c2468327131a0b944f38601014a0d8426b82d10b0602c440081d10fce062433b41578c5e12845668b730b0e1b4406c87b308ca2e043f384c90ad222bc0f5842d084e0ddc15982b702ae16a44c2867f0b8e1eec3b1850309d107ae05087d906b6091a06cc7f503d6036440842ad90a60cda07cc0f9066d0aae1ad8afc85370fec48d42878fc60284018805f0dda29e2039c11f006201ca123c41514021cc20ffc3f10b06144c1e486250b6e21ec0ff423f8c521fa20b5c16d1261051622a891e82830fec03340098f661fa405381410dda1fe4409890113b20a6c3e7881b001205ac45587c0828300c419b83350fe2046412b87c1028221243ff8b4b0136274c4ec81450c961f3c00488aa846f18bc4e54233864e0ae2116cb5b14a5089e19b83350232073a0ffc3cf0985073e14d822d167103563e08261185d017e3f688830fc500c60768031060622c402f812d0fc5017e0ff80d5003e00c405381cf0cfe1a0434187f910061fec377874f013624044e989d91486115422c833b0b9e174c2ea82950f9e1ecc115891d05d6004c113876d10021b1c37081d1062e017c08884b3170a14c429241cf839e03520ffc303006222c43f141cf814e03020e4c52b048a16420c9c3ff081d054e0a9818909a10636028821c8237116407340d58f92176c018c7ed003e1fbc01880d5040903c61fa82870bd9035611b823301aa2af43dd40d5860612940f78569094208dc0d280d50fb210b447887e702360ebc2c5852b0326063418387cf05a21e1c07880dc832708cc053830304560c143e782d10f0e03c43d9811f08ca0cec07ccc2d0dd903c607880f90e1e019a0c6c233031a27643ff81418f3a08b40a0418d8466129400f87cf11f60c5c3c3812904d61b8437280c906761c0439986f306f21264155818c8237128411b80d50fb210b4478811b0fce06942b48599046600c42fb8303065e0ec42c8843311ea08940328247048a08fc1bb818d060e1f3c168878701b6110409c8301097e0e5c1cc81930392001a0c6c003003e05043ff876713a627642e98295062e13c40c686e082831bbc3ce81ce823708dc2cc830307560eb41f58591044a0194122811b060e1f3c168878701ba03e407884be82370ecc1d582370466029c0a087b301ba047c3c3811b0f9e09ac44841418766) (q (ReplayFast.packedGroup 6 0x67e0cf87e686930df43f343398b0a1f9a19ac58d0fcd0cce2c487e6866315fc3f3419d833a1f9a196c5130fcd0cae28a87e6864b14443f3431b89c6164218bc4fb0fcd0c3627a87e6861713dc3f343098b061f9a183c4e30b2d0c1627185188603138c1bf42f986b6115c3e884ab08190bae16d886e85d3209c4048bec85cb18c4311402d82da00b2167c5eb0fad0b2e190862d0c450ab616182ab86320b42151c3e504d216aa039c7a10ebe01ca150c72f12b90a1e22b888484ff0c1c18288891109055e0ab8710808717a4021426d8ffe1e744b9426b883e0e8a130c3fb00ca145c2df8bb30535097e14982cc84af000c4bb424980660922128c26d0d1e1942123c5e9089617e211fc5431169058612e8160846f11644a4422f932e0d52094c2db05a100d60338997069604dc48c88ff05a224b406e809503e60eac01a8129044508b65f58066818b058c062422b80ae1a2204dc81310e6058c04d422782ae2d2a10ec09311a1085600182930be220c2105c15f04ba0a9c4348208831b117c0c641ef83de21820ffc5f10592233c06580cd0c9907be2a4888083d70d940ee86bb0df9077e2a58209078213820ecc3910e8a174c31541b182be06c20e7c4650bf21e84050872f0829070e43e82a683731d7443041af929617e20c6c5430c0105f62f385350bf10566401881313bd052e1fd85be82870c6c601412f86220b2408786148247152432041198ad61aa2084c293104d00b62a488870f461e7436b875b005a0a8207cc30f058e08c430940f1854e1d6c2e9843481ab0eac1d78562818b048422f85490bd617fc3d186970d86096c40581d3049e080205dc3ab075e159204dc549120902260b1854907a22b242e586ed10e6137a037c2bb057101ae0b381b8802f052c3c3400d88ea2df2005c139018a1eec00b832f0fda07643e4800b001a1f8c321812d01121f3c04d80f90f65003600587ed002e03140ec87c900121f7c30584a5185e0034089811f02321ecc06a87cf0bd603c404780bb08fa1f1421484a106ee1074620835707ae0e5434387d90f3a1c241c6400d818a18bc00587ed002e07643e48089066e1f3c37683270ff2204c006808f013e0d7c3d9400d8fda0a8c2e7855680171fb400b80c503b21f2400487df0c16002c089811f025a0cc43d987e3185e035431787cf0bd60034047847d0f8a10a4250841d18820f5c1ca8b2b0fb100363f685eb0b42207a005c7ed03b21f24305800b0fc601bc04f845f185a04cc376833b045600343d188bb05461b5432d886d042a1e4a006c22b013e1b5c34b82a9054621b43c98295001a01ac0868b4680df005c3dd80c5065e002c32187b301361f3c18383050fda17ac3f181d90f92002408480a3012601bc442845b08962f9c565864b0806057443c406f8b3207e43d186f50cbe01bc19d4109860e0c14062832f0c86166400b81d90f9207e440f88910daa09b43428c268017005c062860b094a18bc61787ed03b21f24091809f02121f3c305800a8213207c183813311221ffc23384530211002e0ec87c903f20b143f6800b0f46027c34385cf035d002e04f86f50dae197c34b833b05520a8c05e825704d60a5414b800b11f61914086866701ce0394233804e82471fb40ec87c900121f7c3d9812f0146024c3d984a506061fb43ef842903de048c62285690f9e07ac2f58293060a0c1c1358158825f10a409187cf0bd6207c4108686818b04e406240fd82fa0632062c0090fbe04bc06240f1852617ac40f81330d9a1ffc36c86ef0f3a0b2419a878f0bf5031600b87bb018a03f43f681d90f9202243e783270c460c9c00487df01e212843d987e301f3027c22f80f881fb00243ef80fd025f044c08f812d0f661f8c23e842913b903f63f687e903b21f2407e87b3013e0c0c3058623115e123c3f1845f185a04cc376874d025e0cec25882570b3e23ec300810d0f461a5c3c940fd8fda00243ef83030fd207643e4832f0c42188c45784a30fc603c43e785eb060a0c1c0a1808f0146024c07e89ad0a56149c2c587e700ce014c13f821d02a22f6207ec7cf052617ac3f483b1090a016407e806902b319c4324850f0d0d03f609e80fc8287207c09988910ffe116c225810881e3108430b40c5802e1eec3f681d90f9200240a1811f013e0384140832f018a1f8c09d845f01f20c0c31086230da2160425183b100aa0fd407881c3010d050e0ac87b281130a4c2f583370dd61bb436c87f910260b1c164881f100a22142fd81430a42022421c80a30e8d056600b87bb03b21f2404d87cf052617ac00480c50fc604b40ac83370dd61bb436c87f910260b1c164881f100a22142fd81430a42022405181de81370c9c04d4159802e1eec181809b0f9e0c1c18281d90f920a4c00480c50fc604b42cc81f90da201a41368a9711221bb405187f909c9026e173873d0ab6026a06ac47d02920e3a00bc0170f76035409cc0091621035600487df0f66047c3e087ed01aa09842a1833b0dda1fe440985dd0f92027c4d440d581aa1fb43d9811f0f8200243ef860b185e117c2ee87c9013e30b407c86ed0676097c128813311f604343c986930cb61ffc3d08c2a82672214410881e81ab1fb400487df0f66047c3e0832f01aa09842a1833b0dda204c300844708be1f8c21484a1097a1304041813881ab1fb43d9811f0012) (ReplayFast.packedGroup 6 0x18540e881d7019215a4247843b08e614b40fd416b8f921f3c14980030fde16643f6828111b212fc26687970146024c36c88470c9603e4097865080ff1f7c3dd810700ca1f0428287cf057e01fc3e4838906421fbc2f8816b011e02843d9819b12d224443f6416b8f9205ac3ad879d146600c20b5c35b0a1214fc5cb872b0bb61e7451987ec829f1b54369872f100e2e5a03fc7df052605b4267894502d5019615f83c90b32073419587d904fa0afc0ce806513720ae4190800709da05d44e3807b00ea01fc0a78593062e109421182830426243c301855f093e0f3c24c42838b320a0c11187b305ea0cfc3f68c4516521272140c5990fda311426d875d0ff9073613e82bf033a2fca083c7bb033a1fa41968107050214c43ea82bf17e5041e3dd87e9065a067408382bd1435041e3e087bb0fd20cb40ce87c90006041c29887d5057e14141e8828b0f9e1f640e681c717ae0e0c149802900820c0c19080690fde17c40a8833d000e04fc1bf835d06ee15a41ac82a70146024c32585d90fda2f9c44e839686b317c436686d50db2211c38588cf0c36074c0eb89f107b20d641c6433d88520cf2298c01f00161fba19ec32d033a0afc14584390a0e2f5c1c1833d000e004c1bf8085084a1272083c7c900061fa4196819d0fbe133c00487d5057e14141e8828b0f9e07340e38bd707060a4c014815100820c0c19082a700d21fbc36686d50be21b64423868505920b1c05f810703a6075c32a87790af2184a13cc51704f21674033887107f6006a295c47f08de125a291c3f90a45149619382d105a602541ed452387fa0c1228fc0210ed114662f28bc28a2b0a4c5f1451388721fa2288c46502b112fe3e487cf0fda31143744301860210a425f450f88521072257c40d095b0fdc2414071895e01c425644f1857e104c27a84f08a0f0afc145850708720d32283c43909e913ee2a484fa8a0b0afc0ce896680bb021c2e083d300b902ae0558363131605a226cc17d150a17e42e584d902d20d8440042a188ae029c0b3853b00e60a844ad44fb82da07620cbc19707e513de3ce87fc802726744d180668023004c00882a883ef0aec0fb43b7914e0b42146c47f076d07fe1468260801f211c36c85e50a7e058c12e850b15d22bd460d83cb15b22a140ef84e115ee174c2e8806d14aa003c0978b35163e07fc06684530c1e10f227ac99d026e08ba279c6d9073d033606680cf100113c64cb834c89df088c10d80771125139e1d583af0abd1396216848c85c70c6417182bb1645138e09b806686e70b7c09a8350860f16fc2e08527060d07de47382db1781015602a83d506e6009400281f6896717ac41143c78a2e12ca06cc0db01b10e862f581ee87370fdc254437587ee0c94216834909520e6c24183a1078e0dd2254c43909510da61a4836916f10246066809101cd12ee24784ba89af0d9437d871089ab04841ef89c4899f029c3ef44b7882612da263c137133913160c3806e89830fe41ce41e782922a941a5899d00a608640f384c0898729ac51344c18abe0eac1e7894286f318c4145834c8233126c3a0873f0e021c941bc811882ef0af40bb8195123226744cb803d03890e6e1a4842d073512fe23e842686d30c941fb840d09020d241b482fd073511e61f88479091912f61fe889a89770d245bc44b988fa2b3225bc46b0c1112ce1fb85c089632a8c09b88e7095726741a644a9826e019c47383390b7d01ce29d807281f317c407c412f8be204ba252c5eb124d0186193806082d714fc0b54017864e005a117c2bf045d0e3e318838e87eb18dc1fa44a18bc21fba24fc4a50c7904f6252813c8277129409d4489894a122224ec4c50fc5126625f87e2892f130c3f1449589821f8a246c4bd0fc5120e26387e2826f04dc3f14481893a1f8a238c4710fc511be23787e288db11b43f1442988521f8a216c42d0fc50ff61fe87e287f30fe43f143f787ee1f8a23fc49f0fc511f625087e288f712dc3f143f187e21f8a23cc4790fc511de24087e288d711fc3f144638c5e1f8a22ac47d0fc5111624187e2887318ec3f1443389761f8a218c47b0fc510be31a87e2883f18cc3f14135826a1f8a209c6390fc5103621787e28807239c2df43f58c5203b21f9c349061503b607687d487d7117c04f89c287cb14ec285816703b10e1e1938386877725941dd43e18b6a2a9217cc27d05da203a0adc2ed02f602d207dc2930bd6041407d84470dbd036606c88a4828f13242a485eb08ca0f845768c1312b217fc17c876506c61e8c37f81d502b6051a1f0c813100611945ce40b5800a25bc2ee80b487b7072431343d1833a0afc4c283c9933a0e0a1ddc657054d0ee62328c12876f0c2430f4399857e0e62198c3310a590e9e19686370516154419885b8873f08840ff439985c20c64168822f178208e447c41b184ba06c21cbc19f06ba267c15c423b869e08ec47c439583ca05245d34393892a296425743918632291a1c7c587064618921c5c465015a0be415386d50ffe1cbc3ce8b9c85f3173c2ea8958835f115c284835b0a760be42e685d1035d09862718260806b138c01a41c989c607220b7c4e302dd0e2649d87e6870f138c3f0438392721f9a1bfc46b0fcd0536271814c86fb23c43f3436d968a1f9a1b4caa70fcd0d7e56087e686bb2afc3f341a183421f9a0cbc1970fcd))) (q (ReplayFast.packedGroup 6 0x67403f800500aa02d43f787c90332061c15f803b007a1fb41fa82f705ea0b843d987c10f9e027c0b685f113021b3426880150fb209840334015813e05b44c086d3100e1b5432d86cd0db20a4c2648501031e00540ba8537077e033416682c903fa0c0c5b580e4807b13243f78199030e0afc01e87d9016e02fc0f380ae816f10e427182b706a502c62718352807b00f44ce833f03fd00f628b82bf007a07fc14483fb14120d1c28f403d857e004a01dc7c90fde1f7c0ca8199030e0afc28385d90fda02dc07d8517007a1ecc04f812112e21e8c215869710da0114058834b141200ec1b5815d074502c64ce8345016100f615f88250696267450b803d07f6147c414818481f713243ef87d903ce1f0405f87b3104a2fd41a58303133a0c6402980fb0f9d02fe3ec8003013e117c09089710f2e1e8c3d087630cbe1d444fc80bf070a12d205bc2bf056e0d3205ac7bb00ca067403f8005030e015448b87ef010b1fa403acbb1146501563e48199030e01d43f680550fd202143f780b709c602d40ab87b305e61f0432e80a70a29055e2328bb4816b0afc1a580b509e902de3f68bfd0f91021603a87ed0f92029c0cc8085083e115c5d580b702a2255a05bc0750fda06643e480a700aa021420f8321057e02dc4128bc506961f3c1798c0d0f8102de3e480a708ae05643a683210fd210140cc82bf0f6602dc0908ae516621f6424783db02ae1f3c4c682d9075e0c6a0abc457110a1e8c3ce86970e56282401d8a4c810b0c8415f862306a6123c089882509c61ecc22b81590e9a20b202ac0750fda1f24202819503320afc042832113c618c441280670f6602dc041815700aa28220abc151037e2ee41c54055857e278c318806700f601dc04184e3104a12241908379142e009c1b783ab075a0f3406e8055002e0bfa042c2b700ea1fb4042843908ae1fbc3e480a703320afc3ba85190f461e740a88a090d2e1cac0ab87b3104a2f141a587cf05e61f040ad822c82af115c0538405057e038409080b7149a00dc00940858fde01d43f687c9014e10140cc82bf010a115c15b8353022620943ba81590a321ecc05b87a30f3a1d340a88a090d2e1cac11b8a4d07ae070418340858fde179405382bf0a0e138c1a9899d063207fc1fe87cf0fb20a4c264850106b602140ba8465015f05dc3e040858fb20d6c280829302ae2ee457640758f9201d405383f507321f3c05787c102b6066415f808513c60b2c033808309f21702042c0a707ea0e643e780af0f82056c0cc82bf010a05bc1a9815d8106019a0adc29309fa145c3ec84c906b605d2042c7ef07ea0e643e782770f660c0c4ce806903fe02143ec40af857e0bd44bc85591492121c4ce84ef010606ea03ac7c9014e06540cc8187057e1fa405787cf06320e641708bc500ea18b41a5806705561ecc3f7807708b2056c0f9815d0c06088a0aec15107be1d945db415b86320b8449640af8fd21f2405382bf015e0c8431689790a2a1f02057c7c90fd2061c3f78bb70ed61b5c4ec407582b6019a002c7bb033a01fc032800500ea1f7c3e484cf0fd605ac181832106321f3c0e287e90fde17c43e482930006132427f85150f820bd42788a050f5e1ea43d686d7100621cc34e8721015e0a940a28a9102ba24cc0d141c586321f3c149899d057e0fd44c287d9099214041ad81750f82070c52482f50ab20544277416b8f920c643e78293057e1fb40b587d9099214041ad81c302a2071c0eb844702ad05ae18c899d00d20c8415f81cd130a00f427e87e9038a31140a8816a83cf14041e141d78fb213f418284c906b605d43e089f50fda055c22b84650a0e05de17987b282eb05b40e141578bd61f6427e84c906b6175c57681c307fe100429a854702ad01d603a8c4282b704dc2098352810b027c14984c902da1404153801509e61b3203ac0050f921eec03f82bf033a019403a87eb06062674190831902ee056c09b80b5010a10a424140858a46021205ac3210fde179418c87cf0bee10e43f480b50f52204c2ab415b8f8217dc15f815b08be1ecc17984c30262014c24f810517ea2fcc0ba83e082b71fbc3e782930bca056c3e0417786321f3c14983210fde179415f87c1133a0c0c223815b910a1e5c36c82c703a20dc205ac303064228143f740758f92101400182bf099215244b387cf052617ac03a87570ec21d6c36c88310dae1e7460e85ff013e028c049843704ae19f4345869f03aa2ad203ac7c902da13240fc82bf031e136c3ec84fd038e2f5c0e68a7b0309017e20f84390fde2f1c3f4400591ae0012020c7ed05e213c2002c07f15261fbc3dd82bf033a071c2ed81c509fa1fb42f280050bba1f7c02087b912d21f043d9806f0772267401e87d8808317744f289f2800b01fc3dd819d00ca001415f81c50bb6071c5498177008201ec03a815b0f82017c17787b30f821f643f687ef0bca13f41dc872c80bf1f642ed87ed057e02d458785dd060a10e402f87de82b7176c15f82ed02b62c3c11185b503cd06763dd899700fd0196032807f8a621f52032c1070b321eec032837d0fb206742b085d900fd073615f899d132e260a0cec7bb020e01fc2ee80650f820afc3e4816d070614143e783210fde267403483030a1214fc3e48003052605ac0e6819d0d99073608487c8833b17c436c8847058e0b2407c812f0c26) (q (ReplayFast.packedGroup 6 0x1b4c36c86850e5e201c0b585d90fbe02942fa80b10e4a0c3c1888671151200520b5c4cb0a6e136a01ec47d02d60bcc217803d097a188a0b5c60505e60bd40bb82f5085e0bcc13d84e30a56017c0b542f585e60ff444d801284f709ec4de42f382721f52176c23d0676173c58442278872089a11ec23d10550bae00f87d485cf17442698410850705b414141c386b60a9c0e186d50ba21cbc4ea42e5815a2c32171c6d713010b761d486b882ff11bc0bf402780ae009a16dc4550f6508161338a970dda1fe4409868f0a66150410242d988ca02b41dd415f84ba057c2a2417b881a05ec2564135826a1eca165c2750f9d059621c84e302e905560ed825e807720140b2815514ce29a401d42bf811e102c157815118690af60cc8066853717cc3a942918a9e0ea43b8428982c615243df422791ce0dca0d6c10d017a1e4c0d686930ffe0aa202ac12d152e223c37680930ff2204c11380548493057c124428782ce1352124c121049101565f38c0700a90a16014806a850715241c542518ffe0942140c6ed0ff209d213ec64b040907e604f88748133100404c840e81cb0d8c07240a586c602944954075834e01d20bac1750f81049e09387c081fb07e407e40d583f2035213cc2e30f8109de27787c084e70e543e0426b944e1f02131c2f90f8109861b687c0845708ac3e0412382461f0205dc1f90175095e2aa87c084831cf43e0417982f21f020a4c1490f8108ee3dc87c0845f22cc3e0422d83f22c02111c94f0f8108864a687c0843f27d43e0421b83f223f210cc9b30f81085e4da87c084271a543e0420d90ce1f02029c0530f81078e0f187c083f708343e041f584e61f020f4c1e90f8107ce0fc856483e307e42b1405780ae1f020f2c1e50f81079e13e87c0830707e40c141e183f20a420ebc21f0f81016602c87c0839b07e40fa41c784361f020e2c7f70f81070617387c0837f0bb43e041bd8632259c16d804083770d9c3e0419d8f562eda0ccc1e10f81065e10c87c0832b0b84169419380c62ada0c7c0a11512103c1de845110ad061612e8b1683030d2418b417f890212520bdc3f7064a12a20bbc47d007905d614282dd06a1049e44a82dd02f2088c10d800703c2049a0b8c5e50a9217fa0b7c46f02d711ac1d8415d95e220120adc3f708c61232038cc1500e219c20acc4570bf1055e14287c0828f0b743e0414386520b42091c2dd0285046622b880310e6204c4f3824709b1043e2f2845702c6048a085c717027e194a07ec8fd03e2090418640fb85ea1f02072c4c906b60d840d140bf8ffe13da05bc09f161902d620083ff100102c62f882c90442033204ac26311b902160b684e080ff290c400406588be2522030c63708620e6c257405f88c612e202ec4130c1101562f385e90e21011e023810a80a310b4241404184760d3201ec631071e138c24b403b95622d1a01bc19f064a0fca01ac32b032d004e2318920801f28cc3cb87a30f3a1b0c3ad800e800b1eec032819d00fe00140cc801500761fbc00984e3006a05440bd81bd037e05fc02082bf00be2f1c1a9822f0fd2267417783fd00b900d603f87bb000a004c01d87ef002a061c03285db0fda00d43e780370a0e021201bc5db0fda1fbc2ee87df05da0bbc3e087b315a61e743ad80750a921fa449981810fb1004e00a80131145005e31b816e802700ec3f780350f9e00543dd807f00ca12840028195030e235c15f80130bba1f7c00384570eea1e843a8879d0e561e5c42387630db217c4034803717d6005c27e808f076a26dc59882370baa174453880f9109a13aa01ac0150f7601fc15f8013000a06640ce806506320b6c5e285dd0bb60d2c46b8077006900ee00a87bb000a06540cc818700fe0afc0ce80650c160c842ed803d0fda01540288a0911ae00dc5f585dd09fa1f7c04a86310c3a1fa401d87cf05b62f1403082ea807700ec14340958642176c3f685dd0fbe0afc17c834d16821f0416d87b30f9e02840a340558f76284c002405180fe0c84172807f002a01943dd83210bb6067415f8005033200f4305819507b628245fb88d717d613f43f685dd0fbe1fa415f803b050e04a43e7403b88ae1e5c3d1879d0f421d8c34b872b0ea2005c04783b512be064c0908b3115ca171c08d845d021e046200bc79d0e561e8c34b89690f6602840908a4c802b1eec002807f033a019402a87df002a00ec00b403d883e02c200bc19900ce0afc1908a090fd21f240018199030e00dc00b848706961fb4089882509c6020c3d9852508be027c3e788850f2e1e8c3d087630dae1d444c0893702a21f64144842b06d613f41ce84c91141005e15f83211412005c17a82f305ba01443f687b30f9e17ac01e862306a6123c23e8113174500f620f834712e6048422f87690f420f5c4ff4017857e0c843f487c9032a06643e080170c5a107c3f6803d178a1f3c2f58170807b1f043f687c90f6606343ce875b17d9005e15f83210c460d4c251882501ba005c2ec82fe80770c840ca8199057e278c318837900ce020c03d803b0a2e0a6c50b8217030a009413c826b007900ee3e482bf0c620c841bc819913c6209403384c90f66027c0018195030e1f642808a09007a128c04a887f0ad2160427583b10ed61b5c01d87c1002e05b44c087ce80770b7401d403d8c6220e201dc9150ab603f200ac7bb00ca) (ReplayFast.packedGroup 6 0x10cc23d8349084d08f60b388c5170508ce13d814884570a0c0f2827301b60b5a086c13d0162068a070c10d0291016e070805a81bb038406e410182021eca07fc0ff0f65089e22287b2842f11dc3d9420d88e21eca029c0530f65015e02b87b2816702cc3d9413182621eca102c2df0f6507e617b87b2838b0bbc3d9405980b21eca0e0c4850f65036e06d87b281e703cc3d940f581ea1eca077c0ef0f6506f6305849e8377182c2c941ad8c4e1fba0d1c61f0fdd061631187ee829318843f74143883e1fba09ec3330fdd04ee19487ee82730c8c3f74133866a1fba096c31d0fdd047e19087ee821b161c3f741038b021fba06cc3090fdd035e31887ee818f18b43f740c190261802038c39300e102262e881a281070a4c252408185260ba2034c4590515017e1b4820c80ab142c0c2403b8d92089a013c2bb0379007643d827680271544198400d888e11b425980ad0fbd002e09c87ed003a002c00687b3013e117c09981ac8017007409687ed003e1fbc005825915921c5411e82ed0dda028c04982950a9a14e4409827c801b003400487df00261f3c0e08149010608ac0034013803a04b43f6801f0fde0914005400d803a0cbc09e80810276007409687ed00260d5c00f87ef001600243ef84170836106412280890f9e07040a4800d000d00763f6801d003e1fbc00583e50fd10076197805e8027009c00e80130526015400f87ef001600243ef809f023e04cc223841d081a28d43674027803a015400487df0f661154287401d8026007401d8973004d00ee00f87ef0502002a013c013003a221422d87fd16aa0a4c00f87ef001604b411e85eb12522a5c5588a6914ce094436e801f0fde002c5338a6915620a4c01d88570cea1b54290868d0d0a0b3406b80c0803b007c3f7800b0f461bd436b803a8027007c3f7800b0f9e007404f87b3002604b4013844701062b24034823c810700243ef8475090a0ec400f87ef038209fa034c6ed102622ea013c013003a027c3d980a3003e1fbc3e78055001600243ef832f004e07040a4814301b2001c02b822b020623e409e8083040a01a42f187e880d307141ea82170761009e096801f0fde002c12c8ac9047a0bb437685cf0a72204c3b78b5080271f3c00f87ef0026002a00ec7cf003e1fbc005801d00270f9400987e8803b007c3f78027018e0c2400f87ef001606ec3778a9704a62a3419781a5053a0b0c09687150f9e00243ef8327046626340d0819f00ce01a447d810d0f6609040038421003906ee00f87ef00160a743ff88c30551031e197801f0fde002c0d2829d058604b438a87cf035a1ecc0e08386804f1f3c3f4812d003e1fbc005871500aa099c494888f0dda1bbc0a881f90d061ecc0a480c7000e00a401341ad803e1fbc00581f90dda2a5c5468ab104a623ec086c1f90dda2a3454b8681025a007c3f781ad00150156147808f0fd206ec02a87b280270c9c0094055803e1fbc005829d065e230c02f82a900aa0fac36a87ff0b2a099412985e70bd2196c3ce8793180e043442b41bb851e1fa4047801f0fde002c00487df065e2fd402f812d048a1c540dd428f803e1fbc1f2800a804b09fc3f7400d80ae003400e841d076200940f4819681d7039c075804901990a3615d804100dd0a2e050812101d50a0e0e087b2828706640a1427f864e086213dc3270fdd09d623187ee8497027c3e5424584ea1ffc3ce86ef15722d3c13f8336844f06fc0f381968357058c26681d505322a1433b81ab0401087660587b2839f0d241ce407594661e743ad8bcf00ea2eea082c1050f65019609080a1039e30441ab86810e9a031c5e98064841b10e41ba41ff88720c640ba8283044e1eca0f6c14705a1076e15d8439096107361fd828e82f710e40bd40b7816e1f2207bc7c91186090c3d9878101ed05de28687d882b711d43d9414f841a079c48a8196822f0b1c16481db019e0b72030c21d0552028c08b405f8faa0bac3f780090fbe01840a7803d00be10a423c83b0829f0bac058c47d0fdd018617587ef0faa11fc03080090fbe11b4206815a80c300f417587ef051a005c18087de807b166421c82eb185d005e3ec8b3f000900562cc801508de018410f85db0bb21f243ef816d002e1f3c4ec86d3100e02c43ec8b3f1406041a00bc01508de01842ed87c90bb2087c3ef801705ca1e043d94017885e0054237806105c21824297814f07ee087c2ed87c902da00f4369880702ee238417084fd0a061eec14581ff10ba005c12283b682ef10bc00a846f00c20b84304852f029e17641ba414f802a11bc03085db0f921764267821f02da1f7c3ec835b161a053c36a86d30e5e201c17384de81db073412540b1802a11bc21783f709021392052c2b90342019a00ac01500c300f40764015885e005427e8b9f00c20a2c05285c10fb20fc41d88501074d018600a84fd085e1eec281850d0fb201841ba4015802a05dc05887b283870acc1a84177885e111417b8c188163005405887cf085e0b840f684e3072102c600a85510bb61f242ec87df0a3a02c40b38004816300f43f78293015a000c21782a703861b3436a86d30fb21b6442386850e5e201c2fa892b06c21c9409780f90ce2029454487ba814b0a2c1e34015973e0ec4217846b096e0bc43e482e10f9e0a4c10f816d17de1ecc1d9803d0fde027c15386cd0daa)))) (q (q (ReplayFast.packedGroup 6 0x3bc16a403d8166001a012c005007600a400580b1007a0a8404187cf045602bc3ef8025043a016c1d88131000e02cc0c2403d8052002c05787e9023e035c0ab835102620384033403b807a02643f6401d8d92079c16081bf04c60d5409681a9003a01dc03d803b0a52053a01ecc43007a1f2400287df02ce027c058845909a900f60058085000a1fb43e48029001600f4057811f039a04f409985df0c12095c23481f4807b059c0018029001602bc05885030fbe133c59f8103112e1664076836306c215a40e482ab0f9e0a4c15286cd0daa1b4c3b186850e5e201c5d789ef148629040c5818910ae200404480d1011900ae497871080530014025825d0a1614fc0b1808100160cbc058803d0052117c0c6809b12ca25443cb87a30f3a1df41ee86d90d861d6c02a8201086a290454282310b9617442be87730ef2218c39286e703ba033c164843d09260c52014c02b0bba00ac00581c5009602c401e800504ba142c0b180810fbe115c0d782890fb21aac3be823f02920f5c08f82bb00de067c0c383b503660abc0148c3317f206b2042c0c70fd9012e3f4803d0a9200140b18081001602c406b80d904661f3c2f58085010e117c09085ff12ca1e5c3d1879d0db21a5c361875b0122096c0d58a0d018a174404e80e30c96074c32880cb059203a4088804b087a2b2a043c00b01ae09dc0154085810203640058005010e05da01ec8a3005700ac00287c9010a1fb4058845f0a920204005803d02ee142c3f480d9010d02163e4802b000a05b4040800b0162004c3f4853f04ba142c0908249013e02dc05d86d50da61a4c35f872f0cb2201c100815f02c22a1421a808515b207442e88095140e1f3c26b844d01d50256005812d05c20b42015c0050f92020400580b1012a1fb405f87cf025a04343f482a10055021e4738086817f152405f8108812b002c0408013018e00143e4816d01621fa429f825d0a162c442028095040a1f3c14984cf120202ec11e86d50d7e0d841b186850e5e27bc5218a28812b002c06381f916221014002808100261fa428581a50f9202c4267811f01da04f40998569112e177c1b1860903e20f4c04a87cf055a019c10d8131139e041204ac50b04ba14fc0b68293021202ec10586d50da61dfc39788070b4a290c56c870c8103046c040800b016204e400281630a061fb462287e910c2065412e87610eb61b0c358879d0efe0b3c1238055012a16ac3e7856b07ba04b4094871703a219b41018161009906560dc818c8273046c040800b0162035c3f68005027209ec0fb87ce8273035c13b411b810202660e3800a80ff1164050809900fd02063e480050102140c27d87ec810300143e4800b016202040638503000613241258121013e1b3436a86d30ec6196c4038ad9141a14bc2a5811f01da15a4275818902721f3c0ca85d90192046c3ef413984961b5432d809f0242176407582530fbd020600587c9018e040c2cc80810f9e03b40e48266820707e406387e90272047c07681030bbe18242d781a2840b04b410288e3046504e606380e18272038213dc45f0741038e10380e30599087613d821c829315a406c80550fd104ce0998148848b275c122428b814211941ad8898850704d41028350827b04f40a4428181ce032416a4171837e05c213fc7df15de1f62058c0b1001509f60b3850b0a760b62015c54902da142c12e803d0176159c35f802f006600ac10483c5009a19ac37d876f06ca08f213bc1c502e109ae3ec817706b608f20a5ca3f0f75016e141805a80171f540a5800b0f91052e004872c8287142c3f4404790e6200c2e8840102d2011a043c0d70296021a058c1430161070610281c084cf04b410282d084a32674111405b80b6019a119c12d029107d62218221048a06a41a841f3844e0942058c0b10399041e13584c7020d071e17880c702e1070609a8a468347019c0988350830b070402c810482e3047c146413b84d604c411084aa820f0d341a781f509c5016e09d81068043075c0e3802100b5021e0d4810c807300e41f78086821b036406b8148820f066416840bb8ffe1d6c4e8403d82da266a006c3cf007a00341d88527017608cc3e78447002a1fb400685e30bd602ec1e783b1007a00140f7810c817700543f6800d0bc614bc223859905d602ec3ec81f30f9205b40b8899b0a1a041a006c00d05d602ec0f982770f910036106843f007a00543f6852f0346099c0c287c904f600343e740bb802a1fb40f987c90a5e111c13e844108da02ec26784b30f9e051c47f427d802a1fb40f987c907ee10e41e7852f088e178c1d8816d0a4e266c27e840284ef11b400bc0170fbd09d60f7800483e70f3c00a85dd03e60ebc24580fc83e70f3c00a81f304c9099e00a8267079e149c0f942678a4e0f3c13283b1001211b43ef4265837e076a004c0090fa906a609c806682e31fb43ec87c902e21d740d441a384ea068a0e6c11f030903f60e281da81db047c0a440138c6e0994192804105c203ec0e683ed01da0c941af83b101fa004a076c1cd008203ec17082650c6e0ebc473814b00ce06841af831f01d90736020860706720994192863703990106132834904ca0c941858637056e0ad402041cd839a019a132c5d9000a1f640cd8b3f0fbd096606d88fe84a7111c22c825183f218220a5c3250295091602981008483) (q (ReplayFast.packedGroup 6 0x4c2ee87c90022003c3e7800502ce027c15486d3100e196436a865b0d9a1d8c2898003081a0cbc0ab83f7004e111c236800d134216f427e83250ad2132427484eb09ba0ddc0c58357073a0094142402787ee059c001840d034a05ec25784c90a06284426e852f06ae16f420e856912f6072c274400f8632003c3f440138186002c00982db015e04d400885130fd2055c1a88319133a0ff41228496802f15bc3ab875b108e1dfc1894013800a059c0bb801d18861794197800b00221f6404f803305521b3436a86d30ffe1b6442386850cb61964403879d00d606d411480130f9e00942338453002e1324107818917fe14d406683a9120e097a00bc29302ce000c00b4025822a064c08e82fa802f00742f2890515722d4c0978547007d004e18c87e9087205d408980bc802300141f28c42801f048c0b2400b801e030c008800b07ca0012008cc43001f003c3ec800b003a1f7c00885e5000a058c4e640118062005c007c0110702002c29f801d0026179434387a30f3a1e7c361875b0e460094202800502c60974285800f150a015460d820115b213840ef8571009207aa012c013003a179400580110d0e1e7c391879d0eb61e8c3618797070214fc3ef800502c60974285800f15d2096c6258a8500aa08040ef816b0ae2077435b86b90c961c7403183a901a617bc1f340138fda176c3f685d900221f24005800504ba058c3f6801d003e1f5429f87df015a004c35f820103a200940138011015a002c29f816304ba004c35f82090092080412d86dd003a0a4c4c081d303aa0e7c36983110cb2064459d4025801609740b1853f0f921f7c05680130d7e08040e8801d003e1f5401280278f9e0b8415540138ffe03c2008c00b002200a400e801f0faa004c09a8011001616643ef8035038a00140d28271001e1f3c01d802712ce0c640cf81a106960ed40f0807900fa0abc1fc8105186610cc0e7403b8fbe00d400e801f05761f5201ac01d001600442f2853f0f9205b434387a30f3a1e7c361875b0e46001412e850b18962a1456c823f00aa003c43b820103be15c4036804d03ba1acc3334013801600440098029800a0f9406140138016004400e85e50a7e1f7c22b81590f2e1e743cf87a1108e1d6c3918751000a058c285823f07961ca454282a300aa05ac1ee85d10ae227c41588b5b00e1004662180110fda00142ed800b0b32007400f87d5082607cc06a822703f204d429f87c90026133c01487cf0526082c02280df020100a60fc800b0b32104c0f9801d06320aac1418c09047208b40dd81808027002c285825d003a14fc2b78a110eb61dfc2d283d700a1004662188a30022002c3e4816d0fbe133c0098005120205b429f86d50da61cbc32c88070e46290c0d88a8500aa14f411a8a6c80270074005827100090046005850b0009002e3f480110e5a002c3ec801d002617942a4828b0069002e00580290fbd006e21c813505b612ba005c01b0016007400985e5006a119413a805e806b006c00580fd002100b6521810a80531774008401b8fd20044009801b000a1cb422f801d0bca07bc443879d0eb61cac2a4840504fe0c941a48064803700443968005034a004400e801f0faa071400985e50a920564087879d0fb21d6c430832506920aec1bf83b5055e0c2c0c181a10282006a009c8a30023007400985e50a921f24008816d003e1f543f48005005a00a405b86d30ffe1964403879d0bfe21ac223845308ce1f7c0bd87d902ee00cc5428ad9036a1e54388824f107500a600e897100521e8a016c8610ec200a636b824a8027004c48b402582da284401282e30ec1009604b80a9052600742f8816d14221d5c3b086d902a61b0c071864b04b6074c1cf83110ca1004e3f687c9002205b400e801f0faa1fa400a801308b21324002850305ca1b54369865b0e5e201c42f80ab15b2152c0348a0700fe07f42ea826e802300a43e48025000a15240b6801d110e1e8c36b86c317320184475802d09f6042435b82950022143437c83a507820824103824f03b900a63e48025000a00a400e801f0faa1fa45fe84390a9200d43e78319038100d600e801f0faa1fa4149805f04d500a63e48005004a101443087610dae05b426782a8804b1fb4588801d003e1f543f680050f921fa40098503112e0d841b180290632239c012402989921f2400e87cf12120a4c2c786cd0a6e054c05a8214804b18dc0fc835105a603cc06d8b9f0c11007600e800b005200940df803b016200d402181210576016c285853b011e17743ef81191389010e01a801d001600a401281bf007602c4021811f057601bc0cf83b500b705e41574043834a06fc08f82bb00de053409487cf0bd61cb4285853b08ae0564060879d0eca1d6c5708a85177603940a888c7056100d600580250052016c3f4401d801600a4012803b0bee02c43dd85dd0582079c11d801d0fbe023c06b84570fd23114608874d025600d4090890d00861f3c096822f024e139c06e404388ae30443a68b3112e62b7c02187a306c61a5c08a8069093608440274035835e1f6422b808f0f760a743cc83b50f9e04fc2f585f915ce0ac43ce836308021d6c0b98bbd0069016e06b8170804b1f24012809f007602c422f8121001600a4002816705521b5432d80e70192047c02d80b10076059c13682a880b71f3c0a382d28097) (ReplayFast.packedGroup 6 0x14006801d0bca0cbc2ee87c90006059c0ae80190a76142c039801b0bf21efc3a8809301461e74355877d0f521d6c1898a850ae219241c9800880331f3c009c00b0bba003400e80130a5e1fa407b85e28027002c05780118632086400880af0fd2004c0ab803d03ca0b5407a81d6802b003c2ee87c9000a0f9400285dd0f92059c00c81d9001a116c2258535003e1c4434784a7002a1c0436a87d906f61c2c5564019801a116c2258447000a00742f28007001605dc28587df0bba1f240018167002a1fa400f80190a3a098435a87cf0eb21eba00fc003001a116c225801d0bca14d438886b50f4a1a3a00cc0070a161f7c0bb800d001600743f480f70bc60ec417e8059160d005600384bb0fbd004e012818502b60ec2008c0af0262088445380670332012c0eb40018cf600040458154801f001c3ef40098d4219c4017826907c5001e00487ed033600340038005014211641434007801a002c00e8405003e1f5400487ed01f600142ed87c91186133c59f87d9000e1f3c14982a50daa1b4c3978807001e051452187e9043e01042ef8a110a3a0a42007c00d080a0024002800b003a007c3ea87ed0bb61f2426788c3167e1f6400387cf05260a9436a868513de000c366884714c6142c44b800f06c2101c22384490cde04c403382250536215a007c00d080a0024002850b0fda007400f87d50016000c0b384cf167e225c1ef87d906c21a043d489ef000e1f3c1498a6314aa0a9436a86d30e5e201c5218a4110ad001e07d821304560c6412c80670432001c1108053026200e41d84009801200140068457003a1794005800f0142004c0088599081217f428887a30f3a1d3434b872b046e01a420a806d07d21c7c3368363009d0046006801d001e028422b8013000a17942fb800b0fd206f462282a10a160ac408c87c90b8e0ffc3a687a9037e0e4c092828d166a27da007c00b015e004409d82bb001e1f22008c00d003a17dc0de8015000a05dc281800f0f9200dc1da800f00221f2200ac00d000a115c00787c9002a00643d44015801a003c3e4800508ae005400cc80310260a7c55d89e702fa0044047802d076900562fb800d003a06f400787c9000a115c2f287650d021d34008808f076a27bc0098a2b0b32003400e87d9006e13242f083930cf215cc2bb82548027003400e85e50a8e0d8457340118576002c057805a801f2ff4006c00d0fbe005400e801f0faa004c09a800b000a003c18c801100321f2446180a70036144c0ba87e8803700742f2853b0bf21e8c3ce86d701e10066013827880230014005800f0026007400f87d5015e04d422380250922230c3e4801508c2113c16285e50bee07fc3f48c450a16225c1b184070032132400840198a16007426d875b0efe1d5c001884710620a5414b88010ada0c4a008c00b001e004c00e800d003e1f540578135088e009424887c9000a00540ff87e90a16225c1ab8221167e1f6405c8057004600642168349032e130415e400f800a005400987cf0022003c3e480a7103e12cc59f86cd0da614bc29d85350a8e006a007c7cf003a17942fb801f0faa04d400580af04ca0aec3f48c45020e17e4060879d0efa1cac3ad802115de1f64120800e80231f3c0028015003a007c3ea8013026a002c057844700221f24053881f167e1ffc3ec879d1466144c3f4815707ee0d4424b82451339004622387cf0bee007400f87d5026a002c057826505761fa4622850b00221c9c3ab877b057e00840078c1f0fb10086285801d0ade2ef42d1824d034e0d2c181819c8023002c00e801f0faa09943f484470f9e211c008800f004100464238763003a28145db83030989003e15d8135015e00440074021803a007c3ea800b04ca1fa415d844f088e06942f28135015e1f6428d803300421c1c4c8837700522814181822280530aec057837f076a04140298250804f04d40578491004a085c10683b103d207b40bc8341055d00861ad850b0041009608280ff00ae036c13980068043200c4398047036d0056009800b003a007c3ea8031026a00143f681a5082607cc0a58257085a05fa009c01508ca007400f87d50016004c0a3800501420c6401087c9118609f428987e9055205940ba86d50332044c32d82808043007400f87d506321194005814704f20aec2898967030e2ed40074015803a007c3ea800b0026051c3f6841304260c6415584e306a208640fd816f00b9004e3e780050026119400a87c9015a09f416584b30d9a1b4c29785350a8e2cfc00dc8070fb2007400f87d50a26059c00587e902ae017c1fb84c90a0616f40b482150ad20ffc01540158f9e004c002801d0be2003400f87d5001606fc00a828b0fb2099415d87e9020e01d40078179068a0d0c4ce82af07f229f400c89da802b002c00e801f0faa06fc00985f703b63112009c7cf000a007400f87d5001600c40b382cb05261b3436a86d30db21a14397880700261fb407d80150826050c11e84db150a1744265801b06c200742f8801f0faa002c2718225022e0c440c740138016007400f87d50a5e1fb407d841300ba12dc23780130037007400f87d50016041c11081c28027007400f87d50016138c09b82210042078c1d84011933a0fe4122842d0931003e11181370149003600e82eb0026003400d87e90bba00443e4400d8bba1f2400887e90016))) (q (ReplayFast.packedGroup 2 0x1f3c009800e800300140018503003a17842f2832f0bba1f24000853b1686020c00b4001800a17743e481670006140c0ec800b0bba1f24006845b08960014001801d0bc213242f280af0a5e14d400080110f9d0006388868f0d9a211c36c83a90d72193c003800b003a0a4c07c80010429000e00387df002a) (q (ReplayFast.packedGroup 1 0x17743e4800502ce000400682431885000600e82eb000217dc621800e80031fb400e85e5000a000c00785dd00021f240b3815d001214ec4408b428013) (ReplayFast.packedGroup 0 0x387df003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296123 : (runProg 6 (evenMask 217) (s2296123,get4 s2296123 0) p2296123).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h50 h58 h60 h64 h75 h91 h107 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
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
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u12 := (R (R (R Z3957 u60 60) u76 76) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2296123 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1098 u30 30),(R u57 Z2074 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨(R u71 Z368 71),Z1221,Z2370,Z3433⟩,⟨Z702,Z1552,(R u50 Z2650 50),Z3645⟩,⟨Z907,Z1818,Z2834,Z3829⟩⟩,⟨⟨(R u65 Z67 65),Z1127,(R u107 (R u75 Z2203 75) 107),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u12 Z453 12),(R (R (R Z1310 u28 28) u30 30) u58 58),(R u107 Z2414 107),Z3500⟩,⟨(R u12 Z771 12),(R u91 Z1586 91),(R u37 Z2710 37),Z3701⟩,⟨(R u91 Z961 91),Z1869,(R Z2880 u64 64),Z3878⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R u71 Z1167 71),(R u101 Z2311 101),(R Z3315 u124 124)⟩,⟨(R (R (R u12 (R Z569 u11 11) 12) u28 28) u44 44),Z1431,Z2484,Z3531⟩,⟨(R u1 Z814 1),Z1639,Z2767,Z3753⟩,⟨Z1006,(R u37 Z1912 37),Z2911,(R (R Z4014 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z305 7),Z1197,Z2346,Z3351⟩,⟨Z652,Z1530,(R (R u50 Z2567 50) u58 58),Z3609⟩,⟨Z876,(R u50 Z1729 50),(R Z2801 u114 114),Z3783⟩,⟨Z1051,Z2029,(R u57 Z3010 57),Z4139⟩⟩⟩,⟨⟨⟨Z35,(R Z1102 u30 30),Z2126,(R Z3208 u125 125)⟩,⟨(R u1 Z392 1),Z1225,Z2378,Z3443⟩,⟨(R u7 Z713 7),Z1557,(R u50 Z2659 50),Z3654⟩,⟨Z921,Z1834,Z2843,Z3841⟩⟩,⟨⟨Z141,(R u7 Z1135 7),(R u107 Z2250 107),Z3292⟩,⟨Z457,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2444,Z3508⟩,⟨(R u12 Z775 12),Z1594,(R u101 Z2736 101),Z3708⟩,⟨Z976,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2884 u64 64),Z3882⟩⟩,⟨⟨Z264,(R u71 Z1175 71),Z2330,Z3319⟩,⟨Z599,(R Z1470 u30 30),(R u57 (R u50 Z2490 50) 57),Z3550⟩,⟨(R u65 Z840 65),Z1649,(R u50 Z2771 50),Z3757⟩,⟨Z1019,(R u101 Z1934 101),(R u57 Z2922 57),(R (R Z4031 u60 60) u124 124)⟩⟩,⟨⟨Z334,Z1201,Z2351,Z3373⟩,⟨(R Z676 u30 30),Z1535,Z2615,Z3613⟩,⟨(R u50 Z880 50),Z1751,Z2806,Z3789⟩,⟨Z1058,(R Z2034 u39 39),(R u57 Z3111 57),(R (R Z4162 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1109,(R (R Z2141 u44 44) u58 58),(R Z3232 u64 64)⟩,⟨(R u12 Z441 12),Z1231,Z2385,Z3452⟩,⟨(R u7 Z725 7),Z1569,Z2679,Z3665⟩,⟨(R (R Z943 u3 3) u27 27),(R Z1843 u44 44),(R Z2855 u103 103),Z3861⟩⟩,⟨⟨(R u12 Z159 12),(R u7 Z1145 7),(R (R Z2275 u76 76) u124 124),Z3299⟩,⟨Z483,(R u91 Z1372 91),(R Z2459 u64 64),Z3515⟩,⟨Z798,Z1614,(R u50 Z2754 50),Z3715⟩,⟨(R Z992 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2890,Z3961⟩⟩,⟨⟨Z285,Z1184,Z2336,Z3325⟩,⟨Z611,(R (R Z1495 u89 89) u125 125),(R u57 Z2503 57),Z3566⟩,⟨Z864,Z1656,Z2781,Z3762⟩,⟨Z1023,(R u101 Z1940 101),(R u57 Z2926 57),Z4074⟩⟩,⟨⟨(R u7 Z343 7),Z1209,Z2359,Z3384⟩,⟨Z681,Z1539,Z2620,Z3617⟩,⟨(R u50 Z884 50),(R (R Z1761 u97 97) u114 114),Z2815,Z3816⟩,⟨(R Z1070 u69 69),Z2051,(R u57 Z3118 57),(R Z1070 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1123,(R u122 Z2160 122),(R Z3236 u64 64)⟩,⟨Z447,(R u57 Z1253 57),(R (R Z2407 u39 39) u43 43),Z3477⟩,⟨(R u12 Z764 12),(R u91 Z1580 91),(R (R Z2694 u114 114) u124 124),Z3689⟩,⟨(R u91 Z948 91),Z1851,Z2859,Z3874⟩⟩,⟨⟨Z180,(R u71 Z1158 71),(R u37 Z2285 37),Z3306⟩,⟨(R (R Z490 u73 73) u76 76),(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2465,Z3524⟩,⟨(R (R Z805 u76 76) u79 79),(R (R Z1631 u28 28) u64 64),Z2762,Z3746⟩,⟨(R Z996 u28 28),(R u37 Z1908 37),Z2907,Z3995⟩⟩,⟨⟨Z293,Z1193,Z2342,Z3335⟩,⟨(R Z625 u5 5),(R (R Z1499 u89 89) u125 125),(R (R u50 Z2562 50) u58 58),Z3589⟩,⟨Z869,(R u50 Z1724 50),Z2794,Z3776⟩,⟨Z1038,Z2022,(R u122 (R u121 Z2978 121) 122),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z363 71),Z1215,Z2366,Z3390⟩,⟨Z688,Z1543,(R Z2645 u123 123),Z3632⟩,⟨Z895,(R (R (R (R Z1787 u3 3) u33 33) u39 39) u43 43),(R Z2829 u39 39),Z3825⟩,⟨Z1076,Z2055,(R (R Z3179 u58 58) u64 64),Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1099,(R (R Z2086 u33 33) u43 43),(R u122 Z3195 122)⟩,⟨(R u71 Z369 71),Z1222,Z2371,Z3434⟩,⟨Z703,Z1553,(R u50 Z2651 50),Z3651⟩,⟨(R Z913 u114 114),Z1822,Z2837,Z3830⟩⟩,⟨⟨(R u65 Z69 65),Z1128,(R u107 (R u75 Z2205 75) 107),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u12 Z454 12),(R (R (R Z1311 u28 28) u30 30) u58 58),(R u107 Z2420 107),Z3501⟩,⟨Z772,Z1588,(R u37 Z2716 37),Z3703⟩,⟨(R Z966 u67 67),Z1870,(R Z2881 u64 64),Z3879⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),(R u71 Z1169 71),(R u101 Z2317 101),(R Z3316 u124 124)⟩,⟨(R (R (R u12 (R Z570 u11 11) 12) u28 28) u44 44),(R (R Z1446 u76 76) u124 124),Z2485,Z3534⟩,⟨(R u1 Z817 1),Z1641,Z2768,Z3754⟩,⟨Z1016,(R u37 Z1913 37),(R u57 Z2919 57),Z4019⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1198,Z2347,Z3352⟩,⟨Z657,Z1531,Z2594,Z3610⟩,⟨(R u50 Z877 50),(R u50 Z1732 50),(R Z2802 u114 114),Z3784⟩,⟨Z1053,Z2030,(R (R (R Z3024 u27 27) u43 43) u60 60),(R (R Z4150 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1103,Z2135,Z3211⟩,⟨(R u1 Z405 1),Z1226,Z2380,Z3445⟩,⟨(R u7 Z714 7),Z1562,(R u50 Z2660 50),Z3658⟩,⟨Z924,Z1837,Z2847,Z3853⟩⟩,⟨⟨(R u12 Z155 12),(R u7 Z1137 7),(R u107 Z2251 107),Z3293⟩,⟨Z458,(R u122 Z1329 122),Z2450,Z3509⟩,⟨(R u12 Z776 12),(R u91 Z1597 91),(R u101 Z2742 101),Z3710⟩,⟨Z977,(R u101 Z1891 101),(R Z2885 u64 64),Z3883⟩⟩,⟨⟨Z267,Z1177,Z2332,Z3321⟩,⟨Z602,(R Z1471 u30 30),(R u57 (R u50 Z2493 50) 57),Z3551⟩,⟨(R u65 Z843 65),Z1653,(R u50 Z2772 50),Z3758⟩,⟨Z1020,(R u101 Z1936 101),(R u57 Z2923 57),Z4032⟩⟩,⟨⟨(R u7 Z337 7),Z1202,Z2353,Z3375⟩,⟨(R Z678 u30 30),Z1536,Z2616,Z3614⟩,⟨Z881,Z1753,Z2807,Z3792⟩,⟨Z1060,Z2048,(R u57 Z3112 57),Z4164⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1111,(R Z2142 u58 58),(R Z3233 u64 64)⟩,⟨(R u12 Z443 12),(R u57 Z1242 57),Z2386,Z3454⟩,⟨Z758,(R Z1574 u27 27),Z2680,Z3666⟩,⟨Z944,(R Z1844 u44 44),(R Z2856 u103 103),Z3866⟩⟩,⟨⟨(R u12 Z161 12),(R u7 Z1146 7),Z2276,Z3300⟩,⟨Z484,(R u91 (R u75 Z1373 75) 91),(R (R Z2460 u44 44) u64 64),Z3517⟩,⟨Z799,(R (R Z1627 u28 28) u30 30),Z2755,Z3733⟩,⟨Z993,Z1905,Z2894,(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z287,Z1187,Z2339,Z3327⟩,⟨Z612,(R (R Z1496 u89 89) u125 125),(R u50 Z2544 50),Z3568⟩,⟨Z865,Z1657,Z2783,Z3763⟩,⟨Z1025,(R u101 Z1941 101),(R u57 Z2927 57),Z4075⟩⟩,⟨⟨(R u7 Z344 7),Z1210,Z2361,Z3385⟩,⟨Z682,Z1540,(R (R Z2641 u113 113) u123 123),Z3618⟩,⟨Z885,(R (R Z1762 u97 97) u114 114),Z2817,Z3820⟩,⟨(R Z1072 u69 69),Z2052,(R u57 Z3123 57),(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1124,(R u122 Z2163 122),Z3237⟩,⟨Z450,(R u57 Z1254 57),(R (R Z2408 u39 39) u43 43),Z3483⟩,⟨(R u12 Z765 12),Z1581,(R (R Z2699 u114 114) u124 124),Z3690⟩,⟨Z950,Z1865,Z2866,Z3875⟩⟩,⟨⟨Z183,(R u71 Z1161 71),(R u37 Z2291 37),Z3310⟩,⟨(R u12 Z557 12),(R u91 Z1421 91),Z2473,Z3525⟩,⟨(R (R Z807 u76 76) u79 79),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u50 Z2764 50),Z3749⟩,⟨Z997,(R u37 Z1909 37),Z2908,(R (R Z3996 u60 60) u124 124)⟩⟩,⟨⟨(R Z295 u69 69),Z1194,Z2343,Z3337⟩,⟨Z635,Z1527,(R (R u50 Z2563 50) u58 58),Z3591⟩,⟨(R u50 Z871 50),(R u50 Z1726 50),Z2795,Z3778⟩,⟨(R Z1046 u5 5),Z2023,(R u122 (R u121 Z2979 121) 122),Z4113⟩⟩,⟨⟨(R u71 Z365 71),Z1217,Z2367,Z3401⟩,⟨Z699,Z1546,(R (R Z2646 u113 113) u123 123),Z3635⟩,⟨Z901,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),(R Z2830 u39 39),Z3826⟩,⟨Z1080,Z2056,(R (R (R Z3180 u30 30) u58 58) u64 64),Z1080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1100 u30 30),Z2117,(R u122 Z3201 122)⟩,⟨(R u71 Z370 71),Z1223,Z2373,Z3437⟩,⟨Z704,Z1555,Z2653,Z3652⟩,⟨(R Z915 u114 114),Z1825,Z2839,Z3833⟩⟩,⟨⟨(R u65 Z71 65),Z1129,(R u107 (R u75 Z2214 75) 107),(R Z3262 u123 123)⟩,⟨(R u12 Z455 12),(R (R Z1312 u28 28) u58 58),Z2435,Z3505⟩,⟨Z773,(R u91 Z1590 91),Z2722,Z3706⟩,⟨Z970,(R u37 Z1876 37),Z2882,Z3880⟩⟩,⟨⟨Z247,(R u71 Z1171 71),(R (R Z2325 u105 105) u125 125),Z3317⟩,⟨(R (R (R u12 (R Z571 u11 11) 12) u28 28) u44 44),Z1447,Z2486,Z3545⟩,⟨(R u1 Z819 1),Z1642,Z2769,Z3755⟩,⟨Z1017,(R u37 Z1914 37),(R u57 Z2920 57),Z4029⟩⟩,⟨⟨(R u71 Z321 71),Z1199,Z2348,Z3359⟩,⟨(R Z673 u30 30),Z1532,Z2611,Z3611⟩,⟨Z878,(R Z1734 u33 33),(R Z2804 u114 114),Z3786⟩,⟨Z1054,Z2031,(R u57 Z3106 57),Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1106,(R (R Z2138 u44 44) u58 58),Z3230⟩,⟨(R Z410 u11 11),Z1227,Z2381,Z3446⟩,⟨(R u7 Z719 7),Z1563,(R u50 Z2663 50),Z3661⟩,⟨(R (R Z938 u3 3) u27 27),(R Z1840 u44 44),Z2850,Z3854⟩⟩,⟨⟨(R u12 Z156 12),(R u7 Z1139 7),(R u107 Z2254 107),Z3294⟩,⟨Z459,(R u122 Z1334 122),(R (R Z2456 u44 44) u64 64),Z3510⟩,⟨(R u12 Z777 12),(R Z1603 u79 79),(R (R Z2748 u113 113) u125 125),Z3712⟩,⟨Z982,(R u101 Z1892 101),Z2887,Z3884⟩⟩,⟨⟨(R Z269 u5 5),Z1182,Z2333,Z3322⟩,⟨Z605,(R Z1472 u30 30),(R u57 (R u50 Z2497 50) 57),Z3563⟩,⟨(R u65 Z849 65),Z1654,Z2773,Z3759⟩,⟨Z1021,(R u101 Z1937 101),(R u57 Z2924 57),Z4033⟩⟩,⟨⟨(R u7 Z338 7),Z1205,Z2356,Z3380⟩,⟨Z679,Z1537,Z2617,Z3615⟩,⟨(R u50 Z882 50),Z1756,Z2808,Z3801⟩,⟨Z1064,Z2049,(R u57 Z3116 57),(R (R Z4165 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z61,Z1112,(R (R Z2143 u44 44) u58 58),(R Z3234 u64 64)⟩,⟨(R u12 Z444 12),(R u57 Z1244 57),Z2392,Z3456⟩,⟨(R u12 Z759 12),(R Z1578 u27 27),Z2683,Z3668⟩,⟨(R u91 Z945 91),Z1845,(R Z2857 u103 103),Z3868⟩⟩,⟨⟨(R Z164 u3 3),(R u7 Z1148 7),(R u37 Z2278 37),Z3304⟩,⟨(R (R Z488 u73 73) u76 76),(R u91 (R u75 Z1375 75) 91),(R (R Z2461 u44 44) u64 64),Z3519⟩,⟨Z800,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u50 Z2758 50),Z3739⟩,⟨(R Z994 u28 28),(R u37 Z1906 37),Z2896,Z3984⟩⟩,⟨⟨Z289,Z1189,Z2340,Z3328⟩,⟨Z615,(R Z1497 u125 125),(R u50 Z2557 50),Z3569⟩,⟨Z866,Z1658,Z2788,Z3764⟩,⟨Z1028,Z1957,(R u57 Z2928 57),(R (R Z4076 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z361 71),Z1212,Z2362,Z3386⟩,⟨Z683,Z1541,(R (R Z2642 u113 113) u123 123),Z3619⟩,⟨Z891,(R (R Z1763 u97 97) u114 114),Z2821,Z3823⟩,⟨(R Z1074 u69 69),Z2053,(R u57 Z3124 57),(R Z1074 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1125,(R Z2165 u105 105),Z3245⟩,⟨(R u12 Z451 12),Z1288,(R u107 Z2409 107),Z3486⟩,⟨(R u12 Z769 12),Z1583,Z2700,Z3694⟩,⟨(R u91 Z952 91),Z1866,Z2869,Z3876⟩⟩,⟨⟨Z186,(R u71 Z1163 71),Z2299,(R Z3311 u124 124)⟩,⟨(R (R u12 (R Z567 u11 11) 12) u28 28),(R u91 Z1422 91),Z2482,Z3528⟩,⟨(R (R Z809 u76 76) u79 79),Z1635,(R u50 Z2765 50),Z3750⟩,⟨Z999,(R u37 Z1910 37),Z2909,Z3997⟩⟩,⟨⟨(R Z298 u69 69),Z1195,Z2344,Z3338⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1528,(R (R u50 Z2565 50) u58 58),Z3593⟩,⟨(R u50 Z873 50),Z1727,Z2799,Z3780⟩,⟨(R Z1049 u5 5),Z2025,(R u122 (R u121 Z2982 121) 122),Z4136⟩⟩,⟨⟨(R u71 Z366 71),Z1219,Z2368,Z3408⟩,⟨Z700,Z1547,Z2647,Z3641⟩,⟨Z902,(R u107 Z1799 107),(R Z2832 u39 39),Z3827⟩,⟨Z1086,Z2057,(R (R (R Z3181 u30 30) u58 58) u64 64),Z1086⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R Z1101 u30 30),Z2122,(R u122 Z3202 122)⟩,⟨Z386,Z1224,Z2375,Z3439⟩,⟨(R u7 Z707 7),Z1556,Z2654,Z3653⟩,⟨Z917,Z1830,Z2841,Z3835⟩⟩,⟨⟨Z87,(R u7 Z1132 7),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u12 Z456 12),(R (R Z1313 u30 30) u58 58),Z2437,Z3506⟩,⟨Z774,(R u91 Z1592 91),(R u101 Z2729 101),Z3707⟩,⟨Z971,(R u37 Z1885 37),(R Z2883 u64 64),Z3881⟩⟩,⟨⟨Z261,(R u71 Z1174 71),Z2329,Z3318⟩,⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z1469 u30 30),Z2487,Z3547⟩,⟨Z833,Z1648,(R u50 Z2770 50),Z3756⟩,⟨Z1018,(R u101 Z1933 101),(R u57 Z2921 57),Z4030⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u103 103),Z1200,Z2349,Z3372⟩,⟨(R Z675 u30 30),Z1534,Z2614,Z3612⟩,⟨(R u50 Z879 50),Z1749,(R Z2805 u114 114),Z3787⟩,⟨Z1056,(R Z2033 u39 39),(R u57 Z3110 57),(R (R Z4159 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1107,(R (R Z2140 u44 44) u58 58),Z3231⟩,⟨Z440,Z1228,Z2382,Z3449⟩,⟨(R u7 Z720 7),Z1568,Z2666,Z3663⟩,⟨(R (R Z942 u3 3) u27 27),(R Z1842 u44 44),(R Z2853 u103 103),Z3857⟩⟩,⟨⟨(R u12 Z158 12),(R u7 Z1143 7),Z2260,Z3298⟩,⟨Z460,(R Z1335 u89 89),(R (R Z2458 u44 44) u64 64),Z3512⟩,⟨Z778,Z1606,Z2753,Z3713⟩,⟨(R Z991 u28 28),(R u101 Z1901 101),Z2889,Z3886⟩⟩,⟨⟨(R Z270 u5 5),Z1183,Z2335,Z3324⟩,⟨Z609,Z1487,(R u57 Z2499 57),Z3564⟩,⟨(R (R Z859 u89 89) u113 113),Z1655,Z2777,Z3760⟩,⟨Z1022,(R u101 Z1939 101),(R u57 Z2925 57),(R (R Z4062 u60 60) u124 124)⟩⟩,⟨⟨(R u7 Z340 7),Z1206,Z2358,Z3382⟩,⟨Z680,Z1538,Z2618,Z3616⟩,⟨(R u50 Z883 50),(R (R Z1759 u97 97) u114 114),Z2811,Z3809⟩,⟨Z1067,Z2050,(R u57 Z3117 57),(R (R Z4166 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1120,(R u122 Z2157 122),(R Z3235 u64 64)⟩,⟨Z446,(R u57 Z1245 57),(R (R Z2404 u39 39) u43 43),Z3458⟩,⟨Z761,(R Z1579 u27 27),Z2692,Z3670⟩,⟨Z947,Z1850,(R Z2858 u103 103),Z3873⟩⟩,⟨⟨Z179,(R u7 Z1149 7),(R u37 Z2281 37),Z3305⟩,⟨(R (R Z489 u73 73) u76 76),(R u91 (R u75 Z1384 75) 91),Z2464,Z3521⟩,⟨Z804,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u50 Z2760 50),Z3745⟩,⟨(R Z995 u28 28),(R u37 Z1907 37),Z2906,Z3994⟩⟩,⟨⟨Z290,Z1191,Z2341,Z3333⟩,⟨(R Z621 u5 5),(R (R Z1498 u89 89) u125 125),(R u50 Z2560 50),Z3570⟩,⟨(R u50 Z868 50),Z1712,Z2793,Z3775⟩,⟨Z1032,Z2011,(R (R u57 Z2929 57) u58 58),Z4078⟩⟩,⟨⟨(R u71 Z362 71),Z1213,Z2365,Z3388⟩,⟨Z685,Z1542,(R (R Z2644 u113 113) u123 123),Z3620⟩,⟨Z892,Z1765,Z2824,Z3824⟩,⟨(R Z1075 u69 69),Z2054,Z3158,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1126,(R u107 Z2201 107),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u12 Z452 12),(R (R Z1309 u28 28) u30 30),Z2411,Z3495⟩,⟨(R u12 Z770 12),(R u91 Z1584 91),(R u37 Z2703 37),Z3696⟩,⟨(R u91 Z958 91),Z1867,Z2875,Z3877⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),(R u71 Z1165 71),(R u101 Z2304 101),(R Z3313 u124 124)⟩,⟨(R (R u12 (R Z568 u11 11) 12) u44 44),(R u91 Z1425 91),Z2483,Z3530⟩,⟨Z811,Z1636,(R u50 Z2766 50),Z3752⟩,⟨Z1000,(R u37 Z1911 37),Z2910,Z3998⟩⟩,⟨⟨(R u7 Z304 7),Z1196,Z2345,Z3339⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1529,(R (R u50 Z2566 50) u58 58),Z3596⟩,⟨Z875,(R u50 Z1728 50),(R Z2800 u114 114),Z3782⟩,⟨Z1050,Z2028,(R (R u122 (R Z2998 u114 114) 122) u124 124),(R (R Z4137 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z367 71),Z1220,Z2369,Z3432⟩,⟨Z701,Z1551,(R u50 Z2648 50),Z3644⟩,⟨Z904,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2833,Z3828⟩,⟨Z1089,(R u57 Z2070 57),(R (R Z3183 u30 30) u58 58),Z1089⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296123 ok2296123)
