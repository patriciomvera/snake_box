import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (lf 155653) (lf 1333091880732491784) (lf 118761685827734) (lf 3211615)) (node (lf 1433745) (lf 106114751783085) (lf 6913024035) (lf 126456051843126)) (node (lf 1261025489527668744) (lf 35738356211759) (lf 1876149) (lf 1261025489527668744)) (node (lf 106113677910169) (lf 128107668906183) (lf 3178785) (lf 106113677910169))) (node (node (lf 1409359877) (lf 102816082665643) (lf 136904298930329) (lf 3408241)) (node (lf 14027202705) (lf 169328347856916) (lf 136904835915977) (lf 16644636744)) (node (lf 10404368998033204142098) (lf 140200551866551) (lf 208915598884956) (lf 10404368998033204142098)) (node (lf 6644080675) (lf 6241755205) (lf 3440941) (lf 6644080675))) (node (node (lf 581639) (lf 8707709976289488486540) (lf 68725987057741) (lf 3441021)) (node (lf 46732801187861) (lf 101167352037526) (lf 130307497500845) (lf 126458199326806)) (node (lf 8117288054694580748428) (lf 869299194305052832) (lf 3326211) (lf 8117288054694580748428)) (node (lf 99517413499043) (lf 778319) (lf 3440955) (lf 99517413499043))) (node (node (lf 92919001325701) (lf 16040452263) (lf 53332690001951) (lf 15302066200)) (node (lf 30238650343447) (lf 11585104749883086422042) (lf 1007735) (lf 2081016)) (node (lf 855771900802187414) (lf 125907840311429) (lf 3260687) (lf 855771900802187414)) (node (lf 88859811120685952352403462) (lf 6107603027) (lf 3162443) (lf 88859811120685952352403462)))) (node (node (node (lf 9518817198302440767492) (lf 8560118005452542083208) (lf 123709622509769) (lf 3408225)) (node (lf 2214731789) (lf 106114751766673) (lf 13208400238163494748198) (lf 16644522042)) (node (lf 88520954912905) (lf 11732412989545260630046) (lf 7986667575) (lf 88520954912905)) (node (lf 106113677893785) (lf 128107668906181) (lf 3326241) (lf 106113677893785))) (node (node (lf 4630618117) (lf 102266259726498) (lf 6241869851) (lf 3359091)) (node (lf 1812127763) (lf 846777897163456660) (lf 128108474212521) (lf 2031695)) (node (lf 120407060603027) (lf 140200551833759) (lf 139104060407996) (lf 120407060603027)) (node (lf 11476967587) (lf 14027432133) (lf 3391797) (lf 11476967587))) (node (node (lf 1630343) (lf 4228259887) (lf 68725718491165) (lf 3383707)) (node (lf 99516071190675) (lf 136902151184567) (lf 7449960495) (lf 15302656096)) (node (lf 2214846491) (lf 581699) (lf 3482023) (lf 2214846491)) (node (lf 125905692598437) (lf 1958095) (lf 3408193) (lf 125905692598437))) (node (node (lf 110511187435657) (lf 35737416622125) (lf 53332690051105) (lf 16644276252)) (node (lf 100615582834835) (lf 103366643761306) (lf 1007667) (lf 100615582834835)) (node (lf 53330676293663) (lf 8412670172895966150788) (lf 3178773) (lf 53330676293663)) (node (lf 127005338443943) (lf 1531274456545771588) (lf 3293515) (lf 127005338443943)))) (node (node (node (lf 1597573) (lf 32438747504683) (lf 119311441666201) (lf 3539297)) (node (lf 5436219409) (lf 864788446778294416) (lf 128108608413863) (lf 14227767363)) (node (lf 7969822190145161576596) (lf 140200686117051) (lf 136904768684216) (lf 7969822190145161576596)) (node (lf 123708011454621) (lf 8560262142083443769480) (lf 3211559) (lf 123708011454621))) (node (node (lf 13221601413) (lf 11068532859376786292748) (lf 1810525) (lf 3252619)) (node (lf 10403111059) (lf 11437512784544503578646) (lf 7449960491) (lf 117661971955796)) (node (lf 981871590655615122) (lf 175926223028272) (lf 17114710206) (lf 981871590655615122)) (node (lf 29139809902627) (lf 14832738501) (lf 3522869) (lf 29139809902627))) (node (node (lf 40133852274697) (lf 4228243495) (lf 121510733455517) (lf 1867783)) (node (lf 117108525703317) (lf 106115288604825) (lf 139654017630414) (lf 15436906598)) (node (lf 2080595991) (lf 1630403) (lf 3178761) (lf 2080595991)) (node (lf 8412526040113757855906) (lf 5436416017) (lf 3547567) (lf 8412526040113757855906))) (node (node (lf 95117487743109) (lf 3288703017) (lf 1585320401323032608) (lf 138549740404776)) (node (lf 118209782161559) (lf 103916399599773) (lf 13651140118577370775602) (lf 118209782161559)) (node (lf 53330676293657) (lf 98531217821735768159698950) (lf 3408153) (lf 53330676293657)) (node (lf 127005875364007) (lf 1531274456545656852) (lf 3424597) (lf 127005875364007)))) (node (node (node (lf 1597603) (lf 58827831894059) (lf 119311307448473) (lf 3506535)) (node (lf 11879456905) (lf 3557187603) (lf 1071984270166769830) (lf 2031811)) (node (lf 1269787) (lf 140200686117039) (lf 8255266875) (lf 1269787)) (node (lf 123708011454609) (lf 1679555) (lf 3457321) (lf 123708011454609))) (node (node (lf 7231862348606289805445) (lf 130303739125925) (lf 51133398294557) (lf 3219847)) (node (lf 46732801122323) (lf 105015642742935) (lf 68726792478765) (lf 138552693194836)) (node (lf 121506840682651) (lf 106115691421881) (lf 3195139) (lf 121506840682651)) (node (lf 29140078338053) (lf 14832738445) (lf 3506487) (lf 29140078338053))) (node (node (lf 79791760533807327459983364) (lf 16040468655) (lf 121510330736797) (lf 16912449543)) (node (lf 7822230218758660702340) (lf 7084382990303170461848) (lf 1657385143260282928) (lf 16644882534)) (node (lf 6375858207) (lf 11953832472922519257092) (lf 3244301) (lf 6375858207)) (node (lf 30239321546787) (lf 123709085524113) (lf 3260743) (lf 30239321546787))) (node (node (lf 112711552966797) (lf 4362477609) (lf 123709823778976) (lf 16644472884)) (node (lf 1253401) (lf 1564735) (lf 2039989) (lf 1253401)) (node (lf 87046201075363972919820304) (lf 8486466157489704943750) (lf 3277083) (lf 87046201075363972919820304)) (node (lf 22542605918217) (lf 12618104419007622332438) (lf 3408215) (lf 22542605918217))))) (node (node (node (node (lf 286725) (lf 128104984289417) (lf 118761685827734) (lf 3318163)) (node (lf 1433759) (lf 106114751783081) (lf 13060772241828601151522) (lf 16644489270)) (node (lf 101715094462613) (lf 35738356211743) (lf 1745077) (lf 101715094462613)) (node (lf 123705863954585) (lf 119310502125705) (lf 3211553) (lf 123705863954585))) (node (node (lf 2483101701) (lf 102815948431523) (lf 136903761928345) (lf 3457393)) (node (lf 7674638256168252833928) (lf 1387137825643986964) (lf 136904835915945) (lf 17047289928)) (node (lf 87421711769747) (lf 140200551866543) (lf 1711436586065690716) (lf 87421711769747)) (node (lf 2886000675) (lf 5167947789) (lf 3457325) (lf 2886000675))) (node (node (lf 1122439) (lf 8707709974640019669132) (lf 68725987057693) (lf 3473789)) (node (lf 46732801122309) (lf 855785096552431766) (lf 139104127393965) (lf 16644751446)) (node (lf 8117414157133615939732) (lf 869299194036617376) (lf 3350935) (lf 8117414157133615939732)) (node (lf 125905692565667) (lf 909391) (lf 3277119) (lf 125905692565667))) (node (node (lf 110511187370117) (lf 16040583343) (lf 12913153249393756454942) (lf 16644243480)) (node (lf 47832447000599) (lf 104466222637226) (lf 974931) (lf 17047715964)) (node (lf 1318945) (lf 125908377182341) (lf 3293455) (lf 1318945)) (node (lf 100616656707747) (lf 5704933395) (lf 3195211) (lf 100616656707747)))) (node (node (node (lf 1106053) (lf 8560118009301034123400) (lf 136904298930391) (lf 3440993)) (node (lf 2214731785) (lf 106114751733905) (lf 13208400242012120989734) (lf 15302393920)) (node (lf 101715094446217) (lf 106115691405495) (lf 1684411688424226870) (lf 101715094446217)) (node (lf 123705863938201) (lf 128107668971721) (lf 3178789) (lf 123705863938201))) (node (node (lf 2483200005) (lf 1417261) (lf 6376087579) (lf 3424627)) (node (lf 82814444134824463330082835) (lf 1499191) (lf 136904835670185) (lf 2031823)) (node (lf 120409073885339) (lf 9371810785588483047582) (lf 2089198) (lf 120409073885339)) (node (lf 11476983971) (lf 14832771277) (lf 3424565) (lf 11476983971))) (node (node (lf 1122313) (lf 3154468903) (lf 123709890978005) (lf 13422878792)) (node (lf 117108257235091) (lf 101717107875993) (lf 7449927727) (lf 126458870415456)) (node (lf 2214846487) (lf 680003) (lf 3514795) (lf 2214846487)) (node (lf 125905424130181) (lf 1712209) (lf 3440961) (lf 125905424130181))) (node (node (lf 110512261243017) (lf 35737416622121) (lf 1585320401457348688) (lf 116559507521576)) (node (lf 118207768879251) (lf 106115557187757) (lf 811091) (lf 118207768879251)) (node (lf 35736342732817) (lf 1630279) (lf 3227927) (lf 35736342732817)) (node (lf 127005875314855) (lf 1531274456545771540) (lf 3342667) (lf 127005875314855)))) (node (node (node (lf 1335431) (lf 32438613270563) (lf 136903762043033) (lf 3342691)) (node (lf 9731940489) (lf 3691421747) (lf 130857454854342) (lf 1867843)) (node (lf 7969822186296669536392) (lf 106115691372719) (lf 8389615723) (lf 7969822186296669536392)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 3309863) (lf 106113677861009))) (node (node (lf 11074183301) (lf 11068532859376786243596) (lf 53332555817045) (lf 3277175)) (node (lf 1220629) (lf 11437512780695877238806) (lf 7181459499) (lf 15302557780)) (node (lf 981886983952621714) (lf 175926223028256) (lf 17114710206) (lf 981886983952621714)) (node (lf 29140078338083) (lf 15906480325) (lf 3359031) (lf 29140078338083))) (node (node (lf 40134926016521) (lf 7449600047) (lf 123709890928797) (lf 1867911)) (node (lf 99516071190661) (lf 136902151184553) (lf 131407076245678) (lf 2031844)) (node (lf 6375596059) (lf 1613893) (lf 3211529) (lf 6375596059)) (node (lf 8412526040113556504708) (lf 6510223377) (lf 3178821) (lf 8412526040113556504708))) (node (node (lf 95118293082253) (lf 4362477613) (lf 123709823844560) (lf 15302230060)) (node (lf 118209782145171) (lf 106115557073053) (lf 2072825) (lf 118209782145171)) (node (lf 53330676293649) (lf 127008023060679) (lf 3424537) (lf 53330676293649)) (node (lf 6715398561535624495238) (lf 1761367) (lf 3490133) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 58827831861283) (lf 136903762026649) (lf 3244399)) (node (lf 14026940553) (lf 3959873587) (lf 136904835916005) (lf 2080963)) (node (lf 32437673631771) (lf 140200686117023) (lf 2072701) (lf 32437673631771)) (node (lf 1335331) (lf 1794253) (lf 3522857) (lf 1335331))) (node (node (lf 73735) (lf 103915460059277) (lf 68725718605853) (lf 3375485)) (node (lf 29139004497941) (lf 855785096552431766) (lf 8389501005) (lf 17047388244)) (node (lf 121506572230797) (lf 7121298999747529801888) (lf 3227907) (lf 121506572230797)) (node (lf 10773096719422698307588) (lf 8707854109071898083468) (lf 3522871) (lf 10773096719422698307588))) (node (node (lf 79791760605864921497911300) (lf 11745452199) (lf 139103053652125) (lf 2080903)) (node (lf 7822230220957683957892) (lf 9150418326558640242840) (lf 1657385143260282928) (lf 138553901154406)) (node (lf 12819112095) (lf 125907840344261) (lf 3162383) (lf 12819112095)) (node (lf 30239724216359) (lf 941365585509941392) (lf 3375433) (lf 30239724216359))) (node (node (lf 385041) (lf 3288670225) (lf 123709555343520) (lf 12214362166)) (node (lf 18143619768329) (lf 35738356244535) (lf 2072805) (lf 18143619768329)) (node (lf 88521357631641) (lf 1646665) (lf 3326235) (lf 88521357631641)) (node (lf 10920688686960707141640) (lf 119311441649815) (lf 3473751) (lf 10920688686960707141640))))) (node (node (node (node (lf 548869) (lf 6789194545579406164104) (lf 14430027926) (lf 3342687)) (node (lf 927837191354318982) (lf 106114751766697) (lf 1062977070777794724) (lf 17047142454)) (node (lf 119307280507029) (lf 34638576148527) (lf 7986798679) (lf 119307280507029)) (node (lf 123708011454623) (lf 128106595147913) (lf 3244321) (lf 123708011454623))) (node (node (lf 4630585349) (lf 95669055742114) (lf 9150593986187843240136) (lf 3482023)) (node (lf 1204243) (lf 1387137825643986964) (lf 128108608430249) (lf 14227767375)) (node (lf 102815008792731) (lf 140200551866527) (lf 1711436586065690716) (lf 102815008792731)) (node (lf 6644129827) (lf 7315628109) (lf 3522861) (lf 6644129827))) (node (node (lf 1237127) (lf 8707709976289488437388) (lf 68725718556749) (lf 3506557)) (node (lf 83418980732527781374738436) (lf 104465886920854) (lf 1957999) (lf 138552827412566)) (node (lf 8117414157133615939724) (lf 869298094524989600) (lf 3416479) (lf 8117414157133615939724)) (node (lf 99517413531813) (lf 1712335) (lf 3350935) (lf 99517413531813))) (node (node (lf 110512261111941) (lf 8781505959783715651750) (lf 12913148743045081579550) (lf 17046896664)) (node (lf 84022336846697872777953286) (lf 104466222637210) (lf 974899) (lf 84022336846697872777953286)) (node (lf 35736342749213) (lf 8412670172896167502018) (lf 3326223) (lf 35736342749213)) (node (lf 127004935774371) (lf 51132995624981) (lf 3244363) (lf 127004935774371)))) (node (node (node (lf 1204357) (lf 8560118009301034107016) (lf 123709622509721) (lf 3490145)) (node (lf 3288604689) (lf 864788446912544936) (lf 131407277777095) (lf 16644571200)) (node (lf 119309428007061) (lf 106115691405487) (lf 16712016057) (lf 119309428007061)) (node (lf 106113677893777) (lf 8560226109437932765320) (lf 3227941) (lf 106113677893777))) (node (node (lf 4630814725) (lf 11068262641749675245580) (lf 14832853147) (lf 3539315)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 1117020816129425608) (lf 16912449615)) (node (lf 102815008776339) (lf 1581121) (lf 17114710206) (lf 102815008776339)) (node (lf 93469629776035) (lf 15906513101) (lf 3473717) (lf 93469629776035))) (node (node (lf 22541666164741) (lf 4228243499) (lf 139103322218715) (lf 14227767303)) (node (lf 117108525670547) (lf 136901614297257) (lf 13503516619794991923246) (lf 16644833376)) (node (lf 4228128799) (lf 811075) (lf 3547567) (lf 4228128799)) (node (lf 99517413499013) (lf 6510223437) (lf 3506497) (lf 99517413499013))) (node (node (lf 1155085) (lf 4362477615) (lf 1585320401457348640) (lf 15302197288)) (node (lf 100615985504407) (lf 106115557187741) (lf 811059) (lf 100615985504407)) (node (lf 53330676293661) (lf 56630687899719) (lf 3277079) (lf 53330676293661)) (node (lf 127005338427555) (lf 1531270608053633044) (lf 3375445) (lf 127005338427555)))) (node (node (node (lf 1335443) (lf 58827831877675) (lf 136904298930389) (lf 3359079)) (node (lf 14026940557) (lf 3959857203) (lf 130857454854310) (lf 1867971)) (node (lf 7969822190145161576584) (lf 106115691372703) (lf 8389615707) (lf 7969822190145161576584)) (node (lf 123705863905425) (lf 630851) (lf 3326247) (lf 123705863905425))) (node (node (lf 13221666949) (lf 97318390292645) (lf 68725987057755) (lf 3449251)) (node (lf 29138736029715) (lf 11437512784544503480342) (lf 1941613) (lf 126458065109076)) (node (lf 1286173) (lf 1441187619047604256) (lf 3162371) (lf 1286173)) (node (lf 29140078370853) (lf 13758931085) (lf 3408183) (lf 29140078370853))) (node (node (lf 40134926082057) (lf 11879702699) (lf 139103322218701) (lf 2031623)) (node (lf 117108257235077) (lf 136902151184537) (lf 139654017433774) (lf 16913301628)) (node (lf 4228112407) (lf 46734412161093) (lf 3178765) (lf 4228112407)) (node (lf 8412526040113757855876) (lf 123709085556937) (lf 3195205) (lf 8412526040113757855876))) (node (node (lf 112711552868493) (lf 3288702993) (lf 1013430876934635680) (lf 16644407340)) (node (lf 7895918115861830975622) (lf 9298023808194401632412) (lf 2040037) (lf 7895918115861830975622)) (node (lf 87045020344130017658339344) (lf 7896134315035445444742) (lf 3490073) (lf 87045020344130017658339344)) (node (lf 8486285992611741450374) (lf 12618104422856248672326) (lf 3539285) (lf 8486285992611741450374)))) (node (node (node (lf 1089541) (lf 10994736874783114616866) (lf 136904298930377) (lf 3285391)) (node (lf 11879587985) (lf 1482805) (lf 128108608659657) (lf 116561655005256)) (node (lf 32437539397651) (lf 105015911309487) (lf 1711436586065690716) (lf 32437539397651)) (node (lf 2617548835) (lf 1794243) (lf 3195179) (lf 2617548835))) (node (node (lf 188423) (lf 6936768500368374268044) (lf 68725987057749) (lf 3391869)) (node (lf 46730922074117) (lf 104465954168998) (lf 8389500973) (lf 123159664394326)) (node (lf 121508719730837) (lf 869299194305118384) (lf 3252619) (lf 121508719730837)) (node (lf 95119098552483) (lf 663631) (lf 3359035) (lf 95119098552483))) (node (node (lf 84122371432581) (lf 16040452267) (lf 9298167940976811344076) (lf 92369177608216)) (node (lf 1237015) (lf 11585104751532957909034) (lf 202317522141232) (lf 17047535718)) (node (lf 10671579287) (lf 112713432342661) (lf 3211535) (lf 10671579287)) (node (lf 56628540153895) (lf 1008921229322190992) (lf 3408201) (lf 56628540153895))) (node (node (lf 9961593105864873607174) (lf 4362477585) (lf 1013430876934635680) (lf 117659958689846)) (node (lf 1261025489527685140) (lf 35738356244527) (lf 2072757) (lf 1261025489527685140)) (node (lf 106113677910173) (lf 1477224663142154308) (lf 3490077) (lf 106113677910173)) (node (lf 1333091880732508196) (lf 14497276102) (lf 3490135) (lf 1333091880732508196))))) (node (node (node (node (lf 548899) (lf 8560118009301034123428) (lf 119311441764505) (lf 3375457)) (node (lf 1187857) (lf 97318390276241) (lf 1892455) (lf 15302344762)) (node (lf 101715094462601) (lf 34638576148511) (lf 7986798647) (lf 101715094462601)) (node (lf 88521223381137) (lf 128107132035269) (lf 3277089) (lf 88521223381137))) (node (node (lf 2483134469) (lf 102266259734699) (lf 1794139) (lf 3539313)) (node (lf 1543675923) (lf 169328347742228) (lf 136904835899561) (lf 1867855)) (node (lf 102814874558611) (lf 140200551833775) (lf 208915598770268) (lf 102814874558611)) (node (lf 11208532131) (lf 7315496973) (lf 3375413) (lf 11208532131))) (node (node (lf 1368199) (lf 3288719403) (lf 68725718556701) (lf 3539325)) (node (lf 86321931657363) (lf 106115288719513) (lf 7449960551) (lf 17047404630)) (node (lf 8117414157133615890572) (lf 565315) (lf 3449251) (lf 8117414157133615890572)) (node (lf 95119098552453) (lf 1695943) (lf 3375425) (lf 95119098552453))) (node (node (lf 92919001391241) (lf 1450033) (lf 1843297) (lf 15302098972)) (node (lf 84023517438318590189256710) (lf 855787295844155546) (lf 1007699) (lf 84023517438318590189256710)) (node (lf 35736342749209) (lf 7822338331541218279556) (lf 3522835) (lf 35736342749209)) (node (lf 100617059377319) (lf 51132995510293) (lf 3260747) (lf 100617059377319)))) (node (node (node (lf 1335429) (lf 1400875) (lf 136903762043081) (lf 3514795)) (node (lf 5436088337) (lf 864788446912512144) (lf 131407277777063) (lf 13423370312)) (node (lf 6789122479188201341064) (lf 106115691405471) (lf 16711884985) (lf 6789122479188201341064)) (node (lf 123705863938193) (lf 8560262138234951729288) (lf 3162407) (lf 123705863938193))) (node (node (lf 11074084997) (lf 11068532859376786292772) (lf 14765744282) (lf 3211639)) (node (lf 10403094675) (lf 11437512784544503578662) (lf 7315742763) (lf 2080975)) (node (lf 120409073901723) (lf 35738356162593) (lf 2089150) (lf 120409073901723)) (node (lf 1351717) (lf 14027432077) (lf 3506485) (lf 1351717))) (node (node (lf 22541666230281) (lf 7449468971) (lf 123709890977949) (lf 14362001415)) (node (lf 86321931657349) (lf 136901614297241) (lf 140203773452463) (lf 17047486560)) (node (lf 6375612447) (lf 1614019) (lf 3383707) (lf 6375612447)) (node (lf 125905692565637) (lf 6510223433) (lf 3522881) (lf 125905692565637))) (node (node (lf 9887797112474236461060) (lf 35737416605737) (lf 1585320401457250336) (lf 16644374568)) (node (lf 118208171548823) (lf 103916399665325) (lf 679987) (lf 118208171548823)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 3375385) (lf 35736342700049)) (node (lf 127005875298467) (lf 12544200348022960848916) (lf 3391829) (lf 127005875298467)))) (node (node (node (lf 1597587) (lf 32438747488291) (lf 123709622493337) (lf 3457383)) (node (lf 10805715081) (lf 3557187619) (lf 127558852591782) (lf 2031683)) (node (lf 7969822190145161560200) (lf 140200686117047) (lf 8389615675) (lf 7969822190145161560200)) (node (lf 123708011454617) (lf 12175328519692063703106) (lf 3408169) (lf 123708011454617))) (node (node (lf 13221798021) (lf 103915460059301) (lf 68725718605909) (lf 3187075)) (node (lf 46730922074131) (lf 105015777091735) (lf 8389501035) (lf 16644735060)) (node (lf 10478164982626875768844) (lf 175926222913568) (lf 3187075) (lf 10478164982626875768844)) (node (lf 29139809902597) (lf 15906611405) (lf 3424567) (lf 29139809902597))) (node (node (lf 79790579942186610048679940) (lf 12819243183) (lf 123709890863261) (lf 2031751)) (node (lf 117108525670533) (lf 136901614182553) (lf 202317522370608) (lf 2080996)) (node (lf 6375596055) (lf 46734143692805) (lf 3195149) (lf 6375596055)) (node (lf 1368103) (lf 123709085556881) (lf 3211591) (lf 1368103))) (node (node (lf 95118293049477) (lf 35737416572945) (lf 123709823844512) (lf 15302295604)) (node (lf 7896026205551422750854) (lf 9298010295745849426076) (lf 2040021) (lf 7896026205551422750854)) (node (lf 87046200935750735069642768) (lf 8486430125394151096454) (lf 3522841) (lf 87046200935750735069642768)) (node (lf 1384489) (lf 12618104422856248672278) (lf 3359063) (lf 1384489)))) (node (node (node (lf 872488965) (lf 10994736881380318601250) (lf 123709622395033) (lf 3342703)) (node (lf 14027071633) (lf 169328347856932) (lf 128108608659625) (lf 15302459464)) (node (lf 50031738724379) (lf 105015911309471) (lf 208915598884972) (lf 50031738724379)) (node (lf 2885984291) (lf 119860593524930) (lf 3309867) (lf 2885984291))) (node (node (lf 319495) (lf 8707655931444491223180) (lf 53332555767837) (lf 3416479)) (node (lf 46732801155093) (lf 104465954168982) (lf 68726792233005) (lf 15302574166)) (node (lf 6936696433977169445004) (lf 869299194305118368) (lf 3285391) (lf 6936696433977169445004)) (node (lf 125905424130211) (lf 647239) (lf 3391803) (lf 125905424130211))) (node (node (lf 92918464454789) (lf 12819226791) (lf 53332690034775) (lf 10201096216)) (node (lf 30238247673875) (lf 11585104751532957909018) (lf 202317387923504) (lf 16913465468)) (node (lf 12819095703) (lf 125907571875973) (lf 3244303) (lf 12819095703)) (node (lf 88859811084653856798556166) (lf 5839167571) (lf 3424585) (lf 88859811084653856798556166))) (node (node (lf 1302673) (lf 97318524526761) (lf 7181492323) (lf 15302311990)) (node (lf 1261021641035644936) (lf 35738356244511) (lf 1876181) (lf 1261021641035644936)) (node (lf 123705863954589) (lf 1477224663142154248) (lf 3522845) (lf 123705863954589)) (node (lf 1333091880732508168) (lf 14497276054) (lf 3539287) (lf 1333091880732508168))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212372c2730661 0x16a2373c18f02fe 0x145c28f46e98c7e 0x1bb62a385aa8dd7) (w 0xe5c29d86310bc9 0x18fc2f746ef8012 0x173e2a685ce8de3 0xa7a379c2930541)) (q (w 0x14f429d46f5852a 0x18e42ae453b8012 0x14f6004807d0a72 0x171c37bc6490b65) (w 0x185632486148df3 0x172437dc63f0c79 0xa8237fc3330dfb 0x152c2f94701852a))) (q (q (w 0x1c1637686408e07 0xa54383c5250542 0x6140cc80848e13 0x1c2e0da829e830b) (w 0x159603e85430ac9 0x16c2ad86370aa1 0x18a4278405b80fa 0x1c3e0ca80848e1b)) (q (w 0x18ea388c7030b5d 0x148431487138c92 0xc5c297462989e2 0x16a431f85708e2b) (w 0x16c238bc0ff0ae3 0x18d42db45b18a9a 0x1c6624f84948b6f 0x18822ddc54d0b75)))) (q (q (q (w 0x172419b471b8df6 0x1c7e31f86088e3b 0x1c8e23687218c7a 0x1734306c60f0c19) (w 0x1c9637e83368b9b 0x3d2393c2f90a5d 0x3d615e82c102be 0xe5c2ae86390bc5)) (q (w 0x19242b7472980fa 0x104436145b38b66 0x65c364472b8846 0xb44346472d8d16) (w 0x18e42ce472f85ae 0x106406581128b3b 0x1cc637485c88833 0x17be238871f0bdd))) (q (q (w 0x11c238fc4470a4d 0xfb2399c5450c12 0xea41b4473587be 0x14ba1b4c391071e) (w 0x1b5c34383a98622 0x17be21f85ee8e6f 0x168a39cc2830109 0x1cee32185a38c4a)) (q (w 0x16b22bfc54d0afd 0x78c160473d8a92 0x1d060ad80848e7f 0xc3c042474384ae) (w 0x1d1614982ae861f 0x1d1e1a78351071d 0xc5c29647498036 0x1d3614982a28e97))))) (q (q (q (q (w 0x1cee119873b0a3d 0x14823a7c4230a21 0x14823a8c3ef09ce 0x1d5622387538a2e) (w 0x1c723abc3730801 0x18742ec45458a8a 0x15162a285a88bb3 0x8222d4c52f0d9d)) (q (w 0x6fc104471d83d6 0x1d6e38882a48eb3 0x14423aec71107d9 0x2123afc4230956) (w 0xc2c15f476183ce 0x1d9621e84708ec7 0x1d9e10581a70419 0x1da618c831b0109))) (q (q (w 0x8b411984af043d 0x1d7e16b875e843f 0xafa3b5c32305c5 0x9fc042476d8642) (w 0xa0e141833c8edf 0x17aa187c30d061d 0x88c17445438a86 0x153c2de82de85d3)) (q (w 0x1dc60de82048a9f 0xa923adc2950eb5 0x56c2d44773852a 0x152c2be415b8306) (w 0xc7618e82e28afb 0x16a614d82fb05bd 0x10122f1c5e3072d 0x88418e477586e6)))) (q (q (q (w 0x49418f82e4863b 0x148218fc31d010a 0x88c171477789d2 0x19042f987508ef3) (w 0x16ac2d785470a96 0x152e31a85f08a8f 0x13bc1f645f18c82 0xb8a3a8c0bf0542)) (q (w 0x135626a826304ba 0x147a3bdc6350c81 0x1df614a82a50e0a 0xe5a3bfc0f10ead) (w 0xff229bc5370bc2 0x3c41ff45e186e6 0x1e0e0f584968f03 0x212389c7130b79))) (q (q (w 0x18dc2b4478581da 0x31600480c50a6a 0xc242b0861d0b85 0xb441a1456980fa) (w 0x7523c3c1930516 0xb920e8c1d1001e 0x19242fb41d58616 0x1e2605f82a68bef)) (q (w 0x1c960b887250a3d 0x1e2e01e803f0565 0xbec28f86fd0661 0x127c10346fd8a2e) (w 0x9cc25e86fc8f1b 0x141c0ee82ae8f1f 0xdcc24e84968f23 0x1e5607882c08f27)))))) (q (q (q (q (q (w 0x1c3a3cbc3cf06fd 0xa5438541838306 0x1e6630785748e1f 0x1e6e12d81ab0451) (w 0x1e760ed8305055d 0x14fe1cb853f0bcd 0xafa2f3c0bf07d9 0x3f23cfc0f10596)) (q (w 0x11a407e47a182e2 0x1e8e078840088d3 0x11c22f2c5e5072d 0x95411347a5879e) (w 0x15262a485988f4f 0x15da2aec55d00f9 0x18d42b9454d8a9a 0x182e30587a48aef))) (q (q (w 0x2122b9c5730c6a 0xac23d4c2890502 0x137a3d5c0e30a12 0x1ebe28f87ad8e36) (w 0x14943d8c5f107d5 0x166639e85988a4b 0x14f239ec4ef07d5 0xa7a06fc0e101be)) (q (w 0x139c1f547b38526 0x1ede20e85108f6b 0x1bba3dcc43d07d5 0xe3a23fc47f0902) (w 0x17c429047bb80d6 0x97c3a045f18f72 0xa8212fc2c1057e 0x15d62ba860f0b5e)))) (q (q (q (w 0x4023a0c2930565 0x75c16245758aea 0x1efe27a86d68f7b 0x17cc3e0c7b50a41) (w 0x16bc31a860f0c82 0x2fc2ba45f38b56 0x1f1616482be8f87 0xfaa2f5c5eb072d)) (q (w 0x1f2615087c78e22 0x18f23e5c40b07fd 0x1424342463d8e66 0x141c34247338d8e) (w 0x13d434646858dba 0x3040ba47cd8d16 0x61c0a347cf817e 0x88c0d647d180e6))) (q (q (w 0x6f4111823c8fa7 0x1f5e190852e8fab 0xa842d5877b0a41 0x139427187c88b57) (w 0x1f6627085208ef7 0x1f6e0f484cf0929 0xfe23eec3cf09bd 0x12f429347df87be)) (q (w 0x1f8e08c813e8fc3 0x2123f2c0670145 0x1ce23f3c3270652 0xa4c385428b8516) (w 0x1fa60da866c8e73 0xc4e18a83130109 0x36a3f5c15f0109 0x3b43b047ed8066))))) (q (q (q (q (w 0x12623b0c2bf057a 0xb7a24cc3c9078e 0xf7c1f547e38fc6 0x1fc60e484848fdf) (w 0x1e423f9c0eb07fd 0x9ec26e47918526 0x18742b047f587a6 0xa1416d833e8ac3)) (q (w 0xc44357830e8c3b 0x16ae06085aa8fef 0x16062ad86370b01 0x1f20bac07d02ea) (w 0x150c2c445818b02 0x131429947f9872e 0xc7e178831e8a67 0xaee02280470575))) (q (q (w 0x1fee14a85170b55 0x9023d8c7b10a41 0xa821dcc3b70772 0x3b40b0473d8e7a) (w 0x1ffe1ec84748ffb 0x120c2a085c50c25 0x192438644838012 0x184e20683fe8a83)) (q (w 0x6ec29a86370b15 0x3cc15f45358012 0x162e04e874281e7 0x16522dec6490b79) (w 0x28a2a1c3970a86 0x17c10246498216 0x2629c80088e1b 0xa6414b81b70a75)))) (q (q (q (w 0x16ae22385aa8a73 0x1eea2b0c56100f9 0x38c1fb474386e6 0xdcc24947bb87be) (w 0xdde1a883769003 0xde21bac35106e9 0xf24268437986a2 0xd961a7836489a3)) (q (w 0x134a0f9c04703e5 0x11c0fa44d38792 0x3de02280f683eb 0xf6a1eec3c507b9) (w 0xd3c1b343c5878a 0x39e01e80e686cf 0xdc21b7c04106dd 0xec02b43718082))) (q (q (w 0x16601d805880af 0x11921edc3c108c5 0xf0c26644638782 0xd661a3835888cb) (w 0x3920efc03f03bd 0xfc0f040e5807a 0x133624f87f083c3 0x16a3f8c3290a5d)) (q (w 0x1d1c1b4405b8076 0x13561e484d486d3 0x37a23fc34d08fd 0xb2c3b040df807a) (w 0x157e2af807c8e8f 0x1f22adc55b00f9 0x159c055407d8ac6 0xe5e2f483968157))))))) (q (q (q (q (q (q (w 0x13c22b1c62b09e1 0x18bc28544f18c5a 0x142e319850a8acf 0x188a2f4c6250c2d) (w 0x183c2fe46178c4a 0x16fe31f85be8bfb 0x158a2efc6350bbd 0x17442d245638c6a)) (q (w 0x166e2e8859a8b4b 0x163a055c5d10155 0x18dc2ad458f8c6e 0x155e31c85568ab7) (w 0x222e8c6390ba9 0x18e42f140098c72 0x15ae318856a8bab 0x1f22c6c6310b19))) (q (q (w 0x180c1cb407d8c06 0x15ee2e2857a872f 0x16522c4c5c50b11 0xd3c00d45958b8a) (w 0xe661cc801a869f 0x6a1a8c3510035 0x1a3c00d439d873a 0x178e34d801a8b8b)) (q (w 0x6a301c6950035 0x5c1cf401b8d32 0x46008839e802f 0xdba00cc019073d) (w 0xd241b8436f8692 0xdbe1df836e8693 0xdda1a4c3bf0691 0xf1c1ba4371878e)))) (q (q (q (w 0xdde1e3837886eb 0x17121a8c04906a1 0x196c2f143798c96 0xefe3298602873f) (w 0x1eea00dc6570035 0x145c3be43c78a12 0x178e14982b08b8b 0xc3c042812505cd)) (q (w 0xbac140828905cf 0x183e19082e28c07 0x188e14b82990a75 0xa84312c6e90b69) (w 0xcea2f1c2930bc6 0xafa315c28505a2 0xb1c19d87a901da 0x1812316c30b05d6))) (q (q (w 0x12dc394462f8aca 0x1cc11e463184da 0x2c407b463385e2 0x17f41fc40b182ba) (w 0xd5c1f840f78b72 0x6400b801a82bb 0x18d6137833087e3 0xa8231bc2790661)) (q (w 0xf8c1f54639817e 0x192e20584768c7f 0xa8a32dc0550401 0x441f846258c4a) (w 0x1a3e27d86d287e3 0x11a41f5469589e6 0x13d436a4469878e 0x1e6438184688d33))))) (q (q (q (q (w 0xf7c2d385af0bee 0x1a6436f446981c6 0xf2c23c46998d2a 0x15be2fb856e8d37) (w 0x1d86247826109a5 0x80234dc69b06fd 0xec07f477d8b32 0xfec16047bb807a)) (q (w 0xcfc18a87a89007 0x14ca18ac2c9068a 0x1cc414f480585f2 0x20c03f828e900f) (w 0x2be05780d88107 0x1a0c147c7150dc1 0x202e14a86389013 0x15020e6c1cd0551))) (q (q (w 0x5e22a0c34b069a 0xbf419841798b02 0xd1c1f6480d84d6 0xe841f6480f8696) (w 0x20462ea83a187d6 0x136026802d0401 0x204e1de83c108dd 0x179240ac61f08c9)) (q (w 0x2429d855d0992 0x7f401181fe8993 0x20660b68332902f 0x13e027816f0201) (w 0x17923dec2f90f79 0xc5c15f481b8c46 0x207e18382b0903b 0x7fa410c1e103fd)))) (q (q (q (w 0x157a411c201033a 0x1944394416f82de 0x1ca2412c6a70d26 0xfa2413c7bb101e) (w 0x14721a5c34b068e 0xb7a414c4450976 0x6c4004415182a2 0xd62416c55d1057)) (q (w 0x75c15e482f80aa 0x13ac244483183fa 0xa6c070881e89d7 0x1e7614d879c81c3) (w 0xbfc199814905bd 0x52c0ab846c9067 0x19042a583e8906b 0xc1c182855e906f))) (q (q (w 0x20e62fe85b8860f 0x20ee25e82710f5d 0xf8421b88370a41 0x4842bd85ea906f) (w 0x12be16e82df095e 0x7ca2bdc2df0152 0x7ce24b849304c2 0x202c249c7050ea5)) (q (w 0x147c382829e907b 0x17d42d88638907f 0x1e12420c0bf0f72 0xc4c15e82bf03e2) (w 0x112c23b4785858e 0x10c40b184768897 0x1d763ae82a29087 0x1d42416c1b71059)))))) (q (q (q (q (q (w 0xff2422c6e90de2 0x6ac11248478816 0x1eac41c83c69093 0x8c012875c878f) (w 0x96e12d8848804b 0x1d7619987311015 0xa823e1c1710f85 0x2102388c7b90e22)) (q (w 0x61c06d47b98526 0xcca41cc1150226 0x2126181884182d2 0x148e291871b09b5) (w 0x121230cc5fd0c31 0x166432d471b8762 0x212e05f85e28cb7 0x14bc295826309a5))) (q (q (w 0xfd437885f8909b 0x3fa427c3df07d6 0x134a2d9c2b30b66 0x2146295852f064e) (w 0x1372429c5cf066d 0xf7c1fa4855879e 0x156c2aa806e90af 0x156e42986108aab)) (q (w 0xb12237c3cf08dd 0x64c08a485383de 0x13a428e4385870a 0x1c86390852090b3) (w 0x17c2391c7230a41 0xa822f8c3df087a 0x147a29cc2a70a72 0x18c4394885b8a26)))) (q (q (q (w 0x12dc42d485d84da 0x217e27a868690b7 0x148431c84e70f8d 0x1cf23e3c0bf0eee) (w 0x191c32085b10a96 0x1e0a39ec0bf0f8e 0x1eb429347c78946 0x188c05a82a08f5b)) (q (w 0x21862ae855f0012 0xc5c3a5848f0579 0x118422f87288e97 0x9dc0b9833690c7) (w 0xc040b9872890cb 0x219e19883371092 0x219a434c27903f9 0x10d422085130b9e))) (q (q (w 0x137c3d687af0c4e 0xe9421a85e48c4f 0x14821d2c5210a3e 0x104c28847ad8a2a) (w 0x14c417c833090d7 0x2f4004486d898a 0x7e407f40b7816e 0x10d422085d490df)) (q (w 0x9f425d86308bab 0x2fc38b86388c63 0x1cf238bc0e30526 0x6441a24871887a) (w 0x21d60b8833690e7 0x144e28984b90a3d 0x21231ec63d0a4d 0x157a43bc18d02fa))))) (q (q (q (q (w 0x11c4236809102b2 0x9f419b40918492 0x1c7243cc16b0493 0xc64296471d8596) (w 0x10ec3d6487b899e 0x1eb607484188877 0xaca28ec7b50a39 0x216414f47b590de)) (q (w 0xdd242cc6e90df6 0xd4424b43838706 0x1c8a437c1cb037e 0xa1c0e947238886) (w 0x824105800d002a 0xb041fd838301ea 0x21428880f58092 0x126402482c102be))) (q (q (w 0x1e0c15e849504c6 0x128c0f584f909ea 0x81c04c820883a7 0x162c3f68116840f) (w 0x19c1ba820b0846 0x81c0e980e901e2 0x124131815f010a 0x1e0c24a82c1057a)) (q (w 0x7ac24c84f709f2 0x10f429041d38946 0xe0e2488370840f 0x8662f282190abd) (w 0x1ca4090851905bd 0x14f2090c5610af2 0xcbc16e819f048e 0x1ac106419f82e6)))) (q (q (q (w 0x99443b432f8956 0x190428e43fb8676 0x9cc33944918e06 0x111c3d844998d16) (w 0x3d60f580f48a33 0x19429ec1cb0419 0x1fb60d9853a8af3 0xe3243ec1eb0581)) (q (w 0xfe2032c06506be 0x71c106438d89d6 0xaf2275c28700be 0xb0243fc1e7064e) (w 0x18f2440c045008e 0x14ba31ec44302da 0x123429548838fce 0x221e269852a910b))) (q (q (w 0x7ac024880306e9 0x1241ba48038f8e 0x18462d8861086eb 0x125a444c4bd0da9) (w 0xe041ff488b893e 0x71c3864381880a 0x22360f5888a8e1b 0x236047808d09b5)) (q (w 0x28c1dd81390261 0x8dc11a823905ca 0x1c40068037005e 0xde3828526801b) (w 0xa7a098c2fb0bc5 0x16ec27841398b32 0x189415942378f56 0x157a11cc293017e)))))))) (q (q (q (q (q (q (q (w 0xcc419b82fd02e6 0x13c642f86888777 0xdda1b8c04906e1 0x11c1c143778092) (w 0xe0e35583f0808f 0x74a197c2d7065d 0x12a42bc41d3859a 0x196254806487e3)) (q (w 0x20da2bcc2870e19 0x127c43745998a2a 0x1a26208877e8c4b 0xb9a12fc88104bd) (w 0x30c01242e785da 0x1aae1e08862804b 0x1322048c8130121 0x9f442e43c38786))) (q (q (w 0xa3404082908993 0xa4604084d2851b 0x10fc06083df0f91 0x1dfe0de87d28e1b) (w 0x11da2c0c58102ed 0xb1c15f47d3881a 0x6dc0d8853a9027 0x111c1ef87b0906f)) (q (w 0x218e21a872890bb 0x1da2437c4410a4d 0x223e021847b0136 0xcfc12b80990fd5) (w 0xb923f5c043068a 0x4642a748918256 0x20f621e883c8a9f 0xba2449c31105c5)))) (q (q (q (w 0xa82174c2f10256 0x225637486fb0eee 0xdd244bc4e10a3d 0xb9a44cc4130846) (w 0x69c0d581ed0c66 0x7b617887788357 0xcae12b86030655 0x62319c4c10031)) (q (w 0xba400c44c38986 0xba403c80189137 0x227e14987aa913b 0x70e0e186330485) (w 0xba4111889d0da6 0x1b4a319c4f705e2 0xa1c3b748a189ee 0x1dfa3b7c0130faa))) (q (q (w 0x70c36b477f83ca 0x229605f86629147 0xd2e1a580b90011 0x62453c2cf0f29) (w 0xbc429482e908b6 0xba40e186d488b7 0xbc444e822308b6 0x14a617c877888b7)) (q (w 0x1b52454c3b70289 0x22740e1845b0986 0x116e17882e90446 0x1de2261c57101f9) (w 0xbc40098877061a 0x15c61dc845c861b 0xd041a28649061d 0x90444d83ad0c93))))) (q (q (q (q (w 0x146c2b8814701b2 0x8f40e082e908b6 0x88c178889d0c06 0x4c319800f002a) (w 0x143424a430d861a 0x6ac449887309aa 0xbc40098603061a 0xbc444986e10446)) (q (w 0x40c15e41ab8446 0x1b5a186c1ef10a6 0xba444e81c30c1e 0x209226ac2f10446) (w 0x225c157450d886e 0x171c2e486f70df6 0x6b413381d70662 0x1dfc3364571847a))) (q (q (w 0xba4111889d0386 0x70c345477f85e2 0xbc41748223113a 0x14a431b48258356) (w 0xa4c14f86ed0b96 0x22740e188250cfe 0x135417882e90446 0x14a42b8477f8efe)) (q (w 0x1a2c33f84b50526 0x70c3bf81af0486 0xbc41748223113a 0x6ae26a81ab08b6) (w 0x19dc22dc4f90da5 0x88c44e81c309ab 0x6ae0d582f105d2 0xad615a84e50559)))) (q (q (q (w 0x6bc11e86030d15 0x4e443444f985e2 0x19fc36881dd0526 0x22740e1868b0cee) (w 0x77617882e90446 0xbe431b86f90f21 0x1b4433b867f05c6 0x22740e181dd09f2)) (q (w 0xbc400982e90446 0x95c443832a83bb 0x70411e808305c6 0x4c111889d03ba) (w 0x19b2041c1f705e2 0x20c33641dd8faa 0x227417482230386 0x494454425785e2))) (q (q (w 0x95c0de876f0486 0x20c0f681dd0b16 0xba4111889d0386 0x20e44d82f10026) (w 0x28c0a3810b01b1 0xfec13282e710ee 0xee4319800f002a 0x69c44d8241075a)) (q (w 0x4c301823d0382 0x42e11182f1113a 0x6340a3864901b1 0x704268810b061e) (w 0x90411e83b9075a 0x5404186031126 0x4c0078223113a 0x20e44d863305e2)))))) (q (q (q (q (q (w 0x20c30782e91145 0x20e178889d0446 0x42e35980bf0cc1 0x20a0d3c15501f9) (w 0x102c1ba41ab8356 0x14ac35741c1883a 0x6d411741c38792 0x3c420241dd84de)) (q (w 0x9060b9856483db 0xb02121c1b5054d 0x2d441b425781d2 0x104c3d140b5874a) (w 0x12ec224852684cb 0xba625d852685cf 0xfd2187c4bb10dd 0x38c425432b86da))) (q (q (w 0xeb60b98248874b 0xf2616688030a21 0x13941fac807066d 0x139409c820087f7) (w 0x8061af834e8273 0x112622a844d0705 0x1e82226c5450c71 0x18943c64455817e)) (q (w 0x73c1b0848489a3 0x10b409943618982 0x1b9a099c13f028e 0x70c04244f98386) (w 0xc7e0e1831e810b 0x60a0c2c1c30309 0x70c12f41838386 0x14a60e1874684bf)))) (q (q (q (w 0x1f9a2a2c1c30ed1 0x70c2c545718386 0xc4e0e183128b17 0x62301c1c30c59) (w 0x70c3d440198386 0x5e0e180168c1f 0x1e12008c1c30021 0x70c18a462d8386)) (q (w 0x18ce0e18882862b 0x223a145c1c30515 0x70c3f546498386 0x20e0e180828d5f) (w 0x11320d5c1c30355 0xa820e1c6b904f2 0x172437486fb016a 0x1c9443a83fb096e))) (q (q (w 0x9e4352864d0d22 0x13940b881c310e2 0x21c433540b589c2 0x1b6a05ac0b50ce2) (w 0x141433e41c38a0a 0x70e0e186c4889b 0x193634085090d81 0x1b42226c5070899)) (q (w 0x1af2335c6bf0a0a 0x1f2a338c6cb0a0a 0x1afa33ec52f056e 0x1372340c67f0a12) (w 0x1bb430b85cb10da 0x113432646a58b5a 0x1b44283867e889b 0x174c41781fe8c9b))))) (q (q (q (q (w 0x209c026853704a2 0x2fc27185e7101e 0x14ac1488570809b 0x19c235ec0490a5e) (w 0x1ac2360c40f083a 0x132358c6b50a0a 0xcdc198885b02ce 0x152413c86a7009b)) (q (w 0x1bb432085cb0b5a 0x1e6402787030742 0x1f2421b86390b5e 0x1ad627184e5017e) (w 0x18ba362c5050d8d 0x21d40ab846304da 0x18342e5845508de 0x16bc37684330f32))) (q (q (w 0x1f0c15087c900a2 0x5c405f84e309ca 0x5c636286dc80a3 0x1ae4356865900a1) (w 0x14443886b280a3 0x10ce21e877a80a3 0x115635881c3017e 0x1b52237c4f50d91)) (q (w 0x1b22317c4f509e6 0x13dc27a84f3016a 0x13d435a86b28cb3 0x13d4336862f09ee) (w 0x19fa356c4f50d16 0x1ad635f85090e2a 0x1ae63df84f50d5a 0x1ae427a82cd0d01)))) (q (q (q (w 0x1f1c0e086ce8d8b 0x1b8c35d873310e2 0x1b1428884f709e6 0x1f1a0e0c6b90946) (w 0x1444440863301ea 0x70434080f58946 0x1ae427a80f9053a 0x13d434541c18d8a)) (q (w 0x18cc05a846e8c67 0xa7416c86d70cfa 0x13dc27a84f301f2 0x210c36440b58382) (w 0x2fc3dc85750ef6 0x1a7c02a82d98d66 0x138c272867f0cda 0x2d416485e10daa))) (q (q (w 0x13d427b81c10a1e 0x221442340b589e6 0x1efc0e086590a1f 0x102c32c45758c66) (w 0x70431985750a22 0xb6433f4575816a 0x19b434f80550e96 0x139428884a10daa)) (q (w 0x13dc27a84f309c6 0x2d62ba87bf016a 0x19fc36487b90d65 0x13d427b86d509c6) (w 0x2d4205871509e6 0x2d60e085750f7e 0x13dc16cc4f50d65 0x11bc31788710aeb))))))) (q (q (q (q (q (q (w 0x59c136850c8cb3 0xcc4414852110b6 0x172c32084e10666 0x139435986390dda) (w 0x1a2c31784f709ea 0x1f2c0af8085010e 0x14bc42382f90092 0x128c3df87db0cb2)) (q (w 0x143627a81c1016a 0x11ba32cc4f70d65 0x18bc2ba80bf0866 0x128c288840b0867) (w 0x70405a850d05a6 0x7064388670816b 0x11602280490801 0x2d4286c4f50cd5))) (q (q (w 0x21c43db86708aeb 0x113435881c3059a 0x12ac05a84f709e6 0xb3428841c38d5a) (w 0x1444166864c889b 0x1ab425580b509ea 0x1ac20e1c1c3081e 0x70605a84f70382)) (q (w 0x11bc43880510d39 0x1a2c27b84f509e6 0x70c27a81c107e6 0x211c33540518c5e) (w 0x70c1b884f500a2 0xa442954051816a 0x15d4022852f0a8a 0x11602887bf016a)))) (q (q (q (w 0x11420784550d81 0x11605a84f709e6 0xdc42ba88470865 0x1b84022c0b5008a) (w 0x2d627f86d280a3 0x216c2f241c1808a 0x10d426441c3906e 0x1a3a207c5210882)) (q (w 0x13fc35b4433808a 0x1322bac04508ab 0x1dec21b844504f2 0x19042e585ad0a92) (w 0x2fc3cc804f0dda 0x139431c85af0e06 0x1b7c33786a90aea 0x1b4c022868d0866))) (q (q (w 0xbe431b404d808a 0x70435b404f8a5e 0x1c4436f4433808a 0x11427184e509f6) (w 0x10cc02286d3017e 0x1b7a219c0450d9a 0x1c54341466b89f6 0x11436946718a12)) (q (w 0xf5c21783828cfb 0x10c43e4469d88f2 0x16f416f81190d3a 0x13c40c287010b4e) (w 0xbe418883190a8a 0x138c27084e50a5e 0x11432b8575017e 0x19f4026843300a2))))) (q (q (q (q (w 0xdd444586d2809b 0x138439087a480a3 0x10ce0f38084830b 0x1b0a2bac3210589) (w 0x141436c46718ce2 0x133433a467d8d86 0x19ac44b84b5097a 0x190436985e706a6)) (q (w 0x18e42d786ed0e06 0x13427184e50d6e 0x1b82026c1c1008a 0x1b64283868310a2) (w 0x6a022c045009a 0x2e441b404d81e6 0x7063e8831e81e7 0x5400780691071))) (q (q (w 0xe061c08370863f 0x11e45380470f45 0x1a7619887bd03f5 0x1132356c7bf0dc1) (w 0x22643c1444d8946 0x12ac1b8444d889a 0x100c28886b18946 0x21f235cc41301e2)) (q (w 0x11433046bb8596 0x1b1613c88548d83 0x11ac0d8845f0785 0x185c306829f0d8a) (w 0x19140b481730b62 0x30c05c86470c86 0x17c425d8521030a 0x1a4c35987af087a)))) (q (q (q (w 0x139413c86bf0ca2 0x1a7c33683cf09c2 0x2120c2c6c90daa 0x5a40cf43c380d2) (w 0x7c40768084833f 0x22042b882bd057e 0x1b04167874e88bf 0x1b1e02e81168be3)) (q (w 0x13d427b85f10309 0x6122f8c7cd09e6 0x128424d84f309ee 0x17c424d868b0be2) (w 0xac05c882a830b 0x17c627282a1053e 0x13d436082cf10d5 0x104c02346cb830a))) (q (q (w 0x1b2c24d84a10d82 0x201431b4047830a 0x190c2e786170d8a 0xc7c0fa41858c8e) (w 0x220415f83270ae2 0x3c420982cf114e 0x1b04132837109ee 0x11c286829d09ea)) (q (w 0x13d436040478d5a 0x1484218847c84cb 0x1bb435286410796 0x26c23d431f89c2) (w 0xc7c15080b3022e 0x19b40ca84e504f2 0x108422f84f50daa 0x11c2798265059e)))))) (q (q (q (q (q (w 0xc7e28686330d5a 0xc7c132840b0f01 0x13d407a4047808e 0x113207ac2cd053a) (w 0x1d6207ac0f50946 0x15c4294431f83c6 0x3d4286444d9102 0x3d435c826481eb)) (q (w 0x11e3568047059a 0x3b424a84cf0109 0x3d60fd869d03ae 0x6b40a0823b0285) (w 0xd3c08c81ef061a 0x874052835f05c2 0x6bc0d88837090a 0x21c045830901ea))) (q (q (w 0x170c2cf817700f6 0x14fc1cb85e50b0e 0x12f421884370cea 0x148417c814d096a) (w 0xcdc28f882910b6 0x15242e586410c6e 0x169c2d686ed0b7a 0x195434b86a90556)) (q (w 0x19a4366818b0cae 0x198c27084e50b56 0x136a07ac279008a 0x18dc1e582f90a66) (w 0x191c22785cf08ea 0x12d4260851f0706 0x114331818b09c2 0x14cc046421d84f2)))) (q (q (q (w 0xcdc17c814d02ee 0x147c32385cf0c6e 0x160c13c804509c2 0x179421383828477) (w 0xd6c11d84bb096e 0x1a5c354821d090a 0x198c366841f0cd2 0x10dc2f2421d808a)) (q (w 0x1bec414885b0a42 0x19d441b821d0c42 0x17c438580b9035e 0x1aa407a82a1053e) (w 0x13942d586550d2e 0x1fe40bb40f589c2 0x1484029814d086e 0x18dc19b882910b6))) (q (q (w 0x15242e5864103fe 0x16ac02285ad0dda 0x14e13c84e109ca 0x7820e0c2f10381) (w 0x20a412884370a86 0x190431b885b0a42 0x138437680530b96 0x216c41485e480a7)) (q (w 0x22c0ff421d89c2 0x203441981e10aba 0x16f42c884e109ca 0x173c19b859b0c76) (w 0x70427841e18c8e 0x152c1f481e10862 0x138c2cc821d0c82 0x13a0e0c2790556))))) (q (q (q (q (w 0x10f429086470b9e 0x13fc35b84fb0dbe 0x22c09c404f89c2 0x10dc2f5858902ee) (w 0x1484414885b029a 0x1bb42e586410c6e 0x1a5c354829f07f6 0x13942d58279008a)) (q (w 0x127407a413989c2 0x7843eb84f081eb 0x14ec0e083e70a42 0xa842f880b30172) (w 0x19d407a86a100a6 0x4e40da81b70362 0x139413c85ab0cd2 0x1a5c35482ab09c2))) (q (q (w 0x11433186570caa 0x1adc27d86df090e 0x19f4337804f09fe 0x11c34686ad0da6) (w 0x14e21e8454809f 0xffa07ac6130d99 0x16c42f886b7080e 0x138402985210c8e)) (q (w 0x198c07886550d2e 0xaac2438567008a 0x1b7c07a86d307e6 0x13c078866f0d1e) (w 0x3d602280470cc6 0x1b4c32080530a41 0x1384272829f0dda 0x157413b83ba8273)))) (q (q (q (w 0x1384272880d1066 0xbc418e81f482ef 0x5dc27880830aea 0x17c405c8669106e) (w 0xa8427f86b70b56 0x191c2de85cf0b62 0x14c33a85210c76 0x139409c86d3036a)) (q (w 0x195434b86a909c2 0x11433180f10cde 0x100a041c68f0dbe 0x1b34078840d0d7a) (w 0x1ab402780f50106 0x11c34680450cc6 0xa1c3b8801a809f 0xb2c22640838af2))) (q (q (w 0x146028867c81eb 0x1b4a09cc6bb0cf9 0x19c252871d0c4a 0x3a407a805103d6) (w 0x198c33e81eb0272 0x3c435d4051808a 0x5de1f886d28273 0x14ec10b821b0e51)) (q (w 0x4dc1d180290432 0x10fc08f811b07de 0xbe435b82df05ba 0x6c02680a50196) (w 0x16f42be870302ee 0x139415285a70b5e 0x1a5c35484e309c2 0x44c05981e30caa))))))))) (q (q (q (q (q (q (q (q (w 0x19a404e808702c6 0x3c40358115030e 0xa602286630596 0x47c08d853b0431) (w 0x139416f82dd023a 0x12a4369404d89c2 0xa40d780a5841a 0x4543b684f1013a)) (q (w 0xb2c02880f100d6 0x100a014c0450cc6 0x3c409c802906e2 0x114331805101ea) (w 0xa40ca86cc8053 0xb2c07a8067022a 0x114331805101e2 0x33c063801a8053))) (q (q (w 0x46e0c3810f013b 0xfac09cc54b0c15 0x5b4060843f02ef 0x138c033811b0cd2) (w 0x1b3422680450cc6 0x104420686b70d42 0x14416580f1080e 0xa40f180450cc6)) (q (w 0xb2c02880f10582 0x11c331868d009e 0x1a02014c6ad008a 0x41c1b4404789ea) (w 0x13dc0f98401001e 0xdcc25084130a22 0xa4132804709ea 0x1462708206809f)))) (q (q (q (w 0x13c083c4f50c99 0x12ec431404f8052 0x147c290885b0602 0x5cc2e586410662) (w 0xa7c1fd86ed02d2 0xefa0e0c4e109ca 0x78600880170032 0x13dc359818500a1)) (q (w 0x13d434f86d509ea 0x13e356804f09e6 0x62c35985ab0ccd 0x1484218864b09ee) (w 0x1c9c31b85c90df6 0x13d402786c90daa 0x11c13284e109ca 0x13e356802909e6))) (q (q (w 0x172c3208849081d 0x139414f81c10dda 0x13d4336418589c2 0x21aa027c633009e) (w 0x61c04241c185ae 0xc04136833083e7 0x3bc033808483eb 0x1b020ffc111022e)) (q (w 0xa402384f50382 0xa4083804f0946 0x13e2608382808f 0x41e0e581bf0035) (w 0xab20e0c0470d1d 0x24073819d0e4e 0xac05c856b0013 0x2124150855d0abe))))) (q (q (q (q (w 0x173c2d883ad03ea 0x1adc31d86470dee 0x139402984ff0a42 0x142402286ad09c2) (w 0x1b7c0148683030a 0x195435486970382 0x11c36980470d1a 0x60c22487d28057)) (q (w 0x14e32b852b099e 0x1ada073c52b0d59 0x113c22586690b56 0x11ec3e983ab0706) (w 0x139407384cf0306 0x14c36f865709c2 0x1424361802b0d9a 0xa434185070db2))) (q (q (w 0x11c35680450cc6 0x15742b680088057 0xeb40fa88490ac2 0x2e437b85cf030a) (w 0x1dec31d86470186 0x13ec36f843d00a2 0x1a5c35486ad09ca 0x101c35b868d0caa)) (q (w 0x1b0c015840d0d9a 0x198c01486830a12 0x11c3698047008a 0xa616a86648013) (w 0x1ad2015c0f10ec5 0x1aba023c7bf09ea 0x19cc08b811105e6 0x6243bd883b0166)))) (q (q (q (w 0x10f41e785ab0cce 0x1a7c33686c90d66 0x13dc27a84e109ca 0x104c28884a10946) (w 0x18bc13282d5008e 0x11c20985110a1e 0x11e3df826505aa 0x1e8c189838506e1)) (q (w 0x3c428888811026 0x19940b886850826 0x1c5432640298052 0x114023802909ea) (w 0x60404240298012 0x2cc08740478326 0x1361aa804c80a3 0x14e01480b50d6d))) (q (q (w 0xaf20b8c4e11075 0x148a0c1c01b03de 0x2120c2c4c504ce 0x1e4c400806904c2) (w 0x175c1a441c1893a 0x195434b87970be2 0x1f6c0ff41ef8052 0x24c09941ff893e)) (q (w 0xbcc19d83110a8a 0x5c433486750c1e 0xf3c0ff866f0b56 0x3bc07581c10d42) (w 0x138427281170222 0xa402286630cae 0x12c3cb40938012 0x190405985df021e)))))) (q (q (q (q (q (w 0x17643a983490f62 0x3c4015850b09e2 0x2427184e10556 0x121c02280290cc6) (w 0x232015c3f3087a 0x121418384c5096a 0x6fc16f853b0e32 0x6c278819b03ca)) (q (w 0x58408c8123024a 0x1f6c0338545010a 0x7bc337849f00c2 0x2427084e50096) (w 0x195c32a86970d52 0x1a0c24380450cc6 0x1d941a980510052 0x185c306866907d2))) (q (q (w 0x16f42d885df0a96 0x191406180c10172 0x18ec32386410c86 0x138c27085210f62) (w 0x10f402280290cc6 0xae01583cf07e6 0x1a3a028c52f0d59 0xffc36140ef8052)) (q (w 0x2416386830a12 0x58601480450cc6 0x19a433a80730265 0x13941e785ab02e2) (w 0xcb4397866f09c2 0xa402286630012 0x7641ab804c8337 0x16f438182b507de)))) (q (q (q (w 0x1c042d385af0dee 0x1a5c35484e30182 0xcb4397866f0caa 0x11433182c70d06) (w 0x4ca026c0290012 0x13423d8669012a 0x66c36684770862 0x58406e80eb0206)) (q (w 0x3bc36f85e10d42 0xb1c34185090d86 0xbe402980450cc6 0xc4427883390636) (w 0x1b840288545010e 0x13601486570012 0x16f433a80730fc5 0x30431d81710cd2))) (q (q (w 0x13c43bd87d9079e 0xbe418885450672 0x195c27084e500a2 0xcb4397866f0dc2) (w 0x10f439586a1021a 0x3bc36f840d0d9a 0x1b0c02684070d6e 0x2416386830a12)) (q (w 0x13601480450cc6 0xa400486710dc1 0x192401586cc80a7 0x13407786df022a) (w 0x2402885e10d42 0x11433186e100a6 0x2cc3d8402b8052 0x138c270843d0126))))) (q (q (q (q (w 0x14c07786df009a 0x1c1a049c0290dc2 0xd42468485096a 0x36c17b83fd039e) (w 0x45c29580b3027a 0x1b3423b86490862 0x1adc01580eb0126 0x1384272834509fe)) (q (w 0x1340228663053a 0x1b84028831100a6 0xa407786df0012 0x12f405985c48057) (w 0x19d43378117036a 0xac307828b0132 0xc6c02680450cc6 0xc4427886570a8a))) (q (q (w 0x1b7c00486e100a2 0x148a015c02901de 0x4842578247049e 0x11ac1aa814f0856) (w 0xb7416f83e90eca 0x19142de854b0c1a 0x30405c863b0c82 0x10f41e787b10a42)) (q (w 0x103435086b70d9a 0x21c015872b080e 0xbe4188854509e2 0x138c27084e500a2) (w 0x195434b86a90012 0x1b7c02286630cae 0xfcc01486e101de 0xae01486d300a6)))) (q (q (q (w 0x1b84015887b008d 0xa433186570012 0x141c404402b808a 0x24014802b0db2) (w 0xa621e87528013 0x3d2015c3cb06f9 0x15ea01ac3170f0e 0x34c00d404582a2)) (q (w 0x1f7c327404d8192 0x31201ec03d0082 0x3043f74041814e 0x9bc19b4053887e) (w 0x29e0b687228127 0x1602021c0430785 0x10cc16140c58116 0x5ec0f940ef8576))) (q (q (w 0x19c0c3810e8207 0x43c0bd80848243 0x4ce03080cf0242 0x2120a8c1e70409) (w 0x6f4102827f050e 0x44404b825e82c3 0xfda04bc0f10226 0x83c0d6415582aa)) (q (w 0x66e06a801a82e3 0x12a41c7831f0401 0x1c720dec6570da6 0x6fe0f5849f0c4a) (w 0x15720e0c80d1059 0x23c2c041d98baa 0x7be0b48240811f 0x1f220f9c0c10de5))))))) (q (q (q (q (q (q (w 0x34c0e641ff87c6 0x80605c863e839b 0x81e31181b3053d 0x9cc3d285cd0669) (w 0x7fe05c81fe842f 0x16aa0efc19d03bd 0x188c14f42198526 0x7fe14c81fe8437)) (q (w 0x206a10ec4a30791 0x1ba444a82a1086e 0x1f7c2b780fe8477 0xc601883668483) (w 0xdb43ef86190915 0x93e21b8520848f 0x8ea12fc067022d 0x188a11dc6fb10b6))) (q (q (w 0x3cc3d94261805a 0x208c41040f38de6 0x18dc398878884cb 0x5be0b3816e84ef) (w 0x92631188610492 0x312156c2930c71 0xa5c12440c58076 0x92401687508493)) (q (w 0x16c42a586390f12 0x1a5c32386410b9e 0xcda124c6a90caa 0xa64150416b82d6) (w 0x19c10242b58172 0xb0600487448577 0x8e2161c0091095 0x2409842398012)))) (q (q (q (w 0xb8628483a48263 0x582183c4110e85 0x2c09940138026 0x4ce00485e28017) (w 0x23a0b0c505048d 0x142411b408f877a 0x3603f800c846f 0xd2a123c4a5060d)) (q (w 0xe6c00643078186 0xc2604784de801b 0x187a09cc43f0271 0x1ac41fe430d8b2a) (w 0x35606a86c68627 0x169a0cdc0cb0335 0xf843d8431f8a82 0x12e42f54339886e))) (q (q (w 0x12c41184349897e 0xd3e21a83488697 0x14ea1aac1e30035 0x6e41534207840e) (w 0xd9e103835b8186 0x1e22018c3b50061 0x1454127426184c2 0xba622282e8849f)) (q (w 0x13221b4c50108b5 0x149a1bec24f05d2 0x9c0374385897e 0xe12013c231045e) (w 0x13c33a4231888a 0xab407184c2809f 0x98439a42ad817e 0x19042d8854b0c72))))) (q (q (q (q (w 0x1b32130c0bf0c8e 0x1eda1c2c67910e2 0x5340d3438f8956 0xb341c7821c834f) (w 0xf42b787ba871f 0x1c9c356439787e6 0x97612e84d28737 0x1ffa1d1c3d308e1)) (q (w 0x2dc40843a5883a 0x12cc0d283db0c02 0x147a05bc42b02a6 0x89c0d641538dfe) (w 0xb7c01e80b6834b 0x16fc37885fd05ba 0x16d42dc83c1069a 0xa6c15883c7046e))) (q (q (w 0x145c1ef83f301c6 0x2de19082bc807b 0x5ba01ec5090079 0x1aa4136837d04c2) (w 0x2405f839702ce 0xb4354823a82df 0x172c2bb88450f76 0x225422286e90f12)) (q (w 0xcc2016c0bf0b92 0x1a5c1cd833302de 0x9b412484c882df 0xcc421b844502ce) (w 0x1954016873d0666 0x59e1cd86a90d2e 0x17741fc80fb0d35 0xdb41ef81630bf2)))) (q (q (q (w 0xe6c3ae84f081f7 0x8de1c08404844f 0x92636488710ced 0x59e1b481670cf1) (w 0x19dc05f81330cfd 0xa442468511056e 0x14ac06e8263010a 0x102c3e5815f0092)) (q (w 0x59c27a852f108e 0x922024c3690736 0x124099c38509ea 0x19da024c69906d2) (w 0xda40afc67909ea 0x1afc170867e82cf 0x1b0c016816e8493 0xb60b380490d2e))) (q (q (w 0x59c024839b0491 0x1afa0b7c02d09ea 0x1ba407d424989ea 0x89c1d2880b0d3e) (w 0xc842b884f910be 0x194c004852f064e 0x1cf422386670862 0x6dc11d40fb89ea)) (q (w 0x19b431b82770b92 0x111407d86d1071e 0xe6c34986a70e7a 0x124124839709ea) (w 0xb40b78009017e 0x59c14e813302ce 0x121c269402d8d32 0xb601686ac8093)))))) (q (q (q (q (q (w 0x17e02f81c70071 0x3ee0f383270589 0x4ce139888909ad 0x14d20b3c02d08a9) (w 0x4b400d416f833a 0x1d4c3828700836f 0x2ee05d86f2844f 0xb640b3c1670da5)) (q (w 0x8ee0b384f7005a 0x92618082690661 0xcda009c1e30025 0x594264426182da) (w 0x59621d83310666 0x9a613e826d0b01 0xaba0b8c1d702e1 0x172437b86fb0eee))) (q (q (w 0x1bec3e042778b8e 0x2f40ae42918de2 0x5760da81fc817b 0x1a320efc1f903bd) (w 0x13240b5416782ce 0x216c21d82e70e52 0xcf40c987f682d7 0x110c3f041f9868a)) (q (w 0x3ae0758400856f 0x1f41b6859303bd 0x1ed4011808b00b6 0x3fc07e81a704a2) (w 0x227c15987df0546 0x1bdc2fb85b10a9a 0xa4c00485ed0bea 0x179202dc0e3017e)))) (q (q (q (w 0x1f62898231049e 0x3f603584a50411 0x3fe290834f0a3d 0x69e16f87130a3d) (w 0xb2c074812101e9 0x78c15d80f48243 0x213436e42098596 0x8d412a82248463)) (q (w 0xbe01780a2844b 0x14f20e0c8650381 0x145419c423580c2 0xcfc14487f684ab) (w 0x9e413042a3868a 0xbf40ec87528577 0x156c3d241d985fe 0xb862f986f2858b))) (q (q (w 0xce61e9827b09bd 0x8a2186c30d08c9 0xebc1e240198032 0xd0630e8340869f) (w 0xdf632b84f50ca5 0x12b21b8c48706e1 0x121c1bb4381890e 0xe1624b823086ef)) (q (w 0x8c21c7c4950461 0x12941184397893a 0xebe2518230874b 0x8c21dac49f0461) (w 0x133c11841eb83d6 0xef624782308777 0x8c21b9c3730461 0x7a411841e583ca))))) (q (q (q (q (w 0x7c60f8823083d3 0x8c21e0c7570461 0x18b411843c3899a 0xf264298230878f) (w 0x8c20e9c1d30461 0x1dd411843d38d12 0x87610e823087b7 0x8c21f1c4d10461)) (q (w 0x91c11843e78d76 0x60e0c18230848f 0x19f21f4c7190461 0x6fc11843eb890e) (w 0xfde4468230837f 0x8c211bc487046d 0x121c12e40fd81fa 0x97627a83be8463))) (q (q (w 0xfe627484ef0a49 0xa942d786ed0921 0xfe622380c107f2 0x1fda042c37d0109) (w 0xdf429443fb86fa 0x10061be854487fb 0x162a202c37d0ae1 0xdf4301440786fa)) (q (w 0xe661be8398881b 0xe72207c37d0e91 0xdf4307439d86fa 0xf1e1be83c6884f) (w 0xa2a18ac37d0629 0xdf4023428b86fa 0x7e61be81f8808f 0xa8a081c37d0205)))) (q (q (q (w 0x60421342a386fa 0xe320c0c2a303f2 0x2120fcc5f70c2a 0x2e00582a381da) (w 0xdf616581eb01f9 0x154a0aec27102b9 0x16602c806f0aae 0x3aa037c3fb05c9)) (q (w 0x11bc36640eb86e6 0xfee1f98376871b 0x97a215c193078d 0x1e6c11f41938326) (w 0x10ce03380f4847f 0x69c0a9814904d1 0x1db20a4c5170dfa 0x69e165815381d2))) (q (q (w 0x10ee143827f0109 0x14e441b80c30435 0x93c17481c28437 0x1ba437d82b50f66) (w 0x106c16781168387 0x60617581808837 0x1362224c4f50d4d 0xe32225c5ad0c2e)) (q (w 0x1124354441d883a 0xdce1b983848893 0xe32226c3b70e35 0x10541c641918322) (w 0x102e205838c882b 0xe32210c4210719 0x63c1c64417882e 0x62e0c5838c831f)))))))) (q (q (q (q (q (q (q (w 0xe32229c4530719 0x115c1c643d587aa 0xf661ec838c88ab 0xe321ebc3d70719) (w 0x10241c6441f883e 0x65e0cb838c8813 0xe32227c44f0719 0x6641c6417f82fe)) (q (w 0x6560ca838c8333 0xe3222bc4730719 0x11e41c6445f88ee 0xe3623d838c88df) (w 0x11721eec46707b9 0x119c212445d88ce 0x3ae20880ea884b 0xcaa0c9c2d10325))) (q (q (w 0x98c024432b8a0a 0x117c04f845684c7 0xf640cc838c813f 0x115e02485308333) (w 0x60e40980e90305 0xa9605f865b0549 0x15a2233c8a50d6d 0x112406f44738892)) (q (w 0x11d6224847e81bf 0x157a23bc4490c61 0x11242f244798892 0x11f6224855c88f7) (w 0x159223fc4490ac1 0x112429b44878892 0x5e62248178891b 0x219a022c4490089)))) (q (q (q (w 0x11242aa448f8892 0x125622486268923 0x67a24bc4490991 0x11242c0419f8892) (w 0x5d622481748937 0x3120f7c44903dd 0x112437740c58892 0xd262248348893b)) (q (w 0x5aa0b2c44902c9 0x112403e416b8892 0x9a6224826880fb 0x70202dc44900b5) (w 0x11240ec41c18892 0x3fe22480fe83b3 0x70a0a4c4490291 0x22c0bc41c38892))) (q (q (w 0x1eac1568717060a 0x169c37b80e108d2 0x22e00482950542 0xf0202ec05d0071) (w 0x1442070c41f01e2 0x145c38441798842 0x126024852a855b 0x14ba17fc2ff1081)) (q (w 0x47c24e4305880a 0x1074288411d823a 0xd24437411f8956 0x63e0c780848693) (w 0x6fe1f380e9037d 0x11e413583010661 0xd9a135c84910ca 0x243a04367856a))))) (q (q (q (q (w 0xa24038824487cf 0x1bc09680848893 0x11a62468550825b 0xf9a246c1e50739) (w 0x7941b943e781ba 0x1bec1b3807c83cb 0x6540ad808480fb 0xdce0cd86b686cf)) (q (w 0xd43df80350dc1 0x1efc18b87c4806b 0x127c40e86e0893f 0x41e08386d2893f) (w 0x212250c5ed00a5 0x9fc0a844a38fe2 0x6b63d381ac82a3 0x19213fc4f50d85))) (q (q (w 0x2a1f8c3f10142 0x1c402f400b8596 0x1d411f40d381a6 0x9fc35f40758766) (w 0x1d603a8364847f 0x9fe0f583710f45 0x4521b2c79f047d 0x1e521d9c067032a)) (q (w 0xb2c08a806b04fe 0x83213fc23f01e2 0xd942038033046e 0x9fc07880970212) (w 0x8fc165879503d6 0x1cfc3f983508067 0xcc11f82cb01e2 0x8fa019c23f0f46)))) (q (q (q (w 0x7ac3ca409783da 0xcc208809706e2 0xe204bc2cb047e 0xe02084c3630396) (w 0x13ac03880a307b2 0x15e415c84568397 0x4c04083790d46 0x7b607482cb00fe)) (q (w 0x8de1ec84ab0721 0xae429684c502c1 0x13dc2bc86b303ae 0x8dc0f686d7077e) (w 0x3a406e807f0026 0xfcc1bb82cb0766 0xa1c0e541ed812e 0x4c0f683bf0397))) (q (q (w 0xb2c1d980e900fe 0xe741d7838283db 0x7ac2bc820b0732 0x1fc009828703da) (w 0x7b616583b301d2 0xe8402b843908d1 0x176c2f6837f0fde 0x131c05181f90796)) (q (w 0x74038866906da 0x27435083df02c2 0x1a5c0cd86b70036 0x8340eb84a9094e) (w 0x7b40e481bf040a 0x45c06e80e90166 0x25c07c81f70766 0xa1c043815f0012)))))) (q (q (q (q (q (w 0x15e165807f0026 0x17c05183530055 0x3a4082801b00e2 0xb2c03f8013050e) (w 0x11d408e80aa8057 0x1fbc1d083570872 0x2cc278866907da 0xac087876d0236)) (q (w 0x17a424484ed0902 0x17ec26385db0bda 0x1f7c0b081f90bfe 0x195434b807f0026) (w 0x75c04b836d07be 0xb2c14381c9040a 0x41622386988157 0x163407280010375))) (q (q (w 0x132c23f84790ada 0x122424587730902 0x17b42fa86150b62 0x41442787ef02ae) (w 0x46c05984f10cd2 0x2ac06e810f0eda 0x7dc0e4820503ae 0x8ac00480f90556)) (q (w 0x1fc0098287010e 0x105c35b86550596 0x1a8404b836d0dc2 0x1084369841f0842) (w 0x7ac12b80828003 0x15c21082cb0002 0x3d41cf400182be 0x2140098151038e)))) (q (q (q (w 0x15e16580e901da 0x1084055c3050dc1 0xb2c0008057022a 0x101412b839e8003) (w 0x79c009805701de 0xb2c0428151038e 0x6000819502b6 0x540f1808301e9)) (q (w 0xdcc2f7805280af 0x5b4069805f02be 0x1f940e583cb070e 0xa1c03884eb07e2) (w 0xb2c03080350d1a 0xfcc0e3837d06ee 0x39637080f5012e 0x37401581f90bb5))) (q (q (w 0x18406a819b021e 0xdb41f983eb0596 0x1284334402b812e 0x45c06e809d03f2) (w 0xac35b8425022a 0x3d4030815f0002 0xfcc1f582cb0dc2 0xae350809706da)) (q (w 0x34c177850300e9 0x7ac01581cd0a02 0x3d4041828703ae 0x71c03086e10596) (w 0xe24275402b8036 0x1dc005811700be 0xac0728669013a 0x6c03081c702a2))))) (q (q (q (q (w 0x10cc02b400b8596 0x1f92015c6e10596 0x6bc036820d0716 0x16c42bf8773026e) (w 0x14c0b6843f0bea 0xdcc0af8001084a 0x19a405980c90196 0xa1c08d810f022a)) (q (w 0x69c07a84f100ce 0xfcc165800b01d2 0xd434686e1012e 0xa1c052400b8056) (w 0x1b8407a82cb00ce 0x3043ad40578cde 0x6bc0e2815f00a6 0x25c20c86b700ae))) (q (q (w 0x19c0d384f10596 0x40c33480f5032a 0x2c07486e101f6 0x2cc0bb40578cde) (w 0x10941ef843f0226 0x19a403381630d6e 0x1a8407480fb0206 0x1b8400580f5032a)) (q (w 0x2d404b83f30596 0x128a02bc66f00ae 0x1b840cd810900e2 0xb2c0e381510056) (w 0x4e4029405f80c2 0x57c000805f0d6e 0x25c35086d30a02 0x544081866902c6)))) (q (q (q (w 0x2c1658061038e 0x107c1b083dc8003 0x6f425483f100ca 0xddc03082cb0da6) (w 0x6c0e3800106fa 0x15c04b83f30056 0xfc436940018cde 0xfcc1be83770596)) (q (w 0x2e37080f5012e 0x1b82015c43108bd 0x1b4a024c0810092 0x2c1ba804907ee) (w 0x2ac337809707e6 0x85c22186988017 0x19a417c841702c6 0xafc089810f0d42))) (q (q (w 0xdcc07487ad0242 0x19d416581e30036 0x1a3437080f500ce 0x6a024c6b7006a) (w 0x12412b80b7034a 0x12637082cb10fe 0xb2c0a98355016d 0x13f417a40538dc2)) (q (w 0x6c02681210552 0x14c01a86e10596 0x8240f181ac809b 0x146202bc0530dc2) (w 0x17e34c83df0a2e 0x57c08d86690182 0x15c00d804d01d2 0x3d403382cb012e))))))) (q (q (q (q (q (q (w 0x14c27880490dc2 0x2e000866f0016 0x19aa024c66f020e 0xcd42e486fb056e) (w 0x136334827302da 0x43c35b80b300bd 0x1340ca83b3082e 0x46c17c86690da6)) (q (w 0x12400a80e9057e 0xb2c04b80f500ce 0xd434684f10dc2 0x600086750cde) (w 0x2c0008153020d 0x633786e10596 0x2e331828f02cd 0x64417b40018002))) (q (q (w 0x19ca00ac343067a 0x1e92024c67509ea 0xe940f2404d82da 0x15e128847280a7) (w 0x137a02fc1730745 0x5fc0c7406187a2 0xd1418d828a80cb 0xc641414075867e)) (q (w 0x1d61688075008e 0x7d418081db04ed 0x27617580488107 0x29607882c7093d) (w 0x552055c7dd0611 0xe7422e40b588c2 0x72402440b78732 0x7c1d380588193)))) (q (q (q (w 0x76202cc22d045e 0x168c320821f0a26 0x7c15385ad0dda 0xec00280030042) (w 0xa5418f81d88007 0x1600486f50a2e 0x1c1ca8491043d 0x123a003c47d0b3a)) (q (w 0x7e07f85150692 0x144c0028473000e 0x167400181ef04c2 0xcdc0b4803b08fa) (w 0x1bd423940058662 0x6d419885ad0f66 0x9bc19b81690076 0x190400240cb90ca))) (q (q (w 0x188c14f80058dda 0x168c2ce8003000e 0x6d4065847d08f2 0x5a4432833104c2) (w 0xe01d826f066e 0x168c30b885500b1 0x106c32f4007836a 0x127434886970cf6)) (q (w 0x1ddc21a8441087a 0x2cc0108299052e 0x16b42898243053e 0x93412980070c86) (w 0xcc413081b50492 0xcdc0b1887510ca 0x1e025803b04de 0xc2d180050de9))))) (q (q (q (q (w 0x6d413780070196 0xfc239400390ca 0x6d4001873903f6 0xcc42cd85b10e1e) (w 0x173c19b816910ca 0x144c00f400584de 0x7e0168660800f 0x8607180bf0481)) (q (w 0x1eca01dc4930de9 0x20fa01bc4bd006e 0x3dc3d5403f897a 0x1b0a02cc3df01c6) (w 0x24440c40a5814a 0x14e42e48609066e 0xcaa048c8950be6 0x11b427386070bee))) (q (q (w 0x29e221816d014e 0x2b608a80ad022d 0x122065c1810091 0x88402440d3847a) (w 0x117c1d583c481ab 0x862072c421071a 0xbc402440e98a2e 0x3c6179804881df)) (q (w 0x12207ac2890091 0x73c02440f7850e 0x3fe0e3804881f7 0x122081c22b05ed) (w 0x8ac0e84105848a 0x4262608048820f 0x12203cc0790091 0x88c0244113850a)))) (q (q (q (w 0x1de03b8048822b 0x12208dc2810091 0x1cc024407180e2 0x47618e804880e7) (w 0x122090c7d50091 0xee40244137881a 0x54621380488273 0x1220a9c62b0091)) (q (w 0x8ac12d4155862a 0x56e115849882af 0x1220b0c22b0519 0x1de4024400d801a) (w 0x5de0d5804882e7 0x122009c0130091 0xf0c02441818682 0x65621d8048831f))) (q (q (w 0x52024c4490091 0x7c34540158456 0x114422c81e0803f 0x7c359419b8cce) (w 0xa6c41a881e803f 0x16c40e086f4834b 0x89c32380b90b9e 0x18a205cc43d0052)) (q (w 0xa540048517087a 0x6ae12681dc834f 0x22a003c1ef000d 0x10ac09b408b817e) (w 0x6b60d08534826f 0x199a080c5730201 0x86c23d41bb89ea 0xad412782e910b6)))))) (q (q (q (q (q (w 0x6ee0dd8668837b 0x1ac02980eb081d 0x121c3024053874a 0x6460c881ba81d7) (w 0xfa0dfc6fb0379 0xa8a01fc2950a2e 0xd9c08b811100ce 0x71622981ba8383)) (q (w 0x6ea029c41100a5 0xd7c123417782ee 0x11e423287f4838f 0x3c40dd41c98c36) (w 0x5ac181816481e3 0x172c32081f505ce 0x34606881ba82cb 0x5ae2d3863b0379))) (q (q (w 0x32a0c5c18b0375 0x1db435640cb85aa 0x72e1b681f8837b 0x3fe0ca80ff01a5) (w 0x9640e6c52d0d59 0x140d58330839f 0x216432385c90b4a 0x12f4139843d0a4e)) (q (w 0x1ba403e4005836a 0x9c1e684da80fb 0x9e23c824d04a6 0x1ab20d5c1f1071d) (w 0x11440dd41d18776 0x76e1ec839283b3 0x2428b82950ac5 0x51e0a381ba83bb)))) (q (q (q (w 0x6a0f1c3210d59 0x22440dd41e58072 0x7ae1d486ac83cf 0x58c29881850685) (w 0x1d4356418588e2 0x21c108817480eb 0x61417c840105ba 0x1a1c0818517026a)) (q (w 0x1d94235814f0752 0x18ec32285bd0c1a 0x1a7c21e83cf0a4e 0x1ab427b875f0d66) (w 0x194419684bd0da6 0x19dc14982d101f2 0x1d428d80350cfe 0x1ac1fd83908207))) (q (q (w 0x108c255803303a6 0xaec369867f0cda 0xf2c26a813503e6 0x17cc2e486090eca) (w 0x7c35984430522 0x11da019c68b02da 0x14843758269086a 0x171c31d83330662)) (q (w 0xa542a041758a2e 0x1daa0c2c0090a2e 0x3bc0dd41d381aa 0x7b616c86b681df) (w 0xaba0e9c1d30d59 0x17c07541f185f6 0xf841ef83e508c6 0x1a5c27a869280bf))))) (q (q (q (q (w 0xad43f6829e81d7 0xe6c37241f986b6 0x3ac03e8698840b 0x57c10281ed0b92) (w 0x81638a86ac81d7 0x732104c1d30109 0x1940dd420b898a 0x7cc308804c80cb)) (q (w 0x125c247404d887e 0x2124127830f10b6 0x6fe37481be8423 0x2e432385cf05fd) (w 0x17c0d342178052 0x14d419881a105fa 0xec05c80c3033e 0x16f428b8295044e))) (q (q (w 0x191c2e7863b030a 0x152c10083cf08d6 0x18343d281690c82 0x17e21e80290c8a) (w 0x2414e878b01d5 0xd1c0b240eb8526 0x3040f986ed0a8e 0x1e3c0b74165888e)) (q (w 0x12ec022416f83e2 0x16a437582b10852 0x2417d85170076 0x169c2de86f70526) (w 0x6163d986ed0c82 0xc0c04480070935 0x9cc372823307ea 0x16b42d182930476)))) (q (q (q (w 0x1bb42e581f50c82 0x2a42d440078f66 0x1bdc2de816f0562 0x145c17d82930012) (w 0x17042db82b08153 0x5d419988330296 0xbec28b80a90b8e 0x2a6149823b0012)) (q (w 0x1f415880410de5 0x171c2e486f70dd2 0x8ec00481b30dca 0x6a411240418526) (w 0x25604a834e8297 0x7c20b7c2cb0381 0x2401041758536 0x16628480588043))) (q (q (w 0x72a0cfc34d0905 0xb404541a18a0a 0x6a618b86ac8117 0x1ab20e0c3110d59) (w 0xc9c35641cb8652 0x7ce18c86ac83e3 0x1ab20fac31b0d59 0xc8c3564219864a)) (q (w 0x49e09381ba8437 0x6ea094c1290375 0x4940dd41238246 0x4ee09d81ba824b) (w 0x6ea095c12b0375 0x1e40dd421f88b2 0x33606681ba80f3 0x63c0c70375))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644497448),(1,792319407653467446512659537929),(2,37782510914149167374114857),(3,20771378097804237154147269260521734150),(4,974901),(5,16644497560),(6,4219248810406530738278445800792108),(8,14631403653),(9,55617339971801877559967788),(10,5111645122406224552872423432388653),(11,14631403667),(12,981896881436475563),(13,136350314676356),(15,125358554218648),(16,26297272838392929216307208),(18,3136315816840481808389),(19,36176269269439748493924609624036497089239648960518),(20,1711436584387780667),(21,118757994004573),(22,5704785945),(23,62870636617056572025176197),(24,116561655931021),(25,564564738399028858185941491732),(26,106115154387097),(27,4612100379833232891940),(29,563000534916046884),(30,309514027251132128707582812185),(31,562982392571469860),(32,170152150909944602714554302090080684130308),(33,905319193217540233),(34,427414925790639929054189556803002207272983),(35,106114550341785),(36,71333744647242472825593900),(38,29319587400945798727770141),(39,1117023015085490220),(40,190),(41,7933005268139209949286),(43,19042721724458782177755142),(44,26297272838396777641426969),(45,103064136238452171058913286),(46,59243416382305122873606277),(47,2535541386516447350978783327125510),(48,1657384041399582737),(50,95668316930076),(55,869298094726135952),(56,79724056453164),(57,86321394720812),(58,106115489931417),(59,86321126219820),(60,112709404557340),(62,126035128763685774618370054),(65,37783285708925460701110313),(66,11678236816),(69,215427258686286506518579978246),(70,1657385143259897873),(71,237708969987889299084955287558),(72,1393928619754375390240381297546493832613494790),(73,1441187617906696224),(74,14027391117),(75,100616656592982),(78,106115557187628),(79,120960775757920),(82,1116998822742138966),(83,309516143240291881924310867997),(84,170152150909937175074318567290433152532484),(85,61146678487097079076730896824938987526),(86,7969822190145161552008),(87,7822230220408129495172),(88,117659959255191),(90,103367511445549188005748767),(91,76170481051454408871673953),(92,20771155038340621079033867414555312134),(93,1387138925356883993),(94,12544200348022356516869),(98,29015916919841163728584713),(99,84122639949852),(100,125905424130092),(101,1121502422637944876),(102,117107988783132),(104,117108257234972),(105,6936768498718703976492),(106,102816082649132),(111,163424709612943488351884935172),(112,7933005275835791097952),(114,9187379356604029861984),(115,238),(116,4612068856834998837277),(117,11437936124558743871533),(119,103916398542876),(120,106115556016156),(121,983017481616946025062514106374),(122,106114751537196),(123,97318121644076),(125,125905155432492),(126,60755311598653848641806438),(127,56825786176067840299278380),(128,29319845655344686706098184),(129,564558995226518870205173342253),(130,8707709976288884260908),(131,1026919682362613805),(132,130307497500716),(133,1026937273473998869),(137,106114751733804),(138,102815814148140),(141,106114751782956),(142,846779546565206060),(143,1121506820483260512),(144,56826413396897592673140780),(145,87421577486364),(146,102815008776220),(147,102814740275228),(148,120406926319644),(149,120409073868828),(150,7121289991997847920784),(152,2398342472200383283220),(153,13577938670708035428397),(155,7121285486197787639852),(156,8154384221869138329644),(157,121506437898268),(163,8117414157133011845148),(164,170159129985684600992166132798790010339334),(165,11879669925),(168,106114751643692),(169,58337681405923516726059052),(170,9187347846801814454316),(171,11476983853),(173,125357210869805),(174,1333094629780037670),(175,1474612),(176,105564995911725),(178,37782068102213908239196166),(179,16644571161),(181,124523971489167488149954566),(183,65288746551240207293907040),(184,90170892574759),(185,855787295844098092),(186,11437512786194039496742),(187,102815276302364),(188,1121523862913359968),(191,88521357631584),(192,5030515483991691649145728937426988),(193,614076597166936533164293652582),(194,309504959495711182306547105820),(197,88520954478620),(199,8707894634869057962028),(200,106113677393948),(201,7969862727489610219665),(202,97318121750572),(203,106113677860960),(204,972888033383817312),(205,125359158370332),(207,32040297801453765893603332),(208,15237474523479363862550),(210,871603483761796348430827053087),(211,37782547861691507384213557),(212,12953575607),(213,1071984266945355878),(214,245132076678022578625117732868),(219,9150427322761369313412),(221,1277980),(222,102816686727318),(223,126035128763685774618337286),(224,12953575611),(225,1032479774832113866773736267782),(226,121510329843740),(227,69218936178205659461886054),(228,8032745358955273320218602517020678),(229,12819292319),(230,1949886),(231,12752134319),(232,16040452198),(233,103366643802156),(234,869298094726373530),(236,121510733455388),(237,70125667436419621632147552),(238,15532721513898436943925),(239,10847144907794593128457),(240,15302607052),(241,12819325111),(242,614077502901971453869552664712),(243,986392784616775708),(244,96218610196582),(245,1581243),(246,1736788),(247,15089873537195483340806),(248,12819292335),(249,12953575599),(250,12953575583),(252,983017481616946023962801184774),(255,50583239565331),(256,1531274456545533971),(258,1581239),(259,983017480915911197966488092676),(260,846779544887230508),(261,1556591),(264,7708107968795288318625608863506438),(267,2535541386516189096561751393378310),(268,12819325087),(269,12819325103),(270,1121506270660337766),(271,121510330736668),(275,563000534916046868),(280,16040419431),(282,70126146975193350909665413),(284,25691703047370651400871958),(285,532505),(292,1441187618577834029),(298,68725584338964),(302,136900070490244),(303,65288783422205408773832849),(305,16040583271),(306,732949363068065809792615391240),(309,119695462494940364083109894),(338,210471871530302691900901326873),(342,4612172457768638652436),(352,1396149973036736550),(353,3136225745947647483926),(354,3579082721601907982368),(368,4612100396326041591828),(387,973123632967559884220785664006),(390,1328622920084013102),(393,1121524414817165481),(407,9187383869000824160409),(412,1657384043010138129),(421,90673532134729138473115660),(428,1459208065542299652),(429,1387155418031431685),(435,95668317397088),(436,181),(439,179227241021511),(442,14362935495),(449,16644784332),(450,127556637737062),(459,128108474212454),(461,63),(470,175928370536465),(471,136904835407974),(473,65288783422201560281784416),(474,128108473950310),(478,131407277252710),(479,125355198398596),(480,972895730502123622),(483,869295343665283174),(484,855784545454309478),(489,968384433085423718),(490,114912724066400),(491,114912723607648),(492,114912455172192),(493,118210990096486),(497,69217792367483099657945190),(499,1396198901304172582),(500,1071982616738316390),(508,4612172453919945162781),(510,855784545856987280),(516,119311441666144),(517,136903762042976),(522,136903762026592),(523,119311307055200),(526,136903761928288),(527,119310501748832),(528,136903761535072),(549,1391672765245423664),(550,1044961022464073892),(551,121510732996704),(554,121509793472608),(557,1867957),(558,9298154428528259072097),(559,120960775880800),(562,1648378493627318318),(563,1117009266021408789),(567,120960239009888),(569,19042721724462630468452358),(572,1783450743219552262),(574,1765436344710070278),(582,8080435104440829116518),(586,2535568624824347347112648862203910),(589,237698391407338813264566026246),(590,262470491963644302907209203716),(632,1523770),(654,114860497212369227316109332),(658,37783433354950489835978772),(666,163421384845592134983488684036),(675,11400650838089163898900),(676,3481897),(677,3449173),(679,15237708729900702588978),(711,3186983),(721,3481901),(722,3547437),(728,3547445),(729,292170473846215003929512673288),(733,3547447),(734,3383611),(743,3547457),(744,3219781),(755,12544168821175362166809),(763,3383639),(794,1441187619047579689),(795,175926223028265),(796,1387155418031472665),(798,4612172460518827106333),(812,16711974996),(842,253),(853,2150175607069896720337866078683142),(855,7121289990347640987785),(866,13577299087540454170665),(882,175926223028269),(886,3449141),(889,169328482099220),(891,3383607),(896,169328750534676),(897,3514709),(901,1387137825644060713),(902,3579060210200035606557),(903,1387141124380270633),(911,1711436585125978141),(918,1026909235994951744),(923,15302402106),(924,1387138925357015081),(925,37783433354926297895436300),(926,563000536660877337),(934,1387138925356941332),(938,1711436583582261277),(943,136902687924377),(944,16040927399),(946,12987070831176964505632),(947,8560118009301034098824),(955,208915598639155),(958,1391638675888308232),(968,11437445230550093045801),(974,11437512782895236112425),(998,1572928),(999,713079154663467799570886598672),(1007,12618104419007823659030),(1008,208915598639149),(1012,1026913077574344741),(1015,1531274456680013844),(1021,4612100396326310027293),(1022,7010586994713040208025),(1029,1387155418434150425),(1030,1441187618846269481),(1034,1837529677976879150),(1035,1333091880732508165),(1048,89467521242993508529545252),(1049,96725650673923516201844767),(1051,119988322805682997972582406),(1054,4612122914324446879769),(1060,1441205211435032607),(1067,12618104422856248696902),(1070,4612235505416387403796),(1074,1441205211434917905),(1080,563003285439946777),(1084,175926222757905),(1104,1867989)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6ea110c2ed0375 0x61c0dd41898312 0x6360c681ba830f 0x6ea09ec13d0375) (w 0x33c0dd40d781ae 0x1de03b81ba819f 0x6ea039c0730375 0x5ec0dd417d82fa)) (q (w 0x88e22781ba82f7 0x6ea112c4550375 0x50c0dd417f82fe 0x5060a081ba8287) (w 0x6ea0a2c1450375 0x4d406d413f827e 0x27c0bf808481b7 0x98c028409f88be))) (q (q (w 0xd741c9413581ce 0xc4c288417f87aa 0x1dc01c41bb8816 0x8b60f181cc8457) (w 0x4ac2174233898a 0x5160398144846f 0x21211ec3ff06e9 0x19c0f9c1f503e6)) (q (w 0x9442c781de847f 0xd643a682b30ba6 0x17fc01285b10b76 0x38c02c87df0042) (w 0x14a010c0bf07be 0x4240244025838e 0xbc082404981f6 0xbe03883b70756)))) (q (q (q (w 0x14e077812505c9 0x55c15e40598432 0x3d40f9415785c6 0x1bc0928084838f) (w 0x77e03b83be80df 0x87e10f8079028d 0x13c2120c05b0fdd 0x7cc028424383d6)) (q (w 0x2fe05f8240848b 0x3e007822901fd 0x172207fc1eb0d15 0x972114c6370386) (w 0x48408b80ad019e 0x19b416b819500ce 0x86c04280730452 0x1a4c32882f90432))) (q (q (w 0x62c07786950daa 0x19dc11d86610842 0x3fc0f6805108b6 0xaf411883bc8243) (w 0x8b40f1851105c6 0x13dc090867f059e 0x3fc11d86610842 0x100a07fc6d301de)) (q (w 0x102c3c883c1047a 0x169c35f80dd0dee 0x19b4405808b0586 0xd1416a82d30cc2) (w 0x19dc32881f502a2 0x6440aa867f08b6 0x14435982f901e2 0x5560e2845e8243))))) (q (q (q (q (w 0x1a1c0c88121082a 0x10dc2de80448243 0x1c0409882270b4e 0x52405484bb0186) (w 0x145c14a8229030a 0x6fc2e440458476 0x4c12e40a98c6e 0x5bc03380cf018e)) (q (w 0x4e04282cf0842 0x7c400980a90cd9 0xbe4022867f0396 0x1a5436a86930ca2) (w 0x116c33b823b0cc2 0x11617d80448027 0x144415e87610399 0x4c022867f059e))) (q (q (w 0x1b54349865103da 0x8ec33084210d2a 0x10840aa845b0cee 0x1a2c11d86610316) (w 0x1b4c07f86870242 0x51c09381de8027 0xefa033c0ef0286 0x33603380cd01ae)) (q (w 0x35e165825f07f9 0xb541a281c7067d 0x198207fc0f10312 0x116c33b80ff10e2) (w 0x1a5436a80130d66 0x2da07fc68b0da6 0x117409c802f022a 0x51c09f812b024e)))) (q (q (q (w 0x66c066402f80e6 0x5f410440b781fe 0x7040b980b7031a 0x78205bc68b01e2) (w 0x3c410f814703b2 0x512066c0ff0d16 0x1c0421885a70a9e 0x1cc06680b3044e)) (q (w 0x145c14a82f903e6 0x116c33b80b70d0e 0x1a2c07886950daa 0x63412240b780a2) (w 0x3ca05bc68b016e 0x9ac10886470b62 0x19fc33681c30b92 0x1a4c32882cf05ae))) (q (q (w 0x8ec33086950daa 0xba066c45b0cee 0x2a4042866d01ee 0x194417c82190436) (w 0x4c34a86d50d26 0x2dc0f6845b0cee 0x104c05840f381de 0x4fc04c8117021e)) (q (w 0x2c60778073005e 0x117404280d50271 0x356077812b024a 0x21207bc0ef05c9) (w 0x49405880d5039e 0x3402e40b181ee 0x2c408e82e3010a 0x11741df83b10756)))))) (q (q (q (q (q (w 0x4ac09381250276 0x1a54079806701ee 0x7b4066823b0cc2 0x5dc0778013016e) (w 0x33c06383be801b 0x8ec3308177001a 0x2e4336400d816e 0x173c08b883300d6)) (q (w 0x191c05984230b7a 0xa4113869f0c76 0x1a1c14a851700be 0x7b421e80cd001a) (w 0x1a5436a86930ca2 0x2dc11d86610026 0x3627b845b0cee 0x5ec04280ef03a5))) (q (q (w 0x1984006805d830e 0x19b2033c0b70476 0xcdc05c8267065e 0x6bc2de85cf1066) (w 0xec34f863b0c8e 0x194421e805f0052 0x8ec33080130d26 0xa540068163016e)) (q (w 0x1a1c28b845b0cee 0x196434a86d500ce 0x9c43be400d8da6 0x19dc33687e90e72) (w 0x7cc00a401388b6 0x88400981930406 0x45c088804b0d5e 0x1a5422d842102f2)))) (q (q (q (w 0x1a2c16a8189001a 0x40c3f480368027 0x1b540068013087a 0x1a2c22d86770d2a) (w 0x4e359867f0da6 0x9c40ae8171045d 0x19dc33687e9020e 0x1a5436a84bd08b6)) (q (w 0x1d409e845e802b 0x6240068421002a 0x1a2c06780c7077e 0x16b42d185490da6) (w 0x116c33b80b30de6 0x12e21e87e0802b 0x1bcc3768641002a 0x1b5400680130166))) (q (q (w 0x116c33b867f0d2a 0x16d407540138d66 0x1b54349865100fa 0x116c33b867f0d2a) (w 0x228400680130d66 0x70411082e28027 0x1a1c01582ac802b 0x1a7c107841d002a)) (q (w 0x1fa413882a5045e 0x8ec34581910cda 0x18e42d685a30216 0x116c33b82930d66) (w 0x1b5400684bd0cc2 0x88419f40158d2a 0x17e0c881c10057 0x22c35f840b08bd))))) (q (q (q (q (w 0x1474218805f0d0e 0x194425e801505a6 0x42c11d868b0322 0x1bb432085af0e06) (w 0x3414986b30c72 0x116c33b86950daa 0x5645086d30cc2 0x21c4033c6590da5)) (q (w 0x1b540098661002a 0x19fc22d86770d2a 0x188411981328027 0x194401f81bf0d0e) (w 0x4c34a86d50d26 0x19dc00687e90cda 0x56345806708b6 0x1c3c2d685491061))) (q (q (w 0xb2402f82710d0e 0x116c33b87e90cda 0x4c00a81a9001a 0x56405540158da6) (w 0x215c37283370996 0x17242fc86210266 0x1a7c10e807d06da 0x194425e875f04e6)) (q (w 0x1b5400680090d26 0x116c33b823b0d2a 0x1b4c0098015012e 0x17e359868b003e) (w 0x105c0b781f101ad 0x8ec330818b01a2 0x54102868b00be 0x62401540158026)))) (q (q (q (w 0x78c16780050f9a 0xec33086870da6 0x1a5436a843d10e2 0x1fa433680150026) (w 0x1964006845b0cee 0x156401340058da6 0x16c42d2835b040e 0xeb40ff8647016a)) (q (w 0x12f40ad85270dca 0xd404b868b07be 0x17242fc86210cc2 0x194421e807d10e2) (w 0x1b5400680090d26 0x4c22d86770d2a 0x1b4c32c8005002a 0x3740eb81a0800b))) (q (q (w 0x1a1c0f181bd057a 0xe6c054400d8a2e 0x194427b86b30027 0x19dc34a86d50d26) (w 0x19b434586d308b6 0x1acc0748686802b 0x116c33b84f70196 0x9e00286950daa)) (q (w 0x1cda015c4470e79 0x2ec37686410eaa 0x19dc34a80050daa 0x9c330865908b6) (w 0x196202fc67f002a 0x12f437686410e3e 0x1a5436a805f0e72 0x19dc33f866d000a))))))) (q (q (q (q (q (q (w 0x664122405f88b6 0x17e02f86d280cf 0x5602f82050029 0x19dc32881650cb1) (w 0x1434a86d508b6 0x39406e83b280bf 0x17dc1d7836d0fbe 0x17b4396842102f2)) (q (w 0x1afc05f87ef0cc2 0x111c060869f0376 0x13dc16986b3023e 0x24328805f0d16) (w 0x116c33b86950daa 0x19fc3698015000a 0x217400685ec80bf 0x111c00f80970fde))) (q (q (w 0x1acc06086950daa 0x814002845b0cee 0x13dc08f869f043a 0x1b4c02f8015059a) (w 0x140268658801b 0x1a7c22d8677001a 0x9b435580a6803f 0x87425d84b704fa)) (q (w 0x19fc04b863d058a 0x110c3498651003e 0x140b686950daa 0xf3c345823b0cc2) (w 0x7e00680150d3e 0x13dc35980c10065 0x1a5436a8005003e 0x1b4c22d8677001a)))) (q (q (q (w 0x116c0818026800b 0x5400686950daa 0x19844388658803f 0x116c33b801f004f) (w 0x1400686950daa 0x19fc01a8026803f 0x116c33b86d3003e 0x5434a86d5001a)) (q (w 0x8940084005800a 0x164042400d8446 0x19a008c0ef03a6 0x43404f40158812) (w 0x1ada00fc073028e 0x1b0c0af8683017e 0x2bc0a340278caa 0x10c0514033828a))) (q (q (w 0x78c0f34035810a 0x16603b801a809b 0x17e0c3817b0109 0x19e06780c70035) (w 0xcf41a2818d03e5 0xb4416a866e80eb 0x1974169866280ef 0x16409f407780ee)) (q (w 0x54408d8125025a 0x1d202cc0f101ea 0x1d607881f502a2 0xcfc0be81510679) (w 0xf1a03ac0f100ea 0x9ec030406980d2 0x1e4095838280c3 0x19c03cc1470286))))) (q (q (q (q (w 0x13fc002408b82ee 0x27e27a8004812f 0x12051c4850009 0xd7c00240a78212) (w 0x2be1f180048153 0x12058c3970009 0xed400240b587d2 0x2e62268004816f)) (q (w 0x1205dc2350009 0x13c00240bf831e 0x31e0648004809f 0x12064c0fb0009) (w 0x1240024025804a 0x1260948140800b 0x2d2065c1670cc5 0xb1c0c140b583d2))) (q (q (w 0xc60188104819b 0x2dc05d848d015d 0x44c01880be815f 0x2d2018c097018e) (w 0x8fc10640b583a2 0x2ee08980c702a6 0x90a05fc02f01a9 0x25c23380d1844e)) (q (w 0x11c05d40d582be 0x10f407880d505a2 0x2d405b80970d6e 0x75c1f3810e8177) (w 0x1192035c0fd00d6 0x23413a80890696 0x11ac0a787cf00f6 0x1ac35083cf0eca)))) (q (q (q (w 0x7e405985850c36 0x16c42d280470de6 0x182431080770cc6 0x21c432381af0b6a) (w 0x12c01b84bd00fa 0x1adc21e86970caa 0xa4c0fb832d012e 0x3041704047816a)) (q (w 0x1a0c02380bb00d7 0x57c04b86b7087a 0x1de05c845c808f 0x1b7a03dc20b09b5) (w 0x198a023c369008e 0x22604b86b710e2 0x57a046c1b5006d 0x2fc07b40898112))) (q (q (w 0x5dc033805900f2 0x1660c480f10382 0x72423c84b70671 0x188441b879d034a) (w 0x6fc0ff86f70c12 0x164278803b02d6 0x1adc21e86970caa 0x1ac36f8009012e)) (q (w 0x57c04b86b7087a 0x11c044866f0d06 0x1a0c0af808d0dbe 0x25c35b86df087a) (w 0x11e1b480470cde 0x10b409f80730021 0x166077807900ee 0x13c40d381ad0075)))))) (q (q (q (q (q (w 0x17c05980c300b2 0xf7c38682e103fe 0x2d401280c70d86 0x10f434b865503ee) (w 0x1adc01686630dbe 0x2c40af8293012e 0x19541cd8228804b 0x1a0c04b86b70d2e)) (q (w 0x11c337868d0dbe 0x11c3468683004a 0x152c183402582be 0xeb432081b308fa) (w 0x924424804b006e 0x1f42e4843d05c2 0x1a5c0af8655006f 0x1b7c01280970d6e))) (q (q (w 0x9634180470d1a 0x14d437b819d02e9 0x13c4014803b0c76 0x2d4063805f00b2) (w 0x1a5c32a81f7016e 0xb433186df087a 0xa600480970d6e 0x7bc25b88150d89)) (q (w 0x9e416284950c42 0x10f41e780830386 0x1954014866f0012 0x30405981ff0d2e) (w 0x9435082e10186 0x11c3468683087a 0x25c35b815f0dbe 0x1a5c32a815f006e)))) (q (q (q (w 0x1a3404b86b70d06 0x1a541b486df008e 0xc0c047807a804b 0x104124833705f2) (w 0x1f40dc85c90c42 0x88c0194007800e 0x1cc069800f0032 0xc40fa81f3014e)) (q (w 0x44c06380f10302 0x7ac05a8065012e 0x64422f400f804a 0x5e11280168033) (w 0x2f2014c2250705 0x46406f842f0862 0xb7c350824b0346 0x1c0c1ed82c105ba))) (q (q (w 0x16bc06e86f70b7a 0x202c16186c30b4e 0x13c40438517007a 0x14417c81c103e6) (w 0x9404b86b70d2e 0xd62018c6830526 0x174411c85b30046 0xdbc1c285d703ae)) (q (w 0x11142f3802106d6 0x9c1ef80e300b6 0x2435b86550d86 0x119c33186830526) (w 0x2c41bd815f012e 0xb6a004c025002a 0xe0a007c075001e 0x9402881f307ae))))) (q (q (q (q (w 0xab4218801588de 0x7ac278800f097a 0x25c23380250322 0x240af86630062) (w 0x25c35b86630056 0x88c22f400982be 0x3c0148018801f 0x240128197083e)) (q (w 0x2bc0338048801f 0x28405b82d10ece 0x11bc02881f30136 0x6601281970446) (w 0x65c03a80f1003d 0x9c42258738803f 0x64337801f097a 0x7440f983cb012a))) (q (q (w 0x39c028846f098a 0x65c0af86830446 0x3e00780250012 0x940cb80250029) (w 0x3c014800f0012 0x111c0684009804a 0x2404b86b70182 0x261b486df02be)) (q (w 0x57c022823709e1 0x1b7c34186970caa 0x1adc004868d0446 0x57c0b28025012e) (w 0x1b7c341865506d2 0x25c35b80090d1a 0x19540b2815e801f 0x3bc045401586d2)))) (q (q (q (w 0x12f413980068033 0x13c41c182250032 0x1a5c32a815f008a 0x62c00786df0d06) (w 0x24346802d0cc6 0xda401280970d6e 0x1c00a8682800f 0x2434680970d6e)) (q (w 0x79a003c6950dbe 0x28a004c30b0442 0x1a007c0a90192 0x7440d54015840a) (w 0x33c064822a803f 0x55a010c0a900c6 0xf1a011c1a90442 0xb1c078833b01ea))) (q (q (w 0x9600381a90312 0x198c04b883d0d6d 0x2e0058006804f 0xa600381a90199) (w 0xe425a80b30a49 0x2a4064800f0a2e 0xf1c01484f100e2 0x2c40038069026e)) (q (w 0xa604b86b7087a 0xf7c01480130d19 0x1a5c32a83d30d86 0x25c00380010d6e) (w 0x4e00586df02be 0xf6406d80730069 0x2b4040807f01ea 0x1a41e38197022e)))))))) (q (q (q (q (q (w 0x1c20f8097058e 0x152c32087768053 0xc62a383ef0542 0x3d41ec80710069) (w 0x65c014808100fe 0x5a014c007078e 0x3bc00c801b009a 0x48c00d401782ee)) (q (w 0x21407687fd0792 0x13c4406849b010e 0x1c0008655002e 0x7c010836701f2) (w 0x413c83370162 0xf240db401b800e 0x8600380ed0ffa 0x107c02181db0109))) (q (q (w 0x4bc027800e8067 0xd4c01987fd0042 0x111c11384f10062 0xbe40a6801b0182) (w 0x6fc2e48637066e 0x1a3400f836704f2 0x38436183df0052 0x1adc34b86550026)) (q (w 0x25c0af80070002 0x3e00580b10dbe 0x772009c0a5000d 0x6e1098215033e) (w 0x80400d802309e1 0xfe42d2854b045e 0x12f413886470c82 0x6a4066801d0096)))) (q (q (q (w 0x1954163801307be 0x57c0038001036a 0x4e04b86b7087a 0xc0b4805703f5) (w 0x165c19888650126 0x9bc01d807d0b92 0xaac21e80130d1a 0x25c35b86970caa)) (q (w 0x57c0038001036a 0x13a4376870a8007 0x1b4117873b0b42 0xf642398035049a) (w 0x9bc0da8085010e 0x5fc1c1401386ce 0x1ff4010812f00c6 0x24c0f1814d0026))) (q (q (w 0x12f42e484f10662 0x5841b3807d007e 0x54346801f04de 0x3c0da8003083e) (w 0x195415580b10016 0x40fb86b70d2e 0x1b7c04b815f000e 0xbc00280d88007)) (q (w 0x14c037812702a2 0x274185811d03aa 0xac0b180090706 0x9c02a84f10202) (w 0x433180cb08ce 0xc350815f000e 0x1b7c04b86b7087a 0x13c43fd8024800b))))) (q (q (q (q (w 0x10f40af8007026e 0x1404b86b70dbe 0x52c04c81e48013 0x11741d8802f024e) (w 0x19c17182e5009a 0x3bc02e801900e6 0x242005c01102ee 0x3e21e80c102da)) (q (w 0x13c400781e30015 0x14004868d042e 0x435b86970caa 0x1b7c04b815f000e) (w 0x640068016800b 0x137425b830c8013 0x31404780ab04ca 0xaac00484f1101a))) (q (q (w 0x25c35b802d0caa 0x413c833702c6 0x7fc24e4009800e 0x12dc25d81b104aa) (w 0x94426b881703fa 0x21e4113847304a6 0x53400480c1088e 0x165c31083370c6e)) (q (w 0x32c13c81bf0b92 0xaac00280150d1a 0x25c35b86970caa 0x1b7c0af80070002) (w 0x15a002c0030d42 0x18d40ae8061029a 0x17242cb86210126 0x1a3425e803f00fa)))) (q (q (w 0x1a8400281b5002a 0x195415586df0006 0x404b86b70d2e 0xda434a815f000e) (w 0x135013e 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h52 h56 h58 h63 h64 h111 h117 h120 h122 h123 h125 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z996 u28 28) u52 52),(R (R Z2220 u105 105) u123 123),Z3752⟩,⟨(R u71 Z321 71),Z1210,(R u57 Z2503 57),Z4045⟩,⟨(R (R Z572 u28 28) u44 44),Z1558,(R u122 (R u121 Z2981 121) 122),(R (R Z572 u28 28) u44 44)⟩,⟨Z790,Z1852,Z3469,Z790⟩⟩,⟨⟨(R u1 Z37 1),Z1051,Z2268,Z3827⟩,⟨(R u71 Z370 71),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2681,(R Z4111 u60 60)⟩,⟨(R Z621 u5 5),Z1592,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z621 u5 5)⟩,⟨(R u1 Z821 1),(R u37 Z1910 37),Z3530,(R u1 Z821 1)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1126,Z2343,Z3876⟩,⟨Z459,(R (R Z1391 u89 89) u123 123),Z2798,Z4142⟩,⟨Z700,(R Z1656 u128 128),Z3327,Z700⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),Z3593,Z895⟩⟩,⟨⟨Z181,(R u71 Z1174 71),Z2389,(R Z3954 u50 50)⟩,⟨Z499,(R Z1472 u30 30),(R u57 Z2919 57),(R (R Z4166 u60 60) u63 63)⟩,⟨(R Z754 u111 111),Z1757,Z3386,(R Z754 u111 111)⟩,⟨Z943,(R u57 Z2070 57),Z3661,Z943⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1020,Z2254,Z3759⟩,⟨(R u7 Z336 7),Z1222,(R Z2618 u52 52),(R Z4062 u60 60)⟩,⟨Z583,(R Z1579 u63 63),(R u57 Z3015 57),Z583⟩,⟨Z796,Z1858,Z3475,Z796⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1075 u69 69) u117 117),(R u37 Z2285 37),Z3833⟩,⟨(R u1 Z398 1),(R Z1335 u89 89),Z2689,(R Z4126 u60 60)⟩,⟨Z632,Z1598,(R (R Z3208 u125 125) u128 128),Z632⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),Z3564,(R u65 Z843 65)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1137 7),Z2349,Z3881⟩,⟨Z469,Z1427,(R u56 Z2810 56),(R Z4147 u50 50)⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1672 1) 37),Z3335,(R u7 Z707 7)⟩,⟨Z903,(R u101 (R u71 Z2000 71) 101),Z3615,Z903⟩⟩,⟨⟨Z185,Z1184,Z2439,(R Z3977 u60 60)⟩,⟨Z522,(R (R Z1498 u89 89) u125 125),(R u57 Z2925 57),Z522⟩,⟨Z768,Z1763,Z3412,Z768⟩,⟨Z950,(R (R Z2138 u44 44) u58 58),Z3668,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1025,Z2258,Z3764⟩,⟨(R u7 Z344 7),(R Z1234 u120 120),Z2630,Z4085⟩,⟨Z595,Z1583,(R (R Z3103 u123 123) u128 128),Z595⟩,⟨Z800,Z1869,Z3500,Z800⟩⟩,⟨⟨(R u65 Z68 65),(R Z1100 u30 30),Z2329,Z3854⟩,⟨(R u65 Z424 65),(R Z1364 u28 28),(R u37 Z2716 37),Z4132⟩,⟨(R Z647 u69 69),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z647 u69 69)⟩,⟨Z866,(R u101 Z1936 101),Z3570,Z866⟩⟩,⟨⟨Z159,(R u7 Z1146 7),Z2362,(R Z3927 u50 50)⟩,⟨Z479,Z1437,(R (R Z2853 u117 117) u120 120),(R Z4153 u50 50)⟩,⟨(R u7 Z716 7),(R u101 (R u65 Z1698 65) 101),Z3351,(R u7 Z716 7)⟩,⟨Z912,(R u56 Z2030 56),Z3620,Z912⟩⟩,⟨⟨Z285,(R u56 Z1195 56),(R (R Z2461 u44 44) u64 64),Z3997⟩,⟨Z529,Z1534,(R (R u57 Z2929 57) u58 58),Z529⟩,⟨Z777,Z1791,Z3433,Z777⟩,⟨Z961,(R (R Z2143 u44 44) u58 58),Z3710,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1038,Z2264,Z3791⟩,⟨(R u71 Z366 71),(R u57 Z1245 57),(R Z2645 u123 123),(R Z4098 u60 60)⟩,⟨Z599,Z1588,(R u57 Z3123 57),Z599⟩,⟨Z804,(R u101 Z1890 101),Z3512,Z804⟩⟩,⟨⟨Z87,Z1109,Z2336,Z3868⟩,⟨Z450,Z1384,Z2762,Z4138⟩,⟨Z682,Z1633,Z3319,Z682⟩,⟨Z881,(R u101 Z1940 101),Z3578,Z881⟩⟩,⟨⟨Z163,(R u71 Z1165 71),Z2373,Z3935⟩,⟨Z490,Z1441,(R u56 (R Z2882 u52 52) 56),(R Z4159 u60 60)⟩,⟨(R u7 Z725 7),(R Z1735 u50 50),Z3375,(R u7 Z725 7)⟩,⟨Z919,Z2055,Z3647,Z919⟩⟩,⟨⟨Z293,(R u56 Z1200 56),(R (R Z2485 u111 111) u128 128),(R Z4031 u60 60)⟩,⟨Z546,Z1553,(R u122 (R u121 Z2976 121) 122),Z546⟩,⟨Z782,Z1817,Z3446,Z782⟩,⟨Z973,(R Z2194 u44 44),Z3718,Z973⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1015,(R (R Z2221 u111 111) u123 123),Z3756⟩,⟨(R u71 Z330 71),Z1213,(R Z2511 u50 50),(R Z4047 u60 60)⟩,⟨Z575,Z1559,(R u122 (R u121 Z2982 121) 122),Z575⟩,⟨Z791,Z1853,Z3470,Z791⟩⟩,⟨⟨(R u1 Z38 1),Z1054,Z2269,Z3829⟩,⟨Z386,(R (R Z1312 u28 28) u58 58),Z2682,(R Z4113 u63 63)⟩,⟨Z626,Z1594,(R (R Z3182 u30 30) u64 64),Z626⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),Z3531,(R u1 Z823 1)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1127,Z2345,Z3877⟩,⟨Z460,(R Z1392 u123 123),Z2799,(R Z4144 u60 60)⟩,⟨Z701,(R Z1657 u128 128),Z3328,Z701⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),Z3610,Z897⟩⟩,⟨⟨Z182,(R u71 Z1175 71),(R Z2406 u63 63),(R Z3957 u60 60)⟩,⟨Z503,(R (R Z1495 u89 89) u125 125),(R u57 Z2921 57),(R Z4167 u63 63)⟩,⟨Z758,Z1758,Z3388,Z758⟩,⟨Z945,(R u57 Z2074 57),Z3663,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1021,Z2255,Z3760⟩,⟨(R u7 Z339 7),Z1225,(R Z2619 u52 52),(R Z4073 u50 50)⟩,⟨Z586,Z1580,(R (R Z3024 u60 60) u63 63),Z586⟩,⟨Z797,Z1861,Z3488,Z797⟩⟩,⟨⟨(R u1 Z43 1),Z1076,(R u37 Z2291 37),Z3837⟩,⟨Z410,Z1341,Z2693,(R Z4127 u60 60)⟩,⟨Z635,Z1604,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),Z635⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z3566,(R u65 Z849 65)⟩⟩,⟨⟨Z141,(R u7 Z1141 7),Z2356,Z3916⟩,⟨Z470,Z1428,(R u56 Z2813 56),Z4148⟩,⟨(R u7 Z710 7),(R u37 (R u1 Z1677 1) 37),Z3337,(R u7 Z710 7)⟩,⟨Z906,Z2011,Z3616,Z906⟩⟩,⟨⟨Z187,Z1187,(R (R Z2456 u44 44) u64 64),Z3990⟩,⟨Z523,Z1528,(R u57 Z2926 57),Z523⟩,⟨Z772,Z1765,Z3425,Z772⟩,⟨Z952,(R (R Z2140 u44 44) u58 58),Z3670,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1028,Z2259,Z3774⟩,⟨(R u71 Z361 71),(R u57 Z1239 57),(R (R Z2641 u113 113) u123 123),(R Z4091 u50 50)⟩,⟨Z596,Z1584,(R u57 Z3110 57),Z596⟩,⟨Z801,Z1870,Z3505,Z801⟩⟩,⟨⟨(R u65 Z69 65),(R Z1102 u30 30),Z2330,Z3855⟩,⟨Z440,(R Z1365 u28 28),(R u37 Z2719 37),(R Z4134 u50 50)⟩,⟨(R Z651 u69 69),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z3263 u111 111) u123 123) u125 125),(R Z651 u69 69)⟩,⟨Z869,(R u101 Z1937 101),Z3572,Z869⟩⟩,⟨⟨Z160,(R u7 Z1149 7),Z2368,(R Z3928 u50 50)⟩,⟨Z480,Z1438,(R (R Z2855 u117 117) u120 120),(R (R Z4155 u50 50) u60 60)⟩,⟨(R u7 Z720 7),Z1712,Z3352,(R u7 Z720 7)⟩,⟨Z915,(R u56 Z2031 56),Z3632,Z915⟩⟩,⟨⟨Z287,(R u56 Z1197 56),(R (R Z2482 u111 111) u128 128),(R Z4011 u50 50)⟩,⟨Z535,Z1540,(R u122 (R u121 Z2973 121) 122),Z535⟩,⟨Z778,Z1799,Z3434,Z778⟩,⟨Z964,Z2170,Z3713,Z964⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1041,Z2265,Z3821⟩,⟨(R u71 Z367 71),(R u57 Z1248 57),Z2675,(R Z4102 u63 63)⟩,⟨Z602,Z1589,Z3158,Z602⟩,⟨Z811,(R u101 Z1891 101),Z3515,Z811⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1110,Z2339,Z3873⟩,⟨Z452,(R Z1388 u89 89),(R u56 Z2767 56),(R Z4139 u63 63)⟩,⟨Z687,Z1653,Z3321,Z687⟩,⟨(R Z887 u50 50),Z1957,Z3579,(R Z887 u50 50)⟩⟩,⟨⟨Z164,(R u71 Z1167 71),Z2375,(R Z3938 u63 63)⟩,⟨Z491,Z1444,(R (R u56 Z2883 56) u64 64),Z4160⟩,⟨(R u71 Z739 71),Z1750,Z3382,(R u71 Z739 71)⟩,⟨Z922,(R Z2060 u120 120),Z3652,Z922⟩⟩,⟨⟨(R u7 Z305 7),(R u56 Z1201 56),(R (R Z2486 u111 111) u128 128),Z4036⟩,⟨Z551,Z1554,(R u122 (R u121 Z2977 121) 122),Z551⟩,⟨Z785,Z1818,Z3449,Z785⟩,⟨(R Z991 u28 28),Z2205,Z3721,(R Z991 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1017,(R (R (R Z2222 u105 105) u111 111) u123 123),Z3757⟩,⟨(R u71 (R Z333 u69 69) 71),Z1219,(R Z2590 u113 113),(R Z4049 u63 63)⟩,⟨Z576,Z1564,(R u57 Z3013 57),Z576⟩,⟨Z794,Z1854,Z3471,Z794⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1072 u69 69) u117 117),Z2270,Z3830⟩,⟨Z387,(R (R Z1313 u30 30) u58 58),Z2683,Z4114⟩,⟨Z628,Z1595,(R (R Z3183 u30 30) u58 58),Z628⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),Z3534,(R u1 Z830 1)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1128,Z2346,Z3878⟩,⟨Z462,(R (R Z1393 u89 89) u123 123),Z2806,Z4145⟩,⟨Z702,(R Z1658 u128 128),Z3331,Z702⟩,⟨Z901,(R u101 (R u71 Z1988 71) 101),Z3613,Z901⟩⟩,⟨⟨Z183,Z1177,(R Z2408 u63 63),(R Z3959 u63 63)⟩,⟨Z514,(R (R Z1496 u89 89) u125 125),(R u57 Z2922 57),Z514⟩,⟨Z761,Z1759,Z3390,Z761⟩,⟨Z947,Z2124,Z3665,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1022,Z2256,Z3762⟩,⟨(R u7 Z342 7),(R Z1230 u120 120),Z2626,(R Z4076 u60 60)⟩,⟨Z588,Z1581,(R u122 Z3093 122),Z588⟩,⟨Z798,Z1867,Z3491,Z798⟩⟩,⟨⟨(R u1 Z45 1),(R Z1097 u30 30),(R u101 Z2311 101),Z3841⟩,⟨(R u65 Z415 65),(R Z1362 u28 28),(R Z2694 u120 120),Z4128⟩,⟨Z637,Z1606,(R (R (R Z3259 u123 123) u125 125) u128 128),Z637⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1934 101),Z3568,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z155,(R u7 Z1143 7),Z2358,Z3921⟩,⟨Z473,Z1429,(R Z2832 u63 63),(R Z4150 u60 60)⟩,⟨(R u7 Z713 7),(R u37 (R u1 Z1678 1) 37),Z3339,(R u7 Z713 7)⟩,⟨Z907,(R u56 Z2025 56),Z3618,Z907⟩⟩,⟨⟨Z247,(R u56 Z1191 56),(R (R Z2458 u44 44) u64 64),(R Z3993 u50 50)⟩,⟨Z525,Z1529,(R u57 Z2927 57),Z525⟩,⟨Z774,Z1773,Z3427,Z774⟩,⟨Z956,(R (R Z2141 u44 44) u58 58),Z3707,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1032,Z2261,Z3784⟩,⟨(R u71 Z364 71),(R u57 Z1242 57),(R (R Z2642 u113 113) u123 123),(R Z4092 u50 50)⟩,⟨Z597,Z1585,(R u57 Z3111 57),Z597⟩,⟨Z802,(R u37 Z1874 37),Z3506,Z802⟩⟩,⟨⟨(R u65 Z70 65),Z1103,Z2332,Z3861⟩,⟨Z443,(R Z1366 u28 28),Z2753,Z4135⟩,⟨Z652,(R (R Z1630 u30 30) u64 64),Z3317,Z652⟩,⟨Z875,(R u101 Z1938 101),Z3574,Z875⟩⟩,⟨⟨Z161,(R u71 Z1158 71),Z2369,(R Z3933 u60 60)⟩,⟨Z481,Z1439,(R (R Z2856 u117 117) u120 120),(R Z4156 u50 50)⟩,⟨(R u7 Z722 7),Z1723,Z3372,(R u7 Z722 7)⟩,⟨Z916,Z2048,Z3633,Z916⟩⟩,⟨⟨Z289,(R u56 Z1198 56),(R Z2483 u111 111),(R Z4014 u60 60)⟩,⟨Z541,Z1550,(R u122 (R u121 Z2974 121) 122),Z541⟩,⟨Z779,Z1813,Z3437,Z779⟩,⟨Z966,(R Z2191 u44 44),Z3715,Z966⟩⟩⟩,⟨⟨⟨Z35,(R Z1046 u5 5),Z2266,Z3823⟩,⟨(R u71 Z368 71),Z1288,Z2676,Z4105⟩,⟨Z605,Z1590,(R (R Z3179 u58 58) u64 64),Z605⟩,⟨(R u1 Z814 1),(R u101 Z1898 101),Z3519,(R u1 Z814 1)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1123,Z2341,Z3874⟩,⟨Z455,(R (R Z1389 u89 89) u123 123),(R u56 Z2768 56),Z4140⟩,⟨Z697,(R Z1654 u128 128),Z3322,Z697⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),Z3589,Z891⟩⟩,⟨⟨Z178,(R u71 Z1171 71),Z2376,Z3940⟩,⟨Z493,(R Z1469 u30 30),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z4161 u63 63)⟩,⟨(R u71 Z742 71),Z1751,Z3384,(R u71 Z742 71)⟩,⟨Z926,(R Z2061 u120 120),Z3653,Z926⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u56 Z1202 56),(R Z2487 u128 128),Z4042⟩,⟨(R (R Z569 u28 28) u44 44),Z1555,(R u122 (R u121 Z2979 121) 122),(R (R Z569 u28 28) u44 44)⟩,⟨Z787,(R (R Z1839 u44 44) u52 52),Z3456,Z787⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z2217 u105 105) u111 111) u123 123),Z3722,(R (R Z992 u28 28) u52 52)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z1018,Z2253,Z3758⟩,⟨Z334,Z1220,Z2594,(R Z4059 u50 50)⟩,⟨Z580,Z1565,(R u57 Z3014 57),Z580⟩,⟨Z795,Z1856,Z3472,Z795⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1073 u69 69) u117 117),Z2276,Z3832⟩,⟨(R u1 Z389 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2688,(R Z4120 u50 50)⟩,⟨Z631,Z1597,(R (R (R Z3184 u30 30) u58 58) u64 64),Z631⟩,⟨(R u65 Z840 65),(R u37 Z1915 37),Z3563,(R u65 Z840 65)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1132 7),Z2348,Z3879⟩,⟨Z467,Z1426,(R u56 Z2807 56),(R Z4146 u63 63)⟩,⟨Z704,(R u37 (R u1 Z1666 1) 37),Z3333,Z704⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z3614,Z902⟩⟩,⟨⟨Z184,Z1182,Z2435,(R Z3974 u50 50)⟩,⟨Z515,(R Z1497 u125 125),(R u57 Z2924 57),Z515⟩,⟨Z764,Z1760,Z3410,Z764⟩,⟨Z948,Z2135,Z3666,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1023,Z2257,Z3763⟩,⟨(R u7 Z343 7),(R Z1233 u120 120),Z2627,Z4080⟩,⟨Z593,Z1582,(R u122 Z3094 122),Z593⟩,⟨Z799,Z1868,Z3498,Z799⟩⟩,⟨⟨(R u65 Z64 65),(R Z1098 u30 30),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3852⟩,⟨(R u65 Z418 65),(R Z1363 u28 28),(R u37 Z2710 37),(R Z4131 u63 63)⟩,⟨Z641,Z1614,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),Z641⟩,⟨Z864,(R u101 Z1935 101),Z3569,Z864⟩⟩,⟨⟨Z158,(R u7 Z1145 7),Z2359,Z3923⟩,⟨Z477,Z1430,Z2850,(R Z4152 u63 63)⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1692 65) 101),Z3341,(R u7 Z714 7)⟩,⟨Z909,(R u56 Z2028 56),Z3619,Z909⟩⟩,⟨⟨(R Z269 u5 5),Z1193,(R (R Z2460 u44 44) u64 64),(R Z3996 u60 60)⟩,⟨Z526,Z1531,(R u57 Z2928 57),Z526⟩,⟨Z775,Z1788,Z3432,Z775⟩,⟨Z958,(R Z2142 u58 58),Z3708,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1034,Z2262,Z3789⟩,⟨(R u71 Z365 71),(R u57 Z1244 57),(R (R Z2644 u113 113) u123 123),(R Z4097 u60 60)⟩,⟨Z598,Z1586,(R u57 Z3112 57),Z598⟩,⟨Z803,(R u37 (R Z1888 u5 5) 37),Z3509,Z803⟩⟩,⟨⟨(R u65 Z71 65),Z1107,Z2335,Z3866⟩,⟨Z444,Z1373,(R u56 Z2755 56),(R Z4137 u60 60)⟩,⟨(R Z678 u30 30),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3318,(R Z678 u30 30)⟩,⟨Z878,(R u101 Z1939 101),Z3575,Z878⟩⟩,⟨⟨Z162,(R u71 Z1163 71),Z2370,(R Z3934 u60 60)⟩,⟨Z484,Z1440,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R (R Z4157 u50 50) u63 63)⟩,⟨(R u7 Z723 7),Z1727,Z3373,(R u7 Z723 7)⟩,⟨Z917,Z2052,Z3644,Z917⟩⟩,⟨⟨Z290,Z1199,(R (R Z2484 u111 111) u128 128),(R Z4028 u50 50)⟩,⟨Z545,Z1551,(R u122 (R u121 Z2975 121) 122),Z545⟩,⟨Z780,Z1814,Z3439,Z780⟩,⟨Z970,(R Z2193 u44 44),Z3716,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1049 u5 5),Z2267,Z3825⟩,⟨(R u71 Z369 71),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2677,(R Z4108 u50 50)⟩,⟨Z609,Z1591,(R (R (R Z3180 u30 30) u58 58) u64 64),Z609⟩,⟨(R u1 Z817 1),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3524,(R u1 Z817 1)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1125,Z2342,Z3875⟩,⟨Z456,(R (R Z1390 u89 89) u123 123),Z2773,(R Z4141 u50 50)⟩,⟨Z699,(R Z1655 u128 128),Z3324,Z699⟩,⟨Z894,(R u37 (R u7 Z1971 7) 37),Z3591,Z894⟩⟩,⟨⟨Z179,(R u71 Z1172 71),Z2383,Z3946⟩,⟨Z496,(R Z1470 u30 30),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z4165 u60 60)⟩,⟨(R u71 Z748 71),Z1754,Z3385,(R u71 Z748 71)⟩,⟨Z940,(R u57 Z2067 57),Z3654,Z940⟩⟩,⟨⟨(R u71 Z320 71),Z1209,(R u57 Z2499 57),(R Z4044 u50 50)⟩,⟨(R (R Z570 u28 28) u44 44),Z1556,(R u122 (R u121 Z2980 121) 122),(R (R Z570 u28 28) u44 44)⟩,⟨Z788,(R (R Z1843 u44 44) u52 52),Z3458,Z788⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z2219 u105 105) u111 111) u123 123),Z3724,(R (R Z995 u28 28) u52 52)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
