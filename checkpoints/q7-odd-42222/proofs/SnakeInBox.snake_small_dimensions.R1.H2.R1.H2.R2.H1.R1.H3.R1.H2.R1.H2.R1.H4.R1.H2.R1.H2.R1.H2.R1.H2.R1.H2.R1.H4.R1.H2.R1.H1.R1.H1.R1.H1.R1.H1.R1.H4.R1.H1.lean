import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195235) (lf 286725) (lf 286725)) (node (lf 3288670245) (lf 688207) (lf 3288670245) (lf 3288670245)) (lf 1794253) (lf 132507057823917)) (node (node (lf 5435957261) (lf 1597575) (lf 5435957261) (lf 5435957261)) (lf 62126769446929) (lf 12544200348022960848916) (lf 16577650871)) (node (node (lf 1261025489527685128) (lf 98967321215016) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136902151184567) (lf 1135030266232520908) (lf 3482023)) (node (node (lf 53330676293661) (lf 138550679928886) (lf 53330676293661) (lf 53330676293661)) (lf 11732417493144888000542) (lf 13208364209366475784230) (lf 3506485))) (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 10994736874783114616866) (lf 15435874388) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7315496973) (lf 132507192090855)) (node (node (lf 1812127763) (lf 16107233392) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 136904298930391) (lf 8255135803)) (node (node (lf 32437539397651) (lf 138549740404776) (lf 32437539397651) (lf 32437539397651)) (lf 9150449853405433594008) (lf 140202833862815) (lf 3326223)) (node (node (lf 123705863938201) (lf 139650460008506) (lf 123705863938201) (lf 123705863938201)) (lf 811075) (lf 6912811049) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3342715) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 138553498501216) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1958095) (lf 7583965233)) (node (node (lf 46732801122309) (lf 109961363914776) (lf 46732801122309) (lf 46732801122309)) (lf 102266796671155) (lf 6107586587) (lf 1711436586065690716)) (node (node (lf 121506572230797) (lf 131952938975276) (lf 121506572230797) (lf 121506572230797)) (lf 103916399665309) (lf 123710025212113) (lf 3391773)) (node (node (lf 6644129827) (lf 13423370312) (lf 6644129827) (lf 6644129827)) (lf 98530627489893313900199942) (lf 7449960547) (lf 3293515))) (node (node (node (lf 253969) (lf 10470088732) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 132506252353681) (lf 2056439)) (node (node (lf 84023517438318590189256710) (lf 102265050841116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3691307031) (lf 53332555767837) (lf 140204511707358)) (node (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (lf 9298023808194401697964) (lf 6778806341) (lf 3522857)) (node (node (lf 30239321546787) (lf 16644595832) (lf 30239321546787) (lf 30239321546787)) (lf 12101424440460528091144) (lf 68727060930605) (lf 3490135)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 828759099802173576) (lf 15301640271) (lf 828759099802173576) (lf 828759099802173576)) (lf 1925315) (lf 139104127590573)) (node (node (lf 3288604689) (lf 1695879) (lf 3288604689) (lf 3288604689)) (lf 106114751783085) (lf 1540282755446358086) (lf 16712122552)) (node (node (lf 119309428007061) (lf 11274838056) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703145) (lf 1135030266232406172) (lf 3211529)) (node (node (lf 53330676293649) (lf 13087752250) (lf 53330676293649) (lf 53330676293649)) (lf 4362477601) (lf 130857387475110) (lf 3522871))) (node (node (node (lf 319495) (lf 3539315) (lf 319495) (lf 319495)) (node (lf 129205167038635) (lf 17046683732) (lf 129205167038635) (lf 129205167038635)) (lf 14027432077) (lf 140203907735727)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 136903762043033) (lf 16980599003)) (node (node (lf 102815008792731) (lf 102266124582956) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 9371954918371161129118) (lf 3211543)) (node (node (lf 106113677861009) (lf 12885549120) (lf 106113677861009) (lf 106113677861009)) (lf 1613893) (lf 8121000009) (lf 3342661))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (node (lf 846773498580123788) (lf 136354743648356) (lf 846773498580123788) (lf 846773498580123788)) (lf 53331750395921) (lf 132507124990128)) (node (node (lf 12080840853) (lf 117657945423896) (lf 12080840853) (lf 12080840853)) (lf 169328347856932) (lf 16846135515) (lf 139104999932092)) (node (node (lf 121508719730837) (lf 102266661453876) (lf 121508719730837) (lf 121508719730837)) (lf 139100906021021) (lf 123709622460577) (lf 3244321)) (node (node (lf 29140078338083) (lf 1597524) (lf 29140078338083) (lf 29140078338083)) (lf 8486430125394151096454) (lf 16040960235) (lf 3260753))) (node (node (node (lf 647215) (lf 11543830572) (lf 647215) (lf 647215)) (lf 26941189365801) (lf 1728595) (lf 2056371)) (node (node (lf 118209782161559) (lf 109961632350236) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 68725718556749) (lf 3187075)) (node (node (lf 14966579351) (lf 105565330604086) (lf 14966579351) (lf 14966579351)) (lf 4362559519) (lf 59930162274341) (lf 3375405)) (node (node (lf 100617059377319) (lf 17047249022) (lf 100617059377319) (lf 100617059377319)) (lf 972888033719779464) (lf 59930162339885) (lf 3195229)))) (node (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 828759099802173576) (lf 16107823216) (lf 828759099802173576) (lf 828759099802173576)) (lf 5436448837) (lf 9298226494919463764140)) (node (node (lf 10805715081) (lf 14362402902) (lf 10805715081) (lf 10805715081)) (lf 106114751766697) (lf 122610110882003) (lf 2056315)) (node (node (lf 6789122479188201341064) (lf 13892911144) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614280873) (lf 69825498701911) (lf 3195149)) (node (node (lf 88521357631641) (lf 12482936890) (lf 88521357631641) (lf 88521357631641)) (lf 106115490054304) (lf 8121016421) (lf 3309887))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 26941055082509) (lf 131955757547606) (lf 26941055082509) (lf 26941055082509)) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 46732801122323) (lf 92369177608216) (lf 46732801122323) (lf 46732801122323)) (lf 3557187603) (lf 136903761928345) (lf 17114816699)) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (lf 1126003273486450842) (lf 53332689952801) (lf 3375385)) (node (node (lf 7084274890716363292816) (lf 123158187999296) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55531042086981) (lf 8121098281) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (node (lf 1062952877965025420) (lf 136354877866086) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 101553310987325458780586000) (lf 132506990543024)) (node (node (lf 30238247673875) (lf 131951596797976) (lf 30238247673875) (lf 30238247673875)) (lf 169328347742228) (lf 1810525) (lf 8523833455)) (node (node (lf 8117414155484147122316) (lf 109963242962996) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557073053) (lf 1013431976446263456) (lf 3506467)) (node (node (lf 55528357437477) (lf 15033983072) (lf 55528357437477) (lf 55528357437477)) (lf 4899528773) (lf 1941613) (lf 3424597))) (node (node (node (lf 1433745) (lf 12214919222) (lf 1433745) (lf 1433745)) (lf 35737416605737) (lf 6107619411) (lf 16712130791)) (node (node (lf 963870386017198214) (lf 123155772080156) (lf 963870386017198214) (lf 963870386017198214)) (lf 1107986675685179542) (lf 105181121531399715726917660) (lf 3260675)) (node (node (lf 35736342749213) (lf 12214460470) (lf 35736342749213) (lf 35736342749213)) (lf 8523358263) (lf 15839568068) (lf 3522861)) (node (node (lf 1035923583082487942) (lf 117661166649416) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 745549) (lf 132507057873125) (lf 3277151)))) (node (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 32438613270563) (lf 17047347326) (lf 32438613270563) (lf 32438613270563)) (lf 6241755205) (lf 69826572574767)) (node (node (lf 14027202705) (lf 15301927012) (lf 14027202705) (lf 14027202705)) (lf 132504104607917) (lf 9076770979996205891734) (lf 8389615675)) (node (node (lf 7969822190145161576584) (lf 125355600674856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184537) (lf 105785658228184424395685918) (lf 3211535)) (node (node (lf 123705863954585) (lf 126456320278586) (lf 123705863954585) (lf 123705863954585)) (lf 1597507) (lf 7584145481) (lf 3408193))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 22541666164741) (lf 22541666164741)) (node (lf 11068532859376786292772) (lf 125359358771296) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 909391) (lf 7584211025)) (node (node (lf 46730922074117) (lf 102264782405656) (lf 46730922074117) (lf 46730922074117)) (lf 92484965266054652776169490) (lf 1117012018962432152) (lf 68727732019293)) (node (node (lf 10478164982626875768844) (lf 117659287601196) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 106115557187757) (lf 1585320401457348640) (lf 3522841)) (node (node (lf 3422855203) (lf 136352327729216) (lf 3422855203) (lf 3422855203)) (lf 112163609419970) (lf 1925227) (lf 3162443))) (node (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 385063) (lf 138554572243056) (lf 385063) (lf 385063)) (lf 132506252353741) (lf 811091)) (node (node (lf 47832447000599) (lf 92369446043676) (lf 47832447000599) (lf 47832447000599)) (lf 103366241173652) (lf 51133398294557) (lf 140204310388959)) (node (node (lf 253979) (lf 123157382692916) (lf 253979) (lf 253979)) (lf 139100905971885) (lf 6913024035) (lf 3309863)) (node (node (lf 55528894341157) (lf 15436636262) (lf 55528894341157) (lf 55528894341157)) (lf 5436416069) (lf 68726792478765) (lf 3359063))) (node (node (node (lf 927837191354318982) (lf 12886007872) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 51132995624981) (lf 17114783959)) (node (node (lf 18143619768329) (lf 136349911810076) (lf 18143619768329) (lf 18143619768329)) (lf 101717107974297) (lf 139103322218701) (lf 3350935)) (node (node (lf 35736342732825) (lf 125356540198966) (lf 35736342732825) (lf 35736342732825)) (lf 3959873567) (lf 1892455) (lf 3375413)) (node (node (lf 22542605918217) (lf 131954818023496) (lf 22542605918217) (lf 22542605918217)) (lf 876635) (lf 130307900350637) (lf 3440993))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 548869) (lf 548869)) (node (lf 2751766537) (lf 1695828) (lf 2751766537) (lf 2751766537)) (lf 1925325) (lf 139104396091597)) (node (node (lf 2214731785) (lf 13422362631) (lf 2214731785) (lf 2214731785)) (lf 91882494582086001678942224) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 1261025489527668744) (lf 100066832859176) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 101717107875993) (lf 1008927827197264028) (lf 3514795)) (node (node (lf 35736342700049) (lf 139650191573046) (lf 35736342700049) (lf 35736342700049)) (lf 11732696719620588290078) (lf 131407143297191) (lf 3522869))) (node (node (node (lf 1105927) (lf 3359091) (lf 1105927) (lf 1105927)) (node (lf 10994736881380318609451) (lf 16107044948) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14027432133) (lf 140203907735787)) (node (node (lf 3422740499) (lf 16643981319) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 123709622509721) (lf 114248139091603012690067514)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 9150418326558640242840) (lf 140202699612375) (lf 3358995)) (node (node (lf 106113677893777) (lf 12885450816) (lf 106113677893777) (lf 106113677893777)) (lf 1614019) (lf 8121098341) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318390292621) (lf 139653010145376) (lf 97318390292621) (lf 97318390292621)) (lf 1712209) (lf 13577312605488510795824)) (node (node (lf 83418980732527781374738436) (lf 10201194520) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1482805) (lf 104576584825608357357961242) (lf 208915598770268)) (node (node (lf 103914654638229) (lf 138550008840236) (lf 103914654638229) (lf 103914654638229)) (lf 139100906021045) (lf 123710025212065) (lf 3490077)) (node (node (lf 87650737709102135901454371) (lf 1597519) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98531217785703672605851654) (lf 7449960491) (lf 3342667))) (node (node (node (lf 385041) (lf 11274616839) (lf 385041) (lf 385041)) (lf 16040452267) (lf 8265082710607389065360) (lf 2023635)) (node (node (lf 84023517546408279781031942) (lf 105563585773596) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396146124410372118) (lf 68725987057741) (lf 140204243271902)) (node (node (lf 14966595743) (lf 138550545711156) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 59930162520133) (lf 3195179)) (node (node (lf 30239724216359) (lf 16912449603) (lf 30239724216359) (lf 30239724216359)) (lf 972891882211819716) (lf 62129722466349) (lf 3539287)))) (node (node (node (node (lf 1589382) (lf 3359083) (lf 1589382) (lf 1589382)) (node (lf 101166882300070) (lf 15302516836) (lf 101166882300070) (lf 101166882300070)) (lf 1925339) (lf 139104127393965)) (node (node (lf 5436088337) (lf 688135) (lf 5436088337) (lf 5436088337)) (lf 106114751783081) (lf 1540282755446358038) (lf 136905708208312)) (node (node (lf 101715631349897) (lf 13087604776) (lf 101715631349897) (lf 101715631349897)) (lf 106115288703129) (lf 1826911) (lf 3227913)) (node (node (lf 87045020344130017658339344) (lf 109963645616186) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 175926222913568) (lf 135255433986214) (lf 3211583))) (node (node (node (lf 581639) (lf 3252619) (lf 581639) (lf 581639)) (node (lf 128654538801323) (lf 123159664394326) (lf 128654538801323) (lf 128654538801323)) (lf 14832738501) (lf 140203773485287)) (node (node (lf 29138736029715) (lf 17046683655) (lf 29138736029715) (lf 29138736029715)) (lf 3691421747) (lf 136904298930377) (lf 16980598971)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 3959775259) (lf 9371950412022486253726) (lf 3227927)) (node (node (lf 123705863905425) (lf 13893107776) (lf 123705863905425) (lf 123705863905425)) (lf 46734412161093) (lf 8120999977) (lf 3211591))) (node (node (node (lf 756688309946753158) (lf 3473789) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 1062952877965025450) (lf 138553766936676) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 62128917192777) (lf 1085498367919390896)) (node (node (lf 12080873621) (lf 123155503644696) (lf 12080873621) (lf 12080873621)) (lf 169328347856916) (lf 14832853147) (lf 1139548160517701820)) (node (node (lf 6936696433977169445004) (lf 105565196386356) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115557138605) (lf 1013431976714764496) (lf 3277089)) (node (node (lf 55528894275619) (lf 14362001475) (lf 55528894275619) (lf 55528894275619)) (lf 8486466157489704943750) (lf 15906726059) (lf 3342673))) (node (node (node (lf 9961593105864873607174) (lf 12080021511) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622125) (lf 5839167571) (lf 1728691)) (node (node (lf 118209782210711) (lf 10469629980) (lf 118209782210711) (lf 118209782210711)) (lf 1107986675685277862) (lf 51132995575837) (lf 3195139)) (node (node (lf 999887088878043286) (lf 12214362166) (lf 999887088878043286) (lf 999887088878043286)) (lf 8523358267) (lf 13134568224772871192612) (lf 3391789)) (node (node (lf 127005338443943) (lf 13422420040) (lf 127005338443943) (lf 127005338443943)) (lf 972891882211819656) (lf 68726792233005) (lf 3244381)))) (node (node (node (node (lf 4630585349) (lf 3211631) (lf 4630585349) (lf 4630585349)) (node (lf 101166882300040) (lf 16643981391) (lf 101166882300040) (lf 101166882300040)) (lf 6241787981) (lf 1957999)) (node (node (lf 11879456905) (lf 15033171975) (lf 11879456905) (lf 11879456905)) (lf 97318390276241) (lf 9076798002144061571270) (lf 8523849851)) (node (node (lf 7969714099905612644488) (lf 11274977320) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280857) (lf 69825498701855) (lf 3244301)) (node (node (lf 106113677910173) (lf 117660227125306) (lf 106113677910173) (lf 106113677910173)) (lf 106115489988768) (lf 6913040457) (lf 3326271))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 59926672416805) (lf 136353804124246) (lf 59926672416805) (lf 59926672416805)) (lf 663631) (lf 9372022478413690945710)) (node (node (lf 29139004497941) (lf 94568200896536) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 1117015867454570696) (lf 16846250171)) (node (node (lf 51129505521677) (lf 11543371820) (lf 51129505521677) (lf 51129505521677)) (lf 1126003273486385306) (lf 53332555735073) (lf 3408153)) (node (node (lf 8264866511433774596240) (lf 125357211287616) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 55531042021381) (lf 7583899689) (lf 3408201))) (node (node (node (lf 24740957888517) (lf 3383707) (lf 24740957888517) (lf 24740957888517)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 101553901283135817486237712) (lf 1007715)) (node (node (lf 47830433718291) (lf 136349643374616) (lf 47830433718291) (lf 47830433718291)) (lf 103366442524850) (lf 53332555817045) (lf 8523735135)) (node (node (lf 8117414157133615890572) (lf 12080242740) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 139101174472877) (lf 1013430876934635680) (lf 3522851)) (node (node (lf 29139809902597) (lf 15301640259) (lf 29139809902597) (lf 29139809902597)) (lf 40136939708425) (lf 68727060930667) (lf 3473749))) (node (node (node (lf 1302663) (lf 12482723847) (lf 1302663) (lf 1302663)) (lf 26941055115281) (lf 5839151123) (lf 16712130775)) (node (node (lf 963870386419851398) (lf 125354795368476) (lf 963870386419851398) (lf 963870386419851398)) (lf 1107986125593821334) (lf 105181121517887267174711324) (lf 3285391)) (node (node (lf 35736342749209) (lf 12214501430) (lf 35736342749209) (lf 35736342749209)) (lf 8523358255) (lf 1876164) (lf 3178801)) (node (node (lf 1035927981531652230) (lf 123158724870216) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 876621) (lf 139104396091627) (lf 3318163)))) (node (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 58826892337187) (lf 14362001492) (lf 58826892337187) (lf 58826892337187)) (lf 7315497029) (lf 69826438324327)) (node (node (lf 7674638256168252833928) (lf 15435874311) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833297) (lf 9076798002144061472918) (lf 8523833451)) (node (node (lf 7969822190145161560200) (lf 126455112319016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614182553) (lf 105785658223678075989245982) (lf 3244303)) (node (node (lf 123708011454623) (lf 131953878499386) (lf 123708011454623) (lf 123708011454623)) (lf 565315) (lf 7584145449) (lf 3440961))) (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421184014633310388236) (lf 126458870415456) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 1712335) (lf 7584210993)) (node (node (lf 46732801155093) (lf 105563317338136) (lf 46732801155093) (lf 46732801155093)) (lf 12282405043) (lf 1117015867454455960) (lf 1711436586065690716)) (node (node (lf 88521223397517) (lf 123156845821996) (lf 88521223397517) (lf 88521223397517)) (lf 106115557187741) (lf 1585320401457250336) (lf 3195163)) (node (node (lf 6644080675) (lf 138551351017536) (lf 6644080675) (lf 6644080675)) (lf 125358017388738) (lf 7449976939) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 10200743943) (lf 95118293082253) (lf 95118293082253)) (node (lf 909359) (lf 139654083887216) (lf 909359) (lf 909359)) (lf 132505178579089) (lf 811059)) (node (node (lf 47832446984211) (lf 94568469331996) (lf 47832446984211) (lf 47832446984211)) (lf 103366442524820) (lf 68725718605853) (lf 1148555360443678942)) (node (node (lf 253975) (lf 125356405981236) (lf 253975) (lf 253975)) (lf 139100905971869) (lf 7181459491) (lf 3408169)) (node (node (lf 55528894275589) (lf 16107044931) (lf 55528894275589) (lf 55528894275589)) (lf 44535120437257) (lf 68727060930661) (lf 3408215))) (node (node (node (lf 1187857) (lf 548871) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 1531274456545771588) (lf 17114783927)) (node (node (lf 18143619751945) (lf 138548935098396) (lf 18143619751945) (lf 18143619751945)) (lf 136901614297269) (lf 123709890863261) (lf 3416479)) (node (node (lf 53328528777241) (lf 126456051843126) (lf 53328528777241) (lf 53328528777241)) (lf 8523309111) (lf 7449927751) (lf 3391797)) (node (node (lf 26940786663433) (lf 136352864600136) (lf 26940786663433) (lf 26940786663433)) (lf 12175328519692063703106) (lf 139104127639725) (lf 3490145))))) (node (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 3288670217) (lf 14362001487) (lf 3288670217) (lf 3288670217)) (lf 1794255) (lf 139104396091565)) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (lf 91882494649641645491159056) (lf 1761367) (lf 3080313)) (node (node (lf 119307280507029) (lf 102265856147496) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297257) (lf 1135030266232520860) (lf 3547567)) (node (node (lf 53328528744465) (lf 105565599039546) (lf 53328528744465) (lf 53328528744465)) (lf 11732696716321784971294) (lf 135255904018630) (lf 3359031))) (node (node (node (lf 73735) (lf 3391859) (lf 73735) (lf 73735)) (node (lf 10994736881380318601250) (lf 16643981396) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 14832771277) (lf 140203907735783)) (node (node (lf 3422773267) (lf 16644104312) (lf 3422773267) (lf 3422773267)) (lf 7084346957107568115856) (lf 136903762043081) (lf 17114833147)) (node (node (lf 10404224882845128286226) (lf 98967589650476) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9150449853405433495704) (lf 140202699579551) (lf 3490067)) (node (node (lf 123705863938193) (lf 13087801408) (lf 123705863938193) (lf 123705863938193)) (lf 1630403) (lf 7584129097) (lf 3195205))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304007577771) (lf 126459138850916) (lf 130304007577771) (lf 130304007577771)) (lf 53331750395977) (lf 132507192107185)) (node (node (lf 99516339658901) (lf 13892780056) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 14967087323) (lf 139105000063196)) (node (node (lf 121506840682645) (lf 139649520484396) (lf 121506840682645) (lf 121506840682645)) (lf 103916399599773) (lf 123709890961617) (lf 3522845)) (node (node (lf 24741763391523) (lf 1695939) (lf 24741763391523) (lf 24741763391523)) (lf 127008023060679) (lf 7181459499) (lf 3178833))) (node (node (node (lf 253959) (lf 11275395112) (lf 253959) (lf 253959)) (lf 16040452263) (lf 8855378520966094717072) (lf 2023603)) (node (node (lf 100615985504407) (lf 10469531676) (lf 100615985504407) (lf 100615985504407)) (lf 101717107957927) (lf 53332555702301) (lf 1148555360443678942)) (node (node (lf 10671579287) (lf 139650057355316) (lf 10671579287) (lf 10671579287)) (lf 4362559543) (lf 59930162520101) (lf 3244331)) (node (node (lf 56628540153895) (lf 16913031292) (lf 56628540153895) (lf 56628540153895)) (lf 7969930299079227113608) (lf 68726792429645) (lf 3359067)))) (node (node (node (node (lf 872488965) (lf 3178861) (lf 872488965) (lf 872488965)) (node (lf 96768366002312) (lf 15435874383) (lf 96768366002312) (lf 96768366002312)) (lf 1053962173398220994) (lf 8855504637150434525356)) (node (node (lf 5436219409) (lf 1106004) (lf 5436219409) (lf 5436219409)) (lf 132503030849705) (lf 1540278906820018198) (lf 136905708208312)) (node (node (lf 119307817394313) (lf 109962437656616) (lf 119307817394313) (lf 119307817394313)) (lf 136902151184565) (lf 53332690034775) (lf 3326217)) (node (node (lf 87046200935750735069642768) (lf 12482895930) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 869298094524989600) (lf 1108016365720617126) (lf 3244351))) (node (node (node (lf 1122439) (lf 3375481) (lf 1122439) (lf 1122439)) (node (lf 128655344124075) (lf 125358687682646) (lf 128655344124075) (lf 128655344124075)) (lf 15906480325) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 17046757502) (lf 46730922074131) (lf 46730922074131)) (lf 3959857203) (lf 123709622395033) (lf 17114816747)) (node (node (lf 119857371906203) (lf 11543273516) (lf 119857371906203) (lf 119857371906203)) (lf 846779546229620890) (lf 1843297) (lf 3277079)) (node (node (lf 123708011454617) (lf 12885590080) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 6778593321) (lf 3227975))) (node (node (node (lf 900803498022609030) (lf 3506557) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486540) (lf 139653278580836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 53331750363153) (lf 1085498367919390896)) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (lf 1387137825643986964) (lf 14967070875) (lf 139104060407996)) (node (node (lf 8117414157133615939732) (lf 12080144436) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115557138589) (lf 1013431976714764448) (lf 3359011)) (node (node (lf 29140078370853) (lf 14362894422) (lf 29140078370853) (lf 29140078370853)) (lf 1646665) (lf 16846282987) (lf 3375445))) (node (node (node (lf 1187975) (lf 12080701492) (lf 1187975) (lf 1187975)) (lf 35737416622121) (lf 6107603027) (lf 137455463973042)) (node (node (lf 819742003801809030) (lf 10469670940) (lf 819742003801809030) (lf 819742003801809030)) (lf 1107986675685277846) (lf 68725718556701) (lf 3227907)) (node (node (lf 1318945) (lf 13087719478) (lf 1318945) (lf 1318945)) (lf 4362526767) (lf 15839568068) (lf 3440941)) (node (node (lf 127005875314855) (lf 13893173320) (lf 127005875314855) (lf 127005875314855)) (lf 972891882211803272) (lf 110016824881924623630630988) (lf 3277149)))) (node (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 16912449615) (lf 1400875) (lf 1400875)) (lf 7315529805) (lf 69826572574827)) (node (node (lf 14026940553) (lf 15033491552) (lf 14026940553) (lf 14026940553)) (lf 132503030833321) (lf 8191327264458147414166) (lf 8389615723)) (node (node (lf 7969822190145161576596) (lf 117659019165736) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3326221)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (lf 106115221553312) (lf 6913040425) (lf 3350935))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 59926672416781) (lf 138552827412566) (lf 59926672416781) (lf 59926672416781)) (lf 647239) (lf 1974385)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (lf 3691405347) (lf 1008925627905540248) (lf 16846119099)) (node (node (lf 10477894764999764770828) (lf 13892943916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 1126002723126591642) (lf 1585320401457348688) (lf 3424537)) (node (node (lf 8265006124671624773776) (lf 126456722931776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 97926681079912863791333380) (lf 8120770601) (lf 3457353))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 401455) (lf 139653412798566) (lf 401455) (lf 401455)) (lf 101553901350691461298487312) (lf 1007699)) (node (node (lf 30238650343447) (lf 138548666662936) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163571348) (lf 68725987057755) (lf 1720444884832075870)) (node (node (lf 270367) (lf 12080283700) (lf 270367) (lf 270367)) (lf 139101174472861) (lf 6913040483) (lf 3178789)) (node (node (lf 55528894308389) (lf 15302418532) (lf 55528894308389) (lf 55528894308389)) (lf 5436416071) (lf 62129722712109) (lf 3490133))) (node (node (node (lf 1433735) (lf 12483354682) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 14698602707) (lf 16712130743)) (node (node (lf 1253401) (lf 126454307012636) (lf 1253401) (lf 1253401)) (lf 106115288719541) (lf 123709890977949) (lf 3293443)) (node (node (lf 53328528793625) (lf 117659958689846) (lf 53328528793625) (lf 53328528793625)) (lf 8523358239) (lf 15839568068) (lf 3244337)) (node (node (lf 1384489) (lf 125357748158536) (lf 1384489) (lf 1384489)) (lf 745539) (lf 132507057873069) (lf 3342687)))) (node (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 15033172052) (lf 58827831877675) (lf 58827831877675)) (lf 5167947789) (lf 110620845065368920025317422)) (node (node (lf 1543675923) (lf 15436144742) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 9076798001593970114710) (lf 8523833435)) (node (node (lf 1269787) (lf 131952670539816) (lf 1269787) (lf 1269787)) (lf 7084382990303170461848) (lf 140202833862875) (lf 3260687)) (node (node (lf 88521223381137) (lf 136351925076026) (lf 88521223381137) (lf 88521223381137)) (lf 581699) (lf 8121016393) (lf 3506497))) (node (node (node (lf 40134926082057) (lf 3195259) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068532859376786292748) (lf 131956428636256) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 1695943) (lf 62129856716849)) (node (node (lf 29139004465157) (lf 10201096216) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 6376104027) (lf 208915598884972)) (node (node (lf 121506840682651) (lf 125355869110316) (lf 121506840682651) (lf 121506840682651)) (lf 139101174472891) (lf 1585320401323032608) (lf 3244315)) (node (node (lf 3422871587) (lf 139650862661696) (lf 3422871587) (lf 3422871587)) (lf 1630279) (lf 7315742819) (lf 3244363))) (node (node (node (lf 112711552966797) (lf 10201653272) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 138555109113976) (lf 11879702695) (lf 11879702695)) (lf 132506252353737) (lf 679987)) (node (node (lf 47832447049751) (lf 98966515908636) (lf 47832447049751) (lf 47832447049751)) (lf 1499191) (lf 53332555767885) (lf 140204511772910)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3424553)) (node (node (lf 88255274378863047984037892) (lf 16107724912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4899512329) (lf 62129722662957) (lf 3424599))) (node (node (node (lf 1140957193) (lf 1597447) (lf 1140957193) (lf 1140957193)) (lf 35737416572945) (lf 1531274456545771540) (lf 16577781975)) (node (node (lf 1261025489527685140) (lf 139648446742556) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 106115288719529) (lf 139103322218653) (lf 3449251)) (node (node (lf 35736342732817) (lf 131953610063926) (lf 35736342732817) (lf 35736342732817)) (lf 8523276335) (lf 61029808365639) (lf 3424565)) (node (node (lf 3288670247) (lf 138551887888456) (lf 3288670247) (lf 3288670247)) (lf 1695949) (lf 139104396091621) (lf 3514795))))) (node (node (node (node (node (lf 548899) (lf 3359079) (lf 548899) (lf 548899)) (node (lf 10920688686960707141640) (lf 15033172047) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1794243) (lf 139104127590605)) (node (node (lf 5435957257) (lf 1105999) (lf 5435957257) (lf 5435957257)) (lf 97318524526761) (lf 47834326425623) (lf 16712122584)) (node (node (lf 88520954929289) (lf 105564391079976) (lf 88520954929289) (lf 88520954929289)) (lf 136901614297241) (lf 1135028616763637916) (lf 3178761)) (node (node (lf 53330676293657) (lf 12482797626) (lf 53330676293657) (lf 53330676293657)) (lf 1581121) (lf 135255904018598) (lf 3408183))) (node (node (node (lf 188423) (lf 3424627) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 16912449620) (lf 102816082665643) (lf 102816082665643)) (lf 15906513101) (lf 132507192058031)) (node (node (lf 82814444134824463330082835) (lf 16912449543) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8855234388183685070992) (lf 119311441666201) (lf 16980599019)) (node (node (lf 10404369013426501148690) (lf 100067101294636) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9150449853405299277976) (lf 8265145767599913156766) (lf 3178773)) (node (node (lf 123708011454621) (lf 109964048269376) (lf 123708011454621) (lf 123708011454621)) (lf 1728707) (lf 7584129065) (lf 3227973))) (node (node (node (lf 110512261177481) (lf 3416479) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125901) (lf 131956697071716) (lf 130303739125901) (lf 130303739125901)) (lf 62128917192781) (lf 132507124990160)) (node (node (lf 10470228117) (lf 10201235480) (lf 10470228117) (lf 10470228117)) (lf 1387137825643986964) (lf 14832853203) (lf 139105000063164)) (node (node (lf 121506572181645) (lf 100067638165556) (lf 121506572181645) (lf 121506572181645)) (lf 139100906021037) (lf 123709890896033) (lf 3178785)) (node (node (lf 29139809902627) (lf 688195) (lf 29139809902627) (lf 29139809902627)) (lf 7896134315035445444742) (lf 109412288176133265261609002) (lf 3244369))) (node (node (node (lf 385031) (lf 11543085063) (lf 385031) (lf 385031)) (lf 1450033) (lf 8855446076609906966672) (lf 2056403)) (node (node (lf 118208171548823) (lf 13087506460) (lf 118208171548823) (lf 118208171548823)) (lf 135801968320663) (lf 68725987057693) (lf 3162371)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (lf 4362559535) (lf 6778560549) (lf 3309867)) (node (node (lf 88859811084653856798556166) (lf 17046683715) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 936859236700815496) (lf 68726792429613) (lf 3490139)))) (node (node (node (node (lf 1409359877) (lf 3195245) (lf 1409359877) (lf 1409359877)) (node (lf 101166412513416) (lf 16107044943) (lf 101166412513416) (lf 101166412513416)) (lf 1679437) (lf 9298240007368015970476)) (node (node (lf 10805715085) (lf 14362001415) (lf 10805715085) (lf 10805715085)) (lf 132504104607919) (lf 1540282755446259734) (lf 16711876792)) (node (node (lf 119309428072601) (lf 11274936360) (lf 119309428072601) (lf 119309428072601)) (lf 101716973658265) (lf 69825498701915) (lf 3178765)) (node (node (lf 87046201075363972919820304) (lf 13893058618) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115490054320) (lf 7584145509) (lf 3277119))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 29139004465171) (lf 85772107743256) (lf 29139004465171) (lf 29139004465171)) (lf 3557187619) (lf 136904298930329) (lf 17114816731)) (node (node (lf 119859250970779) (lf 13087637548) (lf 119859250970779) (lf 119859250970779)) (lf 1126003273486450858) (lf 53332690051105) (lf 3326231)) (node (node (lf 123708011454609) (lf 117660629778496) (lf 123708011454609) (lf 123708011454609)) (lf 46734143692805) (lf 8121098313) (lf 3260743))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (node (lf 1062952877763674252) (lf 131956831289446) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 62128917192721) (lf 132507124760752)) (node (node (lf 17044108140563) (lf 126454038577176) (lf 17044108140563) (lf 17044108140563)) (lf 1387137825643986964) (lf 14698569883) (lf 2089087)) (node (node (lf 8117414157133615939724) (lf 13087703092) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139101174472885) (lf 1013431976714698912) (lf 3457315)) (node (node (lf 24741763391493) (lf 15033172035) (lf 24741763391493) (lf 24741763391493)) (lf 44535120453701) (lf 16040943787) (lf 3391829))) (node (node (node (lf 1302673) (lf 12214255623) (lf 1302673) (lf 1302673)) (lf 62126769446959) (lf 5704933395) (lf 17114800375)) (node (node (lf 963857191877664902) (lf 117658213859356) (lf 963857191877664902) (lf 963857191877664902)) (lf 9076626847213796245654) (lf 68725718491165) (lf 3252619)) (node (node (lf 18144022470681) (lf 109963377180726) (lf 18144022470681) (lf 18144022470681)) (lf 4362526751) (lf 1933541) (lf 3457325)) (node (node (lf 819750800968704134) (lf 13422461000) (lf 819750800968704134) (lf 819750800968704134)) (lf 630851) (lf 110016382146554406048989228) (lf 3211615)))) (node (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 17046683727) (lf 32438747504683) (lf 32438747504683)) (lf 5436448781) (lf 69826572574823)) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (lf 106114751766673) (lf 9076798002144061571222) (lf 8389615707)) (node (node (lf 7969822186296669536392) (lf 123156577386536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184553) (lf 105785658228184424664121374) (lf 3162383)) (node (node (lf 106113677910169) (lf 125356808634426) (lf 106113677910169) (lf 106113677910169)) (lf 869298094524989600) (lf 8121098343) (lf 3375425))) (node (node (node (lf 13745036271621) (lf 3506553) (lf 13745036271621) (lf 13745036271621)) (node (lf 11068262641749675245580) (lf 139652339056726) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 778319) (lf 7584211053)) (node (node (lf 29138736029701) (lf 100065759117336) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 1117015867454570648) (lf 2072701)) (node (node (lf 10478164982626875818004) (lf 11543412780) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 106115557187765) (lf 12986944728738600452128) (lf 3490073)) (node (node (lf 2617548835) (lf 131954281152576) (lf 2617548835) (lf 2617548835)) (lf 125907840344261) (lf 13282160192310947151912) (lf 3490121))) (node (node (node (lf 9887797112474236461060) (lf 3441023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 385067) (lf 136355548954736) (lf 385067) (lf 385067)) (lf 123709085556937) (lf 1007667)) (node (node (lf 47830836387863) (lf 139648178307096) (lf 47830836387863) (lf 47830836387863)) (lf 101167217918100) (lf 68725718605909) (lf 140204578824415)) (node (node (lf 2080595991) (lf 117659824472116) (lf 2080595991) (lf 2080595991)) (lf 103915996946589) (lf 7181492323) (lf 3309861)) (node (node (lf 29140078338053) (lf 15435874371) (lf 29140078338053) (lf 29140078338053)) (lf 4899528713) (lf 68726792478821) (lf 3539285))) (node (node (node (lf 1433759) (lf 12885426183) (lf 1433759) (lf 1433759)) (lf 35737416605713) (lf 119861130453186) (lf 17114783975)) (node (node (lf 18143619768341) (lf 131951865233436) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974313) (lf 139103053766813) (lf 3326211)) (node (node (lf 53330676293663) (lf 123157516910646) (lf 53330676293663) (lf 53330676293663)) (lf 3959873583) (lf 15839568068) (lf 3309875)) (node (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (lf 876611) (lf 139104127639781) (lf 3408225)))) (node (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 58827831861283) (lf 15301640276) (lf 58827831861283) (lf 58827831861283)) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 5570207763) (lf 16107044871) (lf 5570207763) (lf 5570207763)) (lf 132504104607913) (lf 123709622509769) (lf 8255266875)) (node (node (lf 32437673631771) (lf 136350717116456) (lf 32437673631771) (lf 32437673631771)) (lf 9150449853405433594024) (lf 140202833862871) (lf 3293455)) (node (node (lf 106113677893785) (lf 138550948364346) (lf 106113677893785) (lf 106113677893785)) (lf 680003) (lf 8121016361) (lf 3522881))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 136354475212896) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1827023) (lf 62129722499121)) (node (node (lf 46732801187861) (lf 13087473688) (lf 46732801187861) (lf 46732801187861)) (lf 12550856883) (lf 8255168603) (lf 208915598884956)) (node (node (lf 121506572230805) (lf 126455380754476) (lf 121506572230805) (lf 121506572230805)) (lf 103916399665325) (lf 123710025212121) (lf 3277083)) (node (node (lf 6644097059) (lf 13422362691) (lf 6644097059) (lf 6644097059)) (lf 56630687899719) (lf 7315742763) (lf 3260747))) (node (node (node (lf 112161729937549) (lf 10469212167) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 132505178546321) (lf 1666398938913718322)) (node (node (lf 84022336846697872777953286) (lf 100066027552796) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405335) (lf 68725987057749) (lf 140204511772894)) (node (node (lf 778271) (lf 131953475846196) (lf 778271) (lf 778271)) (lf 7084401006900703232156) (lf 1876069) (lf 3457321)) (node (node (lf 1368103) (lf 16643981379) (lf 1368103) (lf 1368103)) (lf 5436416009) (lf 68727060930637) (lf 3473751))) (node (node (node (lf 2214731789) (lf 1105987) (lf 2214731789) (lf 2214731789)) (lf 62126769446953) (lf 1531270608053633044) (lf 16577781943)) (node (node (lf 1261021641035644936) (lf 94569274638376) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288719513) (lf 139103053652125) (lf 3457285)) (node (node (lf 53328528777233) (lf 136351656640566) (lf 53328528777233) (lf 53328528777233)) (lf 8523276319) (lf 61029808136231) (lf 3473717)) (node (node (lf 26940786647049) (lf 139651399532616) (lf 26940786647049) (lf 26940786647049)) (lf 1679555) (lf 132507057823949) (lf 3539297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x298e2d18591149d 0x298c5228597148d 0x29960f6821094c7 0x16ac4fb81ed1219) (w 0x69c1c94a678b22 0x65403c4a6986a2 0x1abc2064a6b834a 0xd2c16946ad8d5a)) (q (w 0x1c5c41d877294db 0x1dea537c06b0506 0x29ce4178a71908e 0x1bde00486f90ded) (w 0x1df253ac6990d79 0x17442b74a778dfa 0x29ee205850694f3 0xb5a53ec34f0d8d))) (q (q (w 0x20ac3de4a7f861e 0x2a0600483fb0dda 0x15ba541c0a905b1 0x211c3e74a858bfa) (w 0x1e7e382879e950f 0x1272544c2ab0595 0x20844024a8b88ea 0x1bb2547c77f151b)) (q (w 0x1c62376c0090dde 0x2403586eb107e 0x2a4617d86888ddf 0x20c4549c8330f35) (w 0x2a5e17c82d6952b 0x2a6644289c10015 0x201a54dc8530f09 0xc44344480790a6)))) (q (q (q (w 0x2a7e0218212953b 0x2112550c309071d 0x2a963cc8aa3908e 0x1f52553c2ad0595) (w 0x29dc4244aa98e06 0xab436082cb1557 0x2abe0ea82c8955b 0x15ba558c66f0d11)) (q (w 0xc343444ab38c02 0x2ade18b8688956b 0x2ae60cd81af00f1 0x26a55dc1d90591) (w 0x7341644abd80b6 0x1ac37c8720957f 0x1c8618782da8df3 0xb62560c05b04a1))) (q (q (w 0x20ec3834ac38682 0x2b1603580410e2e 0x1e2563c8230cbd 0x13b435f4ac98356) (w 0x2b3655487809597 0x1afc41188531085 0x211c39948238cbe 0x3fc568c77b159f)) (q (w 0x2b56382878295a7 0x2b5e27d84f50819 0x215e42b88330fb9 0xe2a56cc1ed0b15) (w 0x144429c4adb82f2 0x2b7e419883095bb 0xbb2570c6ab0cd9 0xaec1694ae38576))))) (q (q (q (q (w 0x2146429885095cb 0x2b9e27081810a71 0x1a323c4c7050f11 0xd0c1694ae98cea) (w 0x1612576c2bb15d7 0x1e641c54aef8b92 0x211442387f695e3 0x1ff43fd4af38a72)) (q (w 0x2bd6552838a8ff7 0x1b1a57bc6710d11 0x19c43434af98d4a 0xaec17d82d695f7) (w 0x1c6441f87ba95fb 0x1cc257fc06b07f6 0x2ba2580c78510a6 0xc241074b0385f6))) (q (q (w 0x12c42538a32960b 0xc4c187891e960f 0x2c1e5838a989613 0x241a585c66f1539) (w 0x120a586c30b061e 0x462587c6fd0fa2 0x2a588c4ad035a 0x1e2589c98910ea)) (q (w 0xfaa501c88d1406 0x12c43474b1588ba 0x2c6615e82d2962f 0x2c6e18783151295) (w 0x242c58ec8650015 0x2c7e304856e9217 0x15d2590ca87105d 0xa4410443b7876e)))) (q (q (q (w 0x20fc3b14b23862a 0x2c9653887988ec7 0x2502593c6090d8d 0x26da594c92b053e) (w 0x2ca65948291052a 0x2cae14883090411 0x2a596c3190d1d 0x2a4f0c8a513c2)) (q (w 0xa7c597c8a113ba 0x1dae423876a9663 0x120a39dc83f0e75 0xf142c54b3389c2) (w 0x21e44d2800a966b 0x2ce627686c0966f 0x194259dc4ed0d85 0x2cf6300829908ba))) (q (q (w 0x1fe259fc46b08fd 0x2d0629e86fd8dfa 0xfac1f484230775 0x2d0e30286c68847) (w 0x1a125a2c3a30ae5 0x211c4014b479642 0x21a4497800a9007 0x2d2e14580789693)) (q (w 0x2d36120876b1039 0x1d123b7c8210edd 0x21e400547458e0a 0x2d46018820e969f) (w 0xbc25a9c7fd1099 0x7a4178c2e90cca 0x2d5e381883696ab 0x2d661d183a507d1)))))) (q (q (q (q (q (w 0x19ec36e4b5b8016 0x6b4257811896bb 0x2d8615582cc96bf 0x2d8e42e88bf0015) (w 0xbb45b2c6610661 0x19c433983ca96cf 0x2dae32a86be96d3 0x2a5b6c6990d7d)) (q (w 0x179c35e4b45968a 0x2a541c54b6f8d26 0x253e4a7800a96e3 0x1eba5b9c6b10669) (w 0x1b7a3d7c72d102e 0x1a943624b758cee 0x2de631286dc96ef 0x1bec5784b7b8cee))) (q (q (w 0x2df61688af18ef6 0x1b125bfc1ed041d 0x84a5c0c42d0856 0x18143664b83852a) (w 0x2e1e2fe8576970b 0x1d025c4c66f0d0d 0x18242b64741908e 0x2e3656682ce9717)) (q (w 0x2a5c7c28d0421 0x2b3423f488d911a 0x2e4e0f480789723 0x1b225cac8610015) (w 0x12b42a94b9789fa 0x2e6627e81a108ba 0x2e524a7c86d129d 0x20bc3424b9591ce)))) (q (q (q (w 0x2e6e3bd86fb8df6 0x1032446c9c91119 0x2e7635389c98d52 0x2a473c8e70015) (w 0x6844e8c89513a2 0x9042df8224973f 0xc6c58b4ba1846e 0xba60f482e89747)) (q (w 0x2d825d2c3490d91 0x4a45b34ba79736 0x6840894b67857e 0x2eae4b6800a9753) (w 0x1b7a5d6c667092d 0x26da5d7c51f0cf2 0x2a5d8c9b30bfa 0x2b545b049c5938a))) (q (q (w 0xab41674bb38fae 0x2dc65b88684976b 0x1b7a381c7030e85 0xcfc19847438a42) (w 0x2ee63dd83fa976f 0xbb25ddc0c705b1 0x17442b64bbd8d02 0x2f062e88240977f)) (q (w 0xcc25e1c227065d 0x2f0c03c8bc58252 0x2f2632b86be978f 0x1f425d4c4ad1751) (w 0x2f2e42487d19066 0x2f36132825f0421 0x2f3e314828d0c9d 0xb2c5e8c65d08fd))))) (q (q (q (q (w 0x11ac2454bd38176 0x59c266852897ab 0x2f661d1857497af 0x1b242f986031391) (w 0x98c19749c98d9a 0x2f762e4863117b7 0x1af25efc8331091 0x1a4c35e4be19556)) (q (w 0x2f9641f86ea97c7 0xfea5f3c2ad0591 0x1e8a374c6e90f72 0x1ee61da87b91076) (w 0x2fa604b825f00f1 0xa8e151828f00f1 0x84a5f5c6a516f1 0x2fbe18a8bed8092))) (q (q (w 0x161a5f8c3c50b09 0xa3403c4bf383da 0xa8c29086e297eb 0x2fde31286770c9e) (w 0x132c33d80f102d5 0x14740cd854f0dbe 0x1b6c28f83c681e3 0x189433b86ad0b0a)) (q (w 0x2fe61a786c882d7 0x30c373883b0e4d 0x205c3c740c38012 0x1ac1c287278e3a) (w 0x59c31786e097f7 0x19dc19783310452 0x2c625fec6b10cca 0xc541ca4b19866e)))) (q (q (q (w 0x30060d4829d17ff 0xb42601c8530fb1 0x10ac5ce4c058176 0x1af24e4c9c90d8e) (w 0xa41714b9d8ca6 0x29cc1654c07804e 0x2cd633e8b3494e7 0x2afa564c1991591)) (q (w 0x8a41274c09855a 0x12a457d4c0b868e 0x2a4e5498734981b 0x1cda300c6010ae1) (w 0x3f441b8c0f8ffa 0x27a4456800a9823 0x305602e82509827 0x1bce1fd86f30f7d))) (q (q (w 0x8223dfc29f0ca1 0x1a946094107820e 0x29ce5398684982f 0xbb260cc0bb08fd) (w 0x30760748c1b8606 0x1a2a60fc3530d99 0x308e1838c21895e 0x1a1a612c03d0205)) (q (w 0x5ec6124c278956 0x30ae07482ec9853 0x2cfa616c3ad0905 0x12943434c2f875a) (w 0x30ce25886869863 0x2fc61ac4e11859 0x30e60c380fc986f 0x3f261dc30505d9))))))) (q (q (q (q (q (q (w 0x12c43464c3d8a5e 0x31060748498987f 0xfea621cacf0f9d 0x112c29e47bd8f7a) (w 0x311e18482d2988b 0x1a223aec8330eb9 0x7b41754c498cc2 0x1f1441d87169897)) (q (w 0x1d7a626c45300d6 0x17412747018e02 0x1d7e0b3812e849f 0xb1c627cad10205) (w 0x1aa163c2ad03aa 0x1c1439c47198e32 0x1cd641987348e0b 0x1cda39cc5db0d79))) (q (q (w 0x5ec29e4c5196a6 0xa5c144807898a7 0x315e5e5847c98ab 0x142c24e4c598d82) (w 0x317632e847c98b7 0x1dec3e78c5f859a 0x31861d48bbe8ef7 0x21142418c638d76)) (q (w 0x7545b04c658f9e 0x35406886ee98cf 0x31ae15582c898d3 0x3194636c65508f9) (w 0x12ac3474c658f9e 0x31c626f847c98df 0x31ce258804907d1 0x40a63ac34105a5)))) (q (q (q (w 0xd3416d4c778176 0x2d065a0883098f3 0x1afa63dc66b05b1 0x21125e5cc711796) (w 0xaac17148458df6 0x31fe18b868e98fb 0x32060818ad10595 0xe2a641c22b0669)) (q (w 0x2b8a642c1011526 0x77c1794c8785f6 0x40c567877a9913 0x11f2567c0bb09be) (w 0xcfc16c4c8b9886 0x2ec6404c8d857a 0x1cdc5ab8684991f 0x1f0e3e183fa8e6f))) (q (q (w 0x1afa5abc30905b5 0x324e34c8c9189ce 0x1f3c05f8c5d14e5 0x3256342882f108e) (w 0x11f264bc6710d19 0x326e1658c99959a 0x1a2264ec291071d 0x11d42944c9f8cea)) (q (w 0x2d5223ac4990936 0x1bf43ee4b5585fa 0x5ec24586fd8a72 0x18942c247dd81b2) (w 0x2c8423d4ca18cee 0x1c2e415870a9947 0x462652c0d901fd 0x2fc0c540f381e6))))) (q (q (q (q (w 0x20ac3d34ca78176 0x20ec37380088f4f 0x16c0ce81528dcf 0x32ae42486ba9953) (w 0x1436238850d0911 0x8aa656cbc914e5 0xea41f64caf8b9e 0x32ce4228bc89963)) (q (w 0x32d63be8bdf0d7d 0x32b265bccb314e5 0x2ec3be88331092 0x2d1c23e4cad89a2) (w 0x2ec65682cb0cba 0x21d403c4b4789a2 0x1ab431286da995b 0x124c01783a50792))) (q (q (w 0x117422c8545092e 0x15b265cc6790876 0x19745394cbb8752 0x32fe42286be997b) (w 0x32d41654cc18d26 0x142420085049987 0x1e431486488a0b 0x32cc5cd8abe8a13)) (q (w 0x32cc5cd82c8998b 0x27364e6800a9967 0x10bc307840b0a01 0xffc20385008c1f) (w 0x179c2f08a46998f 0x332e235848c9993 0x3324666c8450d85 0x1afc32a847a999f)))) (q (q (q (w 0x211c42487cf19a3 0x334e418882f1066 0x2d4e3ea8b530d85 0x335615f833b0661) (w 0x15dc1d48cd30d09 0x8bc30784d1199e 0x1784666460f8d6e 0x32ca66bc8d1199f)) (q (w 0x33664d98cb383b2 0x336e18a829f0729 0x212436185e71232 0x67c34288311066) (w 0x134466286b70a0a 0x337465988cc99bb 0x183c2688b4719b2 0x1ab426286e09967))) (q (q (w 0x142431485ff0a02 0x2174462829f00f2 0x68c0c9819f1162 0x2db2284ccc70a0a) (w 0xcec45c8cd9908a 0x3376458829f0726 0x337e220843b0c9d 0x142466e8cdb1639)) (q (w 0x331c2688cc50a0a 0x183c6598b4f0d6e 0x14265a386b7198e 0x2aec4d985f10add) (w 0x13ec27a840d0556 0x26d2307c9ab134a 0x11744d3816b0b3a 0x26ac4d285f10c8e)))))) (q (q (q (q (q (w 0x15aa58ec62310f2 0x117402484ad1962 0x16a436089a70ca6 0x2c744d981d90bce) (w 0x2d3e28f8550963b 0x208442488051639 0x183c3be877f1066 0x134427d84f5081a)) (q (w 0x22ec4d589a50a12 0x100c53d460f968e 0x2b242518b4e8807 0x11f42358bcf135e) (w 0x26ba402c8791356 0x131c23e8cb908d6 0x201422c85410a0e 0xb2c3c087fd0faa))) (q (q (w 0xaac30788e3017e 0x134435b88bb12d2 0x233a307c509168e 0x1ab437086250b3a) (w 0x15045ff88bf1182 0x10ec22e854708b2 0x3c42064805853e 0x1b7c33c8651085e)) (q (w 0x13ec1b140f1853e 0x3c453dc6b10d5a 0x188c55c80790726 0x1b82078c29f0c52) (w 0x3c4370c6e30cc2 0x14845e7807881e3 0x188c20640f181e2 0x1314328864f085e)))) (q (q (q (w 0xd8a371c8c5117e 0x13d426586651906 0x10bc356840d0dbe 0xe4c37086230ca2) (w 0xb0c0788071035e 0x217445f829f045e 0xa7c35b86e3118a 0x6b45ff40f1900a)) (q (w 0x183c14f80f10dc7 0x26da078c509168e 0xb408c460f999e 0x148403c8805805e) (w 0x18ba564c551087e 0xd8c20186b116ea 0x16bc4e044038dc2 0x1b84315840d13ba))) (q (q (w 0x2c76601882c9383 0x333c4fc859d149d 0x100c27d84f51382 0x134435b82c30722) (w 0x333c50849c1845e 0x2b24256853f1382 0xc54371829d0516 0x1424268860f035a)) (q (w 0x2d1c2688cd701e2 0x39c03c46e381e2 0xa2c0248b11005e 0x151c21d8bff08ca) (w 0x27066008315084a 0xe4408d81490805 0x2ffc232828b0092 0x100e18a84250876))))) (q (q (q (q (w 0x100c037804301e5 0x183c18a8805062a 0x8bc26886b70586 0x15042a285471382) (w 0x1b8c66b84d10c1e 0x3c42848b4709a2 0xbac0f6862e81e3 0x1b7c22086690b9a)) (q (w 0x2b22079c67b0dc2 0xa2c07985410a7e 0x6b46008395053e 0x2d2a079c303166e) (w 0x14841ca829d853a 0x2ae41c844038a86 0xbac27d81e906c6 0x1b7c33486b10d5a))) (q (q (w 0x217446282fd0806 0x19ec07988bf1176 0x8bc35b82c301e2 0x233a078c509168e) (w 0x29ec36e86250b3e 0x333c46882a30726 0x1adc16185430a42 0x217445f822f09a2)) (q (w 0x15b446640f3918a 0x20cc42486c10bce 0x10ac2178c090efa 0x1a4435886ad1172) (w 0x22c446280f30dbe 0x2d1c26888bf1176 0x3ce33d80f10a12 0x24c08d81490195)))) (q (q (q (w 0x150429f825f1592 0xe5433d86df0dba 0x52617f81ad0722 0x22041518ccf13b9) (w 0x134435b82c314f6 0x10fc370425f845e 0x39412f83638882 0xe440a4866905da)) (q (w 0xb0c0d682ff072a 0x15b44d941498cf6 0x20cc42486c10bce 0x10ac2178c090efa) (w 0x1a4435886ad130a 0x241c4d589a509a2 0x167c4da425f81e2 0x134436e860f0c4a))) (q (q (w 0x52412f89070cf6 0x3ce28480f101e6 0x167c32386251369 0x100e42486be8293) (w 0x10bc2f884c50819 0x19dc31281490db6 0x26cc4d389b508ba 0x26dc2d585b50b3e)) (q (w 0x26ac483825f0b62 0x5260788509134a 0xa8c016803307d5 0x6b425685510a42) (w 0x21942da888484bf 0xa8c29086e08a8b 0x193c12f85450a8f 0x16d425689ec8b9b)))))))) (q (q (q (q (q (q (q (w 0x173421f89110aa2 0x150437045cd835a 0x167c4fb45cd8b9a 0x167448d45f1921a) (w 0xe941f1460f8b6a 0x10bc20686e38746 0x97c2a88651098a 0x183c2f8845d095a)) (q (w 0x173422086230c4a 0x11745fb425f835a 0x16d42cf88c1119e 0x1736458885d118a) (w 0x17322f8c60f0be1 0xaac55f425f84be 0x2fdc22c816a8b9b 0x328401883a5087a))) (q (q (w 0x5ae31286770b0e 0x183e0ec81cd1231 0x5245a380f104bd 0x16c44be425f8a12) (w 0xea41f1477d9206 0x28c4244847b077a 0x20162a8850b0a3e 0x1b7c33b859f149d)) (q (w 0x134425688050a82 0x1f543bc88530fb2 0xaac55f87810ffa 0x109435686de934b) (w 0x26ae33c851f0aa2 0x201421286ad1349 0x12b44d58a3108d6 0x27740d685b513f2)))) (q (q (q (w 0x1f542d888d11422 0x1e0442987fd0fb2 0xaac2688abf0ef2 0x1ab4667891c8d5b) (w 0x3cc0a4825f0efa 0x2d1c268850901e2 0x3ce33e8bf081e3 0xf8a0a4c6130b09)) (q (w 0x28e212fc42b084a 0x6b428245098ae2 0x17242064571833e 0x1ab63278651085e) (w 0xbaa3bec6931969 0x3945c947d583d2 0x2a3ecc2ed05d6 0x331c005480593b2))) (q (q (w 0x26ae4388baa934b 0x11f24e0c4d11981 0xea42b949d988d6 0x330460949ed8906) (w 0x1a12078c0f109a2 0x2b262358a7b9946 0x147c24f8bad0dbd 0xa241c94b118cf2)) (q (w 0xc541cb4b4780f2 0x2d3e31486e09697 0x193255cc5431572 0x337a5bac6230bea) (w 0x2fc64d4b938532 0x24d449786ac9757 0x13d456b86230a8e 0x117449a8869125e))))) (q (q (q (q (w 0x2b5c64a88de8a8f 0x2dd45c984d112da 0x21724b6c45d0532 0xbc01688611752) (w 0x262456b88e0975b 0x2f3e19c83929313 0x2ec5d68ab91312 0xa645ba80a9017e)) (q (w 0x21245b68a7308ba 0x134434288311066 0x25b65c9896d0556 0x25b42a38c9511b5) (w 0x27044a2454789a2 0x101c00545478a8e 0x1b8c1dd83ec880f 0xf2c2c1820c92db))) (q (q (w 0x160e32783a50066 0x22ba1ddc3a30775 0xf9a55cc0bf0176 0x25b424f83bb0b06) (w 0x2cf422e8651085e 0x32da2c1c2991726 0x2b5c457496d89a2 0x25b405f80bb117e)) (q (w 0x19442fa85830092 0x160e5c9829908ba 0x13142fac6e30d59 0x1adc2b884ad0aa2) (w 0xe52356c29908ba 0x2ae465b46e38532 0xb0c19186e3034e 0x160c35684d10d06)))) (q (q (q (w 0x2af22a3c5471726 0x14444c9458388be 0x1402356c9951342 0xcc21fec3fd080a) (w 0x2692202c4c90996 0xd441c946e38d6e 0x15c455cc29912db 0x2af635b85470a0a)) (q (w 0x1b8a59ecbdf16d9 0x10c402f4b7590d2 0x2af45ba405f8296 0xb43714abd8a8e) (w 0x2e4e0ea893c96eb 0x1aea106c0310419 0x19541288bdf8ba2 0x1344054814708fa))) (q (q (w 0x1f3c41888331092 0xcb20a3c82f108e 0x1b8a196c3330cd2 0xe3a199c299041a) (w 0xa641a883330646 0x1adc28286830586 0x24f2199c547157a 0x1aec2e885690aee)) (q (w 0x11f424186550752 0x20cc42388490f9e 0x2ec418882f174e 0x2fc649388b30d0a) (w 0x11c5fbc3230719 0x2dd41994bff8346 0x13442a38abd17e2 0x51e0a386848667)))))) (q (q (q (q (q (w 0x109428084cb0296 0x11402d809b8136 0x14141a88571052e 0x109423344cb8d6e) (w 0x119e40b871c884b 0xe0c2a3c72700d5 0x1c761d483e68707 0x44c25388911592)) (q (w 0xbc0168033028e 0xd442b884d10dc6 0xff426584250a0a 0x3c459b83330d6e) (w 0x1c9e2d888648997 0xa443718abd9142 0x2cdc07883330996 0x3c4434800a8997))) (q (q (w 0x44a5bac6b7198e 0x132c5ba4bf1806a 0x16c5ff809a8997 0x1a0c16181a3052e) (w 0x16e35b850506a2 0x1b8c04dc02d0419 0x1a0c161838d0646 0x83635b850506a2)) (q (w 0x8341488abd0015 0x2af2106c6b7198e 0x1e204dc6e30136 0x26c1488289157a) (w 0x141402d820d0326 0xfea02dc6b707fa 0x174c04dc5df0f72 0x11b400f86bb0ad2)))) (q (q (q (w 0x1f3c23e84830caa 0x2e9c41988471092 0x1a1405d8831105e 0x24cc49389411166) (w 0x1344265805b125a 0x3c459b8333079a 0x19f41e2849a80b7 0x132e34986be841b)) (q (w 0x125624a86630935 0x2b5c09f82290659 0x16c4491449b975a 0x1adc2b883928cc7) (w 0x20c459e88e08f73 0xce455ec685192a 0x2cf62688a690f72 0x1aec2ed8bd913a9))) (q (q (w 0x27741968693048a 0x1e4005812913d2 0x1a1441888331092 0x4c4440849a848b) (w 0x1ac45fe87428937 0x126c03c82450e87 0xa5c1a880f509a2 0x9161998b3d0512)) (q (w 0x2442201c6930805 0x241224dca110b62 0x2db44cd89118b62 0x1a1441888331092) (w 0xa4424d824509a2 0x198a122c333167a 0x218403c87431982 0xa5c1448c9511ee))))) (q (q (q (q (w 0xccc59e82910936 0x198e19c824509a2 0x2af2508c0bf1985 0x2d2426882450cc6) (w 0x92c32a8bde848b 0x32da125c22908fa 0x3240a546638176 0x1e4094832d0486)) (q (w 0xa5c1448351034e 0xd440d38390967b 0x29a4148832316eb 0x23ca5d3c6830586) (w 0x1aec2e885db0aee 0x11f424186550752 0x211c05d88490f9e 0x20bc45788f71066))) (q (q (w 0x2f7e3428c951062 0x26a5d3c4d1174e 0x11b400f86bb0bb6 0x1dec23e84830caa) (w 0x211c2dc88490f9e 0x20c44178ad71066 0x22cc05d868517be 0x24cc49789351282)) (q (w 0x16c1228ba7125a 0x13441e68b370666 0x21e44d2405b81e2 0x20ec3a3409b8d6e) (w 0x1ac0c582458e2e 0xcce32a8c628317 0x131420286650939 0x10bc60a44c7898e)))) (q (q (q (w 0x12cc26387478a02 0xbc01680330226 0xd4434181470dc6 0x16c35b85710a0a) (w 0x19e429441478136 0x224424a8499098a 0x2ec638846908d6 0xcc039889510ba)) (q (w 0x51c25d86e3005e 0x1f3c35b83fd0d06 0x16c342882f108e 0x131e33e858c828f) (w 0x24be448850b0929 0x51c14885450015 0x16c04d86b7198e 0x14141a88b4a828f))) (q (q (w 0x122249ac6b70ae2 0x1aa4d2c535079e 0x16d44824245848a 0x21245b6898b126a) (w 0x134434288311066 0x24d602d809b028e 0x11f4199c3330905 0x1f3c49a88b90176)) (q (w 0x16a44cb882f108e 0x20cc4248b6d1316 0x134402d86851062 0x16bc4cd4935828e) (w 0x262c49a8ba78532 0x20cc4248b6d028e 0x16c26886851062 0x1ee449541478136))))))) (q (q (q (q (q (q (w 0x16bc594493581e2 0x199465786dc97bf 0xa8c094832d0662 0x2ff6358833b051e) (w 0x24d45ef85b511fd 0x2db4494833b1262 0x1a1441888331092 0x1414078892b09a2)) (q (w 0xccc63845058d6e 0x1f3c28288b30176 0x20cc423893d1092 0x1a14418882f0b52) (w 0x13440a3893b1262 0xe4a0a3c05b01e2 0x1adc2b883338532 0x17e452645058672))) (q (q (w 0x11ec4f483ad15ae 0x174435d86550d26 0x15dc4ea45f989a2 0x27a434986bb0bb6) (w 0x1ee619c87b8926b 0x2c1d1893513b9 0x28622fcc4d10bf2 0x212426885f91982)) (q (w 0x211c3e788311066 0x17e62828685105e 0xd8c19c8743168d 0x1ee414482970bf2) (w 0xd8e28286b70ae2 0x71c237846d1501 0x1f3c3bd847d03a6 0x134464a88e68a0b)))) (q (q (q (w 0x14fc36f436386c6 0xcbc09f86650226 0x1acc66088ad065a 0xb44308ad70452) (w 0xd8c01788811112 0x325435b85710672 0x29a455e436389a2 0xd8c5d384d106c6)) (q (w 0x21245b68b37028e 0x134434288311066 0x2f621b1c05b1532 0xeb435d89d50ba2) (w 0x2ec23e84830caa 0x2124268800b117e 0x211c3e788311066 0x92a2b8c685105e))) (q (q (w 0x220442e8ad70176 0x21241a884d10ae2 0x211c3e788311066 0x1412125c685105e) (w 0x2ec2dc84830756 0x221c43f885d15ae 0xa4459e88651102 0x1f3c26882c30496)) (q (w 0x1e14603882f108e 0xaac342882d10a6 0x1aec5df8a0a8497 0x120c32a83a9075a) (w 0x92c46280bb08fa 0x20cc42388490f9e 0x13443428831105e 0x31944cb424b9532))))) (q (q (q (q (w 0x22e405d8483075a 0x211c42487cf16da 0x1a14418882f1066 0x198c460450589a2) (w 0x92e268824b0a0a 0xeb435d8bbf11e5 0x11f424186550752 0x211c05d88490f9e)) (q (w 0x20bc45788e91066 0x92c3428c951062 0xd8c02d8147166e 0xe4a125c9ab09a2) (w 0x24fa1b1c33b17fa 0x25144a0816b0b3a 0x24ac4988cc10b5e 0x134402d81470496))) (q (q (w 0x1245c1405b81e2 0x5ae03d8afe828f 0x1d1a125c6fb0ef5 0x1adc1a882bf080a) (w 0x92c0ea8a468a0b 0x4a40a580a90aea 0xa5c48e80790326 0x141414c82910512)) (q (w 0x10bc21583fd09a2 0xafc20285010862 0x30520a5c6b706a2 0x10bc0a588a10532) (w 0x1adc15f84050a02 0x336443a414b86a2 0x13440a5800b0497 0x26c35b8cc700b6)))) (q (q (q (w 0xff62d888b08297 0x198466a813d0725 0xc401782bf05e6 0x16c26886e30496) (w 0x1b8a125c09b06a2 0x52c12582910e4e 0x8a4197409b8136 0x2fca0a5c2bf0d66)) (q (w 0x52c56b424b8cfe 0x10c64ee899b0297 0x2a9c05d83fd11a1 0x2db442787a10f06) (w 0x14164c78cac87fb 0x10c41618b3d1221 0xa641488b7505fe 0x21d2218c35114d2))) (q (q (w 0xd4421888810296 0x29a414c82910936 0x10c617f83908297 0x52c26883fd034e) (w 0xd4453482990522 0x16e02d809b166e 0x1b9204dcc570d7d 0x19ec179414b8a3e)) (q (w 0xff60178031115a 0xb4224dc0bf196d 0x317416545719556 0x211c3c187cf0aeb) (w 0x17e641c882f0f42 0x132626484c50dbd 0x2e52331c6690dbd 0xbb2371c4d1192a)))))) (q (q (q (q (q (w 0x1b8a37dc68101d6 0x16e0788b4900b6 0x204a078c8511059 0xfec30e87bb107e) (w 0x1c9e26f8cd88dc7 0xcba2c1c0450b05 0x2c437746b38d66 0x1d1e4298ac68e87)) (q (w 0x1aea3bdc049134d 0x29ca3c1c693108a 0x142c3724785855a 0x16ac2d88a468f73) (w 0x1f3e4b68b368f77 0x2a9a375c6eb0011 0x151c1c048318176 0x151e2768a108703))) (q (q (w 0x21860048be50e51 0x122a233c46700d5 0x2e5243ac46b01b2 0x13b424d47cf8f9e) (w 0x15323e7c7cf0937 0x31b435f48bf8a3e 0x239e4ea800a918b 0x32ba49ac43f17ad)) (q (w 0xe941e4493f84c6 0x18ce22086328793 0xf2a1e3c3a5078d 0x10fc29343cb874a) (w 0x14ae21f852a8a4f 0x11da318c4410c61 0x10fc2944477874e 0x7ce01881f2887f)))) (q (q (q (w 0x18ba0f7c03103dd 0xc40f845298882 0x3b601780ec83e3 0x118a077c02f01dd) (w 0x10ec23244638876 0x136016804c88cb 0xee2025c02d0095 0xe945b443b98746)) (q (w 0x25b62208be88c5f 0x31224eac675190d 0x10ec21249dd862e 0x38601380e0884b) (w 0x1462071c02701c5 0x10cc22a443b886e 0x1146219845088ab 0xf0a1e0c02b0781))) (q (q (w 0x9401f43c38056 0x1060128040807f 0x145228bc4370a2d 0x10dc28d4515886e) (w 0x146e21c861e8a33 0xed230ec4390c39 0x10cc22943b58736 0x15761d0855c88a7)) (q (w 0x37a0f3c02903cd 0x16a453340df804e 0x27a618c8b5e8c3f 0x2f0a174c2bf05d1) (w 0x17ec6054a0b857e 0x26264c789889423 0x327a4c7c299179d 0x945624a19860a))))) (q (q (q (q (w 0x108e5ac842294cf 0x2722220c44117b9 0x10e437149c98746 0x29a615f8bc68dc7) (w 0x17d255ec02718d1 0xc0c3ec45f599be 0xd8e4c783628fb3 0x22378c6f10011)) (q (w 0x1bfc01040098dea 0x1bd638d806a8043 0x1aa37fc71700d5 0x1c94053406b8e3e) (w 0x29e39180a68e2f 0x70a38dc74f0385 0x1d440e1471f8e9a 0x70e3a981c28e47))) (q (q (w 0xfea15cc7770571 0x1f9c26143fb8f82 0x130e3f284c28e4b 0x171a2aec8010ab9) (w 0x209432f45c79016 0x1d3e413865e8e9b 0x1a8a32fc8290cbd 0x21043514751907a)) (q (w 0x29e42980a68d47 0x130a38fc8530e3d 0x214c2e344c390a6 0x1d4e41087b48b8f) (w 0x823bbc821103d 0x208438d40219042 0x1ed63fe87b68e37 0x1c5a3dbc7fd0fc1)))) (q (q (q (w 0x1ff439247178ffa 0x1d36423874c8e4b 0x1dc23a7c8330e9d 0x1e843b047718f42) (w 0x70e3d081c28ec3 0x1c4237fc83b0dfd 0x20fc3d24711907e 0x1e9641f87e88f43)) (q (w 0x1baa3e0c83f101d 0x20fc5dc46eb907e 0x157641f855c8fc3 0x1eb23a8c83f0ea1) (w 0x20ac39547ad9056 0x1f9641588088e57 0x1bc23e4c8170f91 0x1fcc00446f1902e))) (q (q (w 0x1ae3f9806a8013 0x1c321fdc7f307f5 0x1e5438a470d8f2a 0x1cbe3ca872e8e2b) (w 0x2a3c9c7950f25 0xffc00543a38746 0xe9e1d3800a87ff 0x2a204c4090015)) (q (w 0xe9400543998732 0x1e5643e800a874b 0x2a3f3c9c30015 0x2204206400b93ca) (w 0xf061ce83c0881b 0xf021e1c39d0785 0x10d41e143c1886a 0x1fa644489c48787))))))))) (q (q (q (q (q (q (q (q (w 0xf1a1e4c43d0791 0x10f41e543c7887a 0x10f621e862e8797 0xe921ccc87f0731) (w 0x8c3ca43a58066 0x1e5644387e68c5f 0x239a206c8890819 0x227440247e79132)) (q (w 0x1ff644889cc8fe7 0x29a2005c8a90015 0x19fc56c4801868a 0x20263f48078900b) (w 0x202e03c81290659 0x203e48c85db1239 0x202a40bc66516c9 0x202e19c8289052e))) (q (q (w 0x207e15782b10dd9 0x1e1a410c2bf16e5 0xa445a5478794e2 0xe643ca86ee904b) (w 0x20a61a28ac0904f 0x2bfa415c4610ca1 0x1bba419c26f0ba6 0x20ee4e78a071126)) (q (w 0x20f648789090ddd 0x20fe2738181026d 0x1b22037c06f054d 0x21061a7830d1892) (w 0xee2423ca930205 0x214e2b9856f085a 0x120c219839b1579 0x21f605a84e10a7a)))) (q (q (q (w 0x22063388673145d 0x120a43ec37710f9 0x78455e4889875e 0x263e28586de91cf) (w 0x14443ee49c390ea 0x142c29c47dd88d6 0x239e0f188e6938b 0x2c4a440c8810d0d)) (q (w 0x111c57f49cd86ca 0x29a605d82ca93cb 0xb6a560c4a10d0d 0x21044a74ac58152) (w 0x11bc23e4841966e 0x2b5e3398688958f 0x22fa4decab11379 0x21f407e48bf8942))) (q (q (w 0x22fc4774b3d82f6 0x23d245fc8f111fa 0x2d1e47b88fd16f2 0x841d784a513e5) (w 0x2d6641d8a2b0072 0xf437683af0041 0x281444789f10dea 0x2d6425084ab1396)) (q (w 0x2af42508a048043 0x34401080531076 0x144120402181aa 0xc744de427384e6) (w 0x138429c49bd85ba 0x24e45d7893b02f6 0x19bc36f850b10ea 0x23a25acc94511b6))))) (q (q (q (q (w 0x23bc45f844b1862 0x142c30988750c86 0x23f433786df0dba 0x11bc06880a6917f) (w 0x281444786ee814f 0x2d7e34384a11396 0x36423e813301f9 0x19cc51b4b6588d6)) (q (w 0x2d945af8b698cde 0x14c59e80a71076 0xcac10c88bf00a2 0xacc13a82410472) (w 0x17441bb837906f6 0x16545a348bf9806 0x23f42fe866f11e6 0x2cf61aa8c1711ee))) (q (q (w 0x21f419586590e3d 0x11f401c803b05c2 0x138464780fd026e 0x303c3bc80bb02f6) (w 0x1e043fd8aa90e06 0xcae0e682b314d2 0x28e431285951475 0x28f452185fd0dba)) (q (w 0x2de4517487d982e 0x22042508a371462 0x272c0104881982e 0x1c7a010c6870942) (w 0xb8c01082190ab2 0x2a6c159888103ca 0x1b142e8876f04e6 0x7ec1204021982e)))) (q (q (q (w 0x3645b282e301fe 0x2cf4010887c9103 0x2da460b86c90d8a 0x22fc59e832b1102) (w 0xd4c1aa8b59039a 0x1fec3b78777137a 0x2a6c6018c0f1552 0x29a43bc87810efe)) (q (w 0xddc16182b30176 0x305c36285d10d92 0x2d8c420888d06f6 0xec55e4021939a) (w 0x40a195c10301fa 0x2bfa420c03b030a 0x54a43ec50f0a26 0x1e1c1664881809e))) (q (q (w 0x22fe1a98b848f0f 0x2b02010c02113c1 0x8458949bd8ce6 0x2b0656b8a348043) (w 0x2aa443a8c3d08f9 0x1de43c08c03181e 0xf0a59ec0d908d6 0xec5a3c6f50f5a)) (q (w 0xde41bb81e5007a 0x303c171848d01fe 0x1de43c08a9b1806 0x2a5acc0d90566) (w 0x129434640218042 0x2d961d3866c96bf 0x2da6226844510f9 0x1d0a5b9c4430a9d)))))) (q (q (q (q (q (w 0x1a223a1c1c703a6 0x215c2444b758602 0x9940f748578daa 0xf1459a8b838b0a) (w 0x162c1328630974f 0xbec57242658b0a 0x2ee606682ec95cb 0x2efe05a84e108f9)) (q (w 0x122c5e1cc030e61 0x2efa5e3c46b1872 0x19cc6184bcf950e 0x61c0bc88f097af) (w 0x2a4633a8a9097b3 0x253a5eec0cd01fd 0x2f964d58bdf9522 0x2a1c6164be98042))) (q (q (w 0x114c37487c497e7 0xdcc1ba86f497fb 0x300628980e297ff 0x2df2605c81f17fd) (w 0xef40a44c15839a 0x26ca0a4c4890daa 0x2bc45534c2d8b4e 0x27ca62ecb1318af)) (q (w 0x30c434384a10b66 0x107402b4c638ce6 0x1c44632cc190032 0x320e0e6824118d3) (w 0x27ac498871908d6 0x16cc643c88313e2 0x32b633a8c269947 0x25da657c9751456)))) (q (q (q (w 0x1c62658c31d18de 0x224c503893b1906 0x32c433a86870956 0x320e6518caf08d6) (w 0x1b142e8860918c6 0x1dbc1b58367182e 0x2a9c3c0877f1552 0x9fc1c380bb0586)) (q (w 0x5cc0c181791626 0x9fc05d8c5d030e 0x328e2d388f298c7 0x1a1c25085a71471) (w 0x328c1ae8c830ce6 0x305c36486c50ba2 0x2aa43b7836b06ce 0xb0c55387810efe))) (q (q (w 0x2c4c13f83870176 0x61c0b9818302f2 0x9fc05d8c6318ba 0x9c01280fe98c7) (w 0x28c42358c649907 0x2ebc0e682410e22 0x28f452d89410e32 0x17f43048a0f113e)) (q (w 0xd9c60b86c50ba2 0x1dfc554876f06d6 0x2c4c05d8aa70f02 0x61c0b9818302f2) (w 0x2d22651c0bb18ba 0x328c1388caf963e 0xd7430288f69947 0x28e42d689f29963))))) (q (q (q (q (w 0x29145bc8a4c9967 0x2de62d085ad148e 0x321a5c9c1cd1725 0x19d44c14b7996f2) (w 0x26f45bc4c878cde 0x31a25bcc5d11966 0x28ac38c824108d6 0x12944498a071276)) (q (w 0x321c3438b790956 0x1b142e88cb11726 0xdac1b38c170d92 0x1e043bf8aa90ede) (w 0x5e458980bb154e 0x31740c381730306 0x2cba515cca30176 0xd745ca4b798c0a))) (q (q (w 0x2e4e0bc8b790d9a 0x305c62ec36b11c1 0x2de436686c506ba 0x32ce2358bbe98d3) (w 0x12ac2528a3d1462 0x1b14343860513f2 0x30941b58c17190e 0x2a9c3c08c0f1552)) (q (w 0x2e4c6348b130176 0x61c1028c8e9727 0x16b449884ab1276 0x24f415686750d0e) (w 0x9c45c98929124e 0x3092498cca31456 0x24c2515cc0515a2 0x12844d7493198c6)))) (q (q (q (w 0x3064270846b1362 0x29a43c08aa90906 0x15b434382ad0752 0xd74330898511c6) (w 0x182436686c5183e 0xc044d54b938176 0x307e59b86c91892 0x12944d88cb3135d)) (q (w 0x2aa42d689a70956 0xab43438a690f02 0x26144d988e30cea 0x307c1ae835312d2) (w 0xc0459b4b939726 0x307e33086891356 0x25bc5bac67516e9 0x2dd44934c63934e))) (q (q (w 0x1e9c3894c699256 0x319400c841d076a 0x26c423588411832 0x1a1c61884ab135e) (w 0x25a41af86750262 0x303c2af80bb0586 0x73460287811552 0x1c5a00ccc6318d2)) (q (w 0x1be42378121019e 0x8743de87c30dda 0x2ec1568219042e 0x85e5ba89aa819f) (w 0x1dbc12085b30032 0x307c3648c050efe 0x31a413a81cd0ba2 0x6460f86c48033))))))) (q (q (q (q (q (q (w 0x1c5e2d389788033 0x6438b8b751859 0x665b189311726 0x1c5e10b8a85136d) (w 0x15c10e86e90e1d 0x197a60fc2410472 0x17442b186c50d22 0x1bb410c871a985b)) (q (w 0x3fc0ba80d30dea 0x8140fe8561058e 0x9a442082ad039a 0xec42698c2d183e) (w 0x2efc60c847d0766 0x26c44d7884108d6 0x1a1c63184ab094a 0x26cc33a82ad0b5a))) (q (q (w 0x21dc4d189a9130a 0x303c56a80bb12d2 0x1dfc3b787811552 0x33a0fec1cd180a) (w 0x90411c805500a6 0x1dfc3b7878104e6 0x7f202ac1cd180a 0x2e4c6348717042e)) (q (w 0x2d8c5f489310032 0xd6c36440198042 0x33e59282c88043 0x1b2a00cc0191119) (w 0xb4a0fec6a70bee 0x11f210bc34f05ea 0x1b52134c46d09a6 0x644f042738c2e)))) (q (q (q (w 0xb1e255868c8033 0xe4200cc0190015 0x64485456186a6 0xe7c1d087468033) (w 0x10e421b86d48e2f 0x24c6122818e90ef 0x11f423f84190769 0x1c643d186eb08de)) (q (w 0x218407149a38dfe 0x38a4d4c46b08de 0x12f423e49b18a22 0x57407e4b9388da) (w 0x1824365415d82e6 0x307e05d894e97d3 0x11fa5d3c67d174d 0x1452616c39f0736))) (q (q (w 0x2e4c2614c319726 0x48e236812309b2 0x13c210bc2bb042d 0x11fa3f6c6f30fda) (w 0x14d2631c47d0832 0x2dc2632c44709ba 0x10dc29d4c6984fe 0x56c07e4c878866)) (q (w 0x32ce1fe8b649947 0xe2a65ac609148d 0x120a102c103040a 0xc9265cc4130822) (w 0x330e16c82db0576 0x331601380250201 0x330a663c4d30a71 0x318c3f64cc3870e))))) (q (q (q (q (w 0xec0c181028fdb 0x74c3768bfe999f 0x1ef266ac2af0562 0xdf438c4cd7903e) (w 0x99c1c94cd986fe 0x33761388b4899b7 0x337e47b85fd11e5 0x33864a085fd1279)) (q (w 0x2ec40bc8cdd16e1 0xd641ad85ab19be 0x305c36486c5069e 0x338e22e854e99bb) (w 0x256a65ac6051969 0x1e14672c95f0bfa 0x16ac66e8c170d8a 0xd6c66f4cdd8b62))) (q (q (w 0x1b1266fc6c90d8a 0x2d42d58cdf19ca 0x16c460b8cdd0176 0x337e2fe8b2e99bb) (w 0x2cda22cc4590a9d 0x33a61a78ce786d6 0x1b34675ccdf0fcd 0x20c4674894e99db)) (q (w 0x20e456a85ab19da 0x33762d88cdd0d0a 0x2c4a674c5fd0d89 0x22345b1801919ba) (w 0x2b423f40198016 0x2a543424cdd88de 0x1a8463187c2952b 0x15a34fc6550d3e)))) (q (q (q (w 0x33b611c82370842 0x1bd2677c51f0a9d 0x300c2464cf18306 0x3046608868499e7) (w 0x2bfa00cc0191215 0x33d650489d3112e 0x24cc433892d15fd 0x320c6168afe9267)) (q (w 0x33e6603886e99ef 0x33ee1cf839b08f5 0x33f621984370a69 0x33fe27485df0d75) (w 0x34061c686fb18a9 0x9f4681c1830715 0x224c4e78afe9a0b 0x227c4ed8afe9a0f))) (q (q (w 0x22ac4f38afe9a13 0x17bc1fd88109a17 0x34360e386ea9023 0xf41da4d0f8e32) (w 0x344e14c87ce9a23 0x33da68ac4df13a1 0x239457f4d178f2a 0x1a645654d1990be)) (q (w 0x347627388ec9a37 0x191a56fcadf0d09 0x137c65f4d1f8c4a 0x117424f85529a43) (w 0x341e5038d069a47 0x3302692ca790d79 0x3c43424d2789be 0x2c3e587884881e3)))))) (q (q (q (q (q (w 0x17ac2ec84d70f85 0xe946504d298df2 0x34b62768cc09a57 0x47e08f816f026d) (w 0x1aea56dc27f15b5 0x309a587c4df161e 0x19cc5af4d2f8cde 0x34c62558b0296bf)) (q (w 0x34ce05a81791849 0x34d622e84ab0aa5 0x162a69bcc4301fd 0xe5a5c1c6711706) (w 0x2db269cc2990696 0x34f64188d3b9556 0x34fe08180a915f9 0x52660188510291))) (q (q (w 0x1af46a0caab0591 0x351628886d49a87 0x1b0a6a3c34d11c1 0x1bf443a4af595ea) (w 0xad415b86ea9a93 0x35c06986ee9a97 0xaec17c82ee81af 0x16438887189a9b)) (q (w 0x353e09b813902b2 0x343a6a8cb910599 0xafc1764d0f83a6 0x35561d483e49aa7) (w 0x2f4e5388a8717a5 0x355e15e833f05a5 0x356633a83010d15 0x3542150c2a117e9)))) (q (q (q (w 0xb325fac0110026 0x7c60c4d5183b6 0x1ccc5388a87059a 0x2fd605b8bf50206) (w 0x211a6adc2610455 0x2dc5be838b0022 0x211e1888d56816f 0x323a6aecaa50d79)) (q (w 0xcec0964d5f830e 0x15ba096c335065e 0xc4c6104aef95de 0x17f44e4856c9ac3) (w 0x358e0bd80fc9393 0x35962458bc301f9 0x1de26b3ca85132d 0x310c07e4d698e8e))) (q (q (w 0x29a2621c17908fa 0x1edc3c04d6b94e2 0x2ec59e8c668f6f 0x15bc30489289adb) (w 0x122454387da9adf 0xb8c58080fe9ae3 0x35ce543847c9603 0x1ea2557c2ab155d)) (q (w 0x1a226bac3b50dee 0x2cf45344d778636 0x123a6bcc2ab0176 0x2cc6144d7b877a) (w 0x28ae05d8a2a9afb 0x2bfa4f2c44f13c9 0x28c06f4d7f8d3a 0x360e23584889b03))))) (q (q (q (q (w 0x190a6bfc69b1afd 0x1c3c02b4d8594f2 0x19ac37d4d878dfe 0x3b237dc49908ea) (w 0x10ac1dd416982d2 0x12640b484929b13 0x112e225853a82d3 0x1432249c66305d9)) (q (w 0xc1c34646638786 0x27604e80de9b17 0x1afa6b9cd730fed 0x137c5e54af395e6) (w 0x185457f4bcb88d6 0x1a5435e4d8d8c32 0x9bc4198aff1b1f 0x363e2e98d8e9b23))) (q (q (w 0x364e1b9837515fd 0x74c0e382b10dd5 0x77c2c04d958e32 0x29a432a8c989b2f) (w 0x326605d8bc90d7e 0x212456a87d10ae9 0x326605d8c99109e 0x124a6ccc30515ed)) (q (w 0xb2a249c16102c6 0x1bd4375881f0156 0x313c16840ab8e32 0x366e0598179189f) (w 0x1a2a6cec16d0221 0x6241c54d9f8cde 0x1a3a6d1c27d1b43 0x62457f4da58952)))) (q (q (q (w 0x369e1c5836f06da 0x1af420f84d50f79 0x1a5c35f4da98d7e 0x36b63398d769b57) (w 0x2bfa6b0c66f1ac1 0x2e43754daf89ae 0x36ce07f8db1815a 0x332a6dac6710b15)) (q (w 0x17d26dbc0d9077e 0x24c69a8551098a 0x11741f5804b0122 0x352c38c4db98956) (w 0x36f626f85389b77 0xc345364dbf830e 0xc341a682d294db 0x367e1868d9e9b83))) (q (q (w 0x1bba6e1c1f901fd 0x1f820f1c1e303c2 0x20ca377c4d509c6 0x29a2419c2810bbe) (w 0x36415580bb15a6 0x137c5b58c7095a7 0x14625b5caa3150e 0xf4c5334dc58fe2)) (q (w 0x37260c3838a9b8f 0x372e34a85d90d79 0x190a6e6c2950c91 0x148403c4dcf8c2a) (w 0x193632686e108c2 0x374604380830a75 0xe441c7849312d9 0x67c5a54dd38cf6)))))))) (q (q (q (q (q (q (q (w 0x17e02f814c9697 0x161a03cc19300f1 0x68c03c45878c42 0x37560e586ec80f3) (w 0x1bac6ebc0af0595 0x37660e581db103e 0xbaa5f5c67717d5 0x376e0f6867f0606)) (q (w 0x1bd26eec81f1bad 0x14f429c808d02be 0x58408b4ddf84aa 0xc0c5324de18236) (w 0x378e0428bfa94cb 0x32525bfc30316fd 0x136c6d54c9589c2 0x139c0598cb689b7))) (q (q (w 0x1a542eb86bc9b57 0x379e63686ba9bcb 0x2d926e1cdc305c5 0x2a2a160c40d0582) (w 0x1ff41d2802f0cf2 0x182457c4a8b880e 0x19c457782649bd3 0x2ede15e8bb695df)) (q (w 0x324256cc3a515b1 0x139c5794c918d26 0x2fc05988c69bd7 0x82c049820e9bdb) (w 0x37c627689d89bdf 0x29dc55488491189 0x1abc36f4df38f02 0x59407746af8a3a)))) (q (q (q (w 0x297c2888a3282cb 0x26e26fac67b0d02 0xd0c1a7899d06d6 0x279431e85c6933b) (w 0x18ce2e486328c7b 0x346a6fbc35705b5 0x35cc29c4df99546 0x37ee31486dc9ae7)) (q (w 0x2b926fec3b314cd 0x2ec42b74dff8682 0x13443644bb19366 0xaf41a183309c03) (w 0xdac5894e038d56 0x25da703c3431c0b 0x163c51c4e0995ca 0x13b45a9847c9473))) (q (q (w 0xd0416a4e0b816a 0x383e5588c129c1b 0x35ce0c084e11ae5 0x171a708c5e117c5) (w 0xc4177421f843e 0x2a8c66842ef805e 0x7641674cd1950e 0x13b405a8c589c27)) (q (w 0x18cc3274e1588d6 0x1a4c36a46338ca2 0x3866026820e9c2f 0x36a270dca7917c5) (w 0x113429d4da99bca 0x11340c4853c9c3b 0x38666f78e189c3f 0x2c4a710c5730fcd))))) (q (q (q (q (w 0x38961698e23857a 0xe3c1c8828b00f1 0x32761a98c9c9c4f 0xf1a714c2bf0fa9) (w 0x1a040b243c78066 0x22c04486429c57 0x38be26f8c989c5b 0x304a31ec63f0c79)) (q (w 0x1fd428b463f8cde 0x2f46864e318df2 0x358a686c2cb0592 0x17ec3634e3381b2) (w 0x310e2768c429c6b 0xaac05d878705c5 0xec01c8dba8f0f 0x38de1a789c89b77))) (q (q (w 0xe2c1b381890de9 0xf2601983c89c73 0x10f21e5c0330795 0x32d4670443d8066) (w 0x33860628b62996b 0x2d226fac6751be9 0x17fc1db4e3b96f2 0x17fe3408c40876f)) (q (w 0x2fb20a5c6790295 0x19ec3ea4c418636 0x29e15b80a69c7b 0x346241ec8631079) (w 0x283c6844d1991d6 0x342e50b8d0a9a13 0x21f24d4c0271351 0x18bc413487d886e)))) (q (q (q (w 0x48e3508122904f 0x78a06bc02701ad 0x10cc4f241e38052 0x279621c8d8c8d43) (w 0x36ea5b4c43716d1 0x321c6ef4d8d804a 0x18f6219863c9b77 0x36424d1cc2d1345)) (q (w 0x185c2294d918502 0xf0c20886ff0f8a 0x14d404586f50f5a 0x56c21c80270a72) (w 0x1fec4d2825b17aa 0x21243e8847b109a 0x300c23585110912 0x1afc42188511a8a))) (q (q (w 0x2c4a30bc4df0d26 0x19fc56c4ddf8d62 0x29e05680a69c7f 0x124a21ec43d0d0d) (w 0xe7c4d444938cf6 0x310e05a8c429353 0x1a1a720c2bb1355 0x11ac64d4e438c7e)) (q (w 0x1b7a722c4e1017e 0x632723c3651bbe 0x71c3764245848a 0x3147064e4983a6) (w 0x392e27186c29c1b 0xdc44bc4e4d8bca 0x1cb40714e4f949a 0xdc44d54e5188ce)))))) (q (q (q (q (q (w 0x172e2e586b29ca7 0x1ace35a812b0661 0x1a645da8aab0d81 0x1b0614f83968d6b) (w 0x379a72aca8718bd 0x1b0272bca871546 0xaf416c4e59862e 0x397671182d89cb7)) (q (w 0x397e0c2803b0201 0x120a730c25b0da9 0x75c40f4e6389be 0x399e1e4849c9ccb) (w 0x109e32784270c91 0x11f2324c4df1a79 0x2b45634d3d88d2 0x39ae05d847c9cd3))) (q (q (w 0xd7430486a90d95 0x39b656882d08d53 0x207a614c0b31852 0x9f45ff80bd817a) (w 0x39be1c582d10592 0x29c45518bc90595 0x1b1c21786c89ce3 0x39d61888af69ce7)) (q (w 0x39de25484b1078d 0x39e652385ad13f1 0x39e42d385b313e9 0x24742c7891a9cf7) (w 0x169c5274e7d9232 0x166c5234e7f8b2a 0x39f673e8e7f148a 0x27273fc37112f9)))) (q (q (q (w 0x218606080b110c2 0x1baa740c0bb11a5 0x3f2741ccfb0162 0x1f4462f4e8595a2) (w 0x1aec427884915aa 0x289262fc0bb09be 0x3a1e4898a1f0b56 0x27e2744c5ad12dd)) (q (w 0x38bc51e4e8b8b42 0x3a36511895f11a2 0x3a3e48e87bb14ad 0xf1a748c4df15e9) (w 0x389a749c4ab0942 0xc341694e278676 0x9c40e682389d2b 0x369618c8da49d2f))) (q (q (w 0x2bfa74cc2f705a5 0xc2458c4e9b84ee 0x3a7e17b8d569d3b 0x33020f9c57903e5) (w 0x62437c4ea189ce 0x2ffc13b8da09d47 0x3a961a182d49b43 0x3a9e27e83490d99)) (q (w 0xb52615c6811855 0xb4a754c2bb05f2 0xb42755c2bb05f2 0x3146464ead839a) (w 0x3ac61dc85769d5f 0x1ef263cc0c518f1 0x1aac3654eb39c92 0x3ade0628ea89d6b))))) (q (q (q (q (w 0x2f5205ec0bd05a1 0x174411d4eb98a22 0x3af60cf838c9d77 0x38ae1758e2b05e1) (w 0x1b0a75fc30b05a5 0xb8a760c5df09de 0x177c3614ec3836e 0x3b1e1df84889d8b)) (q (w 0x1ec2412c19f1049 0xa041c54ec98dee 0x3072766c1891d97 0x3ada60ec681057e) (w 0xcf43634eb786b6 0x3b461828ae89d9f 0x1b2a769c3ad1831 0x104c29d4ed5996a))) (q (q (w 0x33c1c544138a72 0x3b5e3048b48819f 0x297452084a11469 0x3b6e1e28aee9db3) (w 0x2922630cc6117c5 0x16b45164edd8ade 0x2a8c70d4edf93e2 0x1df63be82c89dc3)) (q (w 0x84275ac3471d69 0x29a204ac0950132 0x2bc453440999556 0x2ec61c4ee384f2) (w 0x3b9e2068b649dcb 0x2f5c4744ee9880a 0x23cc6b685ad11de 0x3bb65c187f29dd7)))) (q (q (q (w 0x29aa777c6b11825 0x1fa44004a6b8fd2 0xa8e3f482a29003 0x1f6223ac7e908e9) (w 0x1fa41b147d98fd2 0x202e3f4880a86c7 0x340262ac7e918a9 0x1fa41504d018fd2)) (q (w 0x27263f489c88543 0x193203cc7e900f1 0x1fa437d464d8fd2 0x38de3f48e368df7) (w 0x389a14ec7e90539 0x33ac2b647e98fd2 0x16b42ca89f69c4f 0x24342c9891a9de3))) (q (q (w 0xd745934ef19de2 0x3bce13c8dc8964f 0x214a77acad5157d 0xc41784ef797ae) (w 0x17242818b769df3 0x3be60178ef89df7 0x153277ec5ad1495 0x374c5ae454d94d6)) (q (w 0x248477e89fc96bb 0x18a44044dd397ae 0xbc01984989dff 0x3c0e1ae8be89e03) (w 0x3c1635882bf0cd9 0x2dda783c7fb0a69 0x114c29a46078c0e 0x16d42d589f49e13))))))) (q (q (q (q (q (q (w 0x3c362768c9a9e17 0xcc2303c4f90c0d 0x7a44044f0f8692 0x3c4e15f82f29e23) (w 0x15aa78acb790d95 0x38bc0054a8f951e 0x2d763528b5c9e2f 0x1ff2315c62b0b19)) (q (w 0x2c47244f19975e 0x3c761838b629e37 0x20a278fc4af192d 0x81a414c8010536) (w 0x39dc2c54c899912 0x3c8e02288089e43 0x160a792c2ef0fb1 0x84a14dc29b033a))) (q (q (w 0x1a9436e45838542 0x3ca61a386c69e4f 0x30fa795c19d1011 0xe8c1f44f2d8636) (w 0x3cc60748d529e5f 0x6a60d481971011 0xee402e842b02a5 0xc0c0f682f08773)) (q (w 0x1bee1d286fa8857 0x35ca799cecd15fd 0x12a44f04f35817e 0x151c32e809a9e6f) (w 0x305279cc0bf0d26 0x11ac79a4c1584e2 0x3cf64b08a251e77 0x2bda79fc6171119)))) (q (q (q (w 0x1aac5b24f41860e 0x3d1615f867f1e87 0x3d1e33f82bf05de 0x3d2673086e30da9) (w 0x3d2e48a86171225 0x236479dc5111e75 0x23ca7a6c9151226 0x27827a7ca2d1e76)) (q (w 0x19fc7904f419e82 0x1aac3634f2183da 0x3d4e33f82ec9ea3 0x2a7aac2bf1c09) (w 0xee45c54f579a4e 0x3d660bb85389717 0x19fc5b2803105e5 0x3a47adc6ab057e))) (q (q (w 0x3d767a086830966 0x38127afc36b1291 0x3d767a08f571eba 0x1e164a787851625) (w 0x3d7449185b513fd 0x16d44c54f5d9e82 0xdac4824f6186d6 0x38ea7b0cf611ec7)) (q (w 0x222c6c34f658c6a 0x3a5c11b8421002a 0x62443b832f042a 0x2dc4168865702ee) (w 0xdcc13881cd157e 0x20b442886ab0262 0x1a1441c877115aa 0x3d767ae888c802b))))) (q (q (q (q (w 0x24a27b3c36b1321 0x317447e4f6986d6 0x16d44744f6b992a 0x2f605e82c89edb) (w 0x32547b7cd2711f5 0x258c75088dc9ee3 0x332c4474f7392ca 0x3d127bac0270056)) (q (w 0x2f5406682f30062 0x129c33f87fd0a22 0x3dde15f882d1806 0x360a5a3c435168d) (w 0x3ddc3424f798a22 0x3c6c5534f779e82 0x272c4c986f517ce 0x6245a38f79140a))) (q (q (w 0x3de278dcf7502ee 0x9f41ba8993168e 0x3ddc78d8b7106d6 0x2b541e6857906e6) (w 0x20b46018f751072 0x3c6e2538f410d0a 0x27406f80a314e5 0x2f541e187af0147)) (q (w 0x24543d7c5111ef2 0x15e416e80f51e36 0x20b460184a7079a 0x22347a0868506ea) (w 0x3d164568f449e37 0x2f9c1b38743154d 0x5dc0c48f451342 0x28a450b89e71156)))) (q (q (q (w 0x2a9c1b487429e8b 0xa6c40089a117ce 0x9b41388a5b128a 0x3d145b88c6904fa) (w 0x22b44918c171452 0x3c6c45589e7142e 0x1a1441c8ad51eba 0x1ebc51a426d9e82)) (q (w 0x1a144168c031a4e 0x16ec79986e28e87 0x2f8c70b84d509c6 0x289c28883731982) (w 0x286c50089c71116 0x20b442883750e86 0x20bc55188390f3e 0x3acc16447438d0a))) (q (q (w 0x1a5434b80b10836 0x32dc6698bc90d86 0x298451484df1a42 0x22ac4f38a171246) (w 0xb7407a826d0e86 0x3d7425383cd0af2 0x20bc551883915aa 0x23ba136cf410d0a)) (q (w 0x20b46018c950f5e 0x31323d7c68506ea 0x31a4209853b04fa 0x23b4288818116e2) (w 0x1ebc50d8a011116 0x1fec1ba8f4d06e6 0x28a24d0c685106e 0x9b44d088fd192a)))))) (q (q (q (q (q (w 0x3d042bc82dd01ea 0x9b67ae84a7079a 0x17041ba8d810e8d 0x2686428869b1a8a) (w 0x14e420984d30fc1 0x6241b98b46942f 0x1cbc4d08a1702ee 0x2f541e187ab0f62)) (q (w 0x20dc60187fb1ef2 0x14442358685105a 0x254c4b2895712aa 0x129c136886b129a) (w 0xb7407a8f5d079a 0x2fa2136cf410af2 0x2bc53949a1868e 0x392405e40af8562))) (q (q (w 0x5c40be86f4989b 0x3ace13e8bfe9b03 0x9b659b826d13a1 0xb240e981c70185) (w 0x2b5432e847314e6 0x272061c6851072 0x29cc686848b0e52 0x20b460186570caa)) (q (w 0x2bc342883915aa 0x34360bf8e1c88e7 0x21442398e610de9 0x2b540578c4d105a) (w 0x9b2057c6851072 0x2fc4ec426d9c7e 0xaec706447389c2 0x3a417c8ae29c3b)))) (q (q (q (w 0xbe415d8f5295c7 0x3cce138838a9e37 0x289a7a0cf1b04d9 0x34727a2ca351d72) (w 0x34767a28cc11a4e 0x3d04082c10505ad 0x9b613682f90576 0x1be26f5c1811bd5)) (q (w 0x3ccc3e1817102fa 0x7c27a0c4db1b96 0xd24179832f04c2 0x3d827a2c6810d56) (w 0x13dc0a64f53894e 0x9b47a28e049ebb 0x253c64a888c9e8b 0x3dac4c84f61972a))) (q (q (w 0x3d827b5c36b1292 0x129c2f84f459e8a 0xafc7a945f184da 0x21dc6c34f459e8a) (w 0x62432b80c10842 0x2afc74b82d1046e 0x3d4e0e682711e66 0x300c0988f751692)) (q (w 0x2b543cf882d10a2 0xcbc10a88390ee2 0xdcc1ba86ab0692 0x5600a89369eef) (w 0x253c34283491eee 0x18243dd4f779e8a 0xd2435586c70c0a 0xb47914f779eee))))) (q (q (q (q (w 0xbc4130832e9e47 0x3dee13b838a84c3 0xdd4051872b1b41 0x368634288390f3e) (w 0x25527bbcf771215 0x122a00ac349002a 0x36845ea4f7d963a 0x1ab44c988731322)) (q (w 0x300c1b58949131a 0x1b227bfc685105a 0x3ddc7024f818cc2 0x3e0e3558ba49eef) (w 0x255c4778c951435 0x32546d088da9f0b 0x3e262cf895c9f0f 0x3de45ea84351f0e))) (q (q (w 0x1a144168c031eea 0x3cca7c3cf850a22 0x23b449b8f8b8302 0x1a1441c879f1f0e) (w 0x167c3d7895c926f 0x9f405747af85ba 0x271c0c0838b06ea 0x25544768a011116)) (q (w 0x1e7c7c285110f5e 0x12cc34283cd1072 0x123a3d7c68305ba 0x23a27c3c0270056) (w 0x3d43d74f8d877e 0x1ebe7bb8f4504da 0x1ebc7a6cf4d1201 0x26623d7cf451eee)))) (q (q (q (w 0x3d8c7a2c36b0b3e 0x304c13687af057e 0x3ae449c47af93a2 0xdcc19782151ea6) (w 0x1aac1a4801506ea 0x20b44288c030262 0x20e43b88ad50f3e 0x3dfc7b44eb98d0a)) (q (w 0x547ba8eb89ea7 0x300c16e80f51ea6 0x1eea00ac685105a 0x1aac400829b164e) (w 0x20065ea89908537 0xa6c1b589930d5a 0x20b460186830966 0x3a401780cd002a))) (q (q (w 0x3d1200ac6850f5e 0x3e2214dc26d057e 0x242c136829b002a 0x3d449b40159826) (w 0x23b41ba80ae8537 0x123c5ea839d086a 0x20b46018f850a22 0x3e1c404807b0d0a)) (q (w 0x144435583471416 0x20b46018f851ed6 0xbc06680f50d0a 0x3a400a829b01ca) (w 0x3e2416e826d0f5e 0x1ebc0748f4d04da 0x167c52a4015802a 0x5414dc923015f)))))))))) (q (q (q (q (q (w 0x5659b89d104da 0x28a3d7cf57015d 0x122c30d87e10e52 0xdd46a284e309aa) (w 0x1a4c26585110186 0x289c50d8a01138e 0x20b44288c031442 0x30e342882f1546)) (q (w 0xe7c4e585110911 0x14443fe4937873a 0xb7407a80c29417 0x542f887af0262) (w 0x14447c340c384da 0x20b460180c3111e 0x9b405785f10d0a 0x24846938912815f))) (q (q (w 0x253c00a80af1246 0x23b47508a26815f 0x2bc7b9829b1ee2 0x2cdc4e8801504da) (w 0x27841838c9e802b 0x2a1c2ba4015802a 0x1aac79440af94e2 0x391432b8bca8187)) (q (w 0x13b479c429b817e 0x17c617c8aec8aeb 0x31723d7c36b1325 0xd641a18f691f16) (w 0x1a1441c879f1d56 0x30ac5194aed9d6e 0xb4a615c2f90576 0xbe415d8aed133a)))) (q (q (q (w 0x1a04571499d802a 0x546938a3515c7 0x2bb64ce80151856 0x30ae693859f14a5) (w 0x2bb4615861714b9 0x28824cec26d133a 0x52576ca250b3e 0x26745764ae395c6)) (q (w 0x17c4702499d84da 0x28bc2d089f095db 0x3de2615c4b10952 0x38347024eb9877e) (w 0x3de2706c2f90576 0xefc0c084e10dfa 0x185c52989fd11f6 0x2bb461585111c1a))) (q (q (w 0x37ac47646fd8962 0x381c51386931c1a 0x1bf450d8eab0a22 0x54136899d0952) (w 0xdac1a189048dfb 0x11ac6b980a91d52 0x236457189150a22 0x267637e80151d6e)) (q (w 0x26744908ae31e95 0x274437e89130dfa 0x26d42cf89068dfb 0x26e2483c26d0dfa) (w 0xbe437e8907193e 0xd0416d4015802a 0x248c2cf8a5e8dfb 0x241e136801514aa))))) (q (q (q (w 0x241c25885a113fd 0x9b400a892314aa 0x241e3408c1a802b 0xdac4cc499d81d2) (w 0x26767aa899c936b 0x325447a49b98966 0x26e400a4a5592ba 0x3be478882f09373)) (q (w 0x674576c19115c7 0x1e12615c0150606 0xc0c61581110152 0x30ae15f80150092) (w 0x30ac5ca8c951ebd 0x278400a8c1b057e 0x4fc7c04c1b9372 0xd2433086651e1e))) (q (q (w 0x2d9c571819d0222 0x367209fc3030692 0x134423e85390152 0x3684494835d1f02) (w 0x300c54387fb0916 0x1a14416882f106e 0x264c4c686ad08d6 0xdac09f894910e6)) (q (w 0x129c18182dd01ea 0x306c00a89b90092 0x256c672856c9837 0x165c1d485911857) (w 0x14e43fb8a8708f6 0x2e52672c8dd09c2 0x144452a8ce5192a 0x672cf8508d6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(5,2064508),(10,76775054664260659010928793),(12,8117405154332609020028),(16,1139548159443640477),(31,9740205143287027277828),(32,9740205152083120300036),(37,92369178460297),(38,109961364504713),(42,9866139701226494640779349021149481066978768789510),(45,8154023897059201384501),(47,56825859922511189674983568),(53,14942214005766452543494),(55,8855234388183685071007),(60,869290396399935622),(74,941353488532947089),(76,1715918190829518873),(77,4612235508165166907412),(78,10256632915856673923093),(81,84024808818506084303175703),(83,15237393441090730926099),(85,419240837358325359305714266051415610802180),(87,1878051627853062164),(91,2398315446752919101445),(94,119997251088368065554128902),(97,139104060137645),(103,2398315447853504561184),(107,1764762774112797123438590556241924),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(118,100066162573463),(119,117658348617879),(120,3137657),(121,130857387614409),(130,8006715689839130517655),(131,55617081717386495095152791),(143,85837127659277656353087508),(145,124834135071054884078067732),(150,75565907375628005150113950),(159,5132061228627313931624005313413256),(163,8892235968219786322073),(164,1022612829910598193043928178770),(165,1148555359906701527),(174,10330604558978157584404),(178,117658147291287),(180,74356907868128918665347224),(181,2941211863021529687805143822876678),(197,1582186419313723367543556622385158),(212,869290396399902854),(225,130869835760325128897200163),(241,1582191373794258791636246970105860),(243,10847144907794660253730),(247,100067236446375),(248,126455515512999),(249,100067236438119),(254,1139539913710731452),(258,96724396038608129240539156),(262,8523395679932774949014),(267,139101174423733),(271,1022575348745992497062811754531),(290,1947304454500553425822304321011718),(293,130857387352233),(295,8707786544080223551645),(303,995414278663643334),(304,619026846056123071536842530966),(306,9372054006909886062790),(308,1531277205727518740),(310,76775312950216632835694745),(313,14093884496544566927454),(333,4612122915425703338013),(334,869292046204256390),(336,1085464828318040198),(337,1085473624947933318),(348,122103647846613067556470802),(352,619044377214654560521313239220),(355,1121531562246611128),(372,6899911046515867852950),(375,1107986675685277831),(376,101167352037526),(405,381129212263185203158231723975436505612292),(406,103366643761306),(409,1085473625686253728),(433,77077913200373681049804934),(448,193137991081698689172025507846),(449,311984466314842790047477006342),(460,67),(465,1613958),(466,199),(467,1728646),(474,11953940561512800755716),(475,132506520756425),(476,60453559844668348738805908),(477,15302492357),(480,179226167279687),(481,179227241021511),(483,14362935495),(484,15436677319),(485,15436792007),(509,14942340130748496445506),(510,100617260425342),(511,1679494),(513,230905965682780),(514,995415926790119602),(515,1794182),(516,1925254),(518,128657491853447),(521,1585320401457225760),(529,1026939475786776712),(530,1080987070704001168),(531,132507124736176),(533,1040432130579177622),(536,869298094457749657),(541,12913288357932668993566),(542,16711876807),(543,1144037465621479582),(544,628949106676212739968446455986),(549,12987016787982039982112),(552,12396644407632368042000),(553,12396716465226405969936),(554,12396716473473078755344),(556,8892344075504718553248),(561,1008921229187940496),(562,1080978823225868432),(563,14794640053176776130566),(569,12544222867120810532893),(570,628947897159993720095179522198),(571,14631485651),(585,1148519072331473055),(586,999917878962077846),(589,563016479579480093),(609,124826092304153396034289690),(611,1071983719337214118),(612,140204243132635),(613,208915733127260),(621,208915598630941),(642,837765198806908986),(644,1062972670515904608),(646,1540284404982276166),(650,12913153249393756520478),(651,12913288357932669026334),(652,12913288357382577635358),(653,13503584176538450182190),(659,1008928926708973726),(660,1080995317913796782),(661,1144036915530088606),(674,109962438172793),(675,4612235504314728464413),(678,68010268698602295073677446),(686,14499618279578013556770),(688,1139516820946264224),(696,209460522156052),(698,572025877857476637),(705,8892159398778776912006),(707,1108018015256764582),(739,124826092376219787239112746),(741,1067482316921069746),(742,1387138925357015081),(760,1139513522344337561),(762,72845935074565467380719792),(764,1697907642758242324),(767,7969961829224420925593),(768,132506520682669),(771,1148557008570163405),(775,1026913077574344741),(779,572025878663061589),(782,13503521126143666995246),(783,900820541996212325),(789,9408947492308324499622),(791,7),(792,1144046262788374702),(793,9372031483412445790382),(798,37726371512884956802973384372658518878577282498566),(799,16712130686),(804,4612122914324446879769),(806,631422266597888873911006118022),(815,1945622115810689074),(817,103375185313607347478388808),(847,1010261835289819438783794733076),(848,2292174757820739162940200003551238),(849,123315082738712731500363834),(852,9335083946572678275229),(854,9371954913421210411066),(855,140204243165403),(857,986391685037965469),(858,37782916774040687840886804),(864,8892199941622528811168),(880,17114710238),(881,277332120402588647808542720046),(883,14351864145614343290884),(884,14352044320389790793794),(885,14499438098204019703812),(886,14647012050793696116740),(887,118781573940590636859768898),(888,14794586003383372529668),(889,14794766178158820032578),(890,14610172612439680614406),(891,15089733908562725355524),(892,15089787958356128956422),(893,628947897159993720094240202902),(894,842274297536028820),(895,14351918195407746891782),(896,3481897),(897,3514653),(898,3547417),(901,3252489),(902,3350793),(904,3219725),(906,3350797),(907,227057338966066),(908,14462598659850004201478),(909,128451984121095870547787811),(910,936859236700323909),(911,124825206662251983023669283),(912,846776247090618516),(913,129358678485806842428817443),(914,129661795582611912733114394),(915,563016480385048635),(917,3252503),(919,3350807),(922,3449113),(923,2302073),(924,1711436586065731685),(925,3219739),(928,3416349),(929,343040185281358849655138379816165888663576),(930,3547421),(931,1860053722890649650),(934,1878068121400131634),(935,1896082519909613618),(936,118781610915157872095215674),(937,3481929),(942,3449129),(943,122610177753243),(944,3547433),(945,3219755),(949,3416365),(951,3481901),(952,3547437),(955,3481969),(957,7084310916763327463488),(958,4686035995256739479588),(961,572025880273846364),(962,102266661969940),(963,25691703047370651400871958),(964,3547447),(969,3350847),(970,79),(975,3547457),(976,3219781),(978,3219805),(979,3252549),(982,3252551),(983,963872583362199617),(986,3514697),(987,2810165),(988,1148555360443678815),(989,131956697145385),(990,14610298737421724516418),(991,1085497266528592041),(992,3219821),(993,15053020595190753755202),(996,3285329),(999,435807185773673309542933856309),(1000,3449173),(1002,9076626847213796319401),(1004,74355690216364324613652614),(1006,314466089824205014044938313753),(1008,14499618272979467206722),(1010,3252585),(1011,1867876),(1012,7121285486748617646214),(1014,3791295481418417005295087090829540971006623764),(1017,1884262),(1021,3514721),(1022,1753174),(1024,12618410667630909669398),(1025,3416421),(1026,127006882062505),(1027,3383655),(1028,95668115996806),(1029,58337570675921678262050950),(1031,8855464068462991482920),(1032,2271899778577775274351287710793772),(1035,135802304028826),(1039,14647012061241271173124),(1040,1148520721598988442),(1041,4612235511464171552818),(1042,7121289984300931063961),(1043,1697253593662491852804),(1044,619042866131027395395489865862),(1045,1085497267669303441),(1048,1387155418434150425),(1049,20771479616322655426023469252228661254),(1053,554626153516774707917492453380),(1054,415961757322706005379592093700),(1055,85838345315541998721253396),(1056,10330613552982870097937),(1058,3121273),(1059,1121499123700572329),(1064,3383679),(1065,1876168),(1067,38387896273766103323918406),(1072,14124386227962115924295612256487645190),(1082,12617996332616766644249),(1083,210015244730447),(1086,2576128492272046993798200480104454),(1088,8117414157133615890445),(1092,12544200348022356475909),(1094,84),(1119,1139543211641413805),(1122,14021056788618216644628),(1139,1582191373794258791633498526580740),(1155,7932924208294793519254),(1157,1376296),(1160,837761897788743738),(1175,7969885235041178214486),(1176,1947304459941199242945950717706246),(1177,425883413369146834369548369936),(1178,139653010940059),(1179,1540348728828502083),(1183,16040427691),(1191,1474612),(1206,1076457628526428294),(1220,8634089657920746111004),(1223,140204511772767),(1230,7932924203345917239361),(1232,9335178527112722604205),(1233,3791262810821603970887542994623255882623926276),(1234,7140254960792178717257078313394245),(1236,25692736069540179337207812),(1237,1490998),(1240,688333048816540419273290604562),(1242,1035930177400258625),(1244,42208019458415513784087891097613754433),(1246,16711950551),(1248,121504558719097),(1249,846828065116680510838457950233),(1250,1585389670891225120),(1252,139104396026044),(1254,12482781239),(1256,1835104),(1258,136901480063126),(1260,1531274456680013844),(1262,138005420974249),(1264,2031736),(1266,2576145827663652890332513010057222),(1268,9187491964736656031880),(1270,1531349773562060820),(1281,95668115996756),(1285,117656267792479),(1288,1139539910891774092),(1291,7971858516062876695847870973624352),(1292,16711606441),(1301,25692367130158954212229145),(1308,1026943867926929504),(1322,69519876158335782153363541),(1329,131956832239737),(1330,8523220017553987543176),(1331,193140408490553001469529890820),(1332,1387155418031472665),(1333,1013405584475791494),(1334,1121502422235496621),(1335,2271823009066154195719340926566406),(1336,3416373),(1337,66524010659860),(1338,208915598770235),(1339,3449141),(1340,1876077),(1341,544986138151632964),(1342,1139548160517480629),(1343,815249400431583380),(1344,2150158270771006118228631549427716),(1345,103366241173525),(1346,16980517093),(1347,3416405),(1348,169328482099220),(1349,140202632503382),(1350,3481957),(1351,11400574281844173340708),(1352,16711606453),(1353,2629913),(1354,2629753),(1355,824258249557745812),(1356,1638472),(1357,3383607),(1358,136905707921577),(1359,828759099802067089),(1360,869298094323663017),(1361,3416445),(1362,3121473),(1363,169328750534676),(1364,3514709),(1365,3121461),(1366,37783433354950488090910740),(1367,1387164214258737193),(1368,17114800312),(1369,16175112365),(1370,136905708019893),(1371,136905708019881),(1372,1085473624679514269),(1373,1387164214124494893),(1374,1582191373794443236556237485244420),(1375,1387137825644060713),(1376,1135044007644069974),(1377,842272648067260564),(1378,103366442524693),(1379,1531274456545263635),(1380,544986138285875268),(1381,1711436586065502237),(1382,2793781),(1383,309514329408655926586499080200),(1384,2531609),(1385,3210116305033915211784),(1386,3547445),(1387,16711868600),(1388,135255433863337),(1389,11806425149668885504025),(1390,12987079838376689066016),(1391,3448953),(1392,1139545959749345458),(1393,6789226070776260771984),(1394,136901815623861),(1395,12986944728738130567197),(1396,136903694680247),(1397,1139513522411446450),(1398,455617249048991973223387283600),(1399,9372067517708566831302),(1400,169878908960800),(1401,4612235510914550038560),(1402,4612172457769041264672),(1403,16711999672),(1404,140204713017532),(1405,16711999704),(1406,136901480063124),(1407,2150158270771006118235229424582662),(1408,16624574865259053319356424),(1409,136903694672053),(1410,869294245227577480),(1411,977365239832690760),(1412,833265447134494760),(1413,140204444131497),(1414,833265447134036008),(1415,37783433354953238614933524),(1416,1148541614467653782),(1417,1523770),(1418,8892344072204908544136),(1419,136902688047257),(1420,106115422945461),(1421,833258850064269364),(1422,3088727),(1423,16980418733),(1424,3088725),(1425,7121222428107295891592),(1426,2629941),(1427,1139548160047554717),(1428,797230050293841964),(1429,7121258459103539544200),(1430,136903694753945),(1431,1966192),(1432,106114751733872),(1433,12544222866020157857812),(1434,127008023060646),(1435,1572928),(1436,14020088513050138288157),(1437,1711436585125978141),(1438,93393098625440303915671572),(1439,1531271707766587412),(1440,1697910392007295008),(1441,1139548160852983981),(1442,1876102),(1443,30830265051100522454581254),(1444,1409068),(1445,7121289985950198505625),(1446,13614183541548704366604),(1447,140203907596463),(1448,101166412267655),(1449,187475122028636),(1450,869295345141883030),(1451,869298094323605652),(1452,51343196109873635959484802685452058630),(1453,118760745795718),(1454,77078355922232001445683334),(1455,136903627710648),(1456,1387138925356941332),(1457,1245208),(1458,137455463710854),(1459,56826413432934086005203094),(1460,2576128492272047016320048250077190),(1461,1878069770600488980),(1462,208915598639163),(1463,1711437685778587693),(1464,66524815949856),(1465,1013431976714305617),(1466,16711688375),(1467,140204713017564),(1468,139104127131760),(1469,140204511731943),(1470,2398315446753187594260),(1471,1040432130579177608),(1472,139104999809221),(1473,1121523314097307816),(1474,1139543211641372845),(1475,139104396026052),(1476,17114800344),(1477,626466878261119757951469592724),(1478,1535756613347213332),(1479,8892159402078050238600),(1480,1391659019605147668),(1481,1531276106215890964),(1482,1277980),(1483,1139548159779242141),(1484,9335137992515777699993),(1485,2531449),(1486,208915598770275),(1487,88521223381088),(1488,6085460710890110692861538700902412),(1489,136902687924377),(1490,1139548159443689629),(1491,1040449724912943272),(1492,68009493651589786521206920),(1493,3394583760614417907741),(1494,8301940138067320078360),(1495,140204511600855),(1496,1139516266358014016),(1497,1535757713060167700),(1498,1387141124380196884),(1499,1126002723327942810),(1500,1107986675685277719),(1501,846776247694622872),(1502,968375087236792470),(1503,12544222866021097381913),(1504,11069113823728717037580),(1505,2810137),(1506,9224218816401005338781),(1507,240188780588241027645629972500),(1508,208915598639155),(1509,4612235510914080219156),(1510,1076461477756739720),(1511,15385021453372368330777),(1512,1531270607113969684),(1513,1878047778421514265),(1514,1540282755446382614),(1515,16711868617),(1516,1008892082800304153),(1517,9224448500532361183407),(1518,1261090910469521416),(1519,16711606324),(1520,169882936098924),(1521,208915733127276),(1522,16710549556),(1523,169328750534692),(1524,9335178527112722612397),(1525,140204713058535),(1526,905324691983769753),(1527,905329639786094745),(1528,7969714099905612644361),(1529,15385039471619370197012),(1530,25692699171557228517990405),(1531,5030515483387007369400132094394520),(1532,1139548159443738805),(1533,311984466093463846764452904966),(1534,2271892346101135253292025345753104),(1535,14610393306415956623366),(1536,688333048816540436867087261714),(1537,3383639),(1538,1387155418031357977),(1539,170427993702407),(1540,1387141124380270633),(1541,2576059158259565002253967672000516),(1542,136904701567129),(1543,3514649),(1544,544953148775776276),(1545,2080894),(1546,2398315445104255696916),(1547,16980598910),(1548,12544168821175362166809),(1549,12756621797389186936182565645944908841647069529912948860559425),(1550,968376736504160409),(1551,98961750958101),(1552,1121531562246471833),(1553,1121531562246463641),(1554,10330505466592283009044),(1555,136905708282057),(1556,29319144589002841736323097),(1557,9334935305787561246772),(1558,186922681524244),(1559,12544240881519320178708),(1560,866660789736636187310775582740),(1561,136905708085401),(1562,102762421346442267177754644),(1563,102762421346442267177951261),(1564,10330613566177009647636),(1565,9187586534832950550678),(1566,84628386469267435451236372),(1567,1121531560635859097),(1568,1121506819946389657),(1569,37782068178780597851987990),(1570,12987016787981905764384),(1571,869298094323679401),(1572,16846364856),(1573,9076838516946374115497),(1574,983017480915911195768203132934),(1575,1955517018993661739016),(1576,3121433),(1577,12986944727638283100185),(1578,869292046472691846),(1579,2398342471100536193044),(1580,37783433354950489835978772),(1581,9076766473646993752159),(1582,837755301121237020),(1583,309521886043776930732528926745),(1584,1711493761006018629),(1585,1531270608053706772),(1586,12987016787982040080461),(1587,11363649243207575085076),(1588,544997681681211424),(1589,169328482099236),(1590,1531291499445788692),(1591,136904298799288),(1592,12544348973407935283220),(1593,9187383881097264046233),(1594,842274297536200861),(1595,10330559516384881221640),(1596,869295895300251801),(1597,116011094679700),(1598,1396146124611698710),(1599,136903694753961),(1600,1955580069388444925960),(1601,153933305774087),(1602,2398292919958219440136),(1603,193520556695584),(1604,6004202364495146816409497229361160),(1605,1265562078530912276),(1606,102816485318804),(1607,3136185210800812793864),(1608,1711437685778554909),(1609,1711436584387567645),(1610,544988886930464797),(1611,136904701575352),(1612,563000536660877337),(1613,3394583760614417907732),(1614,1139516820946264233),(1615,16711614647),(1616,140203907670214),(1617,1261025489930362900),(1618,10330568524683177787400),(1619,713079154663467799570886598672),(1620,66497856833785376866992273),(1621,1891580571160510556),(1622,136904298799287),(1623,16980418604),(1624,9335119958324179501084),(1625,1126035159055220862),(1626,1139541005369638956),(1627,563016480049242132),(1628,1531270607986597908),(1629,15839567941),(1630,66526023950356),(1631,68727665008732),(1632,69827377963100),(1633,74960337607122625355743297),(1634,153933775577095),(1635,12986944728738533384224),(1636,1080989263283986477),(1637,1540278907021344790),(1638,68727597793372),(1639,10330469437794794242065),(1640,1878069770264944708),(1641,1697925785170124868),(1642,21103076624462356498464516915004047366),(1643,2150158270771006118239079124484100),(1644,14462819353825609121798),(1645,106115489857585),(1646,1531270607113756691),(1647,139104127590512),(1648,99516339626008),(1649,8892344075504718520480),(1650,42041500850799548596761996795868520480),(1651,12885942331),(1652,1139548160853319900),(1653,139104126632036),(1654,6085386431465328322524682710548484),(1655,9408852908468738850976),(1656,980472087565787576298069237766),(1657,1860034480363323414),(1658,564532698138107373520033136656),(1659,3791507817615253956627998588333557120564887568),(1660,170436516528135),(1661,186923151433795),(1662,193520556802127),(1663,14020088513050473832525),(1664,4361195966466576045898066369446022),(1665,1441187618107891729),(1666,1441187617638129681),(1667,554629177676250378731163729936),(1668,594245072691046850945888796688),(1669,628911625031406149845175746576),(1670,12986944728737324965905),(1671,12961311729172319095035640455412973574),(1672,802215371406632653983806726148),(1673,4888538611627161948410177064009781),(1674,123153691680853),(1675,462830544142487055252367311834356084015120),(1676,386269332112014665571836854288),(1677,1711436583582261277),(1678,846827157093744924585674678294),(1679,1148550411970207952),(1680,563017031751573589),(1681,8892344074404871348384),(1682,208922578231418),(1683,572025880273756245),(1684,170159296078386367733228142054230097788934),(1685,17114734823),(1686,572025880273657885),(1687,140204444491977),(1688,1121520015763759285),(1689,84627943648315082530856985),(1690,9187564039927376715936),(1691,1535741218305245192),(1692,8892199939423304261792),(1693,169882935853115),(1694,1531339877957410836),(1695,84633994675830989344940040),(1696,209460522270756),(1697,4612235516959112183844),(1698,14093884496544365551703),(1699,7121294495048188510236),(1700,240188780772717486579109855257),(1701,14499438109751106387972),(1702,9076622342513851834518),(1703,3166831055063889927389216783328923367818444804),(1704,11363649242107861958661),(1705,1107988325019869334),(1706,7969930299079226622021),(1707,102816686710957),(1708,136903694753975),(1709,128654404575399),(1710,176480005865580),(1711,29319587364910404303265800),(1712,1148554809278111897),(1713,10330613546385800347668),(1714,28412966863725374375903252),(1715,1139543209358950458),(1716,1391679361644118066),(1717,1878047777414856729),(1718,250093207596888775321025060889),(1719,1139536612288839724),(1720,1535779155818987590),(1721,29319919496391667547873300),(1722,2028429149014349121198275170451460),(1723,136905707823257),(1724,3579060210200169848857),(1725,1540340480276619286),(1726,84628386370166254490329113),(1727,2576170576490284032236265043787782),(1728,119686534126683053747314694),(1729,1540282755446382662),(1730,13577835024694687432752),(1731,1582216129874555527191914881269764),(1732,15302631621),(1733,1121531561642483865),(1734,1582191373794627758048966672064521),(1735,208915598811243),(1736,517249969199395741771411336494911381028870),(1737,2576128490155799620174094574682118),(1738,12961311729173830436795617726582358022),(1739,13208620918393862373446),(1740,136904701305001),(1741,2398315440155648008200),(1743,1148554808674230453),(1744,172883548936859856139349576916098223366150),(1745,1441205211434917905),(1746,136903627645081),(1747,435579043897361967706576557386363226685446),(1748,980563363679120080605477978178),(1749,4612231007312170688537),(1750,136903627448473),(1751,170158797617887948390144828080598986915846),(1752,118780098020886115820675078),(1753,7971680246349215079729945590693894),(1754,136904701427878),(1755,103366957998189880329822233),(1756,75264524615074624495222936),(1757,119696643086575924498661382),(1758,12987070831177568526368),(1759,106390084249006641368277017),(1760,1121502422235496605),(1761,6288240240178592523154040880807956),(1762,14757962764753532796958),(1763,1582203757426076486034534661431300),(1764,1441205211434975257),(1765,208915598762029),(1766,1085498367919104169),(1767,111225861386506745001148464),(1768,1585320401456734217),(1769,9298280534815584616572),(1770,982954919004746136508650536964),(1771,1387137825643929619),(1772,8053089726611606117099180201844742),(1773,1040432131183288473),(1774,983017480915911189170462179332),(1775,17114816570),(1776,7969822189595405746312),(1777,2555776746237655846213994112163846),(1778,208915598762085),(1779,114860497212369227316109332),(1780,1148557008569860269),(1782,83566440718357),(1783,101166412513425),(1784,12544348967910376710164),(1785,1391681010508931092),(1786,1112489721328312415),(1787,828761848849604756),(1788,1878069769794969629),(1789,1148555360443703471),(1790,16783227644741282626526855608829870089),(1791,1121499123834855581),(1792,139104999669853),(1793,139100771754138),(1794,12483289153),(1795,1139514621721305153),(1796,9187487458390128197686),(1797,4612172453921891262489),(1799,16711614590),(1800,1711437685778685997),(1801,11363649242107862163476),(1802,37783433354947741056475161),(1803,1720444885033402462),(1804,900821091886612632),(1805,208922578247805),(1806,6899911046516270407833),(1807,12986944727637813633041),(1808,1605732),(1809,12148170810),(1810,103366442524730),(1811,1139536612960370788),(1812,9076640358562769789097),(1813,6789226075724600008856),(1814,13577312605488510410769),(1815,563003285439946777),(1816,2555821323262962247516906628186118),(1817,84628386433217747979804692),(1818,1139548160450330797),(1819,1139543212245393589),(1820,8032626513990533241755717719015430),(1821,139104126631980),(1822,9408668240540568248489),(1823,15503646889),(1824,12148170806),(1825,16711876734),(1826,3579060210200035606557),(1827,1148553159808393271),(1828,119988322805682997972582406),(1829,1711436585126076493),(1830,1711436584656314445),(1831,1144039661892304961),(1832,1744480360882367976155257424183302),(1833,12214853697),(1834,126041880303552395066245140),(1835,15385147566806989971476),(1836,9187564022333042925728),(1837,103366643851412),(1838,103366240927802),(1839,10330613552982870114321),(1840,1720444884831944751),(1841,12544348973407935168532),(1842,119988322805688496067747846),(1843,74357424408490929508909206),(1844,1531274456545304595),(1845,12544200348022960726041),(1846,154484940767252),(1847,3568538480744022923295058299559571949009215494),(1848,1878069770264682516),(1849,139104999809212),(1850,136904701288617),(1851,136903761911961),(1852,1080989268317175849),(1853,131956697792553),(1854,131956832239784),(1855,1080963974650789953),(1856,9150269673679700271125),(1857,7971828801270250571536676159537156),(1858,1391629878721429524),(1859,136354744041556),(1860,900819987810664489),(1861,1080973869248733225),(1862,8855446060663363838064),(1863,1117024664285413488),(1864,37782916796572980434305056),(1865,136904298930375),(1866,1121502422705283250),(1867,90673421260580225223573545),(1868,846777347407757481),(1869,144294678971646624732516993322805295824902),(1870,106115422920873),(1871,842273747780346025),(1872,572025880273756189),(1873,1012664271464551554390421651462),(1874,9334894775594569318548),(1875,1139540463197839517),(1876,846777347407552660),(1878,1387137825308483604),(1879,842272647731716249),(1880,129757741678792),(1881,119688341966159518873493510),(1882,1139540462862295213),(1884,103367843513969610435764297),(1885,90678180443985650374705164),(1886,7121289990348714778777),(1887,869298094323679385),(1888,1711436585461456925),(1889,11437229051169701388310),(1890,1711436585461579853),(1891,12618036868861838114889),(1892,12064467880474358890500),(1893,1441214007527866385),(1894,1441214009675620369),(1895,1139548160517480635),(1896,136903694672041),(1897,102762421292397422382063641),(1898,76473782453557429707505708),(1899,139104127590444),(1900,9298136362446528184406),(1901,76775977105068579482165449),(1902,136355280519268),(1903,1026938376207122473),(1904,229263543361661),(1905,279800140950478200850467782681),(1906,84628386424216047893815318),(1907,9224480051020600803506),(1908,619044377214668071320329609394),(1909,41376846144461750969346174900471300121),(1910,1121505171081592934),(1911,16845856894),(1912,126457260343397),(1913,11806425167262682292249),(1914,1950087779065372713),(1915,16711983319),(1916,12349530247),(1917,631425893412236701799384973468),(1918,1135032458745028649),(1919,9408924976504311513222),(1920,1108004270019068039),(1921,9335178527112722489501),(1922,1148553159004086455),(1923,1932097572764876880),(1924,7140240110045289805723028817510416),(1925,125357748330537),(1926,37782068178774002191540244),(1927,9335178504020159602842),(1929,1107988324952621206),(1930,9335178522162772680816),(1931,1134960438115999769),(1932,140204511600726),(1933,1040432131384483990),(1934,136901614297112),(1935,1121523315909263513),(1936,9187518999530573209753),(1937,905319193217540233),(1938,74355727132375419045748880),(1939,140204713099502),(1941,6420192104062886551686),(1942,1121531560635736217),(1943,972888033719287942),(1944,9076766461001670779033),(1945,1441187617906696224),(1946,29319919496391667548069917),(1947,119311441272952),(1949,38386973832974677137858589),(1950,614072665575086753199860228125),(1951,69827377766487),(1952,4237577169921246848400250581401117624841248774),(1953,1139545958205767814),(1955,1139537711868608695),(1956,63473212966840620113051787593081520194),(1959,4624919275122187887796184913813557),(1960,139104060145851),(1963,1134976933206696021),(1964,12986944728738600329247),(1965,1139537711868600470),(1966,76472638611294281497002132),(1967,837768495260770356),(1968,98966516473953),(1970,139104396091436),(1971,102263104897089),(1974,900805695501574172),(1975,76168082591896315026382876),(1978,188030850342919),(1980,12618144956902162473030),(1981,1441187617906622481),(1982,1697908742404325398),(1985,139102986395805),(1986,7896017197250642714710),(1987,188022797295623),(1990,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x300c15880df0915 0x2ffc4168a730e56 0x217c47586850152 0x6240c0811111ba) (w 0x11ac1ba8ce502da 0x3d460d8f850a22 0x129c181826d05ba 0x278400a89b90092)) (q (w 0x160e02485829837 0x319434d869d1b25 0x28142c18a3104e6 0x1fec49b8f7517aa) (w 0x20b441b8c0310a2 0x38a43d7427380f6 0xc0c139880917aa 0x28c2139c82d1806))) (q (q (w 0x144418185830b2e 0x1a12139c68504e6 0x2c765ea8583963a 0x83a672ca2f0a22) (w 0x334672827305ce 0xbc072826d094e 0xc0c4dc80491836 0x3d5c072c9e1002a)) (q (w 0x185c4ce8a3284db 0x54072826d14ba 0x10c0ce811081cb 0x9ce576811084db) (w 0x2232173c59d1531 0x2c4a072cb3701ca 0x241c00a499d8be2 0x39425989078576)))) (q (q (q (w 0x286c57388ee9373 0x22342358d7295db 0xd0c75480a9172a 0x35ce30b88fa9837) (w 0x367641b87fb15ce 0x36745138c9111d9 0xc0c70e8aed1836 0x20dc3fd882f1546)) (q (w 0x314136827295db 0x2b9c4c8426d8606 0x2bb41368c5d06d6 0x12434288370ff6) (w 0x26e400a89071416 0xc0c08289e101ca 0x2cdc07282bb002a 0xc0c34440e593a2))) (q (q (w 0x304c0728675002a 0x3961d28474802b 0x41613881cd040d 0x9b633583a50bfd) (w 0x242a139c50f198d 0x23e223ac9e10b3e 0x1a144f045ff9e7a 0x32240b68bf0920f)) (q (w 0x26e613881cd1e66 0x2ffc0e98ddd1899 0x28544f188a71cde 0x6041c5827d1922) (w 0x2bb615f8f429417 0x20225f8c08d0a75 0x45c08a82610122 0x3a437d4091857e))))) (q (q (q (q (w 0x306e3408f308df7 0x9b6074826d05d9 0xdcc6c08eb30715 0x31341588dd698bb) (w 0x3a40724c4d98ba 0xafc3558bc50d02 0x26e262ec7fd0692 0x22324dcc7610f3e)) (q (w 0x3174663c00b1a4e 0x24d41984c5d802a 0x3db407482bf041a 0x23b26c0c6ab068e) (w 0x26e446d8d811ede 0x2374477867f01d2 0x11d400a8c5d11ea 0x22324dcc839057e))) (q (q (w 0x14447ad80cd17aa 0x11d44168c030fe6 0x3d42da874298bb 0x31744a7848505ba) (w 0x1d0e34289b908ea 0x280444589c71899 0x32544dccad50f3e 0xea41d68c2a9403)) (q (w 0x11a44a8847b188a 0x13842858497041a 0x20bc543818115ce 0x255424bc8370ff6) (w 0x25744ab867f01d2 0x282a615c8391402 0x2a8c41c8ad50f3e 0x32444b14a0b905e)))) (q (q (q (w 0x282e4178aa31416 0x31a449283471e29 0x321c2688c4d1e66 0x144429c8f87126e) (w 0x282c3558c2b090a 0x300c3cf8ad50ff6 0x544168839106e 0x11d43a186850302)) (q (w 0x1d0e70282bf152e 0x282e13e818916e1 0x119c5ea872d0145 0x3dd44c686ad1326) (w 0xdd41b98a0b06d6 0x20b46018f6705ba 0x11ac4d28ac88d5b 0x1d0e3a1890a952f))) (q (q (w 0x541a48bc501c9 0x1aac15f80e90d02 0xdd46ca82d081cb 0x23ac1b98a0b0596) (w 0x20e456a8a0110be 0x280424b88dc9403 0x5461680e514aa 0x1a043a180a908ea)) (q (w 0x22344178a8701d2 0x1d0c05486850f0a 0x125e0ea82d081cb 0x11f23c2c83915aa) (w 0x1aac054846b1c02 0x1ff41a4882f150e 0x16c447b4a01911a 0x23743c28f4f170e)))))) (q (q (q (q (q (w 0x2a1c59f8ae70752 0x144441b87fb105e 0x26e447647859f0a 0x2a4500878512aa) (w 0x1a1441c80e50e86 0x3d43568f5e8f0b 0x396342878501ca 0x1ab65108d2714a5)) (q (w 0x28ba072c0e5198d 0x288460d8ae70a22 0x20dc3fd8f4711ea 0x1bea3c2c68505f2) (w 0x33440046fb8cfe 0x1ff478d851106d6 0x20b460189b50df6 0x1e163c2868505f2))) (q (q (w 0x20b46018bb91a39 0x1ab433f86fb0d0a 0xaec17c80c50f0a 0x1d0c23a801501ca) (w 0x3132072c9e11216 0x11da17cc79f15aa 0x39459b4475899e 0x5434640e593a2)) (q (w 0x3960728675060e 0x1b1c66f85991531 0x27d2267c6ab0692 0x1245ad46ad8b3a) (w 0x9b6181826c8df7 0x25723a1caed1c09 0x3be43a147858b22 0x1bea3a1c0e50606)))) (q (q (q (w 0x98479548019df2 0x19843328bc50232 0x123c1df89ee84c3 0x4fc07249b597aa) (w 0x5140a186c8827f 0x26d406681170232 0xc0c00a87fd0a22 0x20b4601866101ca)) (q (w 0x26d20a1c6810d0a 0xba406687fd0a22 0xc0c1a48bc51012 0xb434086610cca) (w 0x3ae44c541458086 0x5143d7836b1322 0x20b460180e50286 0x2e920a1c6810d0a))) (q (q (w 0x144454b899909a2 0x288451789f706d6 0x20dc3fd86610286 0x1a04342882d1806) (w 0x133c70241438e86 0x50e0a18a511492 0x12409f802f16b5 0x35ba09fc01501ca)) (q (w 0x265c4c68bd51b42 0xb7407a813f1322 0xdac2888c031f0e 0x3cba09fc685105a) (w 0x4fc3fe4145914a 0x21b4797413f8d02 0x50c0248145027e 0x1a041e580e5002a))))) (q (q (q (q (w 0xb408b413f8e86 0x2d9c0548091022f 0x266459f80cd0692 0x27dc1b583ad19ca) (w 0x2a1c2c88a21145e 0x198400a8685105e 0x24634080e50606 0x29440a1c59313f5)) (q (w 0x227413040918122 0x33944cc80cd0692 0x542c88a2106d6 0x39404880490606) (w 0x1d0c09f89e10d02 0x17fa09fcf610123 0x1a0409f8a331bea 0x39471f80910e86))) (q (q (w 0x27444f08cc7166e 0x54072830315d2 0x4fe3568a488123 0x4fe09f85910285) (w 0x294452285a913ed 0x200209fc853027e 0x4fc00a80e50606 0x50e0728b7f027f)) (q (w 0x10c09f867f0fb1 0xaec0728143005a 0x540488b030122 0xd9c68740159826) (w 0x2460ec82d08087 0x1462072c27916e1 0x1bbc38c413f88da 0xdc41b589668287)))) (q (q (q (w 0x25cc6938980828b 0xdc44b7426192fe 0x133e1b8897485d3 0x394a2ffc37112f5) (w 0x2245f84015802a 0x1ab630480c28113 0x3d72377c2bd15c1 0x1aac58947438256)) (q (w 0x200676483c28f5f 0x3a9237ec0c50df9 0x5459b49b5857a 0x26e60bb8ea2802b) (w 0x2baa500c0bf1511 0x21c29e4a21857a 0x2a5e2378c9a94ab 0x132a570c3c71705))) (q (q (w 0xd745c24ae99546 0x2b1e0588ac695db 0x15ba581c8390d09 0x112437c4b5b99be) (w 0x1a8430e86e31036 0x2d9e5f487e68dc7 0x2dfe4f186930e2d 0x2e0e40f81c90591)) (q (w 0x1c823a1c3490e85 0x3542390c35b018a 0x23429e4b858182 0x2a5e0588a96970f) (w 0xecc5c28acd0905 0x144c7ac4ba58182 0xecc5c88b849773 0x1c845ca4b858182))))))) (q (q (q (q (q (q (w 0x79e0db81e68e43 0x2e464748b5f11dd 0x2f160058d2713c1 0xb6c5f8c0c51729) (w 0x151e15585469837 0x2f2615c6170ff9 0x313638c86f51bb2 0x317655d8aab16dd)) (q (w 0x2dc200ac0151825 0x1bac38c818904ee 0x3146fb4cc78392 0x222c772885a99cb) (w 0x306445e488b804e 0x343e1cf839b138e 0x374268ec01516c5 0x1ca402080611362))) (q (q (w 0x30641d986eb0e12 0x197415782b11da6 0x14ec7bc8c008767 0x1e8c1da83db07a6) (w 0x4c37586e70e52 0x197415782b11832 0x17e405d8b629363 0x300644680150d0a)) (q (w 0xdc40ff83b31361 0x29a46028ee516e2 0x20b4601818718ee 0x2a1c41c870515aa) (w 0x1a1441b87fb105e 0x223426e8d1d0767 0x2a1c4458d0f1802 0x1a1441c882f0e0a)))) (q (q (q (w 0x13447c149b1802a 0x40c0428bfe9803 0x207c6008bd916e2 0x17e432e8c19003e) (w 0x20c44ca8a7305a2 0x20bc56a8705150e 0x287405d86851072 0x232c50389cf1126)) (q (w 0x26c64f080151362 0x38c50ec2b1152d 0x36ec288872b152f 0xf40e389a29803) (w 0x4405d81d50076 0x234c69388d49aa3 0xecc26e85f89adf 0x278c4538a5d0d0a))) (q (q (w 0xece6b78e2f0176 0x372c0ee8d0517fd 0x207c37387bd0eaa 0x30645f1801f0ad2) (w 0x2b545438aa305a2 0x135c2748839105e 0x1a1432e82af0562 0x2ec5398a951932)) (q (w 0x273c4498a3f1482 0x541d988cb140e 0x39521d9c88d1362 0x182c365475594e2) (w 0xec424148cb89fe 0x33461d88d89363 0x290633a8c391082 0x2a5a61dc4050a05))))) (q (q (q (q (w 0x14e254bcf3b09c2 0xe2c4458c391802 0x2bc3cc87330fee 0x1aac05d80151c02) (w 0x34740c3836b1626 0x2902600c37506e2 0x75c3cd80ab0e6a 0x23ac46f88db1de6)) (q (w 0x138415482af10be 0x2bc5348c051a1e 0x290605d8a71150e 0x2ffc46d872b152d) (w 0x3bcc4458c39190e 0x1e6439987f71d9a 0xdc40c380bb1482 0x23ca520c37306ea))) (q (q (w 0x23dc46d8ce903b2 0x2bc60284d109c2 0x23626b7c0bb14e2 0x236c60a8d819432) (w 0x2ffc3958a9711be 0x30e40818c87010a 0x1ccc3fb838b1116 0xd245208d6f0f32)) (q (w 0xdc41ba8c01068e 0x61c1b58b130d56 0xecc00a8d1d0176 0x399460243b393a2) (w 0x39cc61d488b94d2 0xecc4464a418d92 0x33fc6c78dae8767 0x29dc0c188490996)))) (q (q (q (w 0x1a4c05d8c0516fa 0xb2c26b8cd6952f 0x100a600ca711ce2 0x2ac57f8a7709ae) (w 0x174c60087991a0a 0x2aa201c0bb0bbe 0x213c3cf8ad51a0a 0x71c0e9840317c6)) (q (w 0xe40814403952e 0xecc78b8d1c952f 0x2a8c6e58c008767 0xece1d989d09877) (w 0x3a6a66bcdd10201 0xecc4464d6f9b96 0x1c343e543b3966e 0x32e41ed84530082))) (q (q (w 0x120c29e8103010e 0x21f43e58f0887b7 0x2ecc134470d8df2 0x2b3a1c0caff0702) (w 0x1d543fb818514aa 0x1bba52ac0bb09be 0x11a423588c90d02 0x2baa377c0a908fa)) (q (w 0x253a567c2bb05ee 0x4c1ed4aeb8766 0x299a1edcb330206 0x38c08080fd001e) (w 0x14442278bff0e56 0x14e429e8e690b5e 0x1fec4178a870e0a 0x1a1441c8373106e)))))) (q (q (q (q (q (w 0x2ece1ba8371030e 0x1cde45187371989 0x274a65ccab31691 0x36561d0839b0ad6) (w 0x1f2c537803d08a5 0x31a45d94d9d8df2 0x196438d4bb3830e 0x1044111847b0cba)) (q (w 0x29bc6ce81fb07e6 0x4045b88db11766 0x1cac3b380e31872 0xdc45ff806b0e32) (w 0x20d41b9837506d6 0x39a467d88390e0a 0x14f4643882f150e 0x20dc3fd85390a22))) (q (q (w 0x2dc238dc1870d0a 0x1fec29e871b011a 0x27840c38685106e 0x1c6e68e81870e6e) (w 0x1c6c26887af0d91 0xf7c229471b86d6 0x15c10d823b0baa 0xcba2eaccfb10fa)) (q (w 0x85458986ab057a 0x175420b84150476 0x1f2c29e877106d6 0x40437f870f0df2) (w 0x30e46d880b9016a 0xdc45ff872b01c6 0x1c1473485390a22 0x20bc5438cfb1072)))) (q (q (q (w 0x321c1ba83730e32 0x61c34288370ff6 0x9c41ef8a66882f 0x30e408080b9082e) (w 0xdc45ff872b01c6 0x20e4382837306ea 0x321c4178a871cd2 0x1fec29c85110a7a)) (q (w 0xf7e0c38685106e 0x8ec2e88f511625 0x1ca43f08db10436 0x204081810101c6) (w 0xf7c2248277010e 0x9cc29c853d0a22 0x1fec67d8e69190e 0x20dc3828771150e))) (q (q (w 0xdc43428839105e 0x61c39b837506d6 0x1c6c68e8aeb13c2 0x1b2c10a8eba84e7) (w 0x2c4c35582bd065e 0xdac05c805707bf 0xdcc37f870f09a2 0x346c3441786ea)) (q (w 0x105c08183df0bab 0x13441b9837506d6 0x1dc438284dd09c2 0x20dc3fd8c871072) (w 0x397220bc1870d0a 0x1f41ef47af86d6 0x105c3d780a90206 0x1c14268836b030e))))) (q (q (q (q (w 0xf7e34288390ee2 0x1b2c10a85d1047d 0x105e35582bd065e 0x241415d82f705a9) (w 0x2e402b8417028a 0x2c4a3d7c36b0152 0x1ebc08185d5082e 0x9dc13886ff0e1e)) (q (w 0x1dc43fd8c8707be 0x1a1441c88370e0a 0xdcc1ba836b030e 0x278426e84e109a2) (w 0x2bac39b871b04e6 0x2a0a139cd1d030e 0x2b944d543df857a 0x9cc5758371082f))) (q (q (w 0x1c6e0f687f284e7 0x27445758e0704e5 0x1ebe3f68c6c84e7 0xb6214ac2950ca1) (w 0x9cc5e247ed99c2 0x2ece30b88c890fb 0x27f254bc0b9152d 0x355c5a44bc597ae)) (q (w 0x1afc5528dc89a3b 0x367617d8e52954b 0x2ba626f8ae90fed 0x34761b58d1d1625) (w 0x17542ec821b047d 0x36c4020844516d2 0x30e408080b50172 0x1c64385872b01c6)))) (q (q (q (w 0x33ec734827117fe 0x1dc43e88dc9198a 0x213c424879f0e0a 0xdc43498d1d0d7e) (w 0x14f4643837506e6 0x36fc28884df030e 0x86c0468aa48437 0x61c6ce8ae90a7a)) (q (w 0x137c34983b3129e 0x2d8c367838710fa 0x86e3678387002a 0x2a43ec0271ca1) (w 0x1b3c1c382730436 0x1cfc1b984668437 0x22bc237883f024e 0xb4c054834118e2))) (q (q (w 0x216c19482bd05ae 0x1f4442787451186 0x21343fd8bb91092 0x9a470284df0996) (w 0xdc445b8afd0152 0x1f443fd88c11c3e 0x2324424884d16be 0xe1c00a86170996)) (q (w 0x21f2139c4df0d9e 0x11bc6e48c39011a 0x2dac04d87990e66 0x36fc29e80a90a22) (w 0xaf457482d7190e 0xdc41b983751626 0x61c26f869306d6 0x234a139c273011b)))))))) (q (q (q (q (q (q (q (w 0x1b3c00a883f9982 0x23413984df070e 0xbec1b888b6811b 0x2341c386cf002a) (w 0x1b3c1c38015107e 0x21f4080427389be 0x34146e48e6903fe 0x21243cf87050fa2)) (q (w 0x137c30b84cb109e 0x284c17b891f030e 0x137c35b8cc104c2 0xdd41b983711b3a) (w 0x242c17b89aa84c3 0x234130821a907f 0xe1c1d9894f04e6 0x8c41c5408d8d9e))) (q (q (w 0x1cd43a0879b0272 0x13840668c390e66 0x250c5ec88fb13aa 0xcfc1a088d51302) (w 0xb5c16980a90686 0xd0c20b4261857a 0x2c4c13082fb1302 0x2a130c37106d6)) (q (w 0x9ce1b58b131442 0x20bc5438e010ddd 0xd0c355868505b2 0x5446a88b711a6) (w 0x2dc2169c2bd070e 0x20e4382810303fe 0x23ea1d9c1870d0a 0xecc05480b51586)))) (q (q (q (w 0x321a377c2bd14ba 0x27824a1c8370ff6 0xd0c16c80a90766 0x98416982bd0dde) (w 0x2341b88387002a 0xdc441f86cf0436 0xdac589808d04e6 0x86e00f8482811b)) (q (w 0x234367838715d5 0x91e123832c811b 0x1c62046c08d13a1 0xcfc45942618306) (w 0x11bc09342739172 0x19fc62542d38982 0x24141a088d88767 0x1bbe26b86be8983))) (q (q (w 0x1f82552c46b1d8d 0x20143f94ae989d2 0x2bae1e58b14900b 0x2b2c4938ce511bd) (w 0x325a57ec6931c22 0xeea577caef1d26 0x213c5654b159702 0x2d8a5b4c69305f2)) (q (w 0x2e0633a808d1842 0x302a5dccd311d15 0x1e6c16583af1a0a 0x1ccc39a8a7117a6) (w 0x2ec6a980cd01fe 0xf4507889f13b6 0x257c16389f91c0a 0x19d4046859b1772))))) (q (q (q (q (w 0x363c6004b819702 0x16cc4fb4bb99546 0x2345c08a4f058e 0x16644864a4f8cea) (w 0x2f6662880fc9703 0x247448d82c71701 0xb1e0468675149e 0x246e73f859b0fe5)) (q (w 0x246a527c59b0bfd 0x100a163c90b058e 0x100e13f837306ea 0x28344eb895d119e) (w 0x293c183859b1136 0x3002163c2c71b3a 0xe2c5be879903a6 0x4940528a689237))) (q (q (w 0x210c42784c315aa 0x135c236873b0d7e 0x246c0c18d930e32 0xdac05d8b690d26) (w 0x3012052c37506e6 0x2b546828a6919aa 0x39c44278799024b 0x130e05d86930d7e)) (q (w 0x13a430d86d30149 0x333c05540a58986 0x74c0e38a710e6a 0xe2c5be87990f36) (w 0x246e1ba83730176 0xe4506cbdd1911 0x1454235865f103e 0x214460787010daa)))) (q (q (q (w 0x1de43c0877f15aa 0x1a4c046852d05a2 0x11bc6b4465f8176 0x71c724881f0156) (w 0x1fd432f8a4f83a6 0x2ffc6c986f90aae 0x1a4c052891b0306 0x135c274837506e6)) (q (w 0x2a5c1da40a58986 0x2aa436a8515167e 0x1de43c08851181e 0x2ec34982d11456) (w 0x186c2ab87f5149e 0x2ffc6c986f90f4e 0x135c052827d0712 0x2c4c15f84c309d2))) (q (q (w 0x14b41b5837306ea 0x29633a8693011a 0x207a13ec2c7165d 0x2dc5dc42c7803e) (w 0x242a05bc38b0f32 0x166c529427d84fa 0x9f613e8a591242 0x274a32fc3071169)) (q (w 0x3c7c5b1491b8b4e 0x26ac13e808d1e3a 0x318c2284a4f86e2 0x332c36980f70c86) (w 0x255c5b4c46b0292 0x1be45a38edb0f96 0x34141c585b312a2 0x300c3cf87d10eee)))))) (q (q (q (q (q (w 0x210c42788491096 0xdcc13f86710d7a 0x2bbc17d886b06ea 0x14b42bc85a70fce) (w 0x29e4367808d0d26 0x25d2577c5a70fce 0xf0c4b78ba716d2 0x1be43d887cb0b66)) (q (w 0x1f443bb8d050716 0x21244258c030f3e 0x1a4c35e8843109e 0x21bc1ba837304fe) (w 0xdc4046852d0af2 0x169c577897914f2 0x293c13e83710ce2 0x246c44b840284fb))) (q (q (w 0xac40e988268807 0x34145348c05055e 0xdd41b9879f15aa 0x246c4278e1a9237) (w 0x293c13e85a70806 0x1ddc6c28a0884fb 0x10e443b88590b4e 0x1a4c13f827d0866)) (q (w 0x2b544188b1284fb 0x9f613e890a8807 0x2cba092c79f0249 0x33c213ec00b04fa) (w 0xc4c347485982e6 0x246e45b8947095e 0x19d4548865f0d11 0x197e04683711236)))) (q (q (q (w 0x246e61389bd15c1 0x5e405a8bd91595 0x17fe2d085fe949f 0x36e253ccbdf05d2) (w 0x29e4577c4ab087a 0x197c07a808d04fa 0x234548891a8cbf 0x13a457f491b8ce2)) (q (w 0x246e48d894e94f3 0x197a5b4c31d0d11 0x308a32fc90b1236 0x2345b1891b8cea) (w 0x25ee2d0897a9703 0x10d421c843710ad 0x2e0457085fe90af 0x230448d82e88bff))) (q (q (w 0x2344de808d0bfe 0x291444b80a485d3 0x213c6308c188bff 0x11ac44d81250fae) (w 0x16b42ff85a1145e 0x281423588568bff 0x226e2d089d690af 0x226c34988570bfd)) (q (w 0x25ea2ffc08d137a 0x17fc4de84cf15a6 0x25ba267c08d007a 0x220c4f58371014a) (w 0x133c4fb8ef1137e 0x303c3808a0c814b 0x28ac3c0877f0712 0x133e01e80bb180a))))) (q (q (q (q (w 0x213a2ffc5ad0fcd 0x17444338be3024a 0x133c0e6856f1566 0x2bdc2c582e50ce2) (w 0x29433883c70bfe 0x215a172c08d137a 0x5b45b944cf937a 0x52461283e10a16)) (q (w 0x1f3439987b31396 0xe6c6878bd3137a 0x2ec07a839d073e 0x2da20a4c03d0ce2) (w 0x1344267814905ca 0x1a4c04683871932 0x29433880f50586 0x37942748dae814b))) (q (q (w 0xdcc1ba84c31a0a 0x301453b879b1092 0x318459f414983aa 0x27c409287d7109e) (w 0x220c0a489f5137a 0x2ec05289eb137e 0x197c13e808d05d2 0xeec12f8d34814b)) (q (w 0x31bc1f183eb0216 0xc7421e845d0956 0x31bc1618387195a 0x205a0a4c08d0956) (w 0x59c1528145068a 0x141c29585f500ee 0x11469a8551098a 0x19d41f583b70216)))) (q (q (q (w 0x309c5eb8aef087a 0x12ac63786cf070e 0x9f4052814908ba 0x2c485865f011a) (w 0x29627e8f82808b 0x42e27e835d0d99 0x2eea0a2c37117c9 0x5261a182bd014a)) (q (w 0x250213ec5b31cf1 0x1cd40e6879b15b6 0xa9601e8d331b36 0x1ab415285b311ed) (w 0x9f613e8e05014a 0x9f4152ca850fcd 0x23402281450b5a 0x394a022ca9905d2))) (q (q (w 0x2340228c270cea 0x216476540459216 0x29a20a2c81f0156 0x5cc130427d8556) (w 0xb962c9896e84c3 0x394a174c59313e1 0x22d2022c0451432 0x2c4a1dbc31b0622)) (q (w 0x29447744c386f6 0x2a245668c2e899f 0x14ae30280c28a0f 0x214a2fac3111c31) (w 0x4522ffc31118de 0x9841c54115818a 0x1ab602289e08cbf 0xaec45782730fd9))))))) (q (q (q (q (q (q (w 0x1ece2d886ac84e7 0x215e59787ed9216 0x1eba44dc4d11591 0x1ebe34d869d0caa) (w 0x22d248dcd2d0d59 0x19fc3f9427384e6 0x9cc1818ef90fb2 0x165c1c5824500f6)) (q (w 0x20e43cf808d0a5a 0x1a4c416885110ee 0xafc4178aa31c22 0x253475788bc84e7) (w 0xa046c88d191266 0x251c1878afc8fb3 0x1f64139497b916e 0x3844416885110ee))) (q (q (w 0x2a8c6c7869319fe 0x330426b8b13105e 0x307443942738d0a 0x9cc3ecc85b1eea) (w 0x20bc6018aa312f6 0x1ab448d8685105a 0xdac1b8837306ea 0x19fc175427390ae)) (q (w 0x25ee0c18b709237 0x219c49689331b22 0x1a144178aa31b1e 0x24cc41f8d569267) (w 0xdc40fa8cc109ae 0x214443b837506e6 0x2a8c67f8e11105a 0x253c3498685105e)))) (q (q (q (w 0x2c4c42b82730d5a 0x2e4c67b427386d6 0x2b0c46d415d82ba 0x51241fcc8d057a) (w 0x92c4674145855e 0x22f46ed89d68497 0x1b5466585149267 0x16bc31b80a30786)) (q (w 0x1f8439787ab0fde 0x214443b89330f86 0xafc342882d1806 0x33fc1b8808d0a5a) (w 0x135c5f18d8f0d26 0xdd442285970996 0x132c71f89988997 0x1ab44d5836b0b2e))) (q (q (w 0x132e1b8885704e6 0x11fc6c7801f1801 0x21dc6028c831a1e 0x2b543828a871546) (w 0x20b441c882f10a2 0x3264342865d09d2 0x132c07a80bb14e6 0x9ce13986930d5a)) (q (w 0x82c6f782871011 0x2c1398b2e8417 0x132e1d4889a84e7 0x14560bc80b501f9) (w 0x19740a2801f08fd 0x2b543cf8a73180a 0x1a144178a871072 0xb1c16541458176))))) (q (q (q (q (w 0x13444d0472f817a 0x226e0be838a90af 0x3ac40449d78502 0x17c44a740eb805e) (w 0xdac488827316c6 0x2b3c45a45f18d5a 0x27ae1818a209223 0xecc4f5859712b9)) (q (w 0x244615f89110606 0xecc4aec5971331 0x22e44a483030576 0xdac13985f11222) (w 0x33cc46445f18d5a 0x29cc59a882d0cba 0x23040f686850146 0x165c2d788cf168e))) (q (q (w 0xdcc1b88bff0e56 0x16c445880bf06ea 0x2dc2051c85b1186 0x28e051828102fa) (w 0x24b467a88570901 0xe6c1f783f507ee 0x2fc17c81cd03aa 0x215c47f48c38d56)) (q (w 0x1cbc0eb89190902 0x230c484883d189a 0x1aac1ba837317fe 0xac4157865d05a2) (w 0x20f605f8ad50596 0x20f242bc5b110c5 0x195c43b885713ae 0x1e7c56a8a870596)))) (q (q (q (w 0x20b441c882f10a2 0x230e05f82730d0a 0x24cc517872f167d 0x20bc5438bff0b2e) (w 0x2b54165865710ee 0x20b442880bf1072 0x28c18183b30d0a 0x300c3cf87d913ae)) (q (w 0x3074342882d1072 0x28c1b582bf1186 0xdac58986ad0be2 0x13444d089268147) (w 0x393c40f848103ae 0x2ffc626872f017a 0x25c41ba83730d9e 0x259c355886f12d6))) (q (q (w 0xb2c32e837106d6 0x28c72940bd817e 0x2c415882ca8147 0x1f662d8890a8be3) (w 0x230e4798be911b5 0x15ba467cb671691 0x92c46683490882 0x92e15f86ab115e)) (q (w 0xc0c220c3b30fe5 0x165c2d1824b1223 0x1ab413986cf057e 0x26ac70287ed0146) (w 0x17f400540a386e2 0x1fb6302800a8497 0x31e2496c6ab1d9d 0xd2c5ab49338616)))))) (q (q (q (q (q (w 0x18ae33b862a93af 0x3c4a4f5c67b1aa5 0x19bc7934a0d8cf6 0x316062894e945f) (w 0x1aa2561c3531bd1 0x19ec78246a989ee 0x2b3e3328ad8959b 0x1b2256cc6ab1e1d)) (q (w 0xac5a34adb8d4a 0x232e1ae88ca95fb 0x17525a3c3031e49 0x3be4680407d80fa) (w 0x9b6340826c8bab 0x1b8a340cc87142d 0xe6c39744398872 0x1cbe34987ae8dc7))) (q (q (w 0x1c323d7c0251aa1 0x9403e470d99fa 0x285e253826c80fb 0x35ba5b3c0c11d05) (w 0x75c6634b6984d6 0xd241a388da96e7 0x1c9623687249703 0xf92051c6350145)) (q (w 0x3c847684b939e46 0x2ee631a8272974f 0x26aa5ddc2f71779 0xaf41b8890b1d32) (w 0x1ece5dc87b30686 0x38125dcc2f70765 0x136409347b38f66 0x14409a8139177b)))) (q (q (q (w 0x5e4445873d17fe 0x1cf61ba85f1016a 0x21da3d9c7b3129d 0x28443e4bd98cae) (w 0x2f640a24bdd82ae 0x2b54416885114d2 0x3d44178a871a1e 0x20e438280bb1906)) (q (w 0xbca051c0a30d0a 0x1eca0a2c67f03da 0x1ab41ba83730146 0x1ab6770882e8147) (w 0x42a3d9c4af0029 0x365c178410b8c0a 0x332c55280cd0da6 0x1b4e1df8c03100e))) (q (q (w 0x2baa5efc2ad1625 0xc0c0248c1d0766 0x1aac4d04aeb895a 0x116022888c9343) (w 0x1de25f2c4710915 0x92c2b64be98e2e 0x11602289e08497 0x300626b846d0135)) (q (w 0x302e2f585d90f85 0x309454b80ad0ded 0x2f4c1d78c3a9843 0xbdc63a43af8176) (w 0x13546054bd3857e 0x30e674489029847 0x2f9a47ac5a111e9 0x28c5974c3b83aa))))) (q (q (q (q (w 0x313607a8cc29897 0x31461a0833f11b5 0x314446e83451249 0x31bc1888aee98c3) (w 0x2c965928f3295df 0x31d61f4845f0095 0x1b2a63cc36512ed 0x15aa644c6ab0686)) (q (w 0xd044774c978cb6 0x16a44604cad9326 0x27dc6ed890c9987 0xafc2c885ab0b52) (w 0x16a44c5896f13ef 0xdc41b580451986 0x27de4fb80449987 0x2dba661ccc30fcd))) (q (q (w 0xc3c0a34b6f908a 0x331e2d5890a828f 0x2c4c02282bf15d6 0xdc44d5827306d6) (w 0x3a1c5758a2284e7 0x25cc15f86830b46 0xdc41b582731322 0x1f9c0228cc316c6)) (q (w 0x5404688c684e7 0x9cc661c6cf070e 0x32f665e847e84e7 0x33561b5899d129d) (w 0x1a0c7478ddb14c5 0x242a531c2bf008a 0x2e6c1684ce583aa 0x2fc5318aeb19ca)))) (q (q (q (w 0xafc02280a319aa 0x2e642d588d894c7 0x27dc5318c4b15d6 0x330c1398b63008a) (w 0x1b4c52249f7857e 0xc0c60e83b3145a 0xbe416589190cb6 0x274c44b82bf017e)) (q (w 0x20e456a882d1412 0x3a9a369c0450d0a 0xbe45814a4599d6 0x1b4c4fa8aeb1232) (w 0x291c4ad8a4511e6 0x27dc44b89d31412 0x267402280a3057e 0x330c1b5827316c6))) (q (q (w 0x2234729836b1626 0xbe62d48a9884e7 0x2e52369c0bf05a1 0x42c46c499d9d4e) (w 0x282648e89f791fe 0x298e46e810b1249 0x1bb24cec6051339 0x75c1684aeb9706)) (q (w 0x2e0e5758b038182 0x1f82356c6ad0d09 0x1b8c65e487b90f6 0x1ab413946e3817e) (w 0x35a455346ad808a 0x1ab40054b99855a 0x28c5ad82728d5b 0x13f475a4b5b8d5a))))))))) (q (q (q (q (q (q (q (q (w 0x298e531895e9737 0x30764ce80a511b5 0x2e6e5bc8b9b11ed 0x522625c6831899) (w 0x257a0a4c08d01ea 0x2d0c0518a0f107a 0xe2c6628103010a 0x1c143cf8179016a)) (q (w 0x1a144178a871072 0xd1c0a486ab008a 0x230c0858a46989b 0x2bc24b84d11342) (w 0x31345318a090176 0x234051822f068e 0x1a1441c8ad5105e 0x125e0a486ab008a))) (q (q (w 0x9c40ff8c051249 0x40c3cf838b15aa 0x20e438280b502f2 0x20f2492c0450d0a) (w 0x2144928901121e 0x2d41c58cc50206 0x20e4382879f02f2 0x114342882f150e)) (q (w 0x301241ec4970292 0x257c4a0891d039a 0x28260528b94924b 0x239442f812511b9) (w 0x52441e80a511d6 0x11404686851072 0x3014674860e824b 0x236448089f709fa)))) (q (q (q (w 0x125c41e8925024a 0x23405186ab0292 0x114342883915aa 0x1b8c4a941259c0a) (w 0x2141418a6f0eea 0x3314081837506e6 0x28c0bc80b50716 0x20e43828ad50f3e)) (q (w 0x114342882f150e 0xa0c4ce8b9a8507 0x7d404680a3045e 0x257a24bc149024a) (w 0x2b540518a0f0e7a 0x1c140bc8cc50e8a 0x2a1c05a8c2d1072 0x1b8e0228685105e))) (q (q (w 0x2f61b880bd128d 0x3014674878512b5 0x4d409b823109a2 0x2f6439e4231816a) (w 0x2b54416885114d2 0x1c140bc8cc50e8a 0x2a1c05a8c2d1072 0x1cf60228685105e)) (q (w 0x1dd604285931bf9 0x2f7439d8bbd13b1 0x28439e89530e32 0x2f415f81450462) (w 0xdd41b980850dc6 0x331408180cd06e2 0x2d428a82830716 0x1c1456a879f02f2))))) (q (q (q (q (w 0x20bc54388390e8a 0x4940fa80450d0a 0x2f60a486ab0652 0x222c5ff88591ef5) (w 0x227c507895f1282 0x2b543cf80a313b6 0xdcc02286851072 0x2a1452288f2824b)) (q (w 0x30744a78c0503b2 0x2b5404680a3024a 0x52402286851072 0x2f670280bd092e) (w 0x301449481d91acd 0x266c47089490216 0x4d405081268217 0x1cfc6a7805909b2))) (q (q (w 0x16637f870f08ce 0x13ac63182d3026d 0x3ccc54b80588143 0x119c39f80a10a2a) (w 0xdcc1c58103010a 0x331405e8d2d142a 0x2d43cf83750e0a 0x1d144178a8702f2)) (q (w 0x16602286851072 0x167400987750769 0x2eec5298a35167e 0x28402c89211772) (w 0x2ffc23387a70e7e 0xdd41b980851302 0x40c50a80cd06e2 0x34b428a838b198a)))) (q (q (q (w 0x1c143cf8179016a 0x20bc54388390e8a 0x16605e80450d0a 0x268c1da8bd10385) (w 0x33dc6f285bd0b7e 0x7fc0fd87a71802 0x29bc5ff8a97184a 0x23429680a30e5e)) (q (w 0x30b4662837306ea 0x1c140818085150e 0x2f8c41c879f0716 0x13a4342882f1546) (w 0x21da050c0451982 0x214400580a10d26 0xaf402c80bd105a 0x49602286850652))) (q (q (w 0x11209ac5ab0089 0x2a41618c611896 0xca415e8059024a 0x516682890a824b) (w 0xae42da80010769 0x1e9c1b8804501a6 0xed20a4c37310b2 0x5242da80ff0026)) (q (w 0x11464188590f4e 0x1d1c48583730e0a 0x1b54618846b167e 0x37942de85bb0fe2) (w 0x320c67b846700d6 0x1c1441688510a5a 0xdcc1ba82c3150e 0x1a4c41c879f028a)))))) (q (q (q (q (q (w 0x1a144178aa317c6 0x2c66084e909ae 0x23405e8329024a 0x6e41034145808a) (w 0x16f43768747037a 0x1d8409a85ef07ee 0xdcc42c82610f82 0x323443341358712)) (q (w 0x3ec23c890b026a 0x51405480ad0172 0x1a4c41c882d0146 0x1a144178aa317c6) (w 0x4940058cc109d2 0x1a4c43b8045017a 0x1a1441688510016 0x2f8a092c0bd008a))) (q (q (w 0x243c4848cc11a52 0x331479982771242 0x20e4382879f0716 0x114342882f1546) (w 0x4d61b98375017a 0x2a0a0a2c0bd0015 0x52668c8cf70682 0x33046e584d709d2)) (q (w 0x2a1c41c8705028a 0x114342882f1546 0xdd419482bd00b2 0x49409a818306e6) (w 0x21dc3498a14824b 0x236c5e98926826b 0x51474f89aa828b 0x2f409a812506e2)))) (q (q (q (w 0x114342882d10a2 0x51619482bd00b2 0x2da468c8bd312d5 0x372c1c58cc504ee) (w 0x6e40c181488373 0x33046e584d709d2 0x2a1c41c87050f3e 0xdd41b8882f1546)) (q (w 0x2f409a812506e6 0x114342882d10a2 0x51419482bd00b2 0x28202cc0bd0016) (w 0x214405e8135183e 0x1143428059105a 0x4961638c048143 0x11ac59f8747129e))) (q (q (w 0x16ec3f886d51862 0x33dc42c84670b7a 0x60c60f8c2d1906 0x2b54046852d0142) (w 0x4d454388390e0a 0xdd44168851017a 0x135c349805906e6 0x2a8c5f18cc109d2)) (q (w 0x2360228685105e 0x8cc5b48c051299 0x2b543cf838b198a 0x2f409a88390e0a) (w 0x2a8c5f1882d10a2 0x13a426b8685105e 0x364a050c0451982 0x33dc05d886b129a))))) (q (q (q (q (w 0x2346e580a10306 0x1c1466084d709d2 0x20bc5518a871072 0x20b442880bd026a) (w 0xdcc1ba80450d0a 0x21463b408d80b2 0x49405588590716 0x29a465e82af003e)) (q (w 0x258c4f180bb180a 0x1c1456a879f114e 0x4d44178a871072 0x1a144168851017a) (w 0x16404680a1808a 0x284696837506e6 0x1141ba837300b2 0x253457f40599c0a))) (q (q (w 0x286054883e811b 0x3b12055c6970ddd 0x1ac45d740bd89d2 0x251449d8939026b) (w 0x1a5420d86f2828b 0x1afc3618cd119f6 0x52655180ab150e 0x22ac4498135111d)) (q (w 0x6f609a89ca8373 0xad46a5883b13ce 0x272c5eb89be8387 0x2f46c841fb93be) (w 0x30b4055808514de 0x2a1c5518cc50206 0x1a1441c882f0e0a 0x512118c0a116e2)))) (q (q (q (w 0x1c1407e80d91aae 0xb7419286851072 0x28402c838701ea 0x51611881f50d06) (w 0x8ce6678a931a09 0x227c2d58ab3112d 0x2dac417428390ce 0xa0c5fd81450d0a)) (q (w 0x1641188c690466 0x30420a2c0a10652 0x516050814502b6 0x8c64f088471691) (w 0x379434a8d250fcd 0x31b455487228507 0x2bfc27486bf0ca6 0x7ec55e82830446))) (q (q (w 0x40c54b8c2503fe 0x364055806b0ece 0x2bfc27488c483f7 0x7fe5438c2d0506) (w 0xb7c0fd82238e66 0x8c4485832905c2 0x88c07e41fb8156 0x1e620fdc0ab03f6)) (q (w 0x2ac0fd838b03fe 0x284118890b0466 0x1c1410241fb828a 0x242c0fd884f0f3e) (w 0x7ee05081450462 0x391c0dc850b10e9 0x1cc43998c0316d6 0x228c66288ab0c7e))))))) (q (q (q (q (q (q (w 0x28402c814503f6 0x7ec3178bfa83f7 0x242c05083290466 0x28602c81450462) (w 0x7ee34b84d70e49 0x1b0a0ffcbaf1395 0x379457f84e90bca 0x1fdc6de42058156)) (q (w 0x314420b422396d6 0x2841b7823193c2 0x15b43f340a1828a 0xdb45b88230828b) (w 0x119a050c0a104aa 0x1ccc6628103010a 0x2d41c2878f0292 0x1954621423189da))) (q (q (w 0x9545b84283949e 0x342108d4e8573 0x1d140818139010a 0x1b0c63687d70e0a) (w 0x9c27680b51596 0x10746a742c78506 0x4e42418085001a 0x1c143a287d10206)) (q (w 0x2d4163884f1092 0xb1e141802709da 0x2a1c5518c6d1595 0xb1c192c38b0f32) (w 0x24e2163c4ed016a 0x25141b9c93b175e 0x2b2c08e8691176e 0x13b43a08aa3026e)))) (q (q (q (w 0xb1e16380a086eb 0x2a1c5b589d906e9 0xdd627680b500b2 0x1e6416382550715) (w 0x6f2050c0a106ea 0x145c6858b6910ea 0x16426f84e91a0e 0x6f613b86f90fea)) (q (w 0x33ec361841b16d1 0x2ac6e581bd19a6 0x1c145438aa3198a 0x20b441c882f1806) (w 0x1e2a0dec36f0d0a 0xb1e1c28bfb10f6 0x32b447e8baf11e1 0x279a1bac3290682))) (q (q (w 0x25d20ffc9cf03fe 0x52e0a586dd0cf6 0x52c4788bd312ed 0x105c0a58916882f) (w 0x260c5e988fc8297 0x24fc0a584179246 0x8bc15e8375065e 0x1ac420b414b89be)) (q (w 0x57c58e814a882f 0xca427482c702b6 0x52e20b8dcb0156 0x3c3d383dd0769) (w 0xe6c08080fd0f7a 0x20e4669815b0e0a 0x17ac2f38685058e 0x2ac6e5814b0d86))))) (q (q (q (q (w 0xf7c07e414b8652 0x2e545fd834102b6 0x52c4278705198a 0x16413b8271037a) (w 0xae45b880a10652 0x28cc58589148297 0x277c58589088573 0x228c5858862858f)) (q (w 0x342c1638b6907bb 0xf7e13882771b96 0x36c40e1855b0e9d 0x1b720e1c0b908f2) (w 0x297a20bc9e10c7e 0x24fc20b89230bea 0x8fc0088a67079a 0x8bc07a810300fa))) (q (q (w 0x1a546ad81c3042a 0xcbc3e18c0b0b72 0x8bc15e837503fe 0x1c6427484d709be) (w 0x2a7452f41c38df2 0x125e33086b11246 0x70c198811d014d 0x125c15e81b906ea)) (q (w 0x331471841c389be 0x1c143b881c310ea 0x210c42788491806 0x137c26b84e907be) (w 0x95413b814b00b2 0x70e1b780a104e2 0x8bc20bc93f082d 0xaf424b8375065e)))) (q (q (q (w 0x297c3398a9c89b3 0x136626c8923146e 0xae20dfc1bf05c5 0x296a15cc6e50cf2) (w 0xae62e882b90c96 0xd0447e8b0b11f1 0x8fa260c3290982 0x24fc15c88230376)) (q (w 0x2e46d88d871a96 0xfc4134869708da 0x142c22187f50a32 0x36f429e86f90e32) (w 0x1f443fd8cc519f6 0x212442687050ee2 0xae610a822f109e 0xf7c275c5eb0d85))) (q (q (w 0xae419743df8156 0xae626c84c1057a 0xb54491831114bd 0x9a405482b90d62) (w 0x36f437c87f50a32 0x130415e84d9198a 0x21243e8884f0e0a 0x371a15cc84d0ff6)) (q (w 0x123423d81010172 0xae423580d913b2 0x212460187050fa2 0x70c1ef8843109e) (w 0x99c0a5805906de 0x9c412a827704f2 0x105c19741018142 0x70e15e84c1092e)))))) (q (q (q (q (q (w 0x297a15cce09147d 0x70c188c98315ca 0x9c408081c38982 0x52c050822f00b2) (w 0x52c26c80a08203 0x5246e2441780b2 0xdbc20b84df1b7a 0x2ac3ce87fb00b2)) (q (w 0x4041c587991546 0x5240af8dc4882f 0x70a24bc4df1b7a 0x2841178059082e) (w 0x13a40a444178296 0x1fbc3f8839d0fc2 0x21d406c85171996 0x2ac02c81c306de))) (q (q (w 0x2a0c5b541499546 0x16426084170292 0x300c0a5822f057a 0x1e645518dcb0f2e) (w 0x52605081010716 0x8ce57f8a830465 0xaf402c837503fe 0x297a20bc36f06da)) (q (w 0x1ac451b8a43137a 0x2ac27484168ab7 0x156c0dc81491b96 0x4041c587991546) (w 0x105e02c80a10296 0x105c57a85eb0465 0x372c055836d06de 0xdd40ff81b90292)))) (q (q (q (w 0xe2c3cc8aa30ab6 0x164050814b0202 0xed466e4233857a 0x179c0e28c210dda) (w 0x2a5c02b823d046e 0x25d220bc7a70e2a 0x2ebc519456d975e 0xc442b68ae50b73)) (q (w 0x156c1ba82330572 0x16424b814b00b2 0x2a8c055879d0ff6 0x8ce080838b0f32) (w 0x32143f8803b08cd 0xdbc43a80d90a2e 0x1e5c601805906da 0xe2c3cd8735198a))) (q (q (w 0x1f0c20b87bc892f 0x27544b54417998a 0x1841c2455b93be 0x105c3c9806180c6) (w 0x59410a855b0f86 0xca407a8331065e 0xf44744417857a 0x237c47c8aef1a7e)) (q (w 0x16fe07a88f711e2 0x17be27485eb15e9 0x16fc1a08eef082d 0x1dac0a58059092e) (w 0x2ac3cd8735150e 0xe2c3cc8aa31b96 0x52405081010bde 0xed2119c233090a))))) (q (q (q (q (w 0x179c3de87a707b2 0x3a4429e8cfb19a2 0x52454b823309be 0x1fec3cd8735150e) (w 0x2a8c6e580ab0f3a 0x4042f7838b0f32 0x2a0c08141498142 0xcbc10a823d00fa)) (q (w 0x1cd41b6836f057a 0x1e643b583750f36 0x26f44e542338716 0x18402b441793be) (w 0x1f0c030c7150f26 0xca411982b9082e 0x85411e8239002e 0x1dac15e8375065e))) (q (q (w 0x8ce02c838b0f32 0x332c3f7839d0fc1 0xdbc43a80d90a2e 0x5c030441780b2) (w 0x156c11e82390f86 0xcc41978165042a 0x2f52030c2bd0652 0x275406686df0a16)) (q (w 0x23f446f88f90cf6 0x121420b80610682 0x3a4435e86910466 0x372c2f781490bc2) (w 0x300c3b58aa30156 0x4041c587970f32 0x28402c80f50296 0x1cec1698e0a8203)))) (q (q (q (w 0x4e40ac82350e32 0x2d44278745026e 0xa0a0a4c25509da 0x6e40a483df02b6) (w 0x404276832900b2 0x52e050825504ee 0x6f4141815b0461 0xca402c82550296)) (q (w 0x2d419281010142 0xf7a0a5c10109da 0x9545fd81bd0292 0x57c013838b04ee) (w 0x2dac11182830f32 0x28419480590296 0x52608084ed016a 0x1a142ad8b690715))) (q (q (w 0x3643cf8849105e 0x1a5c01380cd02b6 0x1f5c3e88a870bd6 0x2764705809b0506) (w 0x2d4276814908d6 0x1142050c0a10202 0x18c12d864307b2 0x5262e78d5a8203)) (q (w 0x8e20a5c2c713cd 0x1dc4376823d002e 0x566421884f014e 0x2ac6e58ae90d85) (w 0x7ec42641bd82b2 0x13620fdcc0b0156 0x88e02c8179030e 0x5c0ac8d4b1d85)))))))) (q (q (q (q (q (q (w 0x8f411c885904c2 0x2a6c60187711eea 0x342a0acc843109e 0x1b0c2748aff07ba) (w 0x5cc0ac80ab1b96 0x56602c814b0306 0x36c46a581bf1045 0x98434b84d70172)) (q (w 0x21d47ba841702ba 0x2a6c60187050fa2 0x60c421884f1092 0x11ac242836d030e) (w 0x17fc431415d81b2 0x2bfc6838cf51146 0x179c2ec815d0156 0x47410a81590bd6))) (q (q (w 0x13040a58331065e 0x61c0c18173057a 0x121402c81791dde 0xe241b6822301b2) (w 0xfe40ae414b8142 0xe743f8851707e2 0x21d47ba8ccb08ce 0x5cc02c88431806)) (q (w 0x12141b681870306 0x5c02b415981b2 0x2d9200bc23d0472 0x52c0e1415d8c7e) (w 0x8bc050817900b2 0x1c7c4258b9c8297 0x78411c87690ede 0x7ec0de82b5038a)))) (q (q (q (w 0xcc4197811d042a 0x6e415e837503fe 0x1c643f8843b1dde 0x6e423386f50df2) (w 0x5c0f08224837b 0x1b0c32b84e905c6 0x26fa0e1cdcb0d7a 0x277c57780fb07c2)) (q (w 0x341c67b839d0736 0x17ac60584551a12 0x2a1c3a981c30bc2 0x1f7c38287890ee2) (w 0x145c43a87e30fb6 0x1fc43b3870f0f8a 0x119c03586ff0df2 0x372c05580d901ea))) (q (q (w 0x1b7449f832e81f7 0x18fc1a081c38d62 0x7ee451885f1156 0xdb40de815901f6) (w 0x5e415e832900b2 0xe240c3818302e6 0x3ee0a5822f0142 0xbec71581490db9)) (q (w 0xc442b685b90cf6 0xdd4198832f0572 0x297a0acc22f057a 0x1ac44c188fd1bfe) (w 0x7ea0acc159037b 0x344407f41fb857a 0x1bb405680d3167e 0x2b602b87130f4e))))) (q (q (q (q (w 0x2b4274841d08f5 0x8e40e881cf038a 0x1c143b887d1047a 0x2b6235884f1092) (w 0x159c1e881cf0769 0x3dc07c8b3f040e 0x1d743e8848b0912 0x1da43b685171806)) (q (w 0x1ef403087ef0f4e 0x372c36184e90fc2 0x96423580ad0156 0x8bc0fd8bfb04ae) (w 0xcc40b2855b0652 0x3d424282bd037a 0x3b7431f81c280c3 0xc4403085d10bce))) (q (q (w 0x3d40ac822f057a 0x1b740a4833480c3 0xbec4ea82eb02ca 0x23f446f88f90cf6) (w 0x56424280610682 0x8bc0a580fb037a 0x5e415e805901ea 0xe240c3818302e6)) (q (w 0x22545b240618142 0x1ff415e8679175e 0x18fc33640ad9826 0x2b4242847513c2) (w 0x1640c38eef0662 0x2840bc806118a2 0x13a42754061857a 0x272c4478afe815b)))) (q (q (q (w 0x3ee1a08b9481f3 0x61c7778f1913a1 0x3dd4718414b80b2 0x2ac0a5848510ea) (w 0x20b44178c031546 0x5cc02c836d0d0a 0x18405081870306 0xff433d8b6480c3)) (q (w 0x3bbc15e89ab0143 0x164609806100b2 0x52e23a8acc80c3 0x360a0acc4a50845) (w 0x1e5403041658b06 0x6f61b289aa80c3 0x16415d83fd02b9 0x70e5e587fc82bb))) (q (q (w 0x2c4c0de815d13c1 0x25ec57f415d80c2 0x2a8c0558d8f1b22 0x2c4a0e7c685105e) (w 0x2f40e741fb80c2 0xdbc342882f1546 0x26344c3896706da 0x73e03088731336)) (q (w 0x88e57f8d911a05 0x1412118cd8f017a 0x262c6718195034a 0x188c4cc89891b6e) (w 0x1b7c37086770c52 0x73c47088750a16 0x259c4c980d90506 0x1a144168c0300c2)))))) (w 0x6560de815d175e 0x7ec1b2872712ed 0x3bfa0aec15d032a 0x65636f86dd0a42))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(5,2064508),(10,139653010686105),(11,6085386449600359341903236829511696),(12,8117405154332609020028),(16,1139548159443640477),(31,9740205143287027277828),(32,9740205152083120300036),(33,106179065928800743338298495913529268371462),(34,8523808833),(37,92369178460297),(38,109961364504713),(42,9866139701226494640779349021149481066978768789510),(44,69824693149721),(45,8154023897059201384501),(47,56825859922511189674983568),(48,6899897503825107886105),(53,14942214005766452543494),(55,8855234388183685071007),(60,869290396399935622),(62,23576857594766550171230217),(68,1585320401456996369),(70,29909780063431378146390843690949148678),(72,1387164214124453908),(74,941353488532947089),(76,1715918190829518873),(77,4612235508165166907412),(78,10256632915856673923093),(80,1148555356215328894),(81,69826572361793),(82,139103321940125),(83,15237393441090730926099),(85,208915598630997),(86,1711436583582408749),(87,1878051627853062164),(91,11419241649460362296378322640699306585317047435270),(94,1711436585461522509),(97,139104060137645),(98,86321931657268),(103,2398315447853504561184),(107,1764762774112797123438590556241924),(111,10256632915856673923090),(112,10256777031044749778962),(113,10256777044239291965458),(114,544997681681244192),(117,968374536876777616),(118,100066162573463),(119,117658348617879),(120,3137657),(121,130857387614409),(124,4340698125673790103975380327317520),(125,103916399665180),(128,7464758664006353824777866433658927),(130,89462908966927663184003080),(131,55617081717386495095152791),(133,51180409844478224349779350863439167513),(138,65288783476248604570755222),(139,7969822186296669536391),(143,85837127659277656353087508),(145,124834135071054884078067732),(146,8052879209406132567316154389045254),(150,75565907375628005150113950),(154,140202833797307),(159,105785658223675876898922526),(161,20771337609745775615846075549136060422),(162,15839297636),(163,8892235966570518880409),(164,131403183644839),(165,1148535565274505371),(172,9187505487633387667592),(174,631424984614699917609984860185),(178,544987237797503046),(180,74356907868128918665347224),(181,2941211863021529687805143822876678),(197,1582186419313723367543556622385158),(202,77078245480487479248289926),(212,869290396399902854),(220,842242405993988103),(222,12214345787),(223,11437427212302957174806),(225,7895769480577828954132),(241,1582191373794258791636246970105860),(243,10847144907794660253733),(247,100067236446375),(248,126455515512999),(249,100067236438119),(254,1139539913710731452),(255,1125969182518329411),(258,63140865351073540909036793534190059526),(261,6789181034780524003462),(262,8523395679932774949014),(267,139101174423733),(269,12544200348019940556805),(271,1022575348745992497062811754531),(273,284378989985797489976181759437484307996309743701532678),(280,34714232176000669838577191872145013709530514792454),(290,1947304454500553425822304321011718),(291,8744603470484221411469),(293,132506520682620),(295,8707786544080223551645),(303,995414278663643334),(306,9372054006909886062790),(308,1531277205727518740),(310,972895729294319769),(313,125352848924696),(318,1387155418165714969),(321,4612068860131788660758),(330,1085497266528428201),(333,4612122915425703338013),(334,869292046204256390),(336,1085464828318040198),(337,1085473624947933318),(338,16980516964),(352,619044377214654560521313239220),(370,900819987945267254),(371,13422764135),(372,963880278333104214),(375,1107986675685277831),(376,101167352037526),(380,13422764133),(405,381129212263185203158231723975436505612292),(406,103366643761306),(409,1085473625686253728),(433,77077913200373681049804934),(441,9408965472063157092396),(448,649850701109550558746440227723208829197841214776212062214),(449,311984466314842790047477006342),(460,67),(465,1613958),(466,199),(467,1728646),(471,567611758935757454296227567119338278428678),(473,1040432681274720425),(474,11953940561512800755716),(475,1121498023382646808),(476,60453559844668348738805908),(477,15302492357),(480,179226167279687),(481,179227241021511),(483,14362935495),(484,15436677319),(485,15436792007),(493,3925393985485653871756437195514511943075569684),(509,14942340130748496445506),(510,100617260425342),(511,1679494),(513,1950160898937495577),(514,995415926790119602),(515,1794182),(516,1925254),(518,128657491853447),(521,1585320401457225760),(523,465523892166122145608117041991897506570265),(529,1026939475786776712),(530,1080987070704001168),(531,132507124736176),(533,1040432130579177622),(536,869298094457749657),(540,18445188629502782599727253331441336326),(542,16711876807),(543,1144037465621479582),(544,828762948696875110),(549,12987016787982039982112),(553,12396716465226405969936),(556,8892344075504718553248),(561,1008921229187940496),(562,1080978823225868432),(563,14794640053176776130566),(569,12544222867120810532893),(571,14631485651),(585,1148519072331473055),(586,999917878962077846),(589,563016479579480093),(609,12483289143),(611,1071983719337214118),(612,140204243132635),(613,995403827665100885),(615,9335065928873485713436),(621,208915598630941),(629,1711436584052170797),(642,837765198806908986),(643,30528587061584316315639828),(644,1062972670515904608),(646,1540284404982276166),(650,10330559522981749661718),(652,12913288357382577635358),(653,13503584176538450182190),(659,1008928926708973726),(660,1080995317913796782),(661,139104395681965),(674,109962438172793),(675,4612235504314862706717),(678,68010268698602295073677446),(686,14499618279578013556770),(688,1139516820946264224),(694,9408965501205986590774),(696,209460522156052),(698,572025877857476637),(707,1108018015256764582),(732,9408965513853256269910),(739,124826092376219787239112746),(741,1067482316921069746),(742,1387138925357015081),(746,532372554500314458727791304864),(760,169330495365139),(764,1697907642758242324),(768,132506520682669),(771,1148557008570163405),(775,1026913077574344741),(779,572025878663061589),(782,13503521126143666995246),(783,900820541996212325),(789,1148547113099509926),(791,7),(792,1144046262788374702),(793,9372031483412445790382),(798,37726371512884956802973384372658518878577282498566),(799,16712130686),(804,4612122914324446879769),(806,631422266597888873911006118022),(815,970641707743292141720725299206),(817,103375185313607347478388808),(832,973127260261581627911116963872),(847,1010261835289819438783794733076),(848,2292174757820739162940200003551238),(849,123315082738712731500363834),(852,1139536614504374429),(854,138546988458008),(855,140204243165403),(857,986391685037965469),(858,37782916774040687840886804),(864,8892199941622528811168),(873,1387155418031357981),(880,17114710238),(883,14351864145614343290884),(884,14352044320389790793794),(885,14499438098204019703812),(886,14647012050793696116740),(888,14794586003383372529668),(889,14794766178158820032578),(890,14610172612439680614406),(891,15089733908562725355524),(892,15089787958356128956422),(893,972888031773270150),(894,842274297536028825),(895,14351918195407746891782),(896,3481897),(897,3514653),(898,3547417),(901,3252489),(902,32154452271064085514196671098464081357266514739206),(904,3219725),(906,3350797),(907,227057338966066),(908,14462598659850004201478),(909,100616656707686),(910,936859236700323909),(911,124825206662251983023669283),(912,1139510222869700636),(915,563016480385048635),(917,3252503),(919,6896333739189557541592742880313364),(923,136341589532679),(924,1711436586065731685),(925,3219739),(929,9335038892430503157908),(930,3547421),(931,1860053722890649650),(934,1878068121400131634),(936,118781610915157872095215674),(938,15384998935372285378580),(943,122610177753243),(944,3547433),(945,3219755),(951,3481901),(952,3547437),(955,3481969),(957,7084310916763327463488),(958,4686035995256739479588),(961,572025880273846364),(963,25691703047370651400871958),(964,3547447),(970,79),(975,3547457),(976,3219781),(978,3219805),(979,3252549),(982,3252551),(983,56493914018809901083312175008081715209),(985,1144051209113960601),(986,3514697),(987,2810165),(988,1148555360443678815),(989,131956697145385),(990,14610298737421724516418),(991,1085497266528592041),(992,3219821),(996,3285329),(999,435807185773673309542933856309),(1000,3449173),(1002,9076626847213796319401),(1004,11275280497),(1006,314466089824205014044938313753),(1008,14499618272979467206722),(1010,3252585),(1011,1867876),(1012,7121285486748617646214),(1014,132507057365116),(1017,1884262),(1021,3514721),(1022,1753174),(1024,252561531298705554139634515972),(1025,3416421),(1026,108863933456486),(1027,3383655),(1028,95668115996806),(1029,58337570675921678262050950),(1031,8855464068462991482920),(1032,2271899778577775274351287710793772),(1035,135802304028826),(1039,14647012061241271173124),(1040,1148520721598988442),(1041,4612235511464171552818),(1042,7121289984300931063961),(1043,1697253593662491852804),(1044,619042866131027395395489865862),(1045,1085497267669303441),(1048,1387155418434150425),(1049,20771479616322655426023469252228661254),(1056,10330613552982870097937),(1058,3121273),(1064,3383679),(1065,1876168),(1067,92367097831431),(1072,14124386227962115924295612256487645190),(1082,12617996332616766644249),(1086,212949262803023434589264822288),(1088,8117414157133615890445),(1092,12544200348022356475909),(1094,84),(1101,1441187618107924497),(1119,1139543211641413805),(1121,626473225859542488353142571036),(1122,14021056788618216644628),(1125,1139548158436941981),(1127,9335178522162772082732),(1139,1582191373794258791633498526580740),(1146,1035913681101463580),(1155,3080440),(1157,1376296),(1160,824256599686324326),(1165,1040432681274720422),(1174,139104060186811),(1175,7969885235041178214486),(1176,1947304459941199242945950717706246),(1177,106115020071065),(1178,139653010940059),(1179,1540348728828502083),(1183,16040427691),(1185,207264452042784),(1191,1474612),(1198,1035930176997695546),(1206,1076457628526428294),(1223,140204511772767),(1232,1139536614571597997),(1233,3791262810821603970887542994623255882623926276),(1234,7140254960792178717257078313394245),(1236,25692736069540179337207812),(1237,1490998),(1240,12544240884268099280916),(1242,1139513522411446420),(1244,123616244075262640916799494),(1246,16711950551),(1248,121504558719097),(1249,846828065116680510838457950233),(1250,1585389670891225120),(1252,139104396026044),(1254,12482781239),(1256,1835104),(1259,869294245496037524),(1260,1531274456680013844),(1262,138005420974249),(1264,2031736),(1266,2576145827663652890332513010057222),(1268,9187491964736656031880),(1269,1148520721666203798),(1270,1531349773562060820),(1280,1387155418165714973),(1281,95668115996756),(1284,139103321939996),(1285,544988885588189201),(1286,1148520721598955670),(1288,1139539910891774092),(1291,968384433085554841),(1292,16711606441),(1294,50583239565331),(1296,139100771778741),(1301,25692367130158954212229145),(1303,140204713124078),(1308,1026943867926929504),(1312,76473782471571833250791580),(1322,37782510914142569163333649),(1330,8523220017553987543176),(1331,193140408490553001469529890820),(1332,1387155418031472665),(1333,1013405584475791494),(1334,1121502422235496621),(1336,3416373),(1337,66524010659860),(1338,208915598770235),(1339,3449141),(1340,170158797617900329906231653185243872100358),(1341,544986138151632964),(1342,1139548160517480629),(1343,815249400431583380),(1344,2150158270771006118228631549427716),(1345,103366241173525),(1346,16980517093),(1347,3416405),(1348,169328482099220),(1349,140202632503382),(1350,3481957),(1351,11400574281844173340708),(1352,16711606453),(1354,2629753),(1355,10330559509787811454981),(1356,1638472),(1357,3383607),(1358,136905707921577),(1359,828759099802067089),(1360,869298094323663017),(1361,3416445),(1362,12618036868861838139465),(1363,169328750534676),(1364,3514709),(1365,3121461),(1366,37783433354950488090910740),(1367,1387164214258737193),(1368,17114800312),(1370,136905708019893),(1371,136905708019881),(1372,1085473624679514269),(1373,1387164214124494893),(1375,1387137825644060713),(1376,1135044007644069974),(1377,1148557008569901229),(1378,103366442524693),(1379,1531274456545533971),(1380,544986138285875268),(1381,1711436586065502237),(1382,140201826934967),(1383,127005875396777),(1384,2531609),(1385,3210116305033915211784),(1386,3547445),(1387,16711868600),(1388,1139513522008596634),(1389,140204712886460),(1390,12987079838376689066016),(1391,3448953),(1392,9187518997882446725288),(1393,6789226070776260771984),(1395,12986944728738130567197),(1397,983017480915911197966488092676),(1398,1139543211641249949),(1400,169878908960800),(1401,4612235510914550038560),(1402,4612172457769041264672),(1403,16711999672),(1404,140204713017532),(1405,16711999704),(1406,3763460089245669244944),(1407,2150158270771006118235229424582662),(1408,16624574865259053319356424),(1409,1387155418031431685),(1410,869294245227577480),(1411,977365239832690760),(1412,833265447134494760),(1414,833265447134036008),(1415,37783433354953238614933524),(1416,1148541614467653782),(1417,1523770),(1418,139104999997637),(1419,136902688047257),(1420,106115422945461),(1421,833258850064269364),(1422,544987237797502998),(1423,16980418733),(1424,3088725),(1425,7121222428107295891592),(1426,1391648022005620768),(1427,1139548160047554717),(1428,797230050293841964),(1429,7121258459103539544200),(1430,136903694753945),(1431,1966192),(1432,106114751733872),(1433,12544222866020157857812),(1434,127008023060646),(1435,1572928),(1436,14020088513050138288157),(1437,1711436585125978141),(1438,93393098625440303915671572),(1439,1531271707766587412),(1440,1697910392007295008),(1441,1139548160852983981),(1442,1876102),(1443,9076622340864785719440),(1444,1409068),(1445,7121289985950198505625),(1446,13614183541548704366604),(1447,140203907596463),(1448,101166412267655),(1449,187475122028636),(1450,869295345141883030),(1451,869298094323605652),(1452,51343196109873635959484802685452058630),(1453,69824693149720),(1454,77078355922232001445683334),(1455,136903627710648),(1456,1387138925356941332),(1457,1245208),(1458,137455463710854),(1459,973123632967559884220785664006),(1460,517249968732870609721648218416342255255558),(1462,208915598639163),(1463,572025880273788973),(1464,66524815949856),(1465,1349327127030779783071730587415475434436050950),(1466,16711688375),(1467,140204713017564),(1468,139104127131760),(1469,140204511731943),(1470,2398315446753187594260),(1471,1860125193092489266),(1472,1139514622123278364),(1473,983017481616946023962465419270),(1474,3726625153941189836805),(1475,12986944727636202749969),(1476,17114800344),(1477,626466878261119757951469592724),(1478,1535756613347213332),(1479,8892159402078050238600),(1480,9187307296806471794716),(1481,534852968530387177594783252633),(1482,1277980),(1483,1139548159779242141),(1484,4501446951832549498900),(1487,88521223381088),(1488,6085460710890110692861538700902412),(1489,136902687924377),(1490,3726656680787848871941),(1491,1121523313090568345),(1492,68009493651589786521206920),(1493,3394583760614417907741),(1494,8301940138067320078360),(1495,140204511600855),(1496,1139516266358014016),(1497,64683139731606947213516824),(1498,1387141124380196884),(1500,1040432131384688809),(1503,12544222866021097381913),(1504,11069113823728717037580),(1505,2810137),(1506,1135044009724444744),(1507,240188780588241027645629972500),(1508,208915598639155),(1509,4612235510914080219156),(1510,1076461477756739720),(1511,15385021453372368330777),(1514,1540282755446382614),(1515,16711868617),(1517,9224448500532361183407),(1518,25994783057009696403808272),(1519,12482682931),(1520,169882936098924),(1521,208915733127276),(1522,1540282755714834454),(1523,169328750534692),(1524,169882734321714),(1525,140204713058535),(1526,905324691983769753),(1527,905329639786094745),(1528,99516071190556),(1529,15385039471619370197012),(1530,25692699171557228517990405),(1531,5030515483387007369400132094394520),(1532,1139548159443738805),(1533,311984466093463846764452904966),(1534,2271892346101135253292025345753104),(1536,563017029738209300),(1537,3383639),(1538,1387155418031357977),(1539,170427993702407),(1540,1387141124380270633),(1541,123315045777652445849600045),(1542,136904701567129),(1543,3514649),(1545,2080894),(1546,2398315445104255696916),(1547,16980598910),(1548,12544168821175362166809),(1549,846777897163366428),(1553,1010196855010560369844457848877),(1554,10330505466592283009044),(1555,136905708282057),(1556,29319144589002841736323097),(1557,963840147635052629),(1558,186922681524244),(1559,12544240881519320178708),(1561,136905708085401),(1562,102762421346442267177754644),(1563,102762421346442267177951261),(1564,900819992307343414),(1565,1387164214527172649),(1566,84628386469267435451236372),(1567,1121531560635859097),(1568,1121506819946389657),(1570,12987016787981905764384),(1571,869298094323679401),(1572,16846364856),(1575,1955517018993661739016),(1577,12986944727638283100185),(1578,869292046472691846),(1579,2398342471100536193044),(1580,37783433354950489835978772),(1581,9076766473646993752159),(1582,4686036000204541804589),(1583,309521886043776930732528926745),(1585,1531270608053706772),(1586,12987016787982040080461),(1587,11363649243207575085076),(1588,544997681681211424),(1589,169328482099236),(1590,1531291499445788692),(1591,136904298799288),(1592,12544348973407935283220),(1593,9187383881097264046233),(1594,596752388641456837677311918232),(1595,10330559516384881221640),(1596,1008906378532102203),(1597,116011094679700),(1598,1396146124611698710),(1599,136903694753961),(1600,1955580069388444925960),(1601,153933305774087),(1603,193520556695584),(1604,1139540462862295221),(1605,1265562078530912276),(1607,3136185210800812793864),(1608,1711437685778554909),(1609,1711436584387567645),(1610,544988886930464797),(1611,13134568224770857787428),(1612,563000536660877337),(1613,3394583760614417907732),(1614,1139516820946264233),(1615,16711614647),(1616,140203907670214),(1617,1261025489930362900),(1618,10330568524683177787400),(1619,713079154663467799570886598672),(1620,66497856833785376866992273),(1621,1891580571160510556),(1623,16980418604),(1624,9335119958324179501084),(1625,1126035159055220862),(1626,1139541005369638956),(1627,563016480049242132),(1628,16175112236),(1629,15839567941),(1630,12544330952411214946324),(1631,68727665008732),(1635,11275280485),(1636,1080989263283986477),(1637,1540278907021344790),(1638,68727597793372),(1639,10330469437794794242065),(1640,1878069770264944708),(1641,1697925785170124868),(1643,871594416043372443829702672401),(1644,14462819353825609121798),(1645,106115489857585),(1647,139104127590512),(1648,99516339626008),(1649,8892344075504718520480),(1651,12885942331),(1652,1139548160853319900),(1653,139104126632036),(1654,6085386431465328322524682710548484),(1655,9408852908468738850976),(1659,3791507817615253956627998588333557120564887568),(1660,170436516528135),(1661,186923151433795),(1666,1441187617638129681),(1670,12986944728737324965905),(1671,186927177818165),(1673,4888538611627161948410177064009781),(1674,123153691680853),(1675,462830544142487055252367311834356084015120),(1677,1711436583582261277),(1679,1148550411970207952),(1680,563017031751573589),(1681,8892344074404871348384),(1683,572025880273756245),(1685,17114734823),(1687,140204444491977),(1691,1535741218305245192),(1692,8892199939423304261792),(1693,169882935853115),(1694,1531339877957410836),(1696,209460522270756),(1697,4612235516959112183844),(1698,14093884496544365551703),(1699,7121294495048188510236),(1700,240188780772717486579109855257),(1701,14499438109751106387972),(1702,9076622342513851834518),(1706,7969930299079226622021),(1708,136903694753975),(1710,176480005865580),(1711,29319587364910404303265800),(1712,1148554809278111897),(1713,10330613546385800347668),(1714,28412966863725374375903252),(1717,1878047777414856729),(1718,250093207596888775321025060889),(1720,1535779155818987590),(1721,76168082591883120215760924),(1722,2028429149014349121198275170451460),(1723,136905707823257),(1724,3579060210200169848857),(1725,1540340480276619286),(1726,84628386370166254490329113),(1727,2576170576490284032236265043787782),(1728,1121496922998505500),(1729,1540282755446382662),(1731,1582216129874555527191914881269764),(1732,15302631621),(1733,1121531561642483865),(1734,1582191373794627758048966672064521),(1735,208915598811243),(1736,517249969199395741771411336494911381028870),(1738,1603406818917769252),(1740,136904701305001),(1743,1148554808674230453),(1745,1441205211434917905),(1746,136903627645081),(1747,435579043897361967706576557386363226685446),(1748,980563363679120080605477978178),(1749,4612231007312170688537),(1750,136903627448473),(1752,118780098020886115820675078),(1753,7971680246349215079729945590693894),(1754,136904701427878),(1755,103366957998189880329822233),(1756,75264524615074624495222936),(1758,12987070831177568526368),(1759,106390084249006641368277017),(1760,1121502422235496605),(1761,6288240240178592523154040880807956),(1764,1441205211434975257),(1765,208915598762029),(1766,1085498367919104169),(1767,111225861386506745001148464),(1768,1585320401456734217),(1769,9298280534815584616572),(1770,982954919004746136508650536964),(1775,17114816570),(1776,7969822189595405746312),(1777,2555776746237655846213994112163846),(1779,114860497212369227316109332),(1782,83566440718357),(1784,12544348967910376710164),(1785,1391681010508931092),(1788,1878069769794969629),(1789,1148555360443703471),(1793,139100771754138),(1799,16711614590),(1801,11363649242107862163476),(1802,37783433354947741056475161),(1803,1720444885033402462),(1808,1605732),(1809,12148170810),(1810,103366442524730),(1811,1139536612960370788),(1814,13577312605488510410769),(1815,563003285439946777),(1817,84628386433217747979804692),(1818,1139548160450330797),(1819,1139543212245393589),(1820,8032626513990533241755717719015430),(1821,139104126631980),(1822,9408668240540568248489),(1824,12148170806),(1825,16711876734),(1826,3579060210200035606557),(1827,1148553159808393271),(1828,119988322805682997972582406),(1829,1711436585126076493),(1830,1711436584656314445),(1835,15385147566806989971476),(1836,9187564022333042925728),(1837,103366643851412),(1839,10330613552982870114321),(1840,1720444884831944751),(1841,12544348973407935168532),(1843,74357424408490929508909206),(1845,12544200348022960726041),(1846,154484940767252),(1849,139104999809212),(1850,136904701288617),(1851,136903761911961),(1853,131956697792553),(1854,131956832239784),(1856,9150269673679700271125),(1858,1391629878721429524),(1860,900819987810664489),(1862,8855446060663363838064),(1864,37782916796572980434305056),(1866,1121502422705283250),(1867,90673421260580225223573545),(1870,106115422920873),(1872,572025880273756189),(1878,1387137825308483604),(1880,129757741678792),(1882,1139540462862295213),(1886,7121289990348714778777),(1887,869298094323679385),(1888,1711436585461456925),(1894,1441214009675620369),(1897,102762421292397422382063641),(1898,76473782453557429707505708),(1899,139104127590444),(1900,9298136362446528184406),(1903,1026938376207122473),(1905,279800140950478200850467782681),(1906,84628386424216047893815318),(1907,9224480051020600803506),(1908,619044377214668071320329609394),(1909,41376846144461750969346174900471300121),(1910,1121505171081592934),(1911,16845856894),(1912,126457260343397),(1914,1950087779065372713),(1915,16711983319),(1916,12349530247),(1917,631425893412236701799384973468),(1918,1135032458745028649),(1920,1108004270019068039),(1921,9335178527112722489501),(1923,1932097572764876880),(1925,125357748330537),(1926,37782068178774002191540244),(1932,140204511600726),(1942,1121531560635736217),(1945,1441187617906696224),(1946,29319919496391667548069917),(1947,119311441272952),(1951,69827377766487),(1952,4237577169921246848400250581401117624841248774),(1956,63473212966840620113051787593081520194),(1970,139104396091436),(1978,188030850342919),(1982,1697908742404325398),(1985,139102986395805),(1987,188022797295623),(1990,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2320383 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x69621a8d831409 0x73e15d8bb90fe5 0x19ec15d80591965 0x8ce2cb81ce83f7) (w 0x2a8c34c8d150d7d 0x57211ac685105e 0x164609415d83f6 0x2c4a0aec15d03f7)) (q (w 0x1860308261837a 0x399a15cca9113c1 0x147c33086671622 0x153c3148a6a858f) (w 0xbec55842d38dc2 0x377a030c06113c2 0x32fa17dc15d037a 0x1a445ca82d309a2))) (q (q (w 0x189416380eb08c2 0xa0c28f86e10c52 0x1b8431282c7019a 0x19a402c83fd0a3e) (w 0x1b5c150864c81d7 0x25b441542c78a42 0xb4c2a784930362 0x12e42a641b18dc2)) (q (w 0xb1c0d8845d172a 0x1afc35e84d10ba2 0x33441782831546 0xbdc1768e3d0d0a) (w 0x1a44330838701ea 0x19a402c83fd0d06 0x8142e881448363 0x1e7c5518d050d7a)))) (q (q (q (w 0xe643428839105e 0x242c1d1862f0f2a 0xd9c1b480eb0362 0xff403086911bbe) (w 0x2cbc0ae866900b2 0x377c0ae40eb85f6 0x3ae0758061046a 0x3ac17d82330fb1)) (q (w 0x255a030c1fb00c2 0x210c601887504fa 0x652075c84f15aa 0x21c45fd814580f6) (w 0x300c7ba81a501d6 0x2ebc36f850b1086 0x654150882a82bb 0x2a220cac6df0a42))) (q (q (w 0x6c605d88750f6e 0x21c4102c86d0ffa 0x57435e85d1032a 0x18402c86df0a16) (w 0x57658986b1175e 0x300c3a38557082d 0x300454484e90ef2 0x2ec64c82ab08d6)) (q (w 0x25844bf85b914a2 0x18433786771426 0x300c43a41958a5a 0x28c4544850b0ef2) (w 0x25f45d780bb1c8e 0x2452119c06112be 0x1a244f042359dbe 0xe1c07a815d063a))))) (q (q (q (q (w 0x1ac40ca823300c2 0x11ac6b2415d9626 0x56c4a3856d0176 0x142c0ae836f02aa) (w 0x1ac403081950dbe 0xdb44d5415d9626 0xa84328415d82ba 0x9f406c8e84832b)) (q (w 0x25fc2dc82838176 0x281407c42c792c2 0x33e44a9808c81f3 0x1f8c56a878904fa) (w 0x253a046c0f910ea 0x232169c4e91932 0xdb41b78205028a 0x1b7c2858baf00c2))) (q (q (w 0x23603089ab05a6 0xdbc0c18a791931 0x25844bf82c706da 0x1844ef88a31426) (w 0x18fc0468232828b 0x195c34a8697028a 0x2c4c358805902ba 0x9f40c18af0811b)) (q (w 0x255c50280f91066 0x3e602c81b903fe 0x25343f088330cbd 0x2b5413e895310d6) (w 0x3e443a87e30f3e 0x363c05e80ab0d7a 0x2ebc36f850b01d6 0x88a07cc52d0d62)))) (q (q (q (w 0x2ec64c8c0109d2 0xdbc07c41459b1e 0x2da07cc06106da 0x13a405d81830502) (w 0x56c6b240b79932 0x3e44d5415d82aa 0x1d3207cc08d1626 0x6e66d88d4b037e)) (q (w 0x36443cf87e10cbd 0x2f5407587e3017a 0x255c36f80d90a16 0x254c435894d175e) (w 0x1a5405b8cf681d7 0x3d468780bb0d2e 0x10dc5d781a4837f 0x1a5411141bf837e))) (q (q (w 0x2f40df41ff8d2e 0x303c554884919f2 0x1e0453b8a9b1806 0xdbc075827d0ef2) (w 0x1a5432b806106da 0x1f1408040eb8d2e 0x1ae40df86e91b22 0x2cfc4ec80bd02ba)) (q (w 0x303c55487771092 0x29dc4ba850b1806 0x1b7c3bc87810efe 0x21bc05d8a69175e) (w 0x3ac4a3897112d6 0x195432b852d00c2 0x1ac407c86970d2a 0x512075c08d1626)))))) (q (q (q (q (q (w 0x1e6c42484e9037e 0x37cc6018c0f1552 0xdbc3bc878114ee 0x25fc05d827d06da) (w 0x277c4518a1312c2 0x18404680eb0cde 0x2bca046cb130d62 0x25640c384df131e)) (q (w 0x3e671789d081d7 0x38bc51f40eb81d6 0x1ac4075414592c2 0x2340a2863f1626) (w 0x25da075c05900c2 0xf020dfc9471c5e 0x253a102c58107ae 0x106c0b5422380c2))) (q (q (w 0x334429286c31012 0x35243fb89571546 0x25640c384df1b7e 0x21b44a9886b129a) (w 0x1b7431480f90a16 0x5ae02c863f0dbe 0x2a8c0ffc0bd03fd 0x14f43ff87f70f3e)) (q (w 0x25640c384df0d42 0x1a544a9886b129a 0x21240ff42338d2e 0x273c4498a770f36) (w 0x8cc717827d140e 0x1a5407a816b1d1a 0x2c4c35880eb0d2e 0x6fc1b7836d028a)))) (q (q (q (w 0x2360de8061011a 0x20e456a827d129d 0x26ac04680610d0a 0x23623b8acc80c3) (w 0x1f8a075c0ab1501 0x2a645528a0d0806 0x3d407787f303e2 0x3c644f08a191b72)) (q (w 0x148431486250796 0x2ebc36f86dd0a16 0x88c030867b01ea 0x5546514145965e) (w 0x1e6c424823082d7 0xc140778ae2837b 0x34bc4f840ef80e2 0x52c41041bf8b66))) (q (q (w 0x28640df89148297 0x5144f08baf00c2 0x6f453b8830837f 0x5720ffc05917f6) (w 0x2dc0ff423182be 0x320a05bcc9909ae 0x7fe2428f751786 0xe1400f80090f21)) (q (w 0x29a44188b3f055e 0x2b5454385f1180a 0x2dc0d287e30fb6 0x11ac118848500b2) (w 0x343a118c0bb03fe 0x232119c39d1ae2 0x8c41b38b13090a 0x1abc36f850b0466))))) (q (q (q (q (w 0x3d40a281bf08d6 0x88c030867b05ba 0x27844de87fc811b 0x60c5b48c56828b) (w 0x303c05d8cf71022 0x212405587811552 0x6920dfc83114ee 0x16f42b181bf086e)) (q (w 0x11ac0ff8b3f1732 0x300c05d8145090a 0x2aa415687790e2e 0x1af435f84e90f02) (w 0x2c4c4188a771092 0x6f20a2c6910d62 0x212405588a31426 0x223c50281bc837f))) (q (q (w 0x2da0dec8490156 0x6f40ff8231086e 0x1c5c0a281bf137a 0x20c4156877914ee) (w 0x1ac4589836706d2 0x18416e808d0d22 0x772046c2230176 0xed403483af0b6a)) (q (w 0x1e2c3ab87a3070a 0x15a437580090dce 0x343c65e86bd003e 0x2a8c602816b1906) (w 0x20bc56a8705150e 0xabc15884e91072 0x32dc3428657055a 0x16407a808d14e6)))) (q (q (q (w 0x88c05d806105ba 0x2407c82228013 0x59c26685268013 0x1a605d8a7280c3) (w 0x2602c80091825 0x23635286b1133d 0x1c6205bc0090015 0x173c77440f98d02)) (q (w 0xcbc36e8e730d92 0x6f62708136828b 0x11fc32a86590c79 0x14ec2258a670026) (w 0x9a40818c2d0a32 0x5120dfc4670fe2 0x23433c82bd0686 0x2c4c3fe80b70012))) (q (q (w 0x19e45b2408d929e 0xaec02c83fd182e 0x7765d789d0828b 0x26aa111cc1716c9) (w 0x2344a78365028a 0x2efa046c7fd016e 0x26aa0a2c6851642 0x19bc4f0423181b2)) (q (w 0xff433d82228503 0x3b9a111c2bb00b2 0xcbc2668e730b9e 0x98415e8e030686) (w 0x16460b86df0dba 0x322a140c2b90502 0x2b6c05a851509a2 0x11ac58983431412))))))) (q (q (q (q (q (q (w 0xae64d580d906ca 0x98e2e782630a51 0x26ac163c0d91639 0x16460b86df0a16) (w 0x149c49f86e085a7 0xd6c701832f0252 0x2de4589802109ee 0x290217dc35b0d8e)) (q (w 0x51447043118686 0x305c2358311132a 0x2f6c589414580b2 0x142c37085c90a52) (w 0xbec3638635163a 0xd9406c814506b6 0xb4c33286771356 0x16460b84850572))) (q (q (w 0x3b9a0a2c2230502 0x88e73986c70b92 0xa0636e86c90992 0x23405b8145129d) (w 0x36640778528811b 0x180c27f8b7681df 0xae61b28980828b 0x2652169cc171e31)) (q (w 0x378c63b42fb98f2 0xab412a870502d6 0x9fc0df43119072 0x303c3bc80bb00b2) (w 0x61c3c087fb1552 0x300c31f89c2837f 0x35aa13fc27d0ef2 0x305c0ee431d903e)))) (q (q (q (w 0xc9602c80b703bb 0x29cc54a83110715 0xc4605d80590d0a 0x9f4538882f120d) (w 0xc743cc4375811a 0xe1476680370f1a 0x1d1a01bc05917f6 0x1423782210b8a)) (q (w 0x21f40df869f0ec6 0x21455487190df2 0x315c3bc87811dc6 0x5ac01b8831055a) (w 0x1605d810301fa 0x278434289430621 0xc941ba808d0e6e 0x15a428440378ffa))) (q (q (w 0x2fac51e81010ba2 0x38c07f82051476 0x1bdc3e3872d0f62 0x49412d82590de2) (w 0x2fec60283a9003e 0x2a1c3bb8c1918c6 0xac44038ad50e0a 0x197415582ad055e)) (q (w 0x20e441788350cb6 0x281c3428a73105a 0x2ec51f89cf1126 0x61c0c18173011a) (w 0x2dc02c80370712 0x16405b8c171e32 0x28615f80a0806f 0xc4421a843702c9))))) (q (q (q (q (w 0x278414180bb03fe 0x2c4a0b9c037011a 0x28fc4bf8365014a 0x61c0bc80b711f2) (w 0xaac4d541bf82e6 0x2ec0df8a73040b 0x257408541bf811a 0xc9c0f680a1132a)) (q (w 0x2c7406682ed05e6 0x4943f584f1097a 0x2a1c6878cbd18c6 0x20e441785f915aa) (w 0x29cc34282a9055a 0x61c0df867b13c2 0x11ac0ff817302f2 0x241c380f5006e))) (q (q (w 0x305c04680bb0586 0xb4a01bc059016e 0x2864e880b700b2 0x14e42688f831729) (w 0x1b7c28580a115ce 0xdc31f80b7182e 0x9f43c087fb00b2 0x14fc5c440a1811a)) (q (w 0x133a085c5c90d8a 0x5e40c389d1175e 0x5ce0ca8902824b 0x305c09280a11355) (w 0x5ca050c0b700b2 0x25bc22d8603184a 0x188c5eb88090582 0x25f20b9c8710c52)))) (q (q (q (w 0xbec0c38173000a 0x2ebc2918525181e 0x25c44b5886f0f02 0xd9c1b2883112ea) (w 0x28bc05d80a11626 0x16431f8c170dbe 0x23416180b7006e 0x5ce0e68a2a8143)) (q (w 0x28645eb891713e6 0xafc140834706e6 0x23405081251e32 0xdc31f80b7182e) (w 0x7c4506419580b2 0x2bc3998ee5019a 0x3b9c30186c509a2 0x2fac50c86290c46))) (q (q (w 0x148c15f8a2f0176 0x16431f8c170dbe 0x24740b98452837f 0x27ac39683050f92) (w 0x14dc06680e3010e 0x1fdc0b58ee50206 0x138450e80af0e66 0x1b7c28580bb11ee)) (q (w 0xa041a4812505ba 0x16460b863f057e 0xdc0508195037e 0x3602071c08d016e) (w 0x3054771865d1e6a 0x142c04680bb01c6 0xa041a481250dbe 0xdc31f80a1057e)))))) (q (q (q (q (q (w 0x65405b8059182e 0x2bc3fb853881c7 0x3b9a081cb8109c2 0x40c071840f1df6) (w 0x142c5178523032a 0xafc14083490dbe 0x2840928f190c7e 0x2ec05b8c17006e)) (q (w 0x2452071c059011a 0x38c49c8a19182a 0xafc0928281068e 0x18fc60b808d0176) (w 0x28405b803700b2 0x1f45e08b7681c7 0x40e098840f09fe 0x1ff4092c05903b9))) (q (q (w 0x21410e80f882e7 0x33ac0ec8103047e 0x283c5bb807d0ba2 0xd7c098814509fe) (w 0xd9c1618387045e 0x21f207cc40f06d2 0x287429b8433010e 0x3e607c8e3a8207)) (q (w 0x2ec6418c870009 0x1fcc2ca890a800b 0x3e43068beb1432 0x2c4c2858ceb19be) (w 0x146588a2f0b92 0x134427086c916ee 0x3b946418d0f0206 0x2ec07a81731abe)))) (q (q (q (w 0x2dc60b86df0a16 0x28416e80590c7e 0x303c156836906ce 0x1dbc3c087fb1552) (w 0x38c58988310efe 0x902002c08d006e 0x61c09240a19b0e 0x1605b80050ffa)) (q (w 0x3592071c10b145d 0x305c36f850b0462 0x16401b863f016e 0x1404680bb08d6) (w 0xd1c49f814a81f3 0x40e51782bf0502 0x216042827114cd 0x90410c81d91ae9))) (q (q (w 0x4c403e8085047a 0xb0c1c3822f06be 0x333c2ca8afc80fb 0x2d24304890b0fce) (w 0x148471d863501de 0x21651785c901ea 0x182457e8a391479 0x245c49d8ccf0c0a)) (q (w 0x174403e80851432 0x318c3648b7707a6 0x134424481a5167e 0x300c6078aa90ede) (w 0x1dfc64d8bf51902 0x20c415687790f02 0x3e40818b1306ce 0x7fc2428d6501a6))))) (q (q (q (q (w 0x11ac11980bb02ba 0x2dc60b86df0a16 0x1402c80370c7e 0x282042c0f5011a) (w 0x1dfc5c281d90ede 0x20c415685d112f2 0x249c207860706ce 0xd741608b1316ee)) (q (w 0x38c5cb80a509fa 0x25dc4b888df0d5e 0x142c0ae81ff0586 0x2ec235863f0dbe) (w 0x9fc1c4818302f2 0x2dc60b8005010a 0x28602c808d006e 0x326c2688a190031))) (q (q (w 0x2840818b13055a 0x2407a808502da 0x2dc60b808d0176 0x121402c80370c7e) (w 0x2f1a004c00508d6 0x142c05d80090462 0x18fc05b8c170dbe 0x140468059006e)) (q (w 0x1a7c2ac821e8033 0x1be406b8aff15fa 0x3b3465888fe810b 0x174403e80850076) (w 0x2cfc3648b7707a6 0x13742698489034a 0x2aa43b7879b09a2 0x2fd46408e451806)))) (q (q (q (w 0x1e043bf8a771936 0xd9c41882ad0ef2 0x640818a191626 0x240c38bc701a6) (w 0x11ac0ff815d0466 0x184c2858005090a 0xdc31f8a2f0dbe 0x23405d80b7182e)) (q (w 0x160fd805901ea 0x1162004c2ad1935 0x1b6c3118ee709f6 0xde31f8a9c8033) (w 0xf9a02ccca10fe5 0xbdc16b4047808e 0x34ac3f9407d8576 0x2a645eb87fc810b))) (q (q (w 0x2861558a72811b 0x2de15582ad12cd 0x37c2069c4dd1361 0x37ec40440d7816a) (w 0x3be57087f281c7 0x103207cc46918b5 0x102081c4fb09ea 0x76c6ea410b8022)) (q (w 0x516002888c824b 0x31aa0a5c6a519d1 0x2de4061415d83b2 0xe741cf848c8187) (w 0xaec17a82ea82e7 0x60e0168b5082f3 0x45a0cac365166d 0x19dc2c54117805e)))))))) (q (q (q (q (q (q (q (w 0x1b5412a8d7e834b 0x122406e8afc837f 0x36c40040dd8916 0x36e2358bd50912) (w 0x18320eec6ab0d91 0x235a0f6c4010816 0x7c60228a29000a 0xe2a0fdc0b51c65)) (q (w 0x89c196421d8302 0x2aea10fc34500f2 0xafc48d4221855a 0x8ce288848e8463) (w 0x9fe5438aa31189 0xb8a140c5e10d85 0xd0447141f783ee 0x31c405c81b885a7))) (q (q (w 0x1f6c38c8789150e 0xdfc1be81850fc6 0x11ac06c8d4910ea 0x6e626f86930a22) (w 0xb5e53b86551955 0x2b7217dc7b71b6d 0x117c31943058ff2 0x1cca049c09300e2)) (q (w 0xc4623581fb179e 0x84a18ec0b91111 0x38ca109c1d91652 0x3a44f543258166) (w 0x7e40f34327860e 0x7e61ac8b4883cf 0x3b0457f8d911135 0xdb41b78d8f09b6)))) (q (q (q (w 0xb8c0ad80e0868f 0xd661a98b4281c3 0x2722140c4e70501 0x2b3c1d9435f86aa) (w 0xefc3ac81e686e7 0x440418a6700d6 0x3f40b582591b86 0xb8c66582cd01fe)) (q (w 0x2a6c6018ad50e0a 0x2ec15587cd0fae 0x13343af41e781b2 0x2b405587bc86eb) (w 0x17c4075439b9b96 0xebe2de874681d7 0xece35f8c230d79 0x12c418d80491bc1))) (q (q (w 0x3ac23c83ae877f 0x2a8c35f841f105a 0x2b5455382ad105e 0x145ad43c19072) (w 0xd1410f814e87a7 0xc163e8830487bb 0x1b72147c28f071d 0x5bc07e43df8cf2)) (q (w 0xcdc16c40d581aa 0x20e4382816a82df 0x1bb409080a687e3 0xd1a090c3770dea) (w 0x20bc55188390f3e 0xfe61b68f40868f 0x932021cda30085 0x1e410f82270276))))) (q (q (q (q (w 0x9361aa8b4a843f 0xe3a1fec29f071d 0x67c55c4401862a 0x103e18c8b168807) (w 0x105e404812915b1 0xcec1c8828f00f1 0x1aac19e86c8851f 0x10d634b8c008867)) (q (w 0xe6a21bc1250f79 0x7c168443b95d6 0x2db200fc0c1197a 0x50e1b483670286) (w 0x1a22225c4df16d9 0xd4c71a44518632 0x2b54551843a88ab 0x20e441780c10162))) (q (q (w 0xf0222cc68514e6 0x1a645f386bd038e 0x20bc551883915aa 0x10ee2f8843a8783) (w 0x116e18a833d0721 0xbf4230c59f10c9 0x229433f87f308eb 0x172c20644778cea)) (q (w 0x2232202ce73080a 0xc0c230447996b6 0x229433f87f310ba 0x280a230cef90cea) (w 0x1d40398493800a 0x11862308b3700da 0x19d445284751df1 0x21c4230867f0fe6)))) (q (q (q (w 0x11d61e9888c88c3 0x141415f846105e5 0x1cc0368031005e 0x2192179c87100ea) (w 0x6841e081110606 0x1a145ca80a90182 0x8c017849b14e6 0x21c4016887f110e)) (q (w 0xbc2230c2f3055a 0x280a24bc8650606 0xbc6a6886d08c2 0x1cc454803110e2) (w 0xeba230c06d00ea 0x10c1b38aff013e 0x21fc44380231416 0x125c156836914e6))) (q (q (w 0x1af435f841f09aa 0x1e7c56a8aa317ce 0x1a144168839105e 0xbcc34c846113a2) (w 0x21c40178d4d10da 0xbc2021c8a90062 0xbc02188a5060e 0x21c2021c8710062)) (q (w 0x5145b143679df2 0x2212021c043075f 0xbd417744618b3a 0x2262177c8711c82) (w 0x1af40ea85d10ade 0x20bc56a8aa317ce 0x219445286851072 0x1a6443882fd0602)))))) (q (q (q (q (q (w 0xc401782f105e6 0x21e4177886d10e2 0x2d22021c8a90086 0x2ac445244979686) (w 0xc1c2498b628973 0x1cc03688a50972 0x304c59b887100ea 0x22645938b488927)) (q (w 0x20e456a8c3b1812 0x29cc34280bf172a 0xc0c4368865055a 0x2234002885d1a9a) (w 0xbcc4388031005e 0x10c60986a5166e 0xc401782f10926 0xbcc59b836b10e2))) (q (q (w 0x2d8c03488a48087 0x223417882ff0602 0xbbc43682f3055a 0x21c401780310086) (w 0xbbe0cf8b948087 0x1032178c3551729 0x232c364845509ee 0x21c423b804288ab)) (q (w 0x339c456436786ce 0xbcc021867b06ce 0x4ac5ca404390e2 0xd9e050804285e7) (w 0x388a23bcf3310d1 0xd5c16cc2d906ca 0xb0c0628043166e 0x45c187886508ee)))) (q (q (q (w 0x1b40b681b5018a 0x20e43cf82c300e6 0x22421abcb370d0a 0x138428589d9092a) (w 0x2a40628b9515ce 0x2a1c3fd83570226 0x2cdc342882f106e 0x2744019802d005e)) (q (w 0x14e21abc2c3111a 0x2a1c3fd89d9125e 0xcc017882f106e 0x2a45ca84e10d0a) (w 0x46408b816d033e 0xb401783570616 0x22121abc88d13a2 0xb444c85a90846))) (q (q (w 0x39443444238066 0x108c0a58f031142 0x67c59b80150d4a 0x138426f8b951152) (w 0x5b444689d109a2 0xf941ec88848847 0x12544488ac90752 0x14e429e850b0886)) (q (w 0xb4017816d0846 0x20dc3fd89d10066 0x10321ecc88d0d0a 0x1aa4304822d049e) (w 0x22645a481fd1342 0x1d44328cc7039a 0x8b60548a8883fb 0x20e456a83d90226))))) (q (q (q (q (w 0xbc1ab886d0d0a 0x2282089c043005a 0x16ac2d8889906be 0x21d406c8c3c849f) (w 0xd7e33386c886af 0x1cc03683571405 0x20b4601804300ea 0x8aa1abc8390e0a)) (q (w 0x21e440b83350672 0x102c330866506e2 0x10c115c37b0a0a 0xf66039806d00ea) (w 0x22b421f89350455 0xd541af8f010cf2 0x137c43c8b951152 0x1b4446800509c2))) (q (q (w 0x2744021807500e6 0xcc017849509a2 0xd7e36f8c128457 0x22a2211c3511691) (w 0x137c5ca886d0042 0x1c1444681fb0176 0x22441ab84d11072 0x2d8c02186850456)) (q (w 0x305a010c9d10226 0x137c43a88a90a22 0x22440108043111a 0x20b460189d10456) (w 0x860898b630d0a 0x1fcc18481e510c9 0x8ae332867705aa 0x22a45e482e31386)))) (q (q (q (w 0x3645518a9b17f2 0x21b40028879069a 0x20bc54389d90176 0x20e438281fb172a) (w 0x300c43a85111826 0xd5e0218685105a 0xb8c36f822b0085 0xd3455180431792)) (q (w 0x2ec436800510f2 0x2212115cc13172a 0x109444c83e5075a 0x13dc20685f30bee) (w 0x8ac4548af909fe 0xea41a68c1306ae 0x21e4436850b0a22 0x2ec43a8ac9172a))) (q (q (w 0xb40fd800513b2 0x2a6c4e8806d0066 0x20e4382882d1806 0x84342882f150e) (w 0x44c5b1804301b2 0xd5e4eb8b488457 0x2c4c4548c931729 0xf9619b834f069a)) (q (w 0x1cc036822b1405 0x13140a6422b80ea 0x1262212c935087e 0xf94212867918f6) (w 0x5b44178aa300e6 0x5ec5ca818710f2 0xbc24a850b0a72 0x20dc3fd80210066))))))) (q (q (q (q (q (q (w 0x27440898b630d0a 0x22342348e6a88ef 0x124e019802f0932 0x10941bd833b0a09) (w 0x21b42498679115a 0x5ec43c8b9508ee 0x142c29c816d030e 0xbc1158891092a)) (q (w 0x1d4039806d0066 0x1fec4178a8713a2 0x44c5b18685106e 0x2232115c0210086) (w 0x2232212c0a913b2 0xb7401981691a7a 0x10fa23bc0a90086 0x19e4456893507b2))) (q (q (w 0x1094448849508ee 0x2a1c0398033005e 0x840898685105e 0x144443a8a0287b3) (w 0x10c03a807300da 0xbc33084991122 0x22a2212c0330cce 0x1a442128c170d7e)) (q (w 0x2a8c01083d90456 0x1a14416882f1806 0x864e8811316c6 0x335a089c1a51139) (w 0x121425b41a5830a 0xe0a115c0210d06 0x8c12c81871a4e 0x112c0ba8887030a)))) (q (q (q (w 0xe0e342882f1546 0x2be422a8645054d 0xd5403a806d0612 0xc8c148805e854f) (w 0xe441ba82a70192 0x19e41ef86df0726 0xca41bd8c13182e 0xd5402182dd00da)) (q (w 0x2d843d7810a80bf 0x1d2c0218ca701fe 0x8c37f870708ce 0x99c5d040c9910e) (w 0x440068869071a 0x10459583090002 0x46018802d10ca 0x21fc008803903c5))) (q (q (w 0x1d9c37f87070086 0x46443802300d6 0x26d40f1830910c9 0x4407f80a90172) (w 0x21b4701811d014e 0xd5402f85050192 0xf3444683831152 0x1d4039806d10fe)) (q (w 0x1c1456a882d0d06 0x20bc54388390ee2 0x8ac44880430d0a 0x2e540c3887902da) (w 0x6140ba825902f6 0x12ec44389d116c6 0x2a6c010868305c6 0x460218685105a))))) (q (q (q (q (w 0xd9a02fcb351139 0x465b1801101ee 0x29e01680311609 0x2194018859f00bd) (w 0x21e41158891014e 0x21b45b189d1030e 0x8434184bb0022 0x17e1b888ac8023)) (q (w 0x21b2064c6790939 0x21e402183e504fa 0x101449640f7800a 0x21e435582bd17f2) (w 0x2a8c44680f7000a 0x1a1441c8ad5105e 0x2fe2085c9d116c6 0x19ac1114187982e))) (q (q (w 0x19e4545849d0db6 0xcc0178c13182e 0x142c1bd81e39122 0x61a111c0430a72) (w 0x2c4c11184d106f6 0x8ac41b87fb0216 0x3dc00288790022 0x2b544178aa3111a)) (q (w 0x2d8c02186851072 0x1c7423d410b93a2 0x88e5438033005a 0xf9c1d48a830905) (w 0x88c234849d0cca 0x2a1c019802d005e 0x2b544178aa301ee 0x142c26f86851072)))) (q (q (q (w 0x137c6de853d0886 0x20dc3fd810b1152 0x12ec008822b1122 0x1a1444686830042) (w 0x21b2008c9d116c6 0x2d8c446801100d2 0x2a5c1be832a8023 0x29c23e88650a5e)) (q (w 0x2a1c382887f110e 0x10c3428839105e 0x3dc541800510f2 0x20bc551883915aa) (w 0x19741548b630d0a 0x44155886d056a 0x1cc50189d10086 0x280a053c06d00ea))) (q (q (w 0x1b407f801308fe 0x280a085c07500e6 0x694413810b0172 0x29c730837f05be) (w 0x1c14416885113a2 0x1fec4178a871072 0x195c5b18685106e 0x4415b82b50cba)) (q (w 0x1cc03680750086 0x2e6154866c814f 0x12440f18d211151 0x274444680f70172) (w 0x2a8c41c8ad50042 0x195c5b18685105e 0x1ac411588910cf2 0xacc28280a71826)))))) (q (q (q (q (q (w 0x1b403a80430022 0xcfc282401180e6 0x1b479983651692 0x29e021807500e6) (w 0x2e65ca83411399 0x151207bc1950085 0x4ac206410b862a 0x6560a9814d00ba)) (q (w 0x44418a824f10c9 0x440cf802d005e 0x83c0fe4223972a 0x4244ec8b6109a2) (w 0xc401682230152 0x2e541aa888d0022 0x2a1c41c8ad50042 0x4260218685105e))) (q (q (w 0x88e018802d1645 0x21b4062830b0221 0x8ae0cf802d005e 0x13fc5a486091d61) (w 0x331c0fe81cd1132 0x84253835510ca 0x20e456a80a916c2 0x10c008822b0d0a)) (q (w 0xb40178111041e 0x42c008819f0062 0x22440088021094e 0x2e54008822b0212) (w 0x8a40a0832c8213 0x103407b85051422 0x1cc03684f709fe 0x3ad2085c35d00ea)))) (q (q (q (w 0x14143a1840d0bf6 0x42c0a9805d01ee 0x1d4039806d06ba 0xdbc1b68b7280bb) (w 0x17443485f10592 0x8c187886d0556 0x2b54446887f110e 0x274459b86851072)) (q (w 0xb401781110086 0xd6c16c405d8022 0xbc088805d063e 0x1a0c59b8011005a) (w 0xcb202ec04305ba 0x17ec1148eb5027a 0x91c0a840f786ba 0x103427b812b0d96))) (q (q (w 0xd9428288cb01ee 0x1a9403a807300da 0x1740218b37002a 0xb2207bc35d0022) (w 0x21b415585f116e6 0xdb41b78505136a 0x43c07b886906ca 0x21fc443802300ba)) (q (w 0x8403a807300da 0x2b545ca888d0022 0x274459b86851072 0x8b202ec0430212) (w 0x3de342883915aa 0x17400880c50086 0x271424e405d972a 0x223426f8cd2818b))))) (q (q (q (q (w 0x2e1a084c9d10d0a 0x106c6d38aff0712 0x348405586c30d2a 0x1fec1b6836f0212) (w 0x20bc41b879f1546 0x8c59b86851072 0x137c021887f110e 0x2744446805d1152)) (q (w 0x88c72488648213 0x1a5420d8b490f7a 0x2ac36182c90876 0x8c00f8d2119a6) (w 0x2b54155887f110e 0x2a1c5638aa31072 0x137c0218685105e 0x8ac4e8805d1152))) (q (q (w 0x22340088b950212 0x274427086be80bb 0x29ea084c88d00ba 0x17427081090caa) (w 0x312084c88d13a2 0xb54088866502da 0x11a4436834f0616 0x2ccc23d80a9017e)) (q (w 0x2b244178891150e 0x1fe408488a90d0a 0xb40178adf1092 0x17427080110066) (w 0x2b9a062c88d13a2 0x1fec33c847b01f2 0x20bc41b8891150e 0x2cdc00a86851592)))) (q (q (q (w 0x44019802f018a 0x22344e8805d09c2 0x11ac0648890818b 0x326019802f08d2) (w 0x3e633c8c7b0939 0x12ca084c033005e 0x2194053810907ce 0x11f40548111061e)) (q (w 0x14f428584430192 0x1e7c54387fb15ce 0x20e4417883710da 0x6d43428c950302) (w 0xb40178b37002a 0x1a0c039806d0066 0x138409880110042 0xea444689d100ba))) (q (q (w 0x3afc0084015818a 0x20bc551801507ca 0x2762010c9d10d0a 0x2a1c44684e1158a) (w 0x541f280110616 0x1744178aa313a2 0x148c21785028023 0xdec609818715f2)) (q (w 0x10c019802f093a 0x29c0088890814f 0x19ac7118c931152 0x4c41f280210cca) (w 0x2a8c00a89d100ba 0x21b2008c685105e 0x20e456a80111402 0x223402e80430d0a))))))))) (q (q (q (q (q (q (q (q (w 0x61c0ee84c28023 0x35c23e88a909a2 0x1a1405a882f150e 0xe4200ac46b0086) (w 0x217400881ad0616 0x168c1da4015802a 0x338c3a488a10f4e 0x20c0098885031e)) (q (w 0x3f407f84d107a2 0xfc423e847f18c6 0x20e438283870a5a 0x2e540d3882f150e) (w 0x11ac06c848d0022 0x20b460188750a16 0x2282009c0430d0a 0x21942a285b119c6))) (q (q (w 0x228431085888043 0x167c2d88103113a 0x2a45ab88650042 0x69c01980310026) (w 0x2d8c43a850b0022 0xb0c00a8b950456 0x10c342882d1806 0xbc6708ba88027)) (q (w 0x355200ac85d005a 0x13b44508cd308ba 0x12b400a8b95068e 0xb443f88870046) (w 0x1442e80430066 0x862148464802b 0x44342801510a5 0x164c089405d966e)))) (q (q (q (w 0xcc018805d1132 0x443428015110a 0x1766098013166e 0x17435b80050d59) (w 0xb6202ec013166e 0x1b2426889d90152 0x20bc5438b37182e 0x22a402180130d0a)) (q (w 0x4c59b83d300ba 0x1761a189cc8027 0x29fc43240a78086 0xeb41d5881107f2) (w 0x1a540548ac90d86 0x2b2c6f884ed1c46 0x221c0118d1b068e 0x2a1c41c879f10fe))) (q (q (w 0x22144178aa30156 0x217405388a9002a 0x10c3428013000a 0x4c02180b90022) (w 0x22a46fc8b94802b 0xd3c1a6882f1626 0x5443c8685066e 0xdec02140138026)) (q (w 0x304c28f81e2802b 0x22a41a7837b1122 0x4c4178aa31a36 0x29e02186850022) (w 0x128c0d6830b0231 0x5ba062c02d005e 0x14147118131018e 0x1cc0368075014e))))) (q (q (q (q (w 0x440098891018a 0xe441848544814f 0x2e541a681a7079a 0x131a062c0a70022) (w 0x348a084c0330062 0x1fcc2cd88a11382 0xe4418488650212 0x1b5430980c5110a)) (q (w 0x224441688510a16 0x2e541a681a70026 0x14b4443887f0e5e 0x1a144178a870022) (w 0xccc31840c5814e 0x163409685cf127e 0x227433e849d0cce 0x125424f88850b3a))) (q (q (w 0x29435988a9018a 0xc401785051c46 0x1d4039806d0066 0xd340d380131122) (w 0x29c00886cf172a 0x33ba00ac879002a 0x13440a780190042 0x11f4097866b0cce)) (q (w 0x324545849d093e 0x147c33c8135092a 0xcc01780151826 0x4c448807300da) (w 0x69c342882f150e 0x29c5ca834d0022 0x147c07c401590f2 0x2244019802f1826)))) (q (q (q (w 0x130c0214019869a 0x5405480191cb6 0x21e40538b95069a 0x22b200ac0110026) (w 0x128c24a851f08ea 0x224400a800510ba 0x44019802f0026 0x1b403a80731406)) (q (w 0x4c07b886c8027 0x2b0c60940158086 0x22645a4837b1152 0x21942d58c090782) (w 0x7c42e8111062a 0x221c011802f04fa 0x20e456a802d10fe 0x21b4342882f150e))) (q (q (w 0x223458980430026 0x5600a8011034e 0x6658983650085 0x21e400a8a011729) (w 0x20e456a888d0032 0x10c009886d0d0a 0x1b405f8a02802b 0x1ef200cc07500e6)) (q (w 0x22a40558d8f017a 0x21fc44388a11716 0x2d241dc8601111a 0x16ac55f8e491132) (w 0x2eb4088831510ca 0x223413e85f110ba 0x645ca81a70676 0xbc53982c90152)))))) (q (q (q (q (q (w 0x44016887f0046 0x2a8c41c8ad50556 0x4c4368685105e 0x6643c80150086) (w 0xe4c1c882910645 0x2e545008a028043 0x2b5403a807300da 0x4c43686851072)) (q (w 0x2eb423040a78086 0x4c4008888d04fa 0x20e456a80a9014e 0x21b41558a730d0a) (w 0x18ac3f980430026 0x10c02f80330062 0x7dc432405f8032 0x99c78c820901b2))) (q (q (w 0x6845b88b630642 0xb74018802d02da 0xaac16483870d06 0x29c1b88c130d62) (w 0x20b454d883915aa 0x21b434280190022 0x6600a80430026 0x280a062c3450329)) (q (w 0x221c01188a90876 0x1d4039806d10fe 0x6406280a510d2 0x29cc16480a90036) (w 0x54053805f0206 0x20e44178ad51546 0x4c43682ab0d0a 0x1032008c0430022)))) (q (q (q (w 0x2eaa009c4f709fe 0x145b140158556 0x227200cc88d0962 0xcc01885a11b6a) (w 0xf7a00dc011114a 0x29b45a4405f8d62 0x29e3728c12814b 0x46408b81a10195)) (q (w 0x304c42e831b1ac2 0xb40178045000a 0x3164468011114a 0x214c3f985931131) (w 0x221400888a51cea 0x229418b820e8193 0xc6018802d0022 0x44452831b0305))) (q (q (w 0x32e59b814510ba 0x219207bc01b1109 0x51459b401b8036 0x40e57b87f281f3) (w 0xf2a084c5790791 0x18943f9410b8af2 0x4462c287f2821f 0x1fca089c58b0fe5)) (q (w 0x19c43f941178b12 0x4b633e87f28257 0x1fca097c6770fe5 0x189c3f941358c5a) (w 0x5061e287f2827b 0x1fca0a8c1eb0fe5 0x2cd43f9415395f6 0x60e60687f282df))))) (q (q (q (q (w 0x1fca0c3cb7b0fe5 0x161c3f9418f97d6 0x68613287f2832b 0x1fca079c0f30fe5) (w 0x15e473e41b59cea 0x7ae10687f283c7 0x1fca0fbcd1f0fe5 0x2b3c3f941fd8856)) (q (w 0x8362bc8ef08413 0x1fca107cba70fe5 0x15e447a422394ca 0x8ae1b987f28453) (w 0x98a116c2310fe5 0x15e404942318af2 0x91e00888a48127 0x4459b80451c86))) (q (q (w 0x98e15e8e94849f 0x79c60c4265867e 0xc3423583a9129e 0x31bc3fe8a0307d2) (w 0xcc443802317ae 0x2d8c03a807300da 0xbc016824f13d2 0x242c07b8043048e)) (q (w 0xbc63f8246805f 0x3dc0628b3681ef 0x214c3f3402f805e 0x253c0f38ed3018b) (w 0x10c44380230192 0x2a6425087fd08d6 0x1d40398a030956 0xbc2578b6300da)))) (q (q (q (w 0x12ac54c801b048e 0x3a52017c247005e 0x18fc0dc800b069e 0x35b44a786890cca) (w 0x21fc44380230fce 0x242c01789d1048e 0x280c0028b370086 0x326036807500e6)) (q (w 0x1b1c36485f70025 0x6e45ca800b06aa 0x1a24330863f0622 0x21fc44380230192) (w 0x2cdc01789d1048e 0x1d40398a03000a 0x32ba009c04300da 0x31c4166800b039a))) (q (q (w 0x2ec3f381e7167a 0xc344a78d6d0556 0x221c011846b0026 0x2744021890b048e) (w 0x280c0028b37005e 0x4e036807500e6 0x91a011ced70aed 0xbe00987fd1dee)) (q (w 0x1f9c2d681591531 0x91c019802d005e 0x4e00987fd1216 0x2a62016cb17048d) (w 0x4c5b1802d0036 0xbe3008b48805b 0x18fc00d8c331531 0xb418c8b37008a))))))) (q (q (q (q (q (q (w 0x91c008801316c6 0x4e30981168023 0x1f9a00dc0451825 0x32c008402d8b2a) (w 0x3162008c0110062 0x379a018c6570cba 0x1e0453b8aa91092 0x13b405f8031059e)) (q (w 0xd3c18483968067 0x1b60598a888087 0x242a023c45f008d 0x2782039c5ab100a) (w 0x16a43f340758b3a 0x389a065ca990193 0x223413980a30abe 0x28e00881450746))) (q (q (w 0x333207bc0b31ac5 0x44404415989be 0x93e00882a2848f 0x101a151c01112d9) (w 0x441b142a78022 0xb6600883fe856f 0xe9a188c0111015 0x44204431f8022)) (q (w 0xcae00883a28643 0x2d92199c01118a9 0x4415043418022 0x1e600880788543) (w 0x1fa214ec0110539 0x440d443438022 0xd1e0088b5c8353 0x20a21adc0110df5)))) (q (q (q (w 0x4410543638022 0xd9e0088b448417 0xf72071c01101c5 0x4410f43738022) (w 0xdd60088416843f 0x45a008c011051d 0xcca147c3bd0afe 0xe0e1c8838f032e)) (q (w 0x9740b08097048d 0xc5c08140978722 0xe26258815284bb 0xfc02b87110e11) (w 0xe9e26888be8747 0x1002089c1df0225 0x7a408343ab867a 0x41e18a81a916aa))) (q (q (w 0x3b607681610725 0x31a0b0cceb1259 0x43c36d40c78262 0xe3c0cb824e83d3) (w 0x2c4c19b8262832f 0x90c094837284c7 0x2ada188c3110666 0xc6c55843738c7e)) (q (w 0xf0605f8f0c8773 0x2442115c2fd0455 0x13bc27542098412 0xf2631f8f2c878b) (w 0xf2e148834b1541 0xa1e1498287048d 0xe0a149c1411dd9 0x10dc40843838672))))) (q (q (q (q (w 0x3e607c8b6287a3 0x2c4a1ecc01b166d 0x12ac4e843438686 0xf7e61389d087bb) (w 0xf9619e829f0801 0xcc4314805f00c1 0x1ac46fd86650676 0xadc0d38079169e)) (q (w 0x1860d389d080bf 0x274203cc4a113a1 0x14fc4e841a7895e 0xfa627e89d0856f) (w 0x27421f8c45713a1 0x147c4e843f989f2 0x100628e89d087ff 0x2742202c52113a1))) (q (q (w 0x150c4e844078a82 0x103622e89d08813 0x274220bc54913a1 0x127c4e84425895a) (w 0x10ae25189d08853 0x27420d6c1ad13a1 0x6644e8419b8336 0x6be0d789d08333)) (q (w 0x27420d5c1ab13a1 0x152c4e844378aa6 0x10fe2a889d08877 0x118a221c52d0a4d) (w 0x14b425a444b8a5a 0x115e296850088ab 0x6ca22ec52d0a05 0x14b425b41b38a5a)))) (q (q (q (w 0x118629684b288bf 0x344a231c2ff032d 0x9540804465870e 0x95618986888203) (w 0x119e21281ad086d 0x91c127813d0c9d 0x199419081a088eb 0x11de71b834f188e)) (q (w 0x1a3a23ec40d0ca1 0x1e4345447f834e 0x12461ee868e891b 0x504214840d07c5) (w 0x50421483e28927 0x10c62318430892b 0x1ba051c0a3166d 0x3a04512406f80ee))) (q (q (w 0x127e3ca8a6688c7 0x1bd2250c79517f5 0x1e543de44a38f2a 0x12b63ca88e68957) (w 0x1bfa257c79516b1 0x1e5403544b38f2a 0x12d63ca871880d7 0x1f8225bc7950df1)) (q (w 0x1e5437944b98f2a 0x12f63ca86e88977 0x2bfa1fdc79507f5 0x1e5402a44c18f2a) (w 0x131e3ca8cd880ab 0x24c2264c7951345 0x1e546d344cf8f2a 0x13663ca8d8689af)))))) (q (q (q (q (q (w 0x38e2274c7951b51 0x1e546c644eb8f2a 0x9163ca824489df 0x26e20c5c7950315) (w 0x1e546bf44f18f2a 0x13de3ca8b6889eb 0x2dca1c0c7950701 0x1e545ee44f98f2a)) (q (w 0x13f63ca8a8089f7 0x2ff227fc7951815 0x1e540df45018f2a 0xe6e3ca839a837f) (w 0x3aa0f3c79503cd 0x1e540dc40eb8f2a 0x50e3ca81428373 0xeca090c7950241))) (q (q (w 0x1e5422c43b38f2a 0xf463ca83d088b3 0x3be1c4818301dd 0x2b4c1bb8083099d) (w 0xb2c1bc8b3d0506 0x1e9c2554083855a 0x7a609781e88307 0xa0e31f81a70d19)) (q (w 0x11d21bcc1751a2d 0xeea1c4c1af0336 0xe2424a843704be 0x50620684290282) (w 0xb2a12fc40d0711 0x15941588747013e 0x1e41e3409f824a 0xce41c7438987ba)))) (q (q (q (w 0xa86150864e8777 0xe52214c6991559 0xe247764417882e 0x11d603c86868713) (w 0x10341f580930095 0x24e20683ea8097 0xfae0cd81af048d 0x102e306840b08b9)) (q (w 0x91a189c3131561 0x13fc7254495953e 0xb2422c83d0899f 0x1b0c5e486950836) (w 0x2a8c0558cbf19a6 0x20e456a85f1105e 0x17c45c143d18d0a 0xaec38d82ea89ff))) (q (q (w 0x14160a88b8e8a07 0x1b0a1f6c40d07d9 0x9944a245098bce 0x7460ea81d112ca) (w 0x31b2132c319187d 0x2ec62f8657171a 0x1c6c116451589be 0x1444044422d85fa)) (q (w 0x35140ef80128113 0x145e04585348027 0x147603f80810a75 0x256a147c1df051d) (w 0x11dc3f3451f86ce 0x257a23bcb371226 0x2c644dd452187ca 0x148e4aa8b131442))))) (q (q (q (q (w 0x22d448085211295 0x149e1f28b2e8a43 0x30e0618abb1255 0x242c59b852716c5) (w 0xdec1b885971626 0x238414f824c8a4f 0x241445c89851336 0x194c2be8d44849b)) (q (w 0xf944e488cc8a53 0x196429484888a5b 0x14fe4288c030a22 0xb7e32e82df0915) (w 0x3512293c59f0a4d 0x123c17186550afe 0x300c42882df0916 0x364342882d1536))) (q (q (w 0x4a293c5110a4e 0x123c1718655077a 0x300c42882df0916 0x364342882d1536) (w 0x14e2009c5270a22 0x13ca2a0c18b09e6 0x13ce29a853b02fe 0x62a2a1c5bb0c39)) (q (w 0x1516209853509ca 0x152630a89e50d42 0x26cc47984031279 0x32d42b787bb119a) (w 0x14ec0bf807f047a 0x2242d885ab06e2 0x22fc49e44038a22 0x15bc2d587bb1366)))) (q (q (q (w 0x152e2d885ab196a 0x35ec08b454d847a 0x15322a7c1df05c2 0x22c040853909a2) (w 0x3d242e185bb0806 0x16c4242893706e2 0x144404485270da2 0x15340e282248807)) (q (w 0x107c3b181c58a96 0x1fc29a881309a2 0xfcc20984490c3a 0xdf41bd83710806) (w 0x184c2a782070b62 0x14446e880890a4e 0x17042ae87aa8807 0x12243a383c30376))) (q (q (w 0x11c420141bb9806 0x1b442a782070376 0x214400985270c26 0xb7c41c87610ee2) (w 0x16d42d5882d1806 0x1fec2888dd10112 0x7120ddc685106e 0x1fc29a84d1083e)) (q (w 0x1d8c25c84130892 0xb841e182070f56 0x1a7434d848b0912 0x37440dd8d450caa) (w 0xdec1b885110112 0x1dc4428852706fa 0x20dc3fd88390ec2 0x1a144168c03126e)))))))) (q (q (q (q (q (q (w 0x15320ddc5b5090a 0x8fc2a541c58402 0x14ec2688133038a 0x170c2a084530a6a) (w 0x351430e854307e6 0x20646c1850d0caa 0x2bf406e87a50f8a 0x6ec26384b300d6)) (q (w 0x1fec7c385b10b6a 0x20dc60188510ee2 0x1444342882d1072 0x1adc1be837f06e2) (w 0x1482035c0130a4e 0xa12099c9911912 0x6ee04484b30ee6 0x8e471d82c90265))) (q (q (w 0x2b54009837b09a2 0x170c41c85bb0ee2 0x20bc2e0874d08d6 0x18540dd86d105be) (w 0x14444168c031f0e 0x1ac34288370ff6 0x4ce1b8837f06fa 0xf342d483c708ed)) (q (w 0xb2422989910a42 0x14d404584b30f8a 0x1d3423581330a72 0x1b3c1f985c10c2a) (w 0xdfc1bd8371090a 0x1ac009852706fa 0x1fec41c8ad5105e 0x300c16f8f87106e)))) (q (q (q (w 0x1b442888685105a 0x4ce28b85388117 0x1eb421c844d0cc5 0x71640d84b7102a) (w 0x196420f84190ad5 0x360c244850d09e6 0x20b460185b70786 0x1fec099882f1006)) (q (w 0x10642794201906e 0x300c6c1850d07c2 0x4cc6e887b5105a 0x3b5211fc8370ff6) (w 0x17b2142c6ab1702 0x704142823b083e 0x8fc24387470aba 0x5fc12682010b52))) (q (q (w 0x4cc26881c50a76 0x1f043d284b70a3a 0x204c40d87ad0fca 0x1adc0dd861d102a) (w 0x20dc3fd88390ee2 0x300c7c38485126e 0x2d220ddc511105a 0xcbc1ba81c1844e)) (q (w 0xe9408841c58d56 0x230c0e286650223 0x20e43b8823b1702 0x147a0e2c6ab0a4e) (w 0x2e0419782bd0592 0x71412082150d56 0x168c41c877115aa 0x14d426886370c76))))) (q (q (q (q (w 0x14ec0bf851d00f6 0xb8c04581bb0c72 0x1b4454d86130a9e 0x1ac4168c0305be) (w 0xdfc1be85270026 0x1fec288837106f6 0xdec5898685106e 0x2bf4286854880f7)) (q (w 0x22c0dd85af00f6 0x184c368854f05c6 0xdf41bf837b06e2 0x2a6c03580130a4e) (w 0x121449b88370ff6 0x20b460182df1f0e 0x151203dc5110d0a 0x22e57e84f507aa))) (q (q (w 0x107c0bfc2410509 0x17b40bf41bb89a2 0x9340dd84bd101a 0x1adc68685a90b5e) (w 0x5fe09984d10a3a 0x38b42b581bb0499 0x104c20c841f09ca 0x5fc1e187ab0972)) (q (w 0x22c044851d0266 0x195434e869b0912 0x3e1c03d8d450ca6 0x200c3fd8777126e) (w 0x20d460188510ee2 0x20b441c882f106e 0xdc428884850d0a 0x149c1be837f06f6)))) (q (q (q (w 0x22c203dc06b0026 0x22e58688bb0612 0x14e20bfcb131442 0x7640b688b3074e) (w 0xcf4296829f0726 0x75c0e480da8377 0x2c7c45988c7038b 0x23442d785a3119a)) (q (w 0x22ec45a88b10376 0x7144d641bb9f0e 0x168c4d98b1f1256 0x30c5d841c58b5e) (w 0x3e1c18a8b1b038a 0x1eac6e784b88187 0xf0c2698089089e 0x5946328ac901ba))) (q (q (w 0x1fec1be851108d6 0x24dc41a8777106e 0x1214342882d1806 0x15bc1d485d1111a) (w 0x2262d785270ae6 0x75c0e480db143d 0x27d45f78291127a 0x16bc2d1808912b6)) (q (w 0x5fc0dd890b1f0e 0x1ac41b87fb06f6 0x300c24289370026 0x149c03d8685105a) (w 0xf94597851106e2 0xdec0bf81bb1216 0x4c03588370ff6 0x20b46018485126e)))))) (q (q (w 0xdc4293807b0d0a 0x1dec10940898a22 0x252c0e28bb10b52 0x6ec48580c30112) (w 0x1fec41c8ad50a4e 0x3e1c2428937106e 0x1a144168c0305be 0xdc403d817f0a22)) (w 0x2c4c1bd801300d6 0x1386f6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,5704785945),(4,3394583760614820585492),(5,2064508),(8,1085473625619234973),(9,9334624524976672923703),(10,3394583760614552150045),(11,6085386449600359341903236829511696),(12,136903761928257),(13,17046634561),(15,12545173145333883379717),(16,614076597093140548022275670168),(17,139103590449196),(22,15301664809),(23,132506520682540),(24,4612172457770383466516),(25,4612172453919945162781),(27,136901345747070),(31,9740205143287027277828),(32,9740205152083120300036),(33,9334921795542730481824),(34,8523808833),(35,8892235975917911220369),(37,5152328791715870583087805275889760),(38,109961364504713),(42,1204362756497131427831292435307499367887478790),(44,140203907399782),(45,8154023897059201384501),(46,1139514621720797239),(47,1148550409084166301),(48,106113677893728),(52,544982287713189913),(54,1387138925356883993),(55,1080961228892078239),(57,891813339654307941),(58,16643842121),(60,136903762042976),(62,100617462030484),(65,14457078617451429223563482547464863750),(66,17114734694),(69,833265441161150488),(70,16710811720),(72,1387164214124453908),(73,8892303531561723166816),(74,941353488532947089),(75,7121289990348781969559),(76,1715918190829518873),(77,4612235508165166907412),(78,10256632915856673923093),(79,68629448161616872110954949991909859334),(80,66524144902164),(81,16980115583),(82,1121502422235496492),(83,1126035162746568830),(85,208915598630997),(86,1711436583582408749),(87,1878051627853062164),(91,102266795630643),(92,851279839737864220),(94,1711436585461522509),(98,1638500),(99,10201767965),(100,15301812297),(101,15302459513),(103,2398315447853504561184),(105,12544240887016878350356),(106,10330424396301230874644),(107,12544348967910376710169),(110,6936836652629852366313405983080464),(111,10256632915856673923090),(112,767606847874486693312988381202),(113,9408965512754818695312),(114,544997681681244192),(117,517280375533227853162701372656582060457988),(118,7121289989249203110039),(119,1121496374048923750),(120,3137657),(121,130856313757798),(123,10330613559580208341014),(124,1573016),(125,103916399665180),(128,911225422852338113376204398639),(129,16711614566),(130,89462908966927663184003080),(131,7121267467952061685913),(132,13423403111),(133,14362927207),(135,140203907735654),(136,16510730342),(137,135253218607143),(138,65288783476248604570755222),(139,130855172620390),(143,85837127659277656353087508),(144,4605219590468654561380556068473651730940215300),(145,124834135071054884078067732),(146,119989614136321549866778630),(149,16712130662),(150,16577650790),(151,17114783846),(153,1585320401457348625),(154,140203772993638),(158,132507191599206),(159,105785658223675876898922526),(160,72846193315463453087678560),(161,7707625166437569291579966546378758),(162,532505),(163,8892235966570518880409),(164,131403183644839),(165,1148557009375502556),(168,96218610196582),(169,16711876710),(172,563016481123344469),(174,1387164214258737197),(176,1139516821147091044),(178,544987237797503046),(180,74356907868128918665347224),(181,153933708468244),(183,118210990227558),(185,188022327369750),(188,1107991623487627430),(193,1463728159052103746),(195,140204511731814),(197,158470228893074475671022075910),(199,140204713058406),(202,1108018015256232038),(203,8892199941622528745625),(204,88521357598816),(205,106113677910112),(208,9372054006909885792358),(210,106395802739669487302393873),(211,136903761535072),(212,106114550341785),(213,88520954880096),(214,106113677860960),(215,106113677795424),(216,3468379745757912539161),(217,5940563246247708852321),(218,136901345747046),(220,2576175533993244730875864544387078),(222,85837312243812533516058644),(223,63473212937124617897047596412019277830),(224,102816082649132),(225,7895769480577828954132),(231,100617462030438),(232,628948802710529645173096652837),(238,139102986404027),(241,131956697530471),(243,103064136238452171058913286),(244,1148555360108003430),(245,8191327264457543041126),(246,1080994217999425708),(247,100067236446375),(248,139648178257985),(249,100067236438119),(251,1148550411970019430),(252,139100905971756),(253,84628386433234242399084569),(254,824251650810232934),(255,391859898503299079),(258,12214247475),(260,100616656592998),(261,828757450534731934),(262,109962437910629),(263,1121496923871846502),(267,139101174423733),(269,12544200348019940556805),(270,1441205211434975261),(271,584366036150313937223810293917),(272,1387164214527172653),(273,6752301057431114416230),(276,702618171617910812),(277,106115154387046),(278,869297544702009446),(280,131957435752551),(281,12618144956902162350102),(282,1026938376207794262),(290,237698391407338813264566026246),(291,11678236816),(293,132506520682620),(295,132504104607902),(298,136905707921561),(302,136902151053414),(303,8892235973166782791776),(304,12483739713),(305,136902151151674),(306,1121531560635932825),(308,1531277205727518740),(310,972895729294319769),(313,125352848924696),(318,1387155418165714969),(319,1878069770264944660),(320,14020088508101597437981),(321,1121497472553697376),(323,97318390276254),(327,130849333370919),(329,9187446933140375142502),(330,1085497266528428201),(333,4612122915425703338013),(334,106114751733918),(336,1085498366040023198),(337,131403519107230),(338,16980516964),(339,219),(347,122610379333728),(348,1135007169977524283),(352,619044377214654560521313239220),(355,4464535452037144829977),(361,7084401007450525270044),(363,1391681011582730323),(364,205),(367,1540282755446136883),(370,900819987945267254),(371,13422764135),(372,963880278333104214),(375,106113677860892),(376,139101174472732),(377,120409073868828),(380,13422764133),(381,93393319986369189638496281),(386,12581251468755078930464),(392,8117436689976502100125),(393,140204444131481),(398,12544200348022356516869),(399,211),(400,235),(402,84628386433217749590450201),(403,9408960992109137420441),(405,197),(406,103366643761306),(409,106114751766686),(416,16779231410),(417,869295894494945338),(419,9408978994413086113975),(427,869294245227429932),(428,1139548160853024941),(429,118760746066073),(431,137455464071294),(433,75566756119510180101988509),(435,229),(441,136902151053438),(442,9334894772295564501136),(444,3791507817615395945876740163064654750638309392),(448,79327478162784209520216624945891526816935514743111686),(449,869297544769151129),(452,9187455929893329354848),(460,67),(461,14611532742961547198509),(465,188188647669256628425568886788),(466,199),(469,9334921798841265365145),(471,1245249),(473,123324453689205225219964973),(474,11953940561512800755716),(475,1121498023382646808),(476,140204444033177),(477,869297544769175725),(479,9187383865151862284436),(480,4612068869479248314397),(481,179227241021511),(482,1711436583045275677),(483,14362935495),(484,1121506819476496510),(485,106115020202153),(488,309521583959873461667647365126),(489,8523522113),(492,17047224440),(493,3925393985485653871756437195514511943075569684),(494,136903761928288),(495,136905708085344),(500,139103053258848),(501,106114550341728),(502,8892303531561588949088),(504,114912724066400),(508,139103053652064),(509,1824016129241743426),(510,1085473625686343849),(511,140202699579488),(512,140202699612256),(514,140202699120736),(515,122610379268192),(516,122610378874976),(517,594282856124505404021115420769),(518,132505178546272),(519,136902688120985),(523,8006828286427287388256),(529,106115556941868),(530,119310501748832),(531,132507124736176),(532,4612172457768638652436),(533,119311441272928),(536,1085473625686335641),(537,139102986444987),(538,68725584338964),(539,990910679237263456),(541,999920078052524128),(542,16711876807),(543,999917878492004448),(544,828762948696875110),(545,1004422578033639521),(549,941364485729419361),(552,136905708019865),(553,12396716465226405969936),(554,977398780306587745),(555,1135028616763637857),(556,309521582963632170503760093190),(557,9334921798840795529369),(558,995415378107793505),(559,1117012018962038881),(560,1117012018962432097),(561,1116976278525091861),(562,596745435989643792530539192373),(563,8117504251668567629920),(569,12544222867120810532893),(570,136905708200032),(572,8523358232),(574,1085497266058690656),(575,136901546942560),(582,1121531561575383136),(584,136902688047200),(585,8892299027961961300064),(586,6789194548328386511001),(587,1139548160852983852),(589,563016479579480093),(591,21762362033678585266511876),(592,38083303383393039970074630),(593,1783450743219552262),(597,1783483732595408962),(598,163424709428498565612926271492),(599,6267479993880358082788650075193350),(601,1751925545827958790),(602,1765436344710070278),(603,1841997538375368710),(604,1769972933713297474),(605,1806001730732261442),(606,1751958535203815490),(608,262470491963644309505084358662),(609,12483289143),(611,1765480876608716806),(612,462800636086606715338551283774792874901508),(613,995403827665100885),(615,1010273924621856611163716468781),(619,53171270007002193249724695823788670982),(620,188180789725234124029280960516),(621,208915598630941),(628,119697676230361337964535874),(629,980545228758551464768329465862),(631,163424709797464981081071755273),(632,15089873537195483340806),(634,314473947251642101741538902022),(635,63140865323836139518937934852383817734),(636,164712783817983090487314029104781238353926),(637,3173083200348500451344),(638,262470491963644302907209203716),(639,119997251173943606440730630),(640,277330608654923735874344075280),(641,9076626847213997596774),(642,8892159402078049992806),(643,30528587061584316315639828),(644,1711436584656273453),(646,1540284404982276166),(650,37782916796572979628900377),(652,12913288357382577635358),(653,13503584176538450182190),(657,6788960311662692745268),(660,115457101710117002365558855),(661,139104395681965),(671,15237582618668259090519),(675,4612235504314862706717),(676,263409273015714166778943459458369821922297458475532294),(688,1139516820946264224),(696,209460522156052),(698,572025877857476637),(739,124826092376219787239112746),(742,1387138925357015081),(746,532372554500314458727791304864),(760,169330495365139),(775,1026913077574344741),(779,572025878663061589),(783,900820541996212325),(791,7),(799,16712130686),(804,4612122914324446879769),(849,123315082738712731500363834),(858,37782916774040687840886804),(864,8892199941622528811168),(873,1387155418031357981),(880,17114710238),(885,14499438098204019703812),(886,14647012050793696116740),(888,14794586003383372529668),(891,15089733908562725355524),(894,842274297536028825),(896,3481897),(897,3514653),(898,3547417),(901,3252489),(902,32154452271064085514196671098464081357266514739206),(904,3219725),(906,3350797),(907,227057338966066),(909,100616656707686),(911,124825206662251983023669283),(912,1139510222869700636),(915,563016480385048635),(917,3252503),(924,1711436586065731685),(925,3219739),(930,3547421),(931,1860053722890649650),(934,1878068121400131634),(936,118781610915157872095215674),(938,15384998935372285378580),(944,3547433),(945,3219755),(951,3481901),(952,3547437),(955,3481969),(958,4686035995256739479588),(961,572025880273846364),(963,25691703047370651400871958),(964,3547447),(975,3547457),(976,3219781),(982,3252551),(985,1144051209113960601),(986,3514697),(988,1148555360443678815),(991,1085497266528592041),(999,435807185773673309542933856309),(1000,3449173),(1002,9076626847213796319401),(1006,314466089824205014044938313753),(1011,1867876),(1014,132507057365116),(1021,3514721),(1022,1753174),(1026,108863933456486),(1031,8855464068462991482920),(1039,14647012061241271173124),(1041,4612235511464171552818),(1042,7121289984300931063961),(1048,1387155418434150425),(1056,10330613552982870097937),(1058,3121273),(1064,3383679),(1065,1876168),(1067,92367097831431),(1072,14124386227962115924295612256487645190),(1082,12617996332616766644249),(1088,8117414157133615890445),(1094,84),(1127,9335178522162772082732),(1157,1376296),(1174,139104060186811),(1177,106115020071065),(1179,1540348728828502083),(1191,1474612),(1234,7140254960792178717257078313394245),(1236,25692736069540179337207812),(1237,1490998),(1252,139104396026044),(1254,12482781239),(1260,1531274456680013844),(1262,138005420974249),(1264,2031736),(1269,1148520721666203798),(1270,1531349773562060820),(1280,1387155418165714973),(1291,968384433085554841),(1292,16711606441),(1294,50583239565331),(1322,37782510914142569163333649),(1336,3416373),(1337,66524010659860),(1338,208915598770235),(1339,3449141),(1342,1139548160517480629),(1346,16980517093),(1347,3416405),(1348,169328482099220),(1350,3481957),(1351,11400574281844173340708),(1352,16711606453),(1356,1638472),(1357,3383607),(1361,3416445),(1362,12618036868861838139465),(1363,169328750534676),(1364,3514709),(1365,3121461),(1367,1387164214258737193),(1368,17114800312),(1370,136905708019893),(1371,136905708019881),(1372,1085473624679514269),(1373,1387164214124494893),(1375,1387137825644060713),(1376,1135044007644069974),(1378,103366442524693),(1379,1531274456545533971),(1380,544986138285875268),(1384,2531609),(1386,3547445),(1387,16711868600),(1395,12986944728738130567197),(1397,983017480915911197966488092676),(1398,1139543211641249949),(1401,4612235510914550038560),(1402,4612172457769041264672),(1406,3763460089245669244944),(1408,16624574865259053319356424),(1409,1387155418031431685),(1411,977365239832690760),(1412,833265447134494760),(1415,37783433354953238614933524),(1417,1523770),(1418,139104999997637),(1422,544987237797502998),(1426,1391648022005620768),(1428,797230050293841964),(1430,136903694753945),(1431,1966192),(1432,106114751733872),(1435,1572928),(1436,14020088513050138288157),(1437,1711436585125978141),(1438,93393098625440303915671572),(1439,1531271707766587412),(1440,1697910392007295008),(1443,9076622340864785719440),(1444,1409068),(1446,13614183541548704366604),(1449,187475122028636),(1455,136903627710648),(1456,1387138925356941332),(1457,1245208),(1459,973123632967559884220785664006),(1463,572025880273788973),(1464,66524815949856),(1466,16711688375),(1467,140204713017564),(1470,2398315446753187594260),(1471,1860125193092489266),(1476,17114800344),(1478,1535756613347213332),(1480,9187307296806471794716),(1481,534852968530387177594783252633),(1482,1277980),(1487,88521223381088),(1488,6085460710890110692861538700902412),(1489,136902687924377),(1490,3726656680787848871941),(1497,64683139731606947213516824),(1498,1387141124380196884),(1506,1135044009724444744),(1508,208915598639155),(1509,4612235510914080219156),(1510,1076461477756739720),(1514,1540282755446382614),(1515,16711868617),(1519,12482682931),(1520,169882936098924),(1521,208915733127276),(1522,1540282755714834454),(1523,169328750534692),(1524,169882734321714),(1526,905324691983769753),(1527,905329639786094745),(1528,99516071190556),(1529,15385039471619370197012),(1531,5030515483387007369400132094394520),(1532,1139548159443738805),(1537,3383639),(1539,170427993702407),(1540,1387141124380270633),(1543,3514649),(1545,2080894),(1547,16980598910),(1549,846777897163366428),(1554,10330505466592283009044),(1556,29319144589002841736323097),(1557,963840147635052629),(1558,186922681524244),(1559,12544240881519320178708),(1562,102762421346442267177754644),(1563,102762421346442267177951261),(1564,900819992307343414),(1565,1387164214527172649),(1568,1121506819946389657),(1570,12987016787981905764384),(1572,16846364856),(1575,1955517018993661739016),(1577,12986944727638283100185),(1582,4686036000204541804589),(1583,309521886043776930732528926745),(1587,11363649243207575085076),(1588,544997681681211424),(1589,169328482099236),(1593,9187383881097264046233),(1594,596752388641456837677311918232),(1598,1396146124611698710),(1599,136903694753961),(1607,3136185210800812793864),(1608,1711437685778554909),(1610,544988886930464797),(1611,13134568224770857787428),(1613,3394583760614417907732),(1614,1139516820946264233),(1615,16711614647),(1618,10330568524683177787400),(1620,66497856833785376866992273),(1623,16980418604),(1628,16175112236),(1629,15839567941),(1631,68727665008732),(1635,11275280485),(1636,1080989263283986477),(1637,1540278907021344790),(1638,68727597793372),(1640,1878069770264944708),(1641,1697925785170124868),(1645,106115489857585),(1652,1139548160853319900),(1653,139104126632036),(1654,6085386431465328322524682710548484),(1660,170436516528135),(1661,186923151433795),(1671,186927177818165),(1683,572025880273756245),(1691,1535741218305245192),(1692,8892199939423304261792),(1693,169882935853115),(1696,209460522270756),(1697,4612235516959112183844),(1698,14093884496544365551703),(1699,7121294495048188510236),(1708,136903694753975),(1710,176480005865580),(1718,250093207596888775321025060889),(1721,76168082591883120215760924),(1723,136905707823257),(1724,3579060210200169848857),(1726,84628386370166254490329113),(1729,1540282755446382662),(1732,15302631621),(1733,1121531561642483865),(1735,208915598811243),(1738,1603406818917769252),(1743,1148554808674230453),(1745,1441205211434917905),(1746,136903627645081),(1749,4612231007312170688537),(1750,136903627448473),(1753,7971680246349215079729945590693894),(1755,103366957998189880329822233),(1760,1121502422235496605),(1764,1441205211434975257),(1765,208915598762029),(1766,1085498367919104169),(1769,9298280534815584616572),(1782,83566440718357),(1789,1148555360443703471),(1799,16711614590),(1801,11363649242107862163476),(1802,37783433354947741056475161),(1803,1720444885033402462),(1808,1605732),(1810,103366442524730),(1814,13577312605488510410769),(1815,563003285439946777),(1821,139104126631980),(1825,16711876734),(1826,3579060210200035606557),(1827,1148553159808393271),(1830,1711436584656314445),(1835,15385147566806989971476),(1836,9187564022333042925728),(1839,10330613552982870114321),(1840,1720444884831944751),(1841,12544348973407935168532),(1845,12544200348022960726041),(1846,154484940767252),(1849,139104999809212),(1851,136903761911961),(1853,131956697792553),(1860,900819987810664489),(1864,37782916796572980434305056),(1867,90673421260580225223573545),(1870,106115422920873),(1872,572025880273756189),(1878,1387137825308483604),(1886,7121289990348714778777),(1894,1441214009675620369),(1897,102762421292397422382063641),(1900,9298136362446528184406),(1909,41376846144461750969346174900471300121),(1910,1121505171081592934),(1911,16845856894),(1914,1950087779065372713),(1918,1135032458745028649),(1921,9335178527112722489501),(1923,1932097572764876880),(1925,125357748330537),(1945,1441187617906696224),(1947,119311441272952),(1951,69827377766487),(1970,139104396091436),(1978,188030850342919),(1982,1697908742404325398),(1985,139102986395805),(1987,188022797295623),(1990,7379400247656378327068)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2320383 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ac23d89a501b9 0xa2c0d4406b8266 0x3645f284c080f7 0x14d42dd818b088a) (w 0x14443c185390266 0x2261be837f06e2 0xb4a061cd471309 0x2472061c0c3066e)) (q (w 0xdc44db8e9d0b6a 0xdec2d7899b0b5e 0x3761858ebc81b7 0x235406c8f7d0d09) (w 0xcc4094824f01ba 0x26ec4cf88fb057a 0x351470b86910caa 0xdc406180130a22))) (q (q (w 0xdc459b40c386f6 0x5fe2da891281bb 0x2a9446a84df00d5 0x2a1c3fd817f10ea) (w 0x20b441788371806 0x144418583090d0a 0x5fe06e801306fa 0x30c04484df1119)) (q (w 0x20dc3fd80db01e2 0x300c7c38485126e 0x2262888685105a 0x2354066819f0229) (w 0x2245138875163a 0x1444342882d1806 0x11840bf80dd0026 0x2e541e684850d06)))) (q (q (q (w 0x30e1bd8e248113 0xdc419b8ea11375 0xdec58980890026 0x20dc1e78f068113) (w 0x36e34281651592 0x2260bf80890185 0x14a420884f50e99 0x1ac23d81330a6a)) (q (w 0xdfc23584e102ca 0x20bc543885106fa 0x121449b88370ff6 0x20b460182df1f0e) (w 0x2bf2061c5110d0a 0x3761be837f0af6 0x26ec46a830b0a45 0x152422984150f06))) (q (q (w 0xdec1b880dd0a1a 0x121449b80890026 0x14e40bd85350186 0x1fec09984b30f8a) (w 0x300c7c3837d106e 0x14444a78685105a 0x385c51340f186fe 0x2144009851101e2)) (q (w 0x3c60618685105a 0x30c07884e7144d 0x37424740c38026 0x300c28880d9034a) (w 0x12e42dd86bc81e3 0xb8c2bf83c30f56 0xf0c3d684aa822b 0x1d34294817f8b82))))) (q (q (q (q (w 0x138c26a8115090e 0x253c04480dd0266 0x20bc5518a9b0d26 0x121449b88370ff6) (w 0x214470b8c0305be 0x3762888685105a 0x3c459b830b118d 0x214438287fb1c2e)) (q (w 0x1a144168839106e 0x4c4a78089144e 0x2642044c51106e2 0x8ca078c8ed0dfa) (w 0x1a1406e882d1806 0x22407888c701b2 0x253c009837b144e 0x24cc46a40898186))) (q (q (w 0x59406e89bb11f6 0x253c1b880c30026 0x2262888089058e 0x123a061c0130015) (w 0x30a06ecc7d051e 0x36406e40f18c2e 0x385c30980f1118e 0x214460185110186)) (q (w 0x224342882d1536 0x1d1c29f817e8187 0xc5436040dd8da2 0x167c52c892101e3) (w 0xdec4cf833b0b2e 0x289c23988fb033e 0x224342882f150e 0x4c1b88f3f1376)))) (q (q (q (w 0x1a6c25c41158186 0x3741e18d450f56 0xc541c840dd90a2 0x24820bfc5b31242) (w 0x5fc52c80f10b6a 0x2dfc26e84d301ba 0x20b4235851102ca 0x67c08a806b0d0a)) (q (w 0x289c23988fb0676 0x144479f89bb133e 0x4c1be837b06e2 0x1fec4178a871806) (w 0xaac342882d106e 0x191a009c0c30112 0x103421b406b881a 0x77c0668c7c8113))) (q (q (w 0x128a061c16f03d6 0x1b1a06ec27704d6 0x37427540f18b92 0x2f9c1b481c90dda) (w 0x1423c8c16822b 0x62e26f83d082ff 0x69655184ff0735 0x6ee41c882f15aa)) (q (w 0x6660d58199048d 0x23ea0d5c58f0fcd 0x13b413f41c5986e 0x41e03d810683af) (w 0x2864104859713c1 0xc0c598839483bf 0x23f2083c1df020e 0x362a0efc8ef1ae6)))))) (q (q (q (q (q (w 0x7f20f5c67b034e 0x3a63fe80e905ce 0x3a60748a170ff9 0x1ff40748f3704d9) (w 0x124212809281d3 0x7f61ee81528127 0x2cb2100c12b08a1 0x10bc2054209834e)) (q (w 0x11d2109c433125a 0x79c76942278ce6 0x8ee2c784408467 0xe3a11fc19b049d) (w 0x8fc1c74097812e 0x32ec731423f8722 0x93e0308396849b 0x9b634a86970955))) (q (q (w 0x1b220c1c1830769 0x14139428587d2 0xa161a4828484e7 0x1bac5b3821b16c1) (w 0x135465f421b958e 0x59c221428f8d2e 0x1a9c3644167899a 0xb4e2738c52858f)) (q (w 0x278203dc07b08b5 0x11b427e40c98192 0x62425a42df88de 0x9dc25a42e182ee) (w 0xdc61708b7106de 0xe6e19c8353133d 0x304a1d3c0b30121 0x2d221a3c2fd068e)))) (q (q (q (w 0xa2c1c743c386a6 0xa2e18a83910352 0xdfc26384ef1b65 0x79417182b506fa) (w 0xad638287891cbe 0xb8e273818115e9 0x2d2219cc3391691 0xc1c07742998532)) (q (w 0x2d22077cd770206 0x66421f43cf8ac2 0xf961f48b9487ab 0xa9c22b43e98016) (w 0x1c40f942d985b2 0x193c213844b012a 0xcec66d820680e3 0x210418e88fb095a))) (q (q (w 0x1d6c5548d7d01fe 0xb343aa87810e66 0x253c15580bb039a 0x1a245ba830d1302) (w 0x144dd89e3007a 0x1ccc54389ec812b 0x3fe05d8d7d09c2 0x2ec56380d11a6d)) (q (w 0x2ae42d98a5881a3 0x23ec5a480051376 0x235477e8a2701fe 0xea4125431d929e) (w 0x14cc77683bd07c2 0x303c3da8c250b42 0x16cc5b08a590f02 0x7d418e8095039a))))) (q (q (q (q (w 0x3bf45ba8981007a 0x1a24186894f0176 0x235400289bb0ce6 0x9f204aca270952) (w 0x5b4612873314e2 0x26044a780bb012a 0x19cc3448b75061a 0x12a446a80051376)) (q (w 0xab47224095944e 0xdec1a188fa8497 0x2f543f1870503f6 0x36451383730a22) (w 0x327c4c08ba311aa 0x115434741fb862e 0x7ec18b848501ea 0x164c4298a4a863b))) (q (q (w 0x26020fdc1fb13fa 0x2cc73643439ab2 0x1450d4325864a 0x10841d143bd9192) (w 0xe8e11b8239001a 0x21245d08dcb0285 0xb443bf8a770ede 0xc000800f001a)) (q (w 0x2fa40a14001804a 0xe5f38699055a 0x1c1f784d91741 0x135a003c4b50ec6) (w 0x50e1d98697099e 0x372c00184a1000e 0x1d8c00084f1043a 0xe2c0bb8025096a)))) (q (q (q (w 0x16d402284a08007 0xfc3bf8c6b17ce 0x73425a87630002 0x5dc01284a30e16) (w 0x368c1388dc90716 0xc2da804485a3 0x207c1648a771092 0x1c2c000803f000e)) (q (w 0x12d4251876f0ec6 0x368c10e81cd05a2 0x9c41c581771b92 0x1a5c1d94001804a) (w 0xc1c0814007897a 0xfe4ef896b117a 0xfc40f8d41000d 0x15c389870f0e2a))) (q (q (w 0x168400684210bb2 0x8dc11c83a30b6a 0x1e01281cd0ede 0x138c26f89c709f9) (w 0xac41578bc909aa 0x372c75682c9001e 0x95c003884b0efe 0x368c10e81cd06da)) (q (w 0x1e01282711b92 0x2f9c1b58aab0005 0x1c16880010ede 0x66d181cd04e2) (w 0x173410380290941 0x2b5460481cd0002 0xe2c0bb8da30ec2 0x50a001c2710f3e))))))) (q (q (q (q (q (q (w 0x34ec5f340079b96 0x3e2f08d42801b 0x44a01fc40d08cd 0x27840f280578256) (w 0xe240a94113874a 0x8761b387e68287 0x3c2089c1130b56 0x58452540f18d4e)) (q (w 0x8e620683d482c3 0x1a5420d801d0305 0x32fc3618cd104fe 0x128a00ecaa30156) (w 0x3b341b484eb04de 0x9be25b87ca8307 0xe520b0c161132d 0x19e460942b18352))) (q (q (w 0xdae1b38a4685a3 0x6b41858d391691 0xe261ff8c128617 0xeaa124c2491691) (w 0x179416f407b80f6 0xab459c87470bae 0x1f340e581db0d32 0x27e20edc7d11092)) (q (w 0xb7e33a8c3704ca 0xca1d1c20914ad 0x2d241098a591992 0x2b545da8b130706) (w 0x2fc09882df0fae 0x157c1d18a570632 0x26dc083891d03aa 0x159459c421386d6)))) (q (q (q (w 0x2c4c34c81db83b6 0x2d241a9838314b2 0x247414582cf03b2 0x227c3eb8ad518ce) (w 0x295c18c80bf13b6 0xb7e1b38a470556 0x11cc61b8b070d1d 0x291c1d18a570632)) (q (w 0x212416f435386ce 0x151a16fc3530fa2 0xb7c4be43538d26 0x2ed2109c9b70426) (w 0x1f4456a884903b6 0x1a6427684830fae 0xb7e1a8882483b7 0x29ca1a8c4d10435))) (q (q (w 0x31f2159c2b3017e 0xd821b5c7791536 0xd2c5a44361845e 0xd161a28b488697) (w 0x2d2214bc2971691 0x9445a4433f867e 0xe8e3058b4884a3 0x2d22148c2911691)) (q (w 0x8bc306435d86ba 0xece11786108757 0x2d22144c2891691 0x32a45a442438486) (w 0xf863e78b4887ab 0x2d22199c3331691 0x2ae45a443ef8baa 0xffe64e8b4887e7))))) (q (q (q (q (w 0x2d22201c7ed1691 0x51c5a4436386c6 0x5261178148828f 0x2d22205caed1691) (w 0xd645a4420b8416 0x104e7818b4886b3 0x2d22010c0211691 0x11945a444159b9a)) (q (w 0x87e10f8b488833 0x2d221e5c3cb1691 0xe0c5a44287850e 0xc461888b488707) (w 0x2d22037c22f00dd 0xa545a4441f8a56 0xeee1dd8b48852b 0x7b21cdc39b1691))) (q (q (w 0xb7c5a441ed845e 0x6e341801a845f 0x8a447442df966e 0xc1618289d88453) (w 0x952153c2a708b9 0x2d8c34180450c7e 0x95659b888d000a 0x19940524421956a)) (q (w 0x33ea052c2550842 0x2ac212ac7170f9a 0x2cdc4d58c130602 0xac618c82b08843) (w 0x10861c386cf0841 0x8ca0edc0bf03b5 0x2adc485423388d6 0x7cc10844278cde)))) (q (q (q (w 0x8462d6842683e7 0x872213c3171215 0x1ff2108ca990422 0x390c1ee8b631af2) (w 0x1b3c558830d129e 0x1084108888d081e 0x390a108c21117ae 0x2cdc1d786cf034e)) (q (w 0x84407c44218422 0x230400289ee8873 0x84400c8b36887f 0x2d4c23d40199712) (w 0x235446384df08d6 0x16473b8152888b 0xee61dc84388893 0x10e43378d771215))) (q (q (w 0x27241a48f8c8897 0x2c1c4fe8d831c8a 0x391c2d080010a16 0x300c380879b040e) (w 0x7343bc877f14ee 0x7941558abf04e2 0x390c077844b1972 0x6421c888d0d9e)) (q (w 0x19bc3418b370842 0x1a2418389ab0422 0xc1c130866f0872 0x84459b84390d12) (w 0x3a44ba40018cde 0x1a6426f8822840f 0x8343f34211855a 0x12141e380590002)))))) (q (q (q (q (q (w 0xba202cc3b90032 0x6418d81031b5a 0x10e402c80010fce 0x64106844880b3) (w 0x16421c80010fce 0x4189894e8003 0x6660980018872 0x25e202cc1970721)) (q (w 0x2cdc207867505ca 0x1a243418019008a 0x640228b370632 0x41ec41978d06) (w 0x65c10042618d06 0xb9612b8e96832f 0x65e000819705bd 0x98200dc0010035))) (q (q (w 0x83408142e98412 0x582183c2610632 0xc1c526837b0d6e 0x65c13080010c6a) (w 0x31740e289fc82c3 0xaac55787811552 0xce2f38032838b 0x7160e2892111b2)) (q (w 0x71452584df0ef9 0xcdc4a782ab0c1e 0x74401988fc838b 0x253c526892314c2) (w 0x223402c8337038a 0x65c00080110706 0x584130831905d2 0x27fc2d6892280b3)))) (q (q (q (w 0xeb40ed41618002 0x65c1bd8160838b 0x29320b0c0591626 0x65c000816106f6) (w 0xe3a02cc0591626 0x13c400341618532 0x16420783d8800f 0x1c202cc0010d06)) (q (w 0xe540868505179a 0x103c18d819705ba 0x16463f81a7053e 0x11459b829f0562) (w 0x434180591826 0x3694615888c80b3 0x1a3c0d386890c7e 0x164542800b0632))) (q (q (w 0x9b202cc00105be 0x40a038c4e91c9a 0x85c4d5410d8b2a 0x74602c8b62832f) (w 0x127c14f825303e5 0x55c0298051122a 0x3dc0de813908e6 0xd439987031552)) (q (w 0x24462780af0f02 0x76405d817b09c2 0x2e441aa83fc80a7 0x2cdc5af83cd122a) (w 0x35e446f40f78036 0xff4485415786aa 0x2dd402980f702ae 0x6c59b83cd16be))))) (q (q (q (q (w 0x31fc10640538206 0x14c56b805908aa 0x14e081801b166e 0x14c1ac89dd1215) (w 0x242a029c01b166e 0x253c1a783fd021a 0x43400d8b3700a6 0xc74560405383a2)) (q (w 0x6c59b80531242 0x14e44681d1021a 0x1f8a07bc1cd1851 0x7ec5ea8921056a) (w 0x260451a80d90a22 0x229c4f18b7515ae 0x383c081805911aa 0x43600d8b37111a))) (q (q (w 0x4320abcb7512f1 0xe52029c053054a 0x1f8c38280fd02da 0x223406c8db7016a) (w 0x89c4bc89f5145a 0x246414f8a190922 0x2cdc0818059119a 0x1244062410d8036)) (q (w 0xd3472c40c580a6 0x40c2c980c483b7 0x7ce2c98102818b 0x14c24880c51531) (w 0xeec5ef894e80a7 0x6c59b80a50532 0x7ee20b8650818b 0x2cdc14c8423049d)))) (q (q (q (w 0x95c259420d8036 0x1f1430d85d90b8e 0x104404084530a02 0x1f4416981390906) (w 0x144c32c87f70e8a 0x272c421884f1092 0x26c0eb8435111e 0x2d41828c9115e6)) (q (w 0x20634984df02f6 0x23bc42f88e50371 0xb5405481c28137 0x1a4c4468b5f069a) (w 0x1a24332849100a6 0x26aa0dcc01b166e 0x6e45d980810136 0x253c0528a910206))) (q (q (w 0x12445af805300b2 0x20631a8a99111a 0x2d7c02980591765 0x77a04dc88d0922) (w 0x192458985750022 0x1adc00080810136 0x2a64446849116be 0x383c029801b166e)) (q (w 0x246403081da8103 0x6c59b885311e6 0x8a204dc081079a 0x2041e6809b1b82) (w 0x253c34486650206 0x26204dc01b166e 0x15bc2e88b390062 0x13b405d8e0f0d26)))))))) (q (q (q (q (q (q (q (w 0x3ab448c409980a6 0x174456a81fb053e 0x28b406b8e150fae 0x14c70786930132) (w 0x6c59b868f00f2 0x2ec04140998176 0x4458981570107 0xf34429401191e6)) (q (w 0x168408641578102 0x26e040809b0206 0x28b404d80990021 0x1a3c03c8157112e) (w 0xf02008c01b166e 0x14c51688f308d6 0x834062868f00f2 0x32e400880a5129e))) (q (q (w 0x325c70940118022 0x1f5c3e98ad5151a 0x384a029c1d90bce 0x3b4c32e8659151e) (w 0xeb405d81d900a6 0x7cc00840538bce 0x1152008c88d0102 0xf3402c868f15ae)) (q (w 0x460e880110102 0x16400083dd0095 0x17340f2836a8097 0x16844f8896f01b2) (w 0x12c0e880110602 0x206113810b03ea 0x245444682fb04f9 0x204481804b121a)))) (q (q (q (w 0xc0411381d10216 0x4400d8b37062e 0xc5c0a1830d129e 0x4400d8b370602) (w 0xc5c0f88b368037 0x4402c80010d06 0x26603083f28103 0x36401e80571601)) (q (w 0x25e44fa82ab0b42 0x2ec0408235078e 0x441308301111a 0x74400d80a5129e) (w 0x15c2d68a9880af 0x240c119890c80af 0x8d40ff80571232 0x2ec00883010102))) (q (q (w 0x2944a78261111a 0x54a02bc1d10036 0x26e02b80790b2a 0x374c1e0809911e5) (w 0x1264234866706b2 0x4240f28b01019a 0x27d4155803d02a6 0xc04040809b12f2)) (q (w 0x98444680bb0022 0x74400d80a5129e 0x26602b80790ce6 0x1f346e986930e8d) (w 0x11a43338ed306b2 0x2944a7808103a2 0x5a4130888d0036 0x1640a981090aaa))))) (q (q (q (q (w 0x248c02b80790ce6 0xaac48689190002 0x98418080991206 0x2944a780810022) (w 0x6c65c40578036 0x10f4025401b80ae 0x12e00d83dd0102 0x6e02581fd0035)) (q (w 0x26a2025c4270021 0x13ea02bc39f0242 0x86438f81e104b2 0x3d9412840798c1e) (w 0x15c03c82990786 0x4e409b811f009e 0xec399870301fa 0x1e0432c80250072))) (q (q (w 0x2464780af0ef2 0xc0458980b71062 0x44186894f062e 0x6c0bd84e10096) (w 0x24b421782a68013 0x6c098833d03ba 0x2c4c12580088073 0x223400d83670072)) (q (w 0xc344a780591bda 0x2602c8b630022 0x235c45b835311a9 0x2f5c07f89fc8073) (w 0xe402583171ba6 0xc04186894f0012 0x402c80110036 0x79c239403b911a)))) (q (q (q (w 0xe4453803b146a 0xc04186894f0012 0x6c00080590022 0x2401c8e2f111a) (w 0xc04186894f111a 0x6c00080590022 0xec71789808077 0x223400480590072)) (q (w 0x6c180830d129e 0x62004c0010022 0x4418089ab06f6 0xdf426440199626) (w 0x225c1bf87d11082 0x71c0e988490e66 0x317c35d8e5703aa 0x26ac6098cb90d26))) (q (q (w 0x2ec00083010096 0x744008830d129e 0xe600d888d09be 0xee2e682d71935) (w 0x1ccc3758841098d 0x34444b81c703a6 0x16b462f82551cae 0x32e401c8693007a)) (q (w 0x81426f803b1826 0x4180804b1356 0x44186894f0176 0x6446801b03a2) (w 0x115404a89c90fcd 0xf342d685a102a6 0xcec02c801b0096 0x404680398032)))))) (q (q (q (q (q (w 0x374c51a403b8ba2 0x13e5e28a34807b 0x734219802f1495 0x39ac16683a909a2) (w 0x35b40f38b3d167e 0x401d81ff08d6 0x12c4d582050ba2 0x253c05d80190602)) (q (w 0x6c0e88011061a 0x87c1c94001911a 0xbe19d81cd0532 0x2cf449683170079) (w 0x64000802f16c2 0x22344d581d10176 0xc04186894f0096 0x744717801b0022))) (q (q (w 0xc344a7888d0036 0x2ec126403b8022 0xf401c804e807b 0x1e0459e8aa90076) (w 0x4496802f16c2 0x22344d581d10176 0xc04186894f0096 0x600c801b0022)) (q (w 0x23ea017c33d1391 0x253c446802f1c5e 0x6400d8011061a 0x240008059115e) (w 0x26ac00088af1dd6 0x6c02c888d0012 0x44186894f0602 0x65a000c2610096)))) (q (q (q (w 0x305c0518b1306f6 0x267b281f90d8e 0x2782008c5a51219 0xa441dd40198002) (w 0xbe0d386868037 0xf3c0d48289071d 0x1a1201cc2ff0786 0xccc1c9403b8376)) (q (w 0x12e61d8b12807b 0x2e52004c41f0011 0x1a64007404f80c2 0xc04248400f855a) (w 0x19545f082ca80af 0xb8462240598cba 0x12e400e87fb06da 0x174c147882f106e))) (q (q (w 0x137c0ac86850bbe 0x5642ed818a80c3 0x2061b784a280f3 0xb241b7836d09f1) (w 0x20e456a808d8556 0x129c1ad40958d0a 0x6e18b801a8133 0x2e5204dc31b0505)) (q (w 0x459740af8846 0x3165cf8b94816f 0x872068c7b302a5 0xc641c140fd8b1e) (w 0x34607e80d081ff 0x2cbc06880fd0401 0x76401940d18002 0x3f626f86c28067))))) (q (q (q (q (w 0x40e06884b11b3d 0x13da084cb1507c5 0xdbc1c584db078a 0x20e4417879f1546) (w 0x47e05b891e821b 0x48659780111231 0x55e597858f1231 0x272a0b4cb25157d)) (q (w 0x2520cbc39d02ca 0x2b541458b370be2 0x2c1a486851072 0x26ac317839908b2) (w 0xaa415e894f057e 0x6e62d187e6834f 0x125c01181bb965e 0x1840c541c38656))) (q (q (w 0x8bc59b406180f2 0x19a40e1800b00c2 0xaf44a782bf1356 0x69c1a2862f0732) (w 0xc441f04079911a 0x16e1c3805b08b2 0xe9431a859f0341 0x16ac67541a18642)) (q (w 0x68619d81a10d8e 0x17c0d3c5b1165d 0x18bc02d800b0342 0x242c33486650732) (w 0x253c0cf888d00f2 0x107a02fc2a9057a 0x1a1400588391dea 0x253c317839900c2)))) (q (q (q (w 0xafc4d582a9111a 0x2cdc03c890b057a 0x8c3f3405f80be 0x69a030c32b03aa) (w 0x17e03c890b00be 0x2cbc332859b01dd 0x1e602f89e10002 0x3882077c3190721)) (q (w 0x4597832b0b4a 0x1e44858c731532 0xcac1d2805f13c2 0x17c332802e80bf) (w 0x53409480e2805f 0x2a41a284d107aa 0x2cbc539803b07a2 0xe6433486650552))) (q (q (w 0xaf44a78b9f0c5e 0x17c446802f13c2 0x3ac0e58e2080f3 0x2a8c63580bd1b1e) (w 0x20e441780c115aa 0xaa403c868514e6 0x26ac31783990656 0x278415e894f057e)) (q (w 0x2a03cc88d005e 0x17c3348079050a 0x2c1f48f8280f3 0xaa402d40c18262) (w 0x22345cf862f0732 0x17c06082bd129e 0x2cda017c02f13c2 0x1e4609802f07a6))))))) (q (q (q (q (q (q (w 0xc464d402f911a 0xa018c0bb08d6 0x1b0c427877105ca 0x2d32001c5e109be) (w 0x5541228e2d00fe 0xe2c32b8d5c80b7 0x29c40d2405f82d2 0x10fc31f83de80f3)) (q (w 0x146c2cb859911a6 0x20640c680631c5a 0x12ec1fd84df0e96 0x1b0c05e80ab1676) (w 0x20742f083d31b1e 0x1e43cc838b02aa 0x2ae13c885b117a 0x165c2318a19116d))) (q (q (w 0x89428d8aa706ca 0x90411e81c90b86 0xf4c0318e2d00fe 0x1e641c5881d0bc2) (w 0x1d943b8827900f2 0x216c2f88aeb102a 0x213c56a8b03117a 0x107408040638156)) (q (w 0x95c02c8481047a 0x63425184ed1bda 0x55440e85e100c6 0x9e403c87990716) (w 0x1d2442487d10ee2 0x216c2f88aeb0f8e 0x213c56a8b03117a 0x111c32140598156)))) (q (q (q (w 0x128c12b825b002e 0x1c4c02c82e31d9a 0x1dc458185f115d6 0x554055884f15aa) (w 0x1e43cc881d0716 0x178413c88bd10b6 0x16a02cc8b111aa 0x3a5c36e82570c26)) (q (w 0x1ac456a87710da6 0x3c31f8b13109e 0xc02f88d30156 0x178402c85b1039a) (w 0x216c1e98c1304f2 0xec469400391aa 0x235400188d10002 0xb9a001c85b117a))) (q (q (w 0x44f083af084a 0x16659b86a503d2 0xebc21280c91531 0x16415b8ce9166e) (w 0x1f9a02cc6a50002 0xe94049405b8bfa 0x16a02fc3af1216 0x16e00c80850b22)) (q (w 0x8e4173406396ee 0xebc02c86db0c52 0x7a400089e1166e 0x1744a740798d4a) (w 0x26ac3fe846b002a 0x1e433d86790d8e 0x1adc03184d107d2 0x1a9402d888d166e))))) (q (q (q (q (w 0x16c36c8646802b 0x1d202ec015080e 0x2e4c031ca990002 0x101c352805d1bf6) (w 0xcac1d28015080a 0x61c02c8b37075e 0x5602d8b770d4a 0x7dc000859f13c1)) (q (w 0x16b410e4059881a 0x278202cc0591532 0x4206818f05ce 0x1643df890a80bb) (w 0x5602d805d002a 0xfac0d7804d0a09 0xa7c184804304be 0x136004894e8087))) (q (q (w 0x11f202cc0b50245 0x33ac54c805b853e 0x17631a859d0b22 0x1d602d83670195) (w 0x2ec1668ad11949 0x253a03cc1d90556 0x2d8c01a80790086 0x24c3fe89ab07ce)) (q (w 0x2a642498805081a 0xcac1d28f650b52 0x17403a8ceb111a 0x167c48c40358c6a) (w 0xd466340438b22 0x44f083670fce 0x5600a8c130146 0x24201ac2731119)))) (q (q (q (w 0x544fe405d8152 0x27ec2d68a4880eb 0x253a03cce7b0002 0x80c5804085874e) (w 0x44c05d80d90f0e 0x15c45f140918556 0x169c46840ab8bc2 0x9bc22940bd919a)) (q (w 0x1a6415687168183 0x32e0e0832e8193 0x62a071c3451729 0x20bc5438cfb0b5e) (w 0x301c1c240eb89be 0x74075806500ce 0x1e2c4a782c90ad2 0x2f2434a841b0972))) (q (q (w 0x32fc147815919a6 0x20b454d872707a6 0x33ec551883915aa 0x137c342882f150e) (w 0x4fc23d401d911a 0xd7424b40659592 0x225c4e9811480cf 0x218c66580e881d7)) (q (w 0x9c015885b19f2 0x52c2688cfb022a 0x19c6048abb01d6 0x32545ca800502fe) (w 0x1e7c4168c031536 0x2a1c00f85f1055a 0x1a1441c8ad5105e 0xf4c6098b2f0016)))))) (q (q (q (q (q (w 0x132c011402b911a 0x242c07487e70826 0x2e540e481cb038e 0x20e456a8be7192a) (w 0x145b1817f0d0a 0x24242978c688047 0x215c0c186ed19f6 0x1bb404e817281d7)) (q (w 0x12147ba81830e56 0x2d8c01180eb01d2 0x20b4601800505ba 0x17c43cf8369154e) (w 0x2b544178a87003e 0x25aa04ec6851072 0x32bc4bc40eb86ca 0x3ac08a812506ca))) (q (q (w 0x2c04e8cf90306 0x2f9c2f8801f0056 0x1e7c4168a9b055a 0x20bc543883915aa) (w 0x1f9a015c88d0d0a 0x72c0e4809d995e 0xabc41c8ad50592 0xf4c60940eb8d0a)) (q (w 0xdc41fb87508203 0x2e54058806709f2 0x404367817f192a 0x2b543a384bf1512) (w 0x1a14416815f1072 0xd4420540b18556 0x11bc28c84f90fde 0x2e541cf846d08d6)))) (q (q (q (w 0x44e08086cf192a 0x13e2033c17f00cd 0x2c41d080670be2 0x33e41b68c6b0226) (w 0x2e544d5815f0556 0x2b544168a9b192a 0x1a144178a871072 0x19e44680eb0056)) (q (w 0x2561558cf90129 0x1942d785e30769 0x96c3f887a90c86 0x21bc25086f10dee) (w 0x14c42978cfb012a 0x9e42f88ecd02be 0x2a6c2d180e51606 0x20e456a879f105a))) (q (q (w 0x20d43bb882f150e 0xd7446740658d0a 0x2762d1809c812b 0x2c606583d506e9) (w 0x19c59780650139 0x1b3c00e802b01d6 0xae446894f0202 0x1b7a032c5a30129)) (q (w 0x5fc080802b0cf6 0x74005850b111a 0x19e00e800a8057 0x624170825719d9) (w 0x1bac38980dd16e2 0x27616482af103e 0x3a4482802f0681 0x1bac39480df17aa))))) (q (q (q (q (w 0x45404e81c9039a 0x20b46018c95172a 0xb740bf87710f3e 0x14080867b16c6) (w 0x20e456a85f11606 0x220411b409d8d0a 0x5b44c382570692 0x30240e68da30942)) (q (w 0x3a44848f3304e2 0x33ec0b280a909a2 0x2e5404e839d185a 0x1dc456a879f192a) (w 0x1a144178a871072 0x4045b182dd0d9e 0x414431409d800a 0x940148f8701d2))) (q (q (w 0x2f540748042804b 0x2cbc0ad814b031e 0x5dc29c80e509a2 0x20b46018025013a) (w 0x20dc3fd88390ec2 0x140808b630d0a 0x5fc0324025911a 0x14e4268840b165e)) (q (w 0x1fec0128c95172a 0x5dc4468685106e 0xc0c4f58b128087 0x4040028b6300cb) (w 0x8c430409d911a 0x2b54002809d154e 0xb7444686851072 0x3e1c58e8197019a)))) (q (q (q (w 0x20b460180e9090a 0x22340028b630d0a 0x18448540238086 0xac0338023004a) (w 0x168c5974023929e 0x18620580950087 0x3a458e80cd00c9 0x38ec1b18b1280cb)) (q (w 0x19448585b1165e 0x2d8c012802317ce 0x2b5464a8b95000a 0x5fc01586851072) (w 0x22344a780670202 0x2b5463589aa8047 0x182012c6851072 0x5fc64a8b9509a2))) (q (q (w 0xbc0584061911a 0x944a7402f86ba 0xd944c340258046 0x25ac05484d1005e) (w 0x1445e8c2d19f6 0x20bc5438c95172a 0xbe446817f0d0a 0x1864a7806100cd)) (q (w 0x6dc10d836d05c1 0x20e456a882f150e 0x10441da40658d0a 0x49407080db1592) (w 0xb8425187a10e56 0x33e400f806506da 0x20b454d80050556 0x14d4099883915aa))))))))) (q (q (q (q (q (q (q (q (w 0x5dc4178a87158e 0x1a1441b87fb0a72 0xac01780611356 0x8c446894f00ce) (w 0x31f4437401f804a 0x26aa013c0270052 0x20e456a85f1011a 0x1a144168a9b004e)) (q (w 0x13c43514029911a 0x2cbc072836d06ca 0xb1426887170296 0x30b467d896b13a6) (w 0x9c01483f507ee 0x8c012801f03b2 0x2a1c03381010d9e 0x1a14416882f1536))) (q (q (w 0x76446801d129e 0x7e05a817b0271 0xaec0bc809705d9 0x44ed402385ea) (w 0x4468402593be 0x1004609402991a6 0xbe3dc8c128057 0x1864518001113d)) (q (w 0x1964fd800113f1 0x912033c36d0101 0x33c1b7807f000e 0xaac0a282790482) (w 0xdb4424877f0ede 0x1e6358a770f36 0x11fa03fc3190505 0x2644d740818636)))) (q (q (q (w 0x1e67858078811b 0x34204ac0a513c1 0x7ac0684097864e 0x2c617b8502813b) (w 0x7a066c4250471 0x14041401f89c2 0x33e33d8c128107 0x304a068c12f1825)) (q (w 0x18a460940db821e 0x37e09a8c1281bb 0x304a070c5251825 0x1b8460940e5880a) (w 0x40636e8c1281d7 0x2e52082c13b1729 0xd345ca410f8252 0x45619d8b948227))) (q (q (w 0x2e52091c19d1729 0x64c5ca41298346 0x4ce0c88b94825f 0x117209ac14f1729) (w 0x4c40d941398262 0x4ee2ce80da8263 0x123209fc0dd0201 0x54424a414b8c7e)) (q (w 0x5360ec820b050e 0xcc2053ceef014d 0x8c4197414f82ce 0x36c08b40a7814e) (w 0x54617886cc822f 0x1f9c00085a913c1 0x30d20aaca9906ce 0x56e0ec80bf171a))))) (q (q (q (q (w 0x201422f8c7507c5 0x1ff400989ab0862 0x57e0aa80150002 0x3b424e81630725) (w 0x11c14f8099048e 0x5bc09e807303de 0x1f9c0af812d01e6 0xc7c1d2832b13c2)) (q (w 0x11e0aa89c90002 0x2782039cb410d09 0x26aa076c7e7198e 0x253c4f0822b0566) (w 0x4076888d1626 0xcf4178834f06ce 0x3440884047808e 0x11c079c0db01db))) (q (q (w 0x4b601a8b368223 0x10940248d8907d9 0x5561b383b2827b 0x174420184d11999) (w 0x540aa800113c2 0x4020aac42f0b92 0x2544a7415f81a2 0x59e067810082cb)) (q (w 0x18e0aa806301d9 0xcac1f182b701d5 0x554031840d074a 0x11ac0f38e6a80c7) (w 0x1744268878281db 0x2a031c01900c6 0x36c08040a38146 0x5a615c899e82ab)))) (q (q (q (w 0xcc20b7c38906bd 0x32a0b9c0e3021e 0x3bbc0b940cb9dde 0x5260a482ea82ef) (w 0x13020bcc0fb05b5 0x2a8c0be8171015a 0x4341b686970d2a 0x13b43428cbf105e)) (q (w 0x39cc0f68138815b 0x2940008bf90d8e 0x4361868c49069e 0xe3c1c8828907d5) (w 0x5f6094824682e3 0xe440978333071d 0x8e067802282ff 0x5420c1c2ef0721))) (q (q (w 0x37c1f5415187ca 0xe4c0728332830f 0x3ba0c4c63f06be 0x922077c0af05de) (w 0x91c0e0832d020a 0x90c16c8134820b 0xe34199810f065a 0x412087c2ef015e)) (q (w 0x5fa082c129025e 0x110a09ac0af0602 0x3bbc15f80a702e6 0x394066417381c6) (w 0x4040c381888317 0x61e31f8eef0672 0x10ea0a5c3010295 0xc5c248418d80c6)))))) (q (q (q (q (q (w 0xfe09e803e831f 0x4fa0c8c5d100b5 0x169c485413f9dde 0x64e00c8b2f0fce) (w 0x1f9c03c8011165d 0x65e04e897c8023 0x2cbc0cec5a70fcd 0x59e7778166833f)) (q (w 0x64c0d0c5ab0fcd 0x6962d4890c8347 0x69e0d181930fce 0x68c0d3805f0085) (w 0x64e59b81930fce 0x1e42d381fd14ad 0xa203cc7e703c6 0x169c59741a38b4e))) (q (q (w 0x2262128088834f 0xcd203bc0770315 0x33c77781670292 0x1f9c00c81a68293) (w 0xeca0c5c7e70b56 0xfb40ca806b085a 0x2220cac0d101b6 0x18c1338af502da)) (q (w 0x36c035864f0ba2 0x274481406b881a 0x6be06d8414834f 0xb440d9ceef06bd) (w 0x1dc15041b78712 0x70e06787d48383 0x91a0e3c08113c1 0x32e07181770196)))) (q (q (q (w 0x6bc03180891531 0x168c59785910b52 0x126c4a84063818a 0x168c597859100d6) (w 0x1ae03184ed0b52 0x262c13f833f1589 0x25bc3428365105e 0xc3c2d18b2f028e)) (q (w 0x18c27685a900d6 0x4ec201841480c7 0x168c597805f13fa 0x18e0e3806303ea) (w 0xf1c2c8861f022d 0x7d42d18b2f00be 0x2d8c4468063038e 0x2782031c88d000a))) (q (q (w 0x27344b7406b8b46 0x7d402f81b7018b 0x17e597848501d2 0x45e206818d08f9) (w 0x27842d185a900bd 0x64c59b80630102 0x278202fc0f90fce 0x36a031c1930136)) (q (w 0x1dc04982a10216 0x2dc4f04077881a 0x220c4df803a8103 0xec20681c08077) (w 0x253c2c885a901b6 0x262a049c5a3165e 0x2b41b28bf102f2 0x16a44b78883137e))))) (q (q (q (q (w 0x2cbc049830f00ee 0x1240ca40778b46 0xec597871b084a 0x1dc2d485a30b22) (w 0x1f9c59b80630326 0x2a6409e80888077 0x70c0cc85a3165e 0x16a401d894f0576)) (q (w 0x64c3f380770606 0xee0058063166e 0x31408b828d0199 0x16a40dc8b2f036e) (w 0x10ac1c48b370fce 0x64c01d848501d2 0x17c44680630016 0x2d8a01dcb37075e))) (q (q (w 0x5ba02fc005038e 0x17c446406385a2 0x1f9c2d18193166e 0xee01d8015165e) (w 0xec02fc0ef13c1 0x1dc0d188b080ef 0x62401040778fce 0x7fc04140899dde)) (q (w 0x169c48940838176 0x20c2d389148127 0xb740448b130126 0xec02780af01ea) (w 0x82041c7e7129e 0xb74041801117ae 0xec02780af01ea 0xa645fb4083965e)))) (q (q (q (w 0x2bc02780830002 0xb7403b80f50076 0x169c4814077812a 0x2784000813512fa) (w 0x1de3f3803b00ee 0xea041c0010021 0x2f44584089881e 0x20e00080830112)) (q (w 0x28c2044c5a513f9 0x45eb85a70122 0x2440ab81528123 0x22341ee87e70002) (w 0x253c04180010022 0xc341c8408393c2 0x20c4f08113009e 0x65c01440838076))) (q (q (w 0x2744b940918002 0x69c4584093918e 0x20c3f380910b4e 0xc042d3897c8123) (w 0x1f9c00883dd0d1e 0x15c4fe409b8002 0x20c04d803a813b 0xc04248890c8137)) (q (w 0x2484489890300a6 0xec3f380910136 0x14e4a7808300ee 0x278203bc0f314ad) (w 0x8c4d5405380a6 0xec04180530226 0x14e1098a228047 0x6ca041c001033d))))))) (q (q (q (q (q (q (w 0x10a448a8b130712 0x2fc10488b10062 0x20c489880f09da 0x253c31f80010076) (w 0x169c10980288123 0x36942838a348137 0x103c01d87e713fa 0x8c05f803b11aa)) (q (w 0x28d423584ae815b 0x61c4fe8b1317ae 0x319c05685950b5a 0x229c490803b0fce) (w 0x272056c023017e 0x2ed43c08aa9185e 0xc040b88a350736 0x2fc05689810296))) (q (q (w 0x2444908a2703aa 0x253c011803b0fce 0x1f9c2ca81428123 0x824458409d85ba) (w 0x245204ec03b013a 0x13b4018801117ae 0x404e80831226 0x22c2041c7e70bce)) (q (w 0x26c008809d881e 0x401d83870126 0x253c04880830fce 0xc451840938046) (w 0x25f4511814b09da 0xc62f380010b4e 0x24c01880331225 0x8c01d87e70106)))) (q (q (q (w 0x27f2011c091129e 0x8c4908efd07be 0xec31f8ab50c7e 0x8e48581a113c2) (w 0x13c018c0af0725 0x20e2c880f28067 0x36465283d7091d 0x24e2c7825c8123)) (q (w 0xec01189e1016e 0x66c15140238fce 0x8a056c391071e 0x2cba062c7e70b46) (w 0x1f9c06280838106 0x1fc4f040238046 0x78c068407f8076 0x39cc1d540c586be))) (q (q (w 0xeaa066c0f1125a 0x6ec03f40d98b92 0xf2077c023002a 0x1b2406280e50812) (w 0xec60b80150786 0x1724160403d8046 0x36453e40c58d8e 0x1b241fc80cd018a)) (q (w 0x163c59740c5802a 0x6c404889ee819b 0x5406681fd046a 0x2cc60b850b00c6) (w 0x1de43c08c0f1806 0x1f9c1788b130442 0x8c1a7894f067a 0x16cc4b740918076))))) (q (q (q (q (w 0x244481897d07be 0x404062834f0646 0x305c0778b63002a 0xac01e80230076) (w 0x16540d2891e8057 0x2fe415b84070212 0x18fc06883230216 0x18c07787e70056)) (q (w 0xae011803b182e 0x29f4031ce7301b1 0xd7c31f8323069e 0x3bc01e802b01d6) (w 0x8c00a8c170076 0xf603186c68057 0x8c00a81bb13c1 0x154554805880c7))) (q (q (w 0x9d42ee87790f02 0x295c4a78a25010a 0x15648f89df1146 0xec015830100c5) (w 0x25fc0768a248057 0x1664518a33129e 0xac597831700d5 0x8c00a803b0fce)) (q (w 0x3ac20486c88057 0x18e60b8391015a 0xea035c3210755 0x18e015802300c6) (w 0xd7c1ee80911871 0x5402a863f0d16 0xbc458983c30056 0x2d8c3f38c17067a)))) (q (q (q (w 0x8c031834f00fe 0x37c0af40558076 0x540dd805480c7 0x1e448f40558046) (w 0x33c01580150d12 0x540dd802300aa 0x540dd40558046 0xd7c2c780d080ff)) (q (w 0x305c1ca829d01ca 0x1543f38015165e 0xae01d80230056 0xac1f5858f00c5) (w 0x8c60b8015165e 0xcba011c7e70076 0xae77782bd01f6 0xee4bf800112f9))) (q (q (w 0x29d202ac2f30661 0x552038c071013e 0x62c485408581a2 0x1a640388be68123) (w 0x23604689a680e3 0x27e4f08c4112dd 0x1102056c3c912dd 0xafc02a809702e6)) (q (w 0x18fc0718eef015a 0x39c5e5820680ab 0x4cc1df81190152 0x124258809f050e) (w 0x2b64f085a512de 0x11ac1088555041d 0x278434c80ad01d2 0x2a41df89be815b)))))) (q (q (q (q (q (w 0x19c544814d024a 0x2a6c1558c6b180e 0x17c43cf8ecd1086 0x176c07e884f15aa) (w 0x2b458940678636 0x18d418d806700aa 0x2544a7888d13c2 0x2804074809e80ab)) (q (w 0x2b543e8888d08e6 0x1b0c133884f1092 0x176c02a84e705c6 0x2440118095129e) (w 0x1f9c2c785a5166e 0x1f9c2d18b37075e 0x154041808080ab 0x29a02ac00b0fce))) (q (q (w 0x35dc4f04067829e 0x27e048808381a2 0x27a053cc170d8d 0x2cdc1d787e70b1e) (w 0x35da04fc7e70b46 0x202056c9e10c7e 0x2cbc7b281af0b22 0x2443f38055013e)) (q (w 0x29745d188d480ab 0x36542d2800713fa 0x1dfc54d8a8d004e 0x177416e815d0ef2) (w 0x1f9c0ec8b37028a 0x12c4091811a800f 0x2a415f8b470092 0x3a445be898113fa)))) (q (q (q (w 0x17204fc9e10636 0x12c4427811b15aa 0x26044b780fd0092 0x17618d85a50bba) (w 0x25c15f80670881 0x3bbc04f816d00ba 0x76413c85dd0c6a 0x278418d85a50c7e)) (q (w 0x3c107898080cf 0x7640338b130b1e 0x2cdc0a2800313c2 0x253c003888d0fce) (w 0x19e048802300aa 0x5b402e82bf0475 0x76413c85dd013e 0xc6c3f385a50c7e))) (q (q (w 0x2cdc0a2888d0006 0x8c4a7800713c2 0x15403383610122 0x7d45848c1a8007) (w 0x2cdc05c80030122 0x85400b40078006 0x2c4c1d887110056 0xe2c1b2844505c2)) (q (w 0x1dc41de836d1d9a 0x213c21f8b5f0f3e 0x216c07e85a5076e 0x1400388d511a6) (w 0x17740118091111a 0x2cdc02a82790fce 0x25ba002c0030586 0x2fc45d185a500fa))))) (q (q (q (q (w 0x24400289e10fce 0x20459b83af0006 0x137c42285088007 0x8c02a8003111a) (w 0x242001c00b0fce 0x5145b18005815a 0x740114007966e 0x2443908007800e)) (q (w 0xe07c8b370006 0x5e60b85910109 0x76048803713c1 0x5c597402b800e) (w 0x2b9c777802e802f 0x56441b87fb02d2 0x9dc060402f8d0a 0x2c4017403784d6))) (q (q (w 0x2cbc2c880d101b6 0xdbc01b402f802e 0x2c44c0807316e2 0x179c453859101a2) (w 0x2234270802f0bd2 0xac00b83cd0302 0x24402a8003000e 0x1f9c2d187e70046)) (q (w 0x1f9c01582f90056 0x21c29b4003966e 0x1c243f780410a32 0xc541788390800f) (w 0x16443f3401785de 0x992017c0810057 0x103c4f040378c7e 0xde01b891e8083)))) (q (q (q (w 0x5c48f863f08a1 0x16944f740178006 0x1760d5808080ab 0xe4c1af816302f9) (w 0x19e7778115027e 0xa8a039c37313c1 0xd7c1c8838f02c6 0x1f677781150202)) (q (w 0x47a039c0730005 0x2163f380730b1e 0x21201ec03d0201 0x2163f38591005a) (w 0x39cc53e801900d5 0xc6448f4019869e 0x214041406b862a 0x24340ad89128107))) (q (q (w 0x1f9c1568083006e 0xc00b894f0046 0xe4403782a2802f 0x1ec19e838f0202) (w 0x34403580171626 0x2140018111182e 0x344178803c802f 0x2140018111182e)) (q (w 0x1cec1bb8126806f 0x9a40288007093e 0x323c50e8ba501aa 0x13840ad801f037a) (w 0xc9415580b302f6 0x2aa43818c0f03b2 0x244c1d387810ff6 0x8c3f383011206)))))))) (q (q (q (q (q (q (w 0xc042825d1162 0x5c01b89e10d12 0x1e4a7808501a2 0x244a00bc08501e5) (w 0xc18c88b11c5e 0x103c090401f8046 0x2c4a01ec0010006 0x248400f807d001e)) (q (w 0xc039891f023e 0x253c0ec808501a2 0x522028c0070fce 0x2c4c48182a9023a) (w 0x1ad403682cf026e 0x5ec0598ad50e8a 0xa04458801f109e 0x248401e85dd09ce))) (q (q (w 0x144039891f023e 0x253c0ec8023000e 0x103c00840078fce 0x7d400189e10002) (w 0x169c03b4011800e 0x29647178a22803f 0x7c2d380010052 0x253c00380370022)) (q (w 0x463f38023010a 0x28c200fc00100a5 0x2f5c554888d08e6 0x3dc1d380650f02) (w 0x8c2d380010052 0x253c00880070fce 0x10a002c00513c2 0x1f9c04280030222)))) (q (q (q (w 0x4600b8b2e800f 0x163f380050b46 0x242c04281b513c1 0x5c0dd4005800a) (w 0x2962002c005002f 0x4201bca5d0002 0xe3a002c005033a 0x242c14889e1062e)) (q (w 0x460018005015e 0x10e002805f0005 0x16b454c82930ff9 0x26ac5b1888d1ada) (w 0xb402189e1026a 0x1400180230fce 0x28d2028c1f5129e 0x144008405397ae))) (q (q (w 0x144003800a80a3 0x1ac1ff890a80a3 0xb402fc0050006 0xccc0708a3280db) (w 0x6a41c883930632 0x2aa4239806306be 0xf0c60b8c670f02 0x3a22031c0bf01a2)) (q (w 0xe4031897f04ca 0x17c036888d01a2 0x14401187e7129e 0xe60038003000a) (w 0x58c124808f0261 0xb44080835f0462 0xe4c18b88d300b2 0x13841e18c1707fe))))) (q (q (q (q (w 0xd7a02cc6350522 0x164040405f898a 0x17c09c40599216 0x22341a3805880bf) (w 0x278202cc3c31216 0x16448580d1156e 0xe8c02f86c880b3 0xf0c60b8023014e)) (q (w 0xc01680d1000a 0xc028802300b2 0x1e0038039000a 0x27f2016cba30111) (w 0x1e045548c37081e 0xb449081d5176a 0x297401b80ff1626 0x2844c0402d817e))) (q (q (w 0xb405f8921020e 0x258c01685ab12c6 0xde1b98a5c805b 0x229c4c080ed00a5) (w 0x3bf44fe8b7511aa 0xc52e80371242 0x5c513802309c2 0x1c4b18a27005a)) (q (w 0xc01187e700a2 0x6ec00e4007800a 0x1c00580050012 0x22c418b88d2800f) (w 0xa44458400980d6 0x760578183071e 0xb600183151215 0x8433281290195)))) (q (q (q (w 0x412010c0af00ce 0xb45b14037815e 0x760028003003a 0x1840e28bed13f5) (w 0x414c811f004a 0x1a3c4fd402d8c6a 0x1a645e58b0717de 0x2cbc14880bf0b4a)) (q (w 0xf448f402d805a 0x1f9c0028003005a 0x2c4a016c0070046 0x14001802d0706) (w 0xa6c25288c8805b 0xa42d288c10d1e 0x8c3f3802d11a6 0xb60018009000e))) (q (q (w 0x1f9c4f08ba300a9 0xb601680811226 0x240168e0f11a5 0x5c00e8003129e) (w 0xe1c00f89e08013 0x6744a780430006 0x16ac00487e70346 0x582004c7e70012)) (q (w 0xc044f04017815e 0x8c324888c803b 0x19a00fc009000e 0xc8c52b80cf0532) (w 0x3d400f8b13016e 0x7d400280030012 0x443f385a70022 0x44057817e8023)))))) (q (q (q (q (w 0x9a008c0050006 0x1c200fc86305fa 0xa64018402d8192 0x3d40108b128073) (w 0x2412010c2990d06 0x37401082fd02ce 0xe40978129048e 0x2a6c597801f005a)) (q (w 0x2a8c41c8ad5105a 0x32a00fc685105e 0xa5c14c899b057e 0x2c4a016c0310043) (w 0x266a018c0cf00ce 0x840168031006e 0x7d40ea832317ce 0x2b5434180f5003e))) (q (q (w 0x142d186851072 0x1c00480110006 0x6ea00fc7e70046 0xc008801f002e) (w 0x36ac0404011800a 0x7e18b8902802f 0xaa477783390661 0x47421482cb1626)) (q (w 0x213c56a8745026e 0x139c00b85db0d86 0x1c00880b302f6 0x1f9c0118003000a) (w 0x254003c94f0012 0xc244854009800a 0x441a581608023 0x1400380090376)))) (q (q (q (w 0x16ac00440038006 0x130c001c7e70006 0x1e1bd8002800b 0xeaa004c0a30005) (w 0x2a008c3f1058e 0xc004802f008e 0x2045b780028013 0xf6a004c0090fce)) (q (w 0x20dc3828a870ff6 0x13843428839105e 0x28d200bc0b502f6 0x2cba010c9fd0132) (w 0x10459b40098012 0x247a011c003008a 0x8c5b1402d813a 0x14ec0ba81be8047))) (q (q (w 0xbe13d86410c76 0x186430a818506f1 0xc613486430a76 0x1a6c1be837f0701) (w 0xc431c844f0daa 0x1294061402f805e 0xc455b89148063 0x14194802f0a16)) (q (w 0x1ddc01380d31a1e 0x21446078aa90ff6 0x1e043bf8b3d1536 0x177416e8b610ef2) (w 0x169c07a81d9166e 0x242c789e10256 0x2ec00180450fce 0x2c94f0046))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2040049),(1,1867902),(2,564561413077937392292771323949),(3,15301304375),(4,15301738541),(5,2064508),(6,563000534916046884),(7,4612194957624430927908),(8,42041703731855336391981685054676664365),(9,572023679639806007),(10,16980516960),(11,36574138550910939258134553),(12,76473782489588980136214573),(13,1121502422638075948),(14,106115288719480),(15,9187347845152479035432),(16,9297920205607601356872),(18,8053981251),(20,83570937692184),(21,15301812327),(22,7416460404726352379928),(25,869291491548561436),(26,15301861441),(29,100063612108854),(31,72846193252408658647785568),(34,8523808833),(37,1387210946589925417),(38,139104394575916),(39,106113677393948),(43,1121506821087354976),(45,8892393603553935302752),(46,15301804135),(48,8053981191),(50,109959216758856),(52,544982287713189913),(58,1085477469681352776),(60,8855464068462655832105),(63,139103522725984),(64,983152),(69,833265441161150488),(70,7084310916759904911424),(73,1121502421429657701),(74,12147687468),(77,4868075441014342573034749345112088),(82,16711589932),(85,38388006967718801656021012),(87,106115556016156),(94,1080989265095368728),(99,10201767965),(107,12544348967910376710169),(129,1121506821087338649),(131,106115154387097),(134,76473745596100832716922909),(135,623980117370539094424796102684),(136,139104395731046),(149,16712130662),(150,15302393983),(160,72846193315463453087678560),(168,1139540461049610268),(169,16711876710),(178,8053489708),(181,153933708468244),(184,869298094524334124),(191,869298094523908124),(199,1121506821087240288),(200,8892235973167319720032),(206,15301746729),(210,900812292571832360),(213,15301746791),(214,106113677860960),(220,15301812337),(221,16107995257),(231,100617462030438),(254,136902687375456),(260,136902150922336),(273,6752301057431114416230),(278,869297544702009446),(287,1085473625686343776),(302,136902151053414),(305,136902151151674),(328,106114751733804),(330,1085497266528395308),(332,132504104607788),(376,139101174472732),(389,8892199937772157141036),(405,197),(412,106115557187628),(417,9298280528217038094390),(421,106115557138476),(427,869294245227429932),(481,139101174472748),(485,106115020169260),(494,136903761928288),(498,139103052759068),(503,532372554500314458727791198252),(511,1139516820946231340),(513,132507056963628),(518,132505178546272),(519,136902688120985),(524,596745435509870818425693446188),(532,4612172457768638652436),(539,990910679237263456),(569,12544222867120810532893),(604,1769972933713297474),(611,1765480876608716806),(640,277330608654923735874344075280),(650,37782916796572979628900377),(698,572025877857476637),(804,4612122914324446879769),(902,32154452271064085514196671098464081357266514739206),(924,1711436586065731685),(938,15384998935372285378580),(961,572025880273846364),(1006,314466089824205014044938313753),(1011,1867876),(1048,1387155418434150425),(1094,84),(1157,1376296),(1191,1474612),(1237,1490998),(1264,2031736),(1322,37782510914142569163333649),(1347,3416405),(1356,1638472),(1364,3514709),(1371,136905708019881),(1386,3547445),(1415,37783433354953238614933524),(1417,1523770),(1428,797230050293841964),(1431,1966192),(1435,1572928),(1455,136903627710648),(1457,1245208),(1529,15385039471619370197012),(1559,12544240881519320178708),(1572,16846364856),(1589,169328482099236),(1683,572025880273756245),(1782,83566440718357),(1815,563003285439946777),(1840,1720444884831944751),(1900,9298136362446528184406)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2320383 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1a22011c4a502a5 0x1412e8903003a 0x278409585a7166e 0x1143f380090b1e) (w 0x2adc48940058006 0x27840958005004f 0x243f385a70b1e 0x160018045166e)) (q (w 0x2d8a00ec01d003d 0x6200fc9e10206 0x11459b830d1892 0x144f0800b0006) (w 0x5440088436800b 0x2431a82f107ca 0x7f2008c3dd009e 0x63c00889210b2a))) (q (q (w 0x2cdc00287e713c2 0x22002c003008a 0x2ec45b40118356 0x2ac589822d12e6) (w 0x2cdc207800f18d6 0x38bc016400f808a 0x213c56a800f1226 0x253c0ec87390b1e)) (q (w 0x1a4c3f38045166e 0x98a007c0090006 0x440e789ab06f6 0x2cdc007c00f1216) (w 0x27840018005008a 0x140ce8008800b 0x242c2cd81fc800b 0x2400289e1031e)))) (q (q (q (w 0x160018045166e 0x11cc12e80231229 0xb3c3c080271552 0x253c0ec82ab1bda) (w 0x103c09580050fce 0xc0228b370022 0x13843ee401993c2 0x4345af8a27146a)) (q (w 0x1400c830d003e 0x27840018045166e 0x1400e8688800b 0x11459b80110256) (w 0x242a002c9e10006 0x2cdc0028011831e 0x169c4f08003008a 0x2cdc00780090fce))) (q (q (w 0x444f08003008a 0xc4f08045166e 0x163f380090b4e 0x1f9c2d280931219) (w 0x2cdc4f080050012 0x1f9c2d38003008a 0x1600481b90012 0xd459b805d04b9)) (q (w 0x2648589e10006 0x1ccc3fb816b0e19 0x3e26f8a550eaa 0xac04681110041) (w 0x460018013006a 0xaac008806916c5 0x2459787e70b52 0x1242c882228023))))) (q (q (q (q (w 0x4e3f389a712d2 0xc5408383ff1301 0x5fa009c0050026 0x5c05789ab05fa) (w 0x240098b3716c6 0x1400180351652 0x243f385a90022 0x1402640119216)) (q (w 0x22340088b2f0016 0x4669380028017 0x27e2009c0090016 0x1404a401780ea) (w 0x7e09680028033 0x5c088803f1241 0x168c2c885a90376 0x253a010c01f0fce))) (q (q (w 0x6b400281bb0832 0x1f9c2d5801f0042 0x8418581ba8043 0x5a010c01f000a) (w 0x5e3f381b90b52 0x103449084030529 0x5c0dc8b2f002a 0x5e3f385ab000a)) (q (w 0x254441780b517e5 0x1f9c2ba8685116a 0x2402011c4ed0006 0x8c2ba87830322) (w 0x6e459784ed0006 0x16ac00f8021002e 0x8406340178fce 0x5c002801f06ae)))) (q (q (q (w 0x8fc59740219242 0x8603f80208047 0x143f383cb0349 0x502013c017003e) (w 0x35c02d89150b22 0x17442ed8a87165e 0x1f9c3428783105e 0x842768003003e)) (q (w 0x6e40114021804e 0xc01a80210116 0x7c00280170696 0x5e44687e70b56) (w 0x1459782990065 0x5e00f81b9002e 0xdec4f0801d02e1 0x5c59b80050786))) (q (q (w 0x3b6200ec003006a 0x63c34789fd185e 0x2d44908a5d062e 0x20c43c08aa9003a) (w 0x2cdc0028b6302ca 0xc3f38035002e 0x6600b8018803b 0x2fc21485db0101)) (q (w 0x742768019129e 0xd0a00ec7e7002e 0x29744fe800707ba 0xd459b87e70b5a) (w 0x1e200fc0170006 0x740fa801f002a 0x50200ac0171626 0x1f9c52b8a330b2a)))))) (q (q (q (q (w 0x1940018035166e 0x35c01d8057002e 0x16b4554800700ca 0x169c02580290f02) (w 0x7400a8019129e 0xd400b8b371626 0x2782003c7e70006 0x6c4854015802e)) (q (w 0x5c59b800513c2 0x5c200cc003006a 0x59416183390646 0x760fe8a988037) (w 0xb7400d800100f1 0x2cdc003801903ea 0x1400b8003006a 0x26ac18081708033))) (q (q (w 0x1c19c801913c2 0xd400b8b37000a 0xc5c1cb40078006 0x165400e40178522) (w 0x5400b890b0b5a 0x1c02780af0fce 0x140018035166e 0x1c1048014800f)) (q (w 0x22340018035166e 0x242d18012800f 0x2c3a009c0070fce 0x1a4c3f385e50762) (w 0x1a00ac0070006 0x2c4a008c9e10022 0x137c35b800d021e 0x2944a781d5000e)))) (q (q (q (w 0xc643f38013000a 0xc01a8011166e 0xc01a809b017a 0x2944a780010d06) (w 0x1f9c00980050022 0xc0415f83ee801b 0x14f40b684c70076 0x143c51884b90a02)) (q (w 0x21540078e610a22 0x542eb83390fee 0x2c4c3aa802500c2 0x2ec2d68a550a2a) (w 0x75400686490b4e 0x459b80a5129e 0x137c00980110d06 0x1c00287e70d26))) (q (w 0x22001c003006a 0x459787e70b4e 0x160dc800193c2 0xc00285ab0015) (w 0x223400087e7000e 0x32b0ae6 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h31 h44 h52 h58 h59 h64 h66 h73 h81 h82 h106 h113 h116 h122 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3767,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z983 52),(R Z4114 u106 106),(R u52 Z983 52),(R u52 Z983 52)⟩,(R u101 Z1891 101),Z2792⟩,⟨⟨(R u7 Z338 7),Z3914,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1202,(R Z2142 u58 58),(R u121 Z3041 121)⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z3981,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1427,(R Z2376 u106 106),Z3335⟩,⟨⟨Z774,Z4048,Z774,Z774⟩,(R u31 Z1574 31),(R Z2620 u59 59),Z3569⟩⟩,⟨⟨⟨Z61,Z3830,Z61,Z61⟩,⟨(R Z1046 u5 5),(R Z4135 u106 106),(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u37 Z1915 37),Z2833⟩,⟨⟨(R u1 Z398 1),Z3932,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1227,Z2255,(R u57 Z3124 57)⟩,⟨⟨Z605,Z3997,Z605,Z605⟩,Z1443,Z2418,Z3390⟩,⟨⟨Z797,Z4064,Z797,Z797⟩,(R u37 (R u1 Z1678 1) 37),(R u52 Z2657 52),Z3620⟩⟩,⟨⟨⟨Z164,Z3872,Z164,Z164⟩,⟨(R Z1102 u30 30),Z4151,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u101 (R u71 Z2000 71) 101),(R u52 Z2878 52)⟩,⟨⟨Z460,Z3948,Z460,Z460⟩,(R (R Z1282 u73 73) u81 81),(R u37 Z2294 37),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z687,Z4013,Z687,Z687⟩,Z1532,Z2463,Z3452⟩,⟨⟨(R u1 Z830 1),Z4080,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1787,(R u37 Z2712 37),Z3668⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3898,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z4167,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2057,(R u121 Z2935 121)⟩,⟨⟨Z515,Z3964,Z515,Z515⟩,(R u31 Z1358 31),Z2342,(R (R Z3261 u95 95) u128 128)⟩,⟨⟨(R u71 Z736 71),Z4031,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1548,(R u52 Z2544 52),Z3515⟩,⟨⟨Z919,Z4098,Z919,Z919⟩,(R Z1840 u44 44),Z2768,Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1017 u82 82),Z4120,(R Z1017 u82 82),(R Z1017 u82 82)⟩,(R u101 Z1899 101),Z2797⟩,⟨⟨(R u7 Z342 7),Z3920,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1210,(R (R Z2191 u44 44) u59 59),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z588,Z3985,Z588,Z588⟩,Z1431,(R Z2381 u106 106),Z3352⟩,⟨⟨Z778,Z4052,Z778,Z778⟩,(R u31 Z1614 31),(R (R Z2643 u113 113) u116 116),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1058,(R Z4139 u106 106),Z1058,Z1058⟩,(R u101 Z1935 101),Z2841⟩,⟨⟨Z440,Z3936,Z440,Z440⟩,Z1235,Z2259,(R u121 Z3137 121)⟩,⟨⟨Z628,Z4001,Z628,Z628⟩,Z1447,Z2432,Z3424⟩,⟨⟨Z801,Z4068,Z801,Z801⟩,Z1712,(R u52 Z2661 52),Z3641⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,⟨(R Z1123 u82 82),Z4155,(R Z1123 u82 82),(R Z1123 u82 82)⟩,Z2026,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u106 106),Z3952,(R (R (R Z490 u66 66) u73 73) u106 106),(R (R (R Z490 u66 66) u73 73) u106 106)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u101 Z2310 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z697,Z4018,Z697,Z697⟩,Z1536,Z2479,Z3471⟩,⟨⟨Z869,(R Z4086 u106 106),Z869,Z869⟩,Z1814,(R u101 Z2729 101),Z3692⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3902,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1183,Z2064,(R u121 Z2941 121)⟩,⟨⟨Z529,Z3968,Z529,Z529⟩,(R Z1388 u95 95),Z2346,Z3318⟩,⟨⟨(R u71 Z749 71),Z4035,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u31 Z1556 31),Z2560,Z3527⟩,⟨⟨Z948,Z4102,Z948,Z948⟩,(R Z1868 u116 116),Z2772,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1021 u116 116),Z4125,(R Z1021 u116 116),(R Z1021 u116 116)⟩,(R u37 Z1906 37),Z2804⟩,⟨⟨(R u71 Z365 71),Z3924,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1219,Z2197,Z3105⟩,⟨⟨Z593,Z3989,Z593,Z593⟩,Z1435,Z2388,Z3373⟩,⟨⟨Z785,(R Z4056 u106 106),Z785,Z785⟩,(R (R Z1655 u95 95) u128 128),(R u52 Z2649 52),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1088,Z4143,Z1088,Z1088⟩,(R u101 Z1940 101),Z2856⟩,⟨⟨Z450,Z3940,Z450,Z450⟩,(R u57 Z1245 57),Z2269,(R u121 Z3144 121)⟩,⟨⟨Z652,Z4005,Z652,Z652⟩,(R Z1496 u95 95),Z2444,Z3432⟩,⟨⟨Z805,Z4072,Z805,Z805⟩,Z1729,(R u52 Z2665 52),Z3651⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,⟨(R Z1128 u82 82),Z4159,(R Z1128 u82 82),(R Z1128 u82 82)⟩,Z2033,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z496,Z3956,Z496,Z496⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2329,(R u31 Z3226 31)⟩,⟨⟨Z703,Z4022,Z703,Z703⟩,Z1540,(R Z2486 u128 128),Z3485⟩,⟨⟨Z877,Z4090,Z877,Z877⟩,(R u52 Z1821 52),Z2753,Z3710⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3906,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1193,(R u57 Z2076 57),(R u121 Z3027 121)⟩,⟨⟨(R Z543 u73 73),Z3973,(R Z543 u73 73),(R Z543 u73 73)⟩,(R Z1392 u95 95),Z2353,Z3323⟩,⟨⟨Z761,Z4039,Z761,Z761⟩,(R u31 Z1560 31),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3534⟩,⟨⟨(R Z966 u81 81),Z4106,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u37 Z1875 37),Z2780,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1028,Z4131,Z1028,Z1028⟩,(R u37 Z1910 37),Z2815⟩,⟨⟨(R u71 Z370 71),Z3928,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1223,Z2220,(R u57 Z3112 57)⟩,⟨⟨Z597,Z3993,Z597,Z597⟩,Z1439,Z2407,Z3384⟩,⟨⟨Z791,Z4060,Z791,Z791⟩,Z1659,(R u52 Z2653 52),Z3615⟩⟩,⟨⟨⟨Z155,Z3864,Z155,Z155⟩,⟨(R Z1098 u30 30),Z4147,(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u37 (R u7 Z1974 7) 37),(R u52 Z2865 52)⟩,⟨⟨Z455,Z3944,Z455,Z455⟩,Z1256,(R Z2273 u106 106),Z3166⟩,⟨⟨(R Z678 u30 30),Z4009,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1528,(R (R Z2458 u44 44) u64 64),Z3439⟩,⟨⟨(R u1 Z819 1),Z4076,(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R Z1760 u66 66) u106 106),Z2700,Z3661⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3884,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z4163,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,Z2051,(R u57 Z2926 57)⟩,⟨⟨Z503,Z3960,Z503,Z503⟩,(R (R Z1339 u82 82) u122 122),Z2336,Z3254⟩,⟨⟨(R u31 (R u7 Z719 7) 31),Z4027,(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,Z1544,(R u57 Z2503 57),Z3505⟩,⟨⟨Z882,Z4094,Z882,Z882⟩,(R u52 Z1830 52),Z2762,Z3716⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3910,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1197,Z2124,(R u121 Z3037 121)⟩,⟨⟨Z551,Z3977,Z551,Z551⟩,Z1423,Z2369,Z3328⟩,⟨⟨Z770,Z4044,Z770,Z770⟩,(R u31 Z1565 31),Z2594,Z3563⟩,⟨⟨Z973,Z4110,Z973,Z973⟩,(R u37 Z1885 37),Z2786,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z986 52),(R Z4115 u106 106),(R u52 Z986 52),(R u52 Z986 52)⟩,(R u101 Z1892 101),Z2793⟩,⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1205,(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3982,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1428,(R Z2377 u106 106),Z3337⟩,⟨⟨Z775,Z4049,Z775,Z775⟩,(R u31 Z1577 31),Z2639,Z3570⟩⟩,⟨⟨⟨Z88,Z3833,Z88,Z88⟩,⟨(R Z1047 u5 5),(R Z4136 u106 106),(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 Z1932 101),Z2834⟩,⟨⟨(R u1 Z401 1),Z3933,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1228,Z2256,Z3129⟩,⟨⟨Z609,Z3998,Z609,Z609⟩,Z1444,Z2420,Z3401⟩,⟨⟨Z798,Z4065,Z798,Z798⟩,(R u101 (R u65 Z1692 65) 101),(R u52 Z2658 52),Z3632⟩⟩,⟨⟨⟨Z184,Z3873,Z184,Z184⟩,⟨Z1105,Z4152,Z1105,Z1105⟩,Z2011,(R Z2883 u64 64)⟩,⟨⟨Z462,Z3949,Z462,Z462⟩,Z1288,Z2299,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z690,Z4015,Z690,Z690⟩,Z1533,Z2465,Z3456⟩,⟨⟨Z833,Z4083,Z833,Z833⟩,Z1788,(R u37 Z2716 37),Z3670⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3899,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1171 71),Z2059,(R u121 Z2937 121)⟩,⟨⟨Z519,Z3965,Z519,Z519⟩,(R (R Z1365 u28 28) u59 59),Z2343,(R (R Z3262 u95 95) u128 128)⟩,⟨⟨(R u71 Z740 71),Z4032,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1551,Z2547,Z3519⟩,⟨⟨Z922,Z4099,Z922,Z922⟩,(R Z1865 u116 116),Z2769,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z3801,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,⟨(R (R Z1018 u82 82) u116 116),Z4121,(R (R Z1018 u82 82) u116 116),(R (R Z1018 u82 82) u116 116)⟩,(R u101 Z1901 101),Z2799⟩,⟨⟨(R u7 Z343 7),(R Z3921 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1213,(R (R Z2193 u44 44) u59 59),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z589,Z3986,Z589,Z589⟩,Z1432,Z2382,Z3353⟩,⟨⟨Z779,Z4053,Z779,Z779⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z2644 u113 113) u116 116),Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u69 69) u81 81),Z4140,(R (R Z1072 u69 69) u81 81),(R (R Z1072 u69 69) u81 81)⟩,(R u101 Z1936 101),Z2843⟩,⟨⟨Z443,Z3937,Z443,Z443⟩,(R u57 Z1239 57),Z2266,(R u121 Z3138 121)⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,(R u31 Z1461 31),Z2434,Z3425⟩,⟨⟨Z802,Z4069,Z802,Z802⟩,Z1723,(R u52 Z2662 52),Z3644⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3877,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1124 u82 82),Z4156,(R Z1124 u82 82),(R Z1124 u82 82)⟩,Z2028,(R Z2908 u116 116)⟩,⟨⟨(R (R (R Z491 u66 66) u73 73) u106 106),Z3953,(R (R (R Z491 u66 66) u73 73) u106 106),(R (R (R Z491 u66 66) u73 73) u106 106)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨⟨Z699,Z4019,Z699,Z699⟩,Z1537,(R Z2482 u128 128),Z3472⟩,⟨⟨Z873,Z4087,Z873,Z873⟩,Z1817,(R u101 Z2736 101),Z3696⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3903,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1184,(R u57 Z2067 57),(R u121 Z2944 121)⟩,⟨⟨Z538,Z3969,Z538,Z538⟩,(R Z1389 u95 95),Z2347,Z3319⟩,⟨⟨(R Z754 u95 95),Z4036,(R Z754 u95 95),(R Z754 u95 95)⟩,(R u31 Z1557 31),(R Z2566 u58 58),Z3528⟩,⟨⟨Z950,Z4103,Z950,Z950⟩,(R Z1869 u116 116),Z2773,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3820,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1022 u82 82) u116 116),Z4126,(R (R Z1022 u82 82) u116 116),(R (R Z1022 u82 82) u116 116)⟩,(R u37 Z1907 37),Z2806⟩,⟨⟨(R u71 Z366 71),Z3925,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1220,Z2217,(R u57 Z3106 57)⟩,⟨⟨Z594,(R Z3990 u106 106),Z594,Z594⟩,Z1436,Z2392,Z3375⟩,⟨⟨Z787,Z4057,Z787,Z787⟩,(R (R Z1656 u95 95) u128 128),(R u52 Z2650 52),Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1089,Z4144,Z1089,Z1089⟩,(R u37 (R u7 Z1962 7) 37),Z2858⟩,⟨⟨Z452,Z3941,Z452,Z452⟩,(R u57 Z1248 57),(R Z2270 u106 106),(R u121 Z3149 121)⟩,⟨⟨Z667,Z4006,Z667,Z667⟩,(R Z1497 u95 95),Z2450,Z3433⟩,⟨⟨Z806,Z4073,Z806,Z806⟩,Z1732,(R u52 Z2666 52),Z3653⟩⟩,⟨⟨⟨Z264,Z3881,Z264,Z264⟩,⟨Z1129,Z4160,Z1129,Z1129⟩,Z2034,(R u57 Z2923 57)⟩,⟨⟨Z497,Z3957,Z497,Z497⟩,(R (R Z1336 u82 82) u122 122),Z2330,(R u31 Z3231 31)⟩,⟨⟨Z704,Z4023,Z704,Z704⟩,Z1541,(R Z2487 u128 128),Z3486⟩,⟨⟨Z878,Z4091,Z878,Z878⟩,Z1822,Z2755,Z3712⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3907,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1194,(R u57 Z2080 57),(R u121 Z3028 121)⟩,⟨⟨(R Z545 u73 73),Z3974,(R Z545 u73 73),(R Z545 u73 73)⟩,(R Z1393 u95 95),Z2354,Z3324⟩,⟨⟨Z764,(R Z4041 u106 106),Z764,Z764⟩,(R u31 Z1562 31),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3545⟩,⟨⟨(R Z969 u81 81),Z4107,(R Z969 u81 81),(R Z969 u81 81)⟩,(R u37 Z1876 37),Z2781,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R Z4132 u106 106),Z1030,Z1030⟩,(R u37 Z1911 37),Z2817⟩,⟨⟨Z386,Z3929,Z386,Z386⟩,Z1224,Z2221,(R u57 Z3116 57)⟩,⟨⟨Z598,Z3994,Z598,Z598⟩,Z1440,Z2408,Z3385⟩,⟨⟨Z794,Z4061,Z794,Z794⟩,(R u37 (R u1 Z1666 1) 37),(R u52 Z2654 52),Z3616⟩⟩,⟨⟨⟨Z158,Z3866,Z158,Z158⟩,⟨Z1099,Z4148,Z1099,Z1099⟩,(R u101 (R u71 Z1988 71) 101),(R u52 Z2866 52)⟩,⟨⟨Z456,Z3945,Z456,Z456⟩,(R u121 Z1265 121),(R Z2275 u106 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z680,Z4010,Z680,Z680⟩,Z1529,(R (R Z2460 u44 44) u64 64),Z3443⟩,⟨⟨(R u1 Z821 1),Z4077,(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R Z1763 u66 66) u106 106),(R u37 Z2703 37),Z3663⟩⟩,⟨⟨⟨Z287,Z3895,Z287,Z287⟩,⟨(R u31 (R u7 Z1149 7) 31),Z4164,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,Z2053,(R u57 Z2927 57)⟩,⟨⟨Z509,Z3961,Z509,Z509⟩,(R (R Z1340 u82 82) u122 122),Z2339,(R Z3258 u128 128)⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z4028,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,Z1545,(R u57 Z2506 57),Z3509⟩,⟨⟨Z884,Z4095,Z884,Z884⟩,Z1831,Z2764,Z3718⟩⟩,⟨⟨⟨Z334,Z3911,Z334,Z334⟩,Z1198,(R (R Z2138 u44 44) u58 58),(R u121 Z3038 121)⟩,⟨⟨Z557,Z3978,Z557,Z557⟩,Z1424,Z2370,Z3331⟩,⟨⟨Z771,Z4045,Z771,Z771⟩,(R u31 Z1566 31),(R u52 Z2600 52),Z3564⟩,⟨⟨Z976,Z4111,Z976,Z976⟩,(R u37 (R Z1888 u5 5) 37),Z2788,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u52 Z989 52),Z4116,(R u52 Z989 52),(R u52 Z989 52)⟩,(R u101 Z1895 101),Z2794⟩,⟨⟨(R u7 Z340 7),Z3916,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1207,Z2170,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z576,Z3983,Z576,Z576⟩,Z1429,(R Z2378 u106 106),Z3339⟩,⟨⟨Z776,Z4050,Z776,Z776⟩,(R u31 Z1579 31),(R (R Z2641 u113 113) u116 116),Z3572⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u5 5),(R Z4137 u106 106),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u101 Z1933 101),Z2837⟩,⟨⟨(R u1 Z404 1),Z3934,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1229,Z2257,(R u121 Z3132 121)⟩,⟨⟨(R Z620 u5 5),Z3999,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1445,Z2427,Z3408⟩,⟨⟨Z799,Z4066,Z799,Z799⟩,(R u101 (R u65 Z1698 65) 101),(R u52 Z2659 52),Z3633⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨Z1106,Z4153,Z1106,Z1106⟩,Z2022,Z2889⟩,⟨⟨Z478,Z3950,Z478,Z478⟩,Z1296,(R u101 Z2304 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z691,Z4016,Z691,Z691⟩,Z1534,Z2472,Z3458⟩,⟨⟨Z865,Z4084,Z865,Z865⟩,Z1799,(R u37 Z2719 37),Z3689⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3900,(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1174 71),Z2060,(R u121 Z2938 121)⟩,⟨⟨Z525,Z3966,Z525,Z525⟩,Z1369,Z2344,(R Z3263 u95 95)⟩,⟨⟨(R u71 Z742 71),Z4033,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u31 Z1554 31),Z2548,Z3521⟩,⟨⟨Z926,Z4100,Z926,Z926⟩,Z1866,Z2770,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3810,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1019 u82 82) u116 116),Z4122,(R (R Z1019 u82 82) u116 116),(R (R Z1019 u82 82) u116 116)⟩,(R u101 (R Z1904 u69 69) 101),Z2802⟩,⟨⟨(R u7 Z344 7),(R Z3922 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1215,(R (R Z2194 u44 44) u59 59),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z590,Z3987,Z590,Z590⟩,Z1433,Z2383,Z3359⟩,⟨⟨Z780,Z4054,Z780,Z780⟩,(R Z1653 u95 95),(R Z2646 u113 113),Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u69 69) u81 81),Z4141,(R (R Z1075 u69 69) u81 81),(R (R Z1075 u69 69) u81 81)⟩,(R u101 Z1937 101),Z2850⟩,⟨⟨Z444,Z3938,Z444,Z444⟩,(R u57 Z1242 57),Z2267,(R u121 Z3142 121)⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4003,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z1494 u95 95),Z2435,Z3427⟩,⟨⟨Z803,(R Z4070 u106 106),Z803,Z803⟩,Z1726,(R u52 Z2663 52),Z3645⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3878,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1126,Z4157,Z1126,Z1126⟩,Z2029,(R Z2909 u128 128)⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2317 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z701,Z4020,Z701,Z701⟩,Z1538,(R Z2484 u128 128),Z3477⟩,⟨⟨Z875,Z4088,Z875,Z875⟩,Z1818,(R u101 Z2740 101),Z3707⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3904,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1187,(R u57 Z2070 57),(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z540 u73 73),(R Z3971 u106 106),(R Z540 u73 73),(R Z540 u73 73)⟩,(R Z1390 u95 95),Z2348,Z3321⟩,⟨⟨Z758,Z4037,Z758,Z758⟩,(R u31 Z1558 31),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3530⟩,⟨⟨Z952,Z4104,Z952,Z952⟩,(R Z1870 u116 116),Z2774,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,Z4128,Z1023,Z1023⟩,(R u37 Z1908 37),Z2808⟩,⟨⟨(R u71 Z367 71),Z3926,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1221,Z2218,(R u57 Z3110 57)⟩,⟨⟨Z595,Z3991,Z595,Z595⟩,Z1437,Z2404,Z3380⟩,⟨⟨Z788,Z4058,Z788,Z788⟩,(R (R Z1657 u95 95) u128 128),(R u52 Z2651 52),Z3613⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨Z1092,Z4145,Z1092,Z1092⟩,(R u37 (R u7 Z1971 7) 37),Z2859⟩,⟨⟨Z453,Z3942,Z453,Z453⟩,(R u57 Z1250 57),(R Z2271 u106 106),(R u121 Z3150 121)⟩,⟨⟨(R Z673 u30 30),Z4007,(R Z673 u30 30),(R Z673 u30 30)⟩,(R Z1499 u95 95),(R (R Z2456 u44 44) u64 64),Z3434⟩,⟨⟨Z808,Z4074,Z808,Z808⟩,Z1735,(R u52 Z2667 52),Z3656⟩⟩,⟨⟨⟨Z267,Z3882,Z267,Z267⟩,⟨(R u31 (R u7 Z1137 7) 31),Z4161,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,Z2035,(R u57 Z2924 57)⟩,⟨⟨Z499,Z3958,Z499,Z499⟩,(R Z1337 u122 122),Z2332,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4025 u106 106),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,Z1542,(R u57 Z2490 57),Z3488⟩,⟨⟨Z879,Z4092,Z879,Z879⟩,(R u52 Z1824 52),Z2757,Z3713⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3908,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1195,(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨Z546,Z3975,Z546,Z546⟩,Z1421,Z2359,Z3325⟩,⟨⟨Z765,Z4042,Z765,Z765⟩,(R u31 Z1563 31),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3547⟩,⟨⟨Z970,Z4108,Z970,Z970⟩,(R u37 Z1882 37),Z2783,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z4133 u106 106),Z1032,Z1032⟩,(R u37 Z1912 37),Z2829⟩,⟨⟨(R u1 Z389 1),Z3930,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1225,Z2222,(R u57 Z3117 57)⟩,⟨⟨Z599,Z3995,Z599,Z599⟩,Z1441,Z2411,Z3386⟩,⟨⟨Z795,Z4062,Z795,Z795⟩,(R u37 (R u1 Z1672 1) 37),(R u52 Z2655 52),Z3618⟩⟩,⟨⟨⟨Z161,Z3867,Z161,Z161⟩,⟨(R Z1100 u30 30),Z4149,(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R u101 (R u71 Z1997 71) 101),Z2869⟩,⟨⟨Z457,Z3946,Z457,Z457⟩,(R u121 Z1268 121),(R u37 Z2278 37),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z682,Z4011,Z682,Z682⟩,Z1530,(R (R Z2461 u44 44) u64 64),Z3445⟩,⟨⟨(R u1 Z825 1),Z4078,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1765,(R u37 Z2706 37),Z3665⟩⟩,⟨⟨⟨Z293,Z3896,Z293,Z293⟩,⟨(R u71 Z1161 71),Z4165,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2054,(R u57 Z2928 57)⟩,⟨⟨Z512,Z3962,Z512,Z512⟩,Z1341,Z2340,(R (R Z3259 u95 95) u128 128)⟩,⟨⟨(R u7 Z723 7),Z4029,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1546,Z2511,Z3510⟩,⟨⟨Z887,Z4096,Z887,Z887⟩,(R u52 Z1834 52),Z2766,Z3719⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3912,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1199,(R (R Z2140 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3979,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1425,Z2371,Z3333⟩,⟨⟨Z772,Z4046,Z772,Z772⟩,(R u31 Z1571 31),Z2606,Z3566⟩,⟨⟨(R u52 Z977 52),Z4112,(R u52 Z977 52),(R u52 Z977 52)⟩,(R u101 Z1889 101),Z2790,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3784,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z991 u28 28),Z4118,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u101 Z1898 101),Z2796⟩,⟨⟨(R u7 Z341 7),Z3919,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1209,Z2185,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z577,Z3984,Z577,Z577⟩,Z1430,(R Z2380 u106 106),Z3351⟩,⟨⟨Z777,Z4051,Z777,Z777⟩,Z1606,(R (R Z2642 u113 113) u116 116),Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,(R Z4138 u106 106),Z1051,Z1051⟩,(R u101 Z1934 101),Z2839⟩,⟨⟨Z410,Z3935,Z410,Z410⟩,Z1231,Z2258,(R u121 Z3136 121)⟩,⟨⟨(R Z625 u5 5),Z4000,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1446,Z2430,Z3412⟩,⟨⟨Z800,Z4067,Z800,Z800⟩,(R u101 (R u65 Z1703 65) 101),(R u52 Z2660 52),Z3635⟩⟩,⟨⟨⟨Z186,Z3875,Z186,Z186⟩,⟨Z1112,Z4154,Z1112,Z1112⟩,Z2025,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u106 106),(R Z3951 u106 106),(R (R (R Z488 u66 66) u73 73) u106 106),(R (R (R Z488 u66 66) u73 73) u106 106)⟩,(R (R Z1309 u28 28) u30 30),(R u101 Z2307 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z696,Z4017,Z696,Z696⟩,Z1535,Z2476,Z3469⟩,⟨⟨Z866,(R Z4085 u106 106),Z866,Z866⟩,Z1813,Z2722,Z3691⟩⟩,⟨⟨⟨(R u7 Z312 7),Z3901,(R u7 Z312 7),(R u7 Z312 7)⟩,Z1182,Z2061,(R u121 Z2940 121)⟩,⟨⟨Z526,Z3967,Z526,Z526⟩,Z1387,Z2345,Z3317⟩,⟨⟨(R u71 Z746 71),Z4034,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u31 Z1555 31),(R u52 Z2557 52),Z3524⟩,⟨⟨Z940,Z4101,Z940,Z940⟩,(R Z1867 u116 116),Z2771,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1020 u82 82) u116 116),Z4124,(R (R Z1020 u82 82) u116 116),(R (R Z1020 u82 82) u116 116)⟩,Z1905,Z2803⟩,⟨⟨(R u71 Z362 71),Z3923,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1217,(R (R Z2195 u44 44) u59 59),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨Z591,Z3988,Z591,Z591⟩,Z1434,Z2385,Z3372⟩,⟨⟨Z782,Z4055,Z782,Z782⟩,(R (R Z1654 u95 95) u128 128),(R u52 Z2648 52),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z4142,Z1076,Z1076⟩,(R u101 Z1939 101),Z2855⟩,⟨⟨Z446,Z3939,Z446,Z446⟩,(R u57 Z1244 57),Z2268,(R u121 Z3143 121)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4004,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R Z1495 u95 95),Z2439,Z3430⟩,⟨⟨Z804,Z4071,Z804,Z804⟩,Z1727,(R u52 Z2664 52),Z3647⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,⟨(R Z1127 u82 82),Z4158,(R Z1127 u82 82),(R Z1127 u82 82)⟩,Z2031,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z494,Z3955,Z494,Z494⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2320 101),Z3211⟩,⟨⟨Z702,Z4021,Z702,Z702⟩,Z1539,(R Z2485 u128 128),Z3483⟩,⟨⟨Z876,Z4089,Z876,Z876⟩,Z1819,(R u101 Z2742 101),Z3708⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3905,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1191,(R u57 Z2074 57),(R u121 Z3026 121)⟩,⟨⟨(R Z541 u73 73),Z3972,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1391,Z2349,Z3322⟩,⟨⟨Z759,Z4038,Z759,Z759⟩,(R u31 Z1559 31),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3531⟩,⟨⟨(R Z964 u81 81),(R Z4105 u106 106),(R Z964 u81 81),(R Z964 u81 81)⟩,(R u37 Z1874 37),Z2776,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z4130,Z1025,Z1025⟩,(R u37 Z1909 37),Z2811⟩,⟨⟨(R u71 Z368 71),Z3927,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1222,Z2219,(R u57 Z3111 57)⟩,⟨⟨Z596,Z3992,Z596,Z596⟩,Z1438,Z2406,Z3382⟩,⟨⟨Z790,Z4059,Z790,Z790⟩,(R Z1658 u128 128),(R u52 Z2652 52),Z3614⟩⟩,⟨⟨⟨Z152,Z3863,Z152,Z152⟩,⟨(R Z1097 u30 30),Z4146,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u37 (R u7 Z1973 7) 37),(R u52 Z2860 52)⟩,⟨⟨Z454,Z3943,Z454,Z454⟩,(R u57 Z1251 57),(R Z2272 u106 106),Z3158⟩,⟨⟨(R Z675 u30 30),(R Z4008 u106 106),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1527,(R Z2457 u44 44),Z3437⟩,⟨⟨(R u1 Z814 1),Z4075,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1750,(R u52 Z2670 52),Z3658⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3883,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z4162,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,Z2048,(R u57 Z2925 57)⟩,⟨⟨Z500,Z3959,Z500,Z500⟩,(R (R Z1338 u82 82) u122 122),Z2335,Z3251⟩,⟨⟨(R u7 Z716 7),Z4026,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1543,(R u57 Z2499 57),Z3495⟩,⟨⟨Z881,Z4093,Z881,Z881⟩,(R u52 Z1828 52),Z2758,Z3715⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3909,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1196,(R (R Z2112 u73 73) u106 106),(R u121 Z3036 121)⟩,⟨⟨Z547,Z3976,Z547,Z547⟩,Z1422,Z2365,Z3327⟩,⟨⟨Z768,Z4043,Z768,Z768⟩,(R u31 Z1564 31),(R (R (R Z2593 u82 82) u116 116) u122 122),Z3560⟩,⟨⟨Z971,Z4109,Z971,Z971⟩,(R u37 Z1883 37),Z2784,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1041,(R Z4134 u106 106),Z1041,Z1041⟩,(R u37 Z1913 37),Z2832⟩,⟨⟨(R u1 Z396 1),Z3931,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1226,Z2254,(R u57 Z3123 57)⟩,⟨⟨Z602,Z3996,Z602,Z602⟩,Z1442,Z2414,Z3388⟩,⟨⟨Z796,Z4063,Z796,Z796⟩,(R u37 (R u1 Z1677 1) 37),(R u52 Z2656 52),Z3619⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R Z1101 u30 30),Z4150,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u101 (R u71 Z1999 71) 101),Z2875⟩,⟨⟨Z459,Z3947,Z459,Z459⟩,(R u121 Z1274 121),(R u37 Z2290 37),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z685,Z4012,Z685,Z685⟩,Z1531,Z2462,Z3446⟩,⟨⟨(R u1 Z827 1),Z4079,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1773,(R u37 Z2710 37),Z3666⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3897,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1165 71),Z4166,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2056,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z514,Z3963,Z514,Z514⟩,(R u31 Z1353 31),Z2341,(R (R Z3260 u95 95) u128 128)⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z4030,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,Z1547,Z2541,Z3512⟩,⟨⟨Z917,Z4097,Z917,Z917⟩,(R u52 Z1837 52),Z2767,Z3721⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3913,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1200,(R (R Z2141 u44 44) u58 58),(R u121 Z3040 121)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3980,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1426,Z2375,Z3334⟩,⟨⟨Z773,Z4047,Z773,Z773⟩,(R u31 Z1572 31),Z2613,Z3568⟩,⟨⟨Z982,Z4113,Z982,Z982⟩,(R u101 Z1890 101),Z2791,Z3764⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
