import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2435500 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 3691405331) (lf 8657952817) (lf 126458199326806)) (node (lf 86321931657349) (lf 69823216672799) (lf 69826438225983) (lf 86321931657349)) (node (lf 12819095703) (lf 12618104422856248573974) (lf 3522869) (lf 12819095703)) (node (lf 1384489) (lf 6913024035) (lf 3482023) (lf 1384489))) (node (node (lf 2751537157) (lf 93091568007182266614972436) (lf 811091) (lf 2751537157)) (node (lf 963857191877664914) (lf 9371806279240076607646) (lf 3195139) (lf 963857191877664914)) (node (lf 15100813469) (lf 14967070875) (lf 3424585) (lf 15100813469)) (node (lf 1053937981860438178) (lf 15504007335) (lf 3359103) (lf 1053937981860438178))) (node (node (lf 1433745) (lf 104465887019158) (lf 7986798647) (lf 1433745)) (node (lf 32437539397651) (lf 5436383241) (lf 3326223) (lf 32437539397651)) (node (lf 24741763391493) (lf 1826911) (lf 3277149) (lf 24741763391493)) (node (lf 7449468971) (lf 7315742821) (lf 125354795368476) (lf 7449468971))) (node (node (lf 82814444134824463330082835) (lf 33539064504349) (lf 17114816731) (lf 82814444134824463330082835)) (node (lf 990879889489084556) (lf 14832738501) (lf 3375401) (lf 990879889489084556)) (node (lf 1368103) (lf 1144037465621479582) (lf 3539301) (lf 1368103)) (node (lf 3288702993) (lf 130307497500845) (lf 125356405981236) (lf 3288702993)))) (node (node (node (lf 1089541) (lf 12148170915) (lf 1657395038999150640) (lf 126459138850916)) (node (lf 702645114753925252) (lf 12819325103) (lf 115457138711704186097745982) (lf 702645114753925252)) (node (lf 53328528793629) (lf 999917328870719638) (lf 3473719) (lf 53328528793629)) (node (lf 10920724719606218145800) (lf 13134604257418382426148) (lf 3506547) (lf 10920724719606218145800))) (node (node (lf 2751668233) (lf 12148162708) (lf 2056419) (lf 2751668233)) (node (lf 13745439023113) (lf 12752126112) (lf 3293443) (lf 13745439023113)) (node (lf 2617548835) (lf 68725987057741) (lf 3195211) (lf 2617548835)) (node (lf 90673421238059478307602444) (lf 1892521) (lf 3473791) (lf 90673421238059478307602444))) (node (node (lf 2214731789) (lf 31339772813337) (lf 8389615723) (lf 2214731789)) (node (lf 102814874558611) (lf 180325276221448) (lf 3375385) (lf 102814874558611)) (node (lf 55528088969221) (lf 53332690001951) (lf 3375457) (lf 55528088969221)) (node (lf 11879702695) (lf 8389501029) (lf 100066832859176) (lf 11879702695))) (node (node (lf 10403111059) (lf 68723570860061) (lf 2072701) (lf 10403111059)) (node (lf 6375612447) (lf 6510223437) (lf 3506473) (lf 6375612447)) (node (lf 56628003282983) (lf 12987084341976450596896) (lf 3457383) (lf 56628003282983)) (node (lf 11879702697) (lf 7449960551) (lf 125356540198966) (lf 11879702697)))) (node (node (node (lf 10000343173) (lf 12282388627) (lf 958563) (lf 10000343173)) (node (lf 30238650343447) (lf 12819292319) (lf 140204511707326) (lf 30238650343447)) (node (lf 53328528777233) (lf 15034138776) (lf 3522875) (lf 53328528777233)) (node (lf 792726454291169416) (lf 15906676901) (lf 3219847) (lf 792726454291169416))) (node (node (lf 42334217805837) (lf 34638441930775) (lf 137454121795762) (lf 42334217805837)) (node (lf 10330428900450345582600) (lf 6778560517) (lf 3482023) (lf 10330428900450345582600)) (node (lf 15235063971) (lf 12839366271999406604316) (lf 3277139) (lf 15235063971)) (node (lf 130304007577765) (lf 7449960491) (lf 1245208) (lf 130304007577765))) (node (node (lf 10805715085) (lf 94905178124558541550665754) (lf 8523833435) (lf 10805715085)) (node (lf 1286173) (lf 15705260236) (lf 3490073) (lf 1286173)) (node (lf 99517413499043) (lf 69825364418591) (lf 3490145) (lf 99517413499043)) (node (lf 12819226795) (lf 7315497005) (lf 138549740404776) (lf 12819226795))) (node (node (lf 29139004465171) (lf 68723570745373) (lf 114852675792889672121417788) (lf 29139004465171)) (node (lf 6375596055) (lf 6510223377) (lf 3457325) (lf 6375596055)) (node (lf 10846928735012546469922) (lf 15101321377) (lf 3211631) (lf 10846928735012546469922)) (node (lf 797232803100295312) (lf 8523735087) (lf 1523770) (lf 797232803100295312)))) (node (node (node (lf 13221666949) (lf 33538661720085) (lf 974899) (lf 13221666949)) (node (lf 47832447049751) (lf 105015911309487) (lf 70927023841377) (lf 47832447049751)) (node (lf 10805829785) (lf 14967087323) (lf 3211591) (lf 10805829785)) (node (lf 10994736874783114616866) (lf 13208400242012121219110) (lf 3441021) (lf 10994736874783114616866))) (node (node (lf 112711552868493) (lf 93696104703966975552176150) (lf 8523800679) (lf 112711552868493)) (node (lf 88520954912905) (lf 1753287) (lf 3162383) (lf 88520954912905)) (node (lf 29139809902627) (lf 139103322218653) (lf 3473751) (lf 29139809902627)) (node (lf 1062946280693858444) (lf 16846282987) (lf 98966515908636) (lf 1062946280693858444))) (node (node (lf 7674638256168252833928) (lf 1126004372998078618) (lf 16980599019) (lf 7674638256168252833928)) (node (lf 85837127663781805736230924) (lf 5167947789) (lf 3178785) (lf 85837127663781805736230924)) (node (lf 99517413499013) (lf 140202833862815) (lf 3391845) (lf 99517413499013)) (node (lf 16040583343) (lf 139104127639781) (lf 126455380754476) (lf 16040583343))) (node (node (lf 10182728842672787832836) (lf 69823216705591) (lf 16980590812) (lf 10182728842672787832836)) (node (lf 12819112095) (lf 14430134419) (lf 3391797) (lf 12819112095)) (node (lf 127005875364007) (lf 6913040483) (lf 3375473) (lf 127005875364007)) (node (lf 3557187619) (lf 131407344877742) (lf 1884262) (lf 3557187619))))) (node (node (node (node (lf 1204357) (lf 3959840803) (lf 1657395038999380048) (lf 138552827412566)) (node (lf 99516339658901) (lf 11732412989545260630046) (lf 115457138711704186634747998) (lf 99516339658901)) (node (lf 14966579351) (lf 14430134423) (lf 3359031) (lf 14966579351)) (node (lf 10920724719606218145828) (lf 15772475619) (lf 3506545) (lf 10920724719606218145828))) (node (node (lf 22541666230281) (lf 93091568025196665124454420) (lf 811059) (lf 22541666230281)) (node (lf 963870386419851410) (lf 12752126112) (lf 3227907) (lf 963870386419851410)) (node (lf 10805780625) (lf 1810525) (lf 3457353) (lf 10805780625)) (node (lf 1053944579064422562) (lf 16040911015) (lf 3383707) (lf 1053944579064422562))) (node (node (lf 1433759) (lf 100617260679318) (lf 7986667575) (lf 1433759)) (node (lf 50031738724379) (lf 180325276237892) (lf 3490065) (lf 50031738724379)) (node (lf 55528357437477) (lf 53332690034775) (lf 3244383) (lf 55528357437477)) (node (lf 7449468967) (lf 8389501035) (lf 126454307012636) (lf 7449468967))) (node (node (lf 10134659219) (lf 68723570860085) (lf 17114816699) (lf 10134659219)) (node (lf 990879889489035404) (lf 15906611405) (lf 3408169) (lf 990879889489035404)) (node (lf 30239321546787) (lf 1843297) (lf 3359079) (lf 30239321546787)) (node (lf 3288670225) (lf 139104127393965) (lf 102266795671606) (lf 3288670225)))) (node (node (node (lf 4630618117) (lf 12148170899) (lf 1657395038864932912) (lf 138553901154406)) (node (lf 1237015) (lf 12819325087) (lf 115457138711701987074490430) (lf 1237015)) (node (lf 53328528793625) (lf 1843415) (lf 3522871) (lf 53328528793625)) (node (lf 10920724719606218129416) (lf 13134568224772871192612) (lf 3252619) (lf 10920724719606218129416))) (node (node (lf 83572548509828) (lf 99517749035156) (lf 2056403) (lf 83572548509828)) (node (lf 10330428900450345598996) (lf 12752126112) (lf 3326211) (lf 10330428900450345598996)) (node (lf 87650737709102135901454371) (lf 53332555702301) (lf 3244363) (lf 87650737709102135901454371)) (node (lf 97318390292645) (lf 1876137) (lf 3539327) (lf 97318390292645))) (node (node (lf 5435957261) (lf 31339772715033) (lf 8389615707) (lf 5435957261)) (node (lf 120409073885339) (lf 181426532859980) (lf 3408153) (lf 120409073885339)) (node (lf 55528894341157) (lf 69825498701855) (lf 3408225) (lf 55528894341157)) (node (lf 12819243183) (lf 7315693613) (lf 1376296) (lf 12819243183))) (node (node (lf 1220629) (lf 33538661785629) (lf 114852675792889672658419804) (lf 1220629)) (node (lf 2080595991) (lf 794705) (lf 3522857) (lf 2080595991)) (node (lf 56628540153895) (lf 12987084341976316379168) (lf 3506535) (lf 56628540153895)) (node (lf 11879686313) (lf 8523735147) (lf 126456051843126) (lf 11879686313)))) (node (node (node (lf 11074084997) (lf 12550824099) (lf 958515) (lf 11074084997)) (node (lf 47830836387863) (lf 17114325175) (lf 140204511576254) (lf 47830836387863)) (node (lf 53328528744465) (lf 6376104027) (lf 3277119) (lf 53328528744465)) (node (lf 32438747504683) (lf 1062975421309026468) (lf 3375485) (lf 32438747504683))) (node (node (lf 9887797112474236461060) (lf 34638307581975) (lf 8389566565) (lf 9887797112474236461060)) (node (lf 10268893333) (lf 1630279) (lf 3514795) (lf 10268893333)) (node (lf 11476983971) (lf 139103322218715) (lf 3359063) (lf 11476983971)) (node (lf 792728653582860428) (lf 109412288176133265261609002) (lf 117657945423896) (lf 792728653582860428))) (node (node (lf 10805715081) (lf 94905178115550791936065562) (lf 8523833403) (lf 10805715081)) (node (lf 18143888236565) (lf 6241787981) (lf 3522841) (lf 18143888236565)) (node (lf 125906229436579) (lf 12913153249393756520478) (lf 3514795) (lf 125906229436579)) (node (lf 16040452267) (lf 68726792429645) (lf 1409068) (lf 16040452267))) (node (node (lf 29139004497941) (lf 1564735) (lf 114852565098911132447113276) (lf 29139004497941)) (node (lf 6375858207) (lf 6107619411) (lf 3522861) (lf 6375858207)) (node (lf 100617059377319) (lf 15101304993) (lf 3244399) (lf 100617059377319)) (node (lf 1466419) (lf 13503584176538450182190) (lf 1753174) (lf 1466419)))) (node (node (node (lf 1122313) (lf 93089501971846011145191444) (lf 1007715) (lf 1122313)) (node (lf 100615582834835) (lf 140200551866543) (lf 8658083937) (lf 100615582834835)) (node (lf 15100813471) (lf 14832853203) (lf 3342663) (lf 15100813471)) (node (lf 102816082665643) (lf 13208400238163494748198) (lf 3473789) (lf 102816082665643))) (node (node (lf 95118293049477) (lf 93696104730989123407757334) (lf 8523800663) (lf 95118293049477)) (node (lf 10805780629) (lf 1884359) (lf 3211535) (lf 10805780629)) (node (lf 55528088969251) (lf 139103053652125) (lf 3490135) (lf 55528088969251)) (node (lf 4228259887) (lf 16040943787) (lf 100066027552796) (lf 4228259887))) (node (node (lf 1204243) (lf 1126004372998013082) (lf 16980599003) (lf 1204243)) (node (lf 88521223397517) (lf 7315628109) (lf 3359011) (lf 88521223397517)) (node (lf 125906229502117) (lf 140202699612375) (lf 3424613) (lf 125906229502117)) (node (lf 1450033) (lf 139104127639725) (lf 139649520484396) (lf 1450033))) (node (node (lf 86321931657363) (lf 69823216705583) (lf 139105000063196) (lf 86321931657363)) (node (lf 14966595743) (lf 12618104422856248672326) (lf 3424565) (lf 14966595743)) (node (lf 819750800968704162) (lf 7181475939) (lf 3408241) (lf 819750800968704162)) (node (lf 3557187603) (lf 139654017663150) (lf 2064508) (lf 3557187603))))) (node (node (node (node (lf 1335443) (lf 12282405043) (lf 1657395038999380016) (lf 139652339056726)) (node (lf 99516071190661) (lf 11732696719070832476190) (lf 115457138711704186634747966) (lf 99516071190661)) (node (lf 14966841503) (lf 14967038103) (lf 3408183) (lf 14966841503)) (node (lf 10920688686960707141640) (lf 1053968771944571042) (lf 3539313) (lf 10920688686960707141640))) (node (node (lf 1677860873) (lf 93091568025198314593222676) (lf 679987) (lf 1677860873)) (node (lf 1253401) (lf 1556656) (lf 3252619) (lf 1253401)) (node (lf 15100813457) (lf 68725987057755) (lf 3490121) (lf 15100813457)) (node (lf 1417261) (lf 1071983720075411622) (lf 3408255) (lf 1417261))) (node (node (lf 11678236816) (lf 104465886920854) (lf 2056315) (lf 11678236816)) (node (lf 10404368998033204142098) (lf 180324605132808) (lf 3358995) (lf 10404368998033204142098)) (node (lf 29139809902597) (lf 69825498701915) (lf 3277151) (lf 29139809902597)) (node (lf 7449600047) (lf 7315742765) (lf 139648446742556) (lf 7449600047))) (node (node (lf 10403094675) (lf 33539064438813) (lf 16846250171) (lf 10403094675)) (node (lf 1302559) (lf 14832738445) (lf 3424553) (lf 1302559)) (node (lf 56627600613411) (lf 53332690051105) (lf 3408231) (lf 56627600613411)) (node (lf 11215841098488869093392) (lf 1067481769849749676) (lf 1490998) (lf 11215841098488869093392)))) (node (node (node (lf 2483200005) (lf 12550856883) (lf 974965) (lf 139653412798566)) (node (lf 30238247673875) (lf 17114325179) (lf 115457101795695841518534718) (lf 30238247673875)) (node (lf 18143888220177) (lf 1761433) (lf 3359035) (lf 18143888220177)) (node (lf 11879653543) (lf 13134604257418382180388) (lf 3449251) (lf 11879653543))) (node (node (lf 24740957921293) (lf 12148048020) (lf 2056371) (lf 24740957921293)) (node (lf 10330428896601853558792) (lf 1441952) (lf 3350935) (lf 10330428896601853558792)) (node (lf 11208532131) (lf 68725987057693) (lf 3260747) (lf 11208532131)) (node (lf 97318390292621) (lf 15436906664) (lf 92369177608216) (lf 97318390292621))) (node (node (lf 5436219409) (lf 31339638497305) (lf 8389615675) (lf 5436219409)) (node (lf 981871590655615122) (lf 1925325) (lf 3424537) (lf 981871590655615122)) (node (lf 55528357404677) (lf 69825364451415) (lf 3440993) (lf 55528357404677)) (node (lf 16040468655) (lf 8389501005) (lf 117659019165736) (lf 16040468655))) (node (node (lf 15944596496403) (lf 68723570810925) (lf 114852675792889672658419772) (lf 15944596496403)) (node (lf 6375596059) (lf 6510223377) (lf 3309867) (lf 6375596059)) (node (lf 56628540137507) (lf 15101321437) (lf 3539303) (lf 56628540137507)) (node (lf 11879686289) (lf 8523735143) (lf 138550679928886) (lf 11879686289)))) (node (node (node (lf 10000375941) (lf 12550824083) (lf 1007735) (lf 10000375941)) (node (lf 47832447000599) (lf 17114325167) (lf 140203706269886) (lf 47832447000599)) (node (lf 10625473221738958618640) (lf 8255168603) (lf 3350935) (lf 10625473221738958618640)) (node (lf 32438613270563) (lf 1892455) (lf 3391869) (lf 32438613270563))) (node (node (lf 95117487743109) (lf 93696104730989123407855654) (lf 8389566517) (lf 95117487743109)) (node (lf 88520954929289) (lf 6912925767) (lf 3547567) (lf 88520954929289)) (node (lf 1351717) (lf 139103053766813) (lf 3408215) (lf 1351717)) (node (lf 1062946280693907620) (lf 16040960235) (lf 138548666662936) (lf 1062946280693907620))) (node (node (lf 11879456905) (lf 855786745484361882) (lf 8255266875) (lf 11879456905)) (node (lf 51129237069845) (lf 5436448781) (lf 3326235) (lf 51129237069845)) (node (lf 99517413531813) (lf 12913288357932669026334) (lf 3539297) (lf 99517413531813)) (node (lf 12819226791) (lf 68726792429613) (lf 117659287601196) (lf 12819226791))) (node (node (lf 29138736029701) (lf 34638576148527) (lf 114852675792886373586534460) (lf 29138736029701)) (node (lf 10805829787) (lf 5839151123) (lf 3178801) (lf 10805829787)) (node (lf 127005875314855) (lf 1013431976714698912) (lf 3285391) (lf 127005875314855)) (node (lf 3691421747) (lf 140203773485287) (lf 1835104) (lf 3691421747)))) (node (node (node (lf 22541666164741) (lf 93091568025198314593337380) (lf 1007699) (lf 22541666164741)) (node (lf 100615985504407) (lf 140200551833775) (lf 8658067553) (lf 100615985504407)) (node (lf 10805813401) (lf 16846135515) (lf 3375433) (lf 10805813401)) (node (lf 102815948431523) (lf 13208400242012120989734) (lf 3506557) (lf 102815948431523))) (node (node (lf 148437157003280) (lf 93696104730988573316399126) (lf 8523800631) (lf 148437157003280)) (node (lf 720660063086346376) (lf 5436399685) (lf 3244303) (lf 720660063086346376)) (node (lf 55528357404707) (lf 1135030266232520908) (lf 3539287) (lf 55528357404707)) (node (lf 7449485359) (lf 16846250155) (lf 1277980) (lf 7449485359))) (node (node (lf 1543675923) (lf 1126002723126591642) (lf 16980598971) (lf 1543675923)) (node (lf 121506572230805) (lf 14832771277) (lf 3391779) (lf 121506572230805)) (node (lf 125906229436549) (lf 140202699612319) (lf 3457381) (lf 125906229436549)) (node (lf 3288719401) (lf 139104127590605) (lf 100067638165556) (lf 3288719401))) (node (node (lf 99516071190675) (lf 69823216705567) (lf 16980476124) (lf 99516071190675)) (node (lf 10671579287) (lf 12618104422856248672278) (lf 3473717) (lf 10671579287)) (node (lf 1035923583082487970) (lf 6778806307) (lf 3441009) (lf 1035923583082487970)) (node (lf 3959873587) (lf 8657952877) (lf 2080894) (lf 3959873587))))) (node (node (node (node (lf 10872832132) (lf 12550840499) (lf 1657385143260282928) (lf 125359358771296)) (node (lf 99516339626117) (lf 12819325111) (lf 115457138711704186634616894) (lf 99516339626117)) (node (lf 1318945) (lf 14430036119) (lf 3424567) (lf 1318945)) (node (lf 10920724715757726105608) (lf 13134604257418382426180) (lf 3359091) (lf 10920724715757726105608))) (node (node (lf 2751602697) (lf 12148162724) (lf 111830139851395718072385586) (lf 2751602697)) (node (lf 18143619768341) (lf 1556640) (lf 3285391) (lf 18143619768341)) (node (lf 8264866511433774596240) (lf 68725718605853) (lf 3539273) (lf 8264866511433774596240)) (node (lf 90673421238059478307651620) (lf 1892581) (lf 3441023) (lf 90673421238059478307651620))) (node (node (lf 1187857) (lf 31339772813353) (lf 8523849851) (lf 1187857)) (node (lf 102815008792731) (lf 180325276237832) (lf 3178773) (lf 102815008792731)) (node (lf 55528894308389) (lf 69825498701911) (lf 3318163) (lf 55528894308389)) (node (lf 11879702699) (lf 59930565189677) (lf 98967321215016) (lf 11879702699))) (node (node (lf 14161191059) (lf 68723570860077) (lf 16846119099) (lf 14161191059)) (node (lf 4228128799) (lf 15906480269) (lf 3457321) (lf 4228128799)) (node (lf 30239724216359) (lf 12987084341976450695248) (lf 3424615) (lf 30239724216359)) (node (lf 11879702701) (lf 1957999) (lf 117659958689846) (lf 11879702701)))) (node (node (node (lf 4630814725) (lf 12282388643) (lf 1007733) (lf 139654889193596)) (node (lf 47830433718291) (lf 12819292335) (lf 140204511707358) (lf 47830433718291)) (node (lf 53328528777241) (lf 1843353) (lf 3391803) (lf 53328528777241)) (node (lf 11879653541) (lf 15369789605) (lf 3187075) (lf 11879653541))) (node (node (lf 24740957888517) (lf 1499191) (lf 1859763) (lf 24740957888517)) (node (lf 10330428900450345598984) (lf 6778626117) (lf 3449251) (lf 10330428900450345598984)) (node (lf 11476967587) (lf 68725718491165) (lf 3342667) (lf 11476967587)) (node (lf 130303739125925) (lf 7315742763) (lf 100065759117336) (lf 130303739125925))) (node (node (lf 82209907429036952849055752) (lf 94905178124558541550665770) (lf 8523833451) (lf 82209907429036952849055752)) (node (lf 981886983952621714) (lf 1925339) (lf 3473689) (lf 981886983952621714)) (node (lf 99517145063587) (lf 52232909938719) (lf 3473761) (lf 99517145063587)) (node (lf 11745452199) (lf 8389500973) (lf 126455112319016) (lf 11745452199))) (node (node (lf 29138736029715) (lf 68723570810909) (lf 114852675792889672658288700) (lf 29138736029715)) (node (lf 4228112407) (lf 663569) (lf 3391789) (lf 4228112407)) (node (lf 56628540203047) (lf 123710025212065) (lf 3441003) (lf 56628540203047)) (node (lf 11879653521) (lf 7449927727) (lf 139650191573046) (lf 11879653521)))) (node (node (node (lf 11074183301) (lf 33538930286629) (lf 974947) (lf 11074183301)) (node (lf 47832446984211) (lf 17114325151) (lf 8658083965) (lf 47832446984211)) (node (lf 10805829789) (lf 104576584825608357357961242) (lf 3547567) (lf 10805829789)) (node (lf 58827831877675) (lf 13208400242012121219142) (lf 3416479) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 93696104730989123407855638) (lf 7852564533) (lf 95118293082253)) (node (lf 10805780631) (lf 179227241136199) (lf 3178765) (lf 10805780631)) (node (lf 24741763391523) (lf 139103322218701) (lf 3424599) (lf 24741763391523)) (node (lf 1062946280693907596) (lf 15906726059) (lf 94568469331996) (lf 1062946280693907596))) (node (node (lf 11879587985) (lf 1126004372998078634) (lf 17114833147) (lf 11879587985)) (node (lf 51129237020685) (lf 6241755205) (lf 3490077) (lf 51129237020685)) (node (lf 99517145063557) (lf 140202833862875) (lf 3375461) (lf 99517145063557)) (node (lf 16040452263) (lf 59930162339885) (lf 125355869110316) (lf 16040452263))) (node (node (lf 29139004465157) (lf 34638576148511) (lf 16980590828) (lf 29139004465157)) (node (lf 10805829783) (lf 1522266157846519826) (lf 3375413) (lf 10805829783)) (node (lf 127005875298467) (lf 1859683) (lf 3309935) (lf 127005875298467)) (node (lf 3959857203) (lf 140203773452463) (lf 1867876) (lf 3959857203)))) (node (node (node (lf 1677795333) (lf 93091568025198314593337364) (lf 1007667) (lf 1677795333)) (node (lf 118209782210711) (lf 140200551833759) (lf 3162371) (lf 118209782210711)) (node (lf 10805813393) (lf 14832853147) (lf 3408201) (lf 10805813393)) (node (lf 129205167038635) (lf 16040911075) (lf 3539325) (lf 129205167038635))) (node (node (lf 1302673) (lf 104465887019174) (lf 7986798679) (lf 1302673)) (node (lf 32437673631771) (lf 4765294601) (lf 3260687) (lf 32437673631771)) (node (lf 29140078370853) (lf 1008927827197264028) (lf 3359067) (lf 29140078370853)) (node (lf 4228243499) (lf 1941613) (lf 117658213859356) (lf 4228243499))) (node (node (lf 1812127763) (lf 33539064504365) (lf 17114816747) (lf 1812127763)) (node (lf 720662262378037388) (lf 15906513101) (lf 3227943) (lf 720662262378037388)) (node (lf 8412490009117514285188) (lf 1008928926708973726) (lf 3506533) (lf 8412490009117514285188)) (node (lf 3288703017) (lf 139104127590573) (lf 1474612) (lf 3288703017))) (node (node (lf 99516339626131) (lf 69823216672815) (lf 2089087) (lf 99516339626131)) (node (lf 14966579355) (lf 12618104419007622332438) (lf 3506485) (lf 14966579355)) (node (lf 1035927981531652258) (lf 7181492323) (lf 3457393) (lf 1035927981531652258)) (node (lf 3691405347) (lf 8657952849) (lf 125358687682646) (lf 3691405347))))))
set_option maxRecDepth 524288 in
private def p2435500 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x168e1a2834b0c99165e011811301611646125858f8052062a095c195070204aa2c6c01d030d162e27585268b1310f40b383f1046a19042424581897a133a276c20b00fe08a21d8c3b10333000427681988aff1a5c32981828adf00a434c455388f211f422c845b07c60b422a2c1670aa50d4e2a283528ad3064c252455382c61afa281c0ad0a0619f22a3c1df081512b625682b68a7f0f2c20540fd807e07c2027c2ed009d028e21e823480d303f403480a289b3085426c82d08a7707d428a821f0a63185428241f983f207ec251452588c6095a291c4630cb9145e0f381ed0cd6011406382548a2b07d411b44ab8a2a12aa26ac51509a900062a3800089bf162c26f44d78b22135a0d9c591036500f62c7803c89d7145c27544f38a2e13ca290c58d0a4112e62cb84b88a1f165c287404f8aa6013a26ec5530a75136e2a98524898b16042bf44c38b0215a225ec5810a450c5e2d183168257168c09540618b460182213c589084d0ece2b783b2862f14fc18b42f78a620bda095c4db025512e626e812a80c31314030404f8986013a01ec4b9007912a625e803c800312a400044ab89560002257c433095d1b4610682408c2311043084639886618e2367c4350d9d19c621a86708c5f10d43174299841a0a6233ec1fd0cf9054610481508d17074c36840dd81ba1a2a25fc3790731128614982aa84b7096c01e4283890a10140ee8483080a03cc0f184bf050506ce25080008347068c0d945118a2e1442286c5a30a19072e02b81ca8dd7108c1c4451b8b46146a374c19d04ad1b9e2328256813f027c12046e5885a124a371c31d0632124a172c2e305ca06da2bac42d047d144e10684d988ca067c12b435188ca0ed4248434d86a20d343264115807a045425c858f09b10a86020803f05410a160ee81e3050a12fe289803c84b715d425f425584b610b412a46e183ea1a5a36fc651008a079c15446dd84421b6e27381828917111c24546d985220a3c02246c58d8a12bc10e463b83ea18ea36bc1ef0cc50ee624a8493085a0ee411f817507f11b5614e829f00891b4e0f7804489f70bac205448b89f6122c23746d187760682367c1f704c6088a32dc2f306860bea29bc4470932121a28ec5330a3902e632d8536805707ac152401180a6004405c802a8d9b1134196846e8a5f01cc27c42cb8a5e0b2a33dc4130cf51b2e0a3818a8d4b0de434986a5071113e605884f9043d1b260fa82388d8f0bb41634667848609040ea86668ce3098c33846c58866107c21184730d8715741c446c186fe0e0430d46bf8122023425246bd828e19960fa82208c5f098c31744e78cca139a35dc46d0d73191c20546b7812a110c11b44f583da079c02241e583ca13d401e466f821e0daa2aec66f0ab9134e21983c908d913362c684cc896b12d426946b588ae17f225dc4bb00791ace27c80b08d630ad4357c379072d1ab63108222819f03fc06744b18962139a312c42d000a018c312824303aa090216fc2df05ba11f2272c58d09c9041601f8043020a07c415246ab85d60daa295c52b05951aa605886a789ce160426746a58ab2138a351c10f0a8300a405840b5816a06420a0c141031514b62a084a78596129c29646a182ce09d411a44d18aa61342257c4fb09fa12bc25885990aba1a7e239869d88360e2234dc25f03ee18ea34cc2eb058d1a5e220816b04691a561c4841b08d91a4e0b581828d2305ac0c345338b4614ca347c20d050e0962346c43504da0872345c065063e0332289c4bf0aea144a263c0fb093f015c0224079800201e424f858f098d1a2604e80448b0f161c286468780ae0734022468586f20e22341c44708d9122e2c685988913122c20a84888d03114c127467f8c42087233ec43d04f208da33dc41f08dd0a660cd82988a530fb420144d78a520b2a14cc29904ad12ce25984d68cd70a243354679868e121a33bc0f504b209740e8c0f903a1194614a82970089158e32885628ceb10d42fd46738ce6177a0e8c1d1008905460a882268ce710dc2fb4671889a11ba278c1a909e211b2337c5810b3519b614984908cd70a2c022466982e60a3c12241cb8396199e07c80448ccb12c427e44f18b361604278466383d20112330c57b0ab3165c2ac465f829e089a32ec28d04b1196e257854c89df165c277407d841601f4114465987be11da32bc207044d156e2c6855a8cab0f741c982e108f9194e31384e08ca3168c2bc464f84f2121a281c5030b461322326c03d059612ec2c885288c9708fc12181010141192622b84768aa3154c2a845958b2a165c2a546478c5615ea322c5a10af1159e2c685668a1712d428545a18b461682321c205048119062d385078b1a141a31fc5a70b1a14da31ec16b0731140625a850089f313e42cb84ca8b0f168c2c9451b8b0e109a260c4410732108c11c44ad8a3600f425684c08c7704fc10e463984da18de0a5821c8c6b046c09280448c67051c10e46318c321662317c1f7043d18b60dc81b7025e068a315c5970b2918a62d185628c4f168c2814625800e05f403182428007000c002815e870b04c41c244a5800200f425085910975128e00084a50945188e1c4862189fa187e2c0855c8c3b07d410f461b80020b2c251858b0a55186625784fa8c2f113423646158b2e13e227ac4b90b1e13d2309c155044d18460b783ef0731) (q (ReplayFast.packedGroup 6 0xee6124824d0b910c161f6849b083902e605c8300831b0abc158861a80a70c142d8818d0a160ee402985f4884f07f41bc844102da065409e839b097215921d9c2ff09ba109a0bfc3e9032e0eca029c5b70792170424e8433075217842dd85c304921a2429e85b9055a0a9402080530cbe0a340bf85f10322113413387388bc31d7c29ec6510a7916de1e485c10d1216dc15682a504920a543cb85ba8b6f1a242db85d7855a0a9414a87968b6f16e400885b68b83165413487c08a7b1a2415243b9875617a412485e10022175c1e78689055a0a9414a828d0c6a1e5c2f886070b82099c2ca41038772040c37e423d888214f411e46ad8796052c35686848da707a415243058f7e17ea0c6c293060a0ee436987a70f2e063415543058526010c334829d085a0844249830501411b4e18586d3008619a414e87af84220282369c29307720dc41ac86d309411e9e14987a70082010c0f487ae8f4f0a4c1dc87a7031b07bc0c68045020609122cac2eb093a1652285c689054a142c15647c18be21a2414682a48f7f115c1d486890c9211e415682a505c60dcc328875f0f7e159c16847bf85c60b3c19f47bd877e11da39cc13508e91656087832d06d61654207429d82e60a7411f447587921ce43d944718e560bfa207c475081e11c23ddc2710b79197e104865e8f7309e437c455d88660f242ae87b28f6f179412485de8f6b0a1c15247b388660f2434247b1887a1c5c25d834b090d1ebe09382aa8f5b083c0bb82428f5701cc2d8463f886a1854315821d083e11ca20ec2b508760d1c20e841b084218fa3d4c0f5093d1e9e14982a48f4b051c0fd806f04411e8e17583668f430fb41cc4789864e1e223cfc34506cd1e761fb829509211e6e038821e8f33051c1c64797823e045c0224795823a0ab23c9c293054e0a9437286868acf0c643718567091d1e4634b816b08460e62008c3a903d61cb40aa8227045a0a941048011052a05fc0c8468983de07a432882a7098e124c24a845f07520fe22aec55d0d05190615a83008a170a5431a40e7812a12d428580af01ce1ada0b3c16702c61292212c441012a0ad429c82ff084a108411c853d8d120e6a29cc4410a7a14e428584c30472108c1cd423b82d608ec378417b83aa05ea11dc64104751e3e21584928e0b1c1424246ef88161bbc164478d83fe08e229ac6f107da1c1228fc3870a3e0b0a237c44b0cb614d4237478b864a1e26225846e8a6b18ac29a434386920d0c326478783be1ae23c2c3c9028e1b2c27186150ab21e0e375821c8f030f2439b477f8cda1254230835e8dcb03dc07d86e48efb047c08b86d9096d1ae635c84748ef70a9408f86d88ef3125c341444987861124236477787e20fac326477585d614a23b9c3c90d751dc615a82c68edf11ac2ca83668d5f10e41f686ae8d6310ec1f686b08dcb1b94120476d8e160a4c08b84b789ea0a9201ec2eb06d100ce01e84b70065114622784510c991dae1a385a3095a0abc1614769810608a23b3c421072d0e0e1c184308ecb114424147638c520e5a3b0c0730d451cde0a3868488130bac204473187961012319c1f50c651a9e04a824b0d4e062c08384e109c60a9c313855904e60e2421186b68acf0a541fc441d872e15ac2b384dd0b4e0bec20e87368a53126c29446638ebe1cc436c81170cc60a923afc11f0ebb07bc156475b856a0bea3acc1df0b1d1d5e1048153044d1d560b583ed04721a241cc475388ae10c2353c18b0d4e02ba374c4bd0a9d084e10986e88ea3055432b474f840a08fa3a6c39507591d2e0b58697073a1a262618508878f08fc12081790d110dee1e3837a8e930814121474785e60bd430d434f85fe0c0417a84a30a560d3c25447458126023c25246a58286077c1e586a483ff07fc10081b28e871ca40ad822d085e082c10483930032001a3a0c4830c8a100a39fc6830c8f191c202473d899a153239dc0c507aa1ce630f859b08d91cde21d834709051cd623686470805135621a83c9028e11b4318821c875f18c433840c587aa1bfa02fc25100be093c12883af018a13541654625879e077c35d438f840a0e9c37a871302ba0e3c044862508611cce102822a8e631b64153472f83fa09e434b86410ded09de13b827509510dee1bd86fe8e5b0a9c15681ed0ca11a860fe86a08e3707f4048871a8e5710841cd4087844e08b41058209010d1ca60ad82268e4f082c0034725827206ca391c27909091c860858091015d1c7e1f584848a5b0a8c04f84f4866314b4198454585260902075c0eb04a105061e6846a82770df409d401d803a050211bc2350a8a08da38ec18b0252062238dc277046d1c661028293047d1c5e140827f097504ee09d838880ff01fc043c087000d1c5622c845b05a10446088836a8e270814114400f803a003c0c5471184e61bc2027c1130046078c027470f88a609ec1f884848e1b0564116470b85260a9a384c3ed0872120a1e0c3c106f60e22383c3eb0782101201cc0390c591c1632284048e070ab4153829109e91c0627e84b10b1d1aa612686a90d95147e2ac851e8dff050c1c44101847e090c08086fd80c6028237dc1d502f91be622986788def114c37846f5840a089a31fc4830c7e0bea379c1cd07f10ba617682e90b4519e621d86788de310e41f684848ddf14842be46ed86f20e6a32ec161030d) (ReplayFast.packedGroup 6 0x20e041876a870705ac051435d8c5216841cc841b0e110d4621b841f08360d42161c3050be507ee07782fc83f307e40fd879a843f0cb410f415785ea017417f414f829e055c00341cf8df61d22099c20d04ae08fc0e7813283f31d540fc821c82ef126c3d140eb886a05da02fc0eb00bd084e22c8382814b0014052403187a200c40d4409f8d8611b201fc1230232011201dc03f00760c342ed403f80760c34161803b013e0c3c14983ad085a1184109823f007e0e8c1af8494807700ec2d842c380760b0c18685b0858717f421d85f280030fcc0008576856f115c24842138daa0f1a0e6c64708d9067e22b83ac831717ec13185f0830f0b5c16141778f4e0872052c1770c95027e2f984430bc900ee01d82c9056e17f405283110be6110c2f282930e160dc43c9849480770adc05281870076093404f852700a6084a04fc5eb00a6173a01dc1870076149c04f85168077061c01d818b06c60adc20a840d06ba17ac1fa8293033e173c1d585bb05d60f2424e873b0e6a076c1f386050555067e0c383f5056e17ac01d8029033e16fc14982a503b6139c09f876d09b1067e20c840d0a5d00ee0c38363056e062c0cf83a9039a00ea109c09f077107361b183a9013e170c131826f0be21efc109403b856e067c04f82b7033e170c13185f1051a0a9c152805708c612440e681f107f20b3401d409f85261c2c1528057075a10b411f81c9013d0eb63c9866c87530d74131826f0be216fc231828d0926124415282a7039a045c1fc82cf06bd067e307860d033e09bc22085c50bde1df4381418b856e061c35a84790cf60d8c0c585fd0ace0cfc331851683170eb415b86b508f219ec23b83d90a4e159c1684187874e0ea40c585cb049a00a42fb85fb0792061a0c5c417049a062a20bc3a90b95062e15b86b508ee0efc1d38029030f105c20c840d0bee051c1c485610a0212d4275877b04421af40c581870bca01d40f1872102cd181614f877e8c0317d419c85bc8bff11e41ed833505a117ae306843f0c09176e2fc85d9887e17ca2eac45708f1170e30584410bd9145e2f284410bf10fd61fa85168b7f16fc21f85c28b9f173c21f85cc8b7717fc21f860887eb11041fa45178bd6110c300435d86ba180a26cc5d5087e176206cc00b01b10fd621f85e686bb10fc30543518c460872109c5bb0882170a0cfc5db04da183a01dc527092600ec190835b0dc60d7412a819b033e09bc10987970dbd084e2dd84430b7d067e2f684430c0500ee248865d04de00ec2dd82d108820fd42e1403b89b2084c00382d10076067c1a885168cbb17b4168844107ea182a293c2b70bf9146629085f0856f10e42fc83a9056e172a245c48b0439135613184d48617134435142b7887217e421d85f3056e0b2618585f4856f10f42f2843b049a10e4206849b00520bac1d385f7028e19742fd877b0a4e15542b0869905921bfc1e082b7055e174c28c855309ae0c8c3cf477b828e093420c840d0a0213ac11086cb00e6076c2de877b055919760a38417082a106420683c909aa0e2413185610be213ac32e85208dff105c20683cb0dfd139e20c840d09ce062a2dcc2b5012a16e2284c2b50a1104461788110895701bc03a84aa865f0f34197840e84b30f3c2364225844a09620fcc1f9043514be087852e8f8704fc10d40a383fa028a3e0c147048e061a370c2470dc118ee123863a8403080404682388e6f051c33f87368f7f1d7c33584b88d2710cc2fb46538ca61a4a3d3c4fd0c32187c2cc86948f4b108c20b82348a2f145c0db43fb839a0fea3c8c45d08ed1e1612385ae8f030f6c168477387920e323b7c30d057119ee23b82e308f1028e13c80a2843f10d430a862b0cf6087a3b5c207045107e603b81f88dbf038401b86de8ecf078c0ee85a28a4b0a3429244f188660f540a184f0838b121c0e28482815f044c01180ae8d9f113421a86cf0c6211ca233c46701960962373c3b70dcd1d560a2813909450bb601282ec8acf11842b3474b886a1e0239bc4370e6d1af621b86bc8c67091c319458b886e162a1c7c3ab071d08de12582368987110c261473f886a1e122b3c2cf0acd1cee21987728e7311043c8472b887a1d52392c4410e951b96219873a8d9b125c39f45b9887e16e223ac43308e91af612687a48abb125c2ae467784d21b3214fc29f0dc918ce21b8632818b10cc062458b848e1af2095c2030255160601f8676826704cc0be44e789ce0872163c6910b160b1a176c2ed02260b1c2c080ae8cc30f6c23b4539893a103a284c2eb0585130e11c85390a120bfc261872a8c6b087c10e80770e49181e125816b08490a260108690844b0a2412e812f0341086e10d8413044917a615a85b98a6618a43b382fe8a430a1c106823e842f16e410b85ca8a1711641ec847687e30bac24d8447079211ac3b785990b3616741a58521098a1544201836b07d60fc4089876a842f171c2ef87b707560e54175849b0bee085c30385c1021e174c2f4802b0a9209cc14385a10a15181e33185bc8bd30bac1b583230bf617862a985d2842f0bac2fc82170bed171e1d485f88b830f2c29e86610a51085e21b83ed0936111c1e485290e6a15ec10b85590f65027e36c809f008916e612685de8b6f0cec23e453d886e052c1e586848a171bdc2f844b9854a0a9c0f48796883b0ee42ee824b0b8d))) (q (ReplayFast.packedGroup 6 0x6bc2fe849706c616642ad846107120f0409d8423031a030c1eb41af8ca215dc09241ab873201f400341738bf216c4103872902e616f40d5828b09ea06bc34985f7025e17f424b825d0bca081c3a886570452172c170813500d6092c196830b0a4906ae32b8485054a06ac27a80f504a909761438485054a147c27a41af840e17ec1c6845b0f22154c18f825d035e089a1c8c11b024a01121c6c5fb08ba17ec23b867b0f010d86164848685ff126417f431182c21c642f242ff84de0cb41c642e1890a0a94092866a857701cc3054105840a10c200fc2b505d6136c26e877105fe0c0400f82f50692129207ec3ab072203f422b845b08b210ac21682e102ba054c0ad82d104520e9c15d80070c6e01f40318311061204141b042e18bbe0b841d3457f825a05f2214c1250db10f760fe827902d6092c2bf4391872203f622d8459085219541684043808603f21d8c4f70b421ee2170c64708b6116422e842905a217c42e583dd049a16dc2de802904c211f41708337072604d41d8460b849a182a323c5b10d6a190618685f3060a0c3a31bc33708f918c635a8476814710cc051420384ca080a292c3c90a490f5e22683d688db10d423641c188a60702076c45301d9135622684d486a310cc1a845f5887e1d6a293c24d0ec1147e07c863089cf10f4273444b886a112a148c43d05210d8e24b8526824f0d8c093433f86c60cfa19ec36306790c461b1831086c30d8c1b0435f86c60d7a1bac3750be9049609285f48237046c2fa4333866617d21b9c3730be90dc61b885f486df0dbc2fa435986b217d21abc3570be90cde19b85f486730ce42fa436d86da17d2090c1210be90c3e18785f485070fb42ab855b0b4215f414141c38792051c04f4173890a045c28f40b5807e05cc05a866882e30de413d86ed072e14ac0e181708c6303dc368405d83ee098c226803b0ce214ec1c685930c4e14342d0805c8c4705f411f461787ce0e92112c43504c6185a097c657051a0894231812e8c43111422685f10cae0a34112812f854a124409781ab0d1514be3c7852e810b0814042460f88ba1ed4143868f054e07a43d44203840604a2306c1f704c2087226fc1df09bd173e12386a483ab10dc2e781d48c1704fc0ef87010bdd182604780ac8c0b1aac374856e8bff009436344718a6618a4238449f854e072407b849e8bf31214091811909e904a613281288bdf09ac3e145eb80e617a6137861c84fb077c13e4395872a1bca04dc3950135074e1ca81d282030e54080452f872a14ba099c3950265178e3d685f88427084c2fc40a5814a17e228bc3950a2d176e3ce85f88acf0e542b3417982f217e21fbc3f70bf105d60ba85f882fb0e540be43f9872a0fe21d2c3a50bf10e7e1cf85f887430e842fc4385872a0e1215dc39505750e9e1d385f88b870a342e14523840e148a260c4c10b9f188429e45c580521a42067c065019d170e23184908b7f048c15381ef0cd5096622682588b0f09b41e787788ad30a1c106825685e30bc40f1840a8a4b16742af85308a3f047c27a866b054912b638d85970d4212b42b74515807e02dc3344485855a0a9c0f6866a88db09b41e78786889707dc131821c8833112c192846a80b30f3c2a3401d83be0072009c01300b10a46229864e84b3099c12c4225840e149206ec2070ed6195c14580dd0a3e08920d0c1ab038e06820e7c2ad054e0a4436b409b840a001404d81cf04810f5e128858708d90f163158559028610621d8c10f0a290d462ac862b0d3d033e19080ce82470ab415281230cd504a622982510d0202fc060856881470bd41798747031a0f1202ec1c1001a09e433e80a30d02121402e812907610b661dd821c81d70f5c0d482d90715027e21980eb06a2108c04f45bb804e06260f1818889cf114c39144df827e060a261c2b50985130621b863683bb078c0ee864c891301fc2de44878c0e17ca13ec13f03ea091c0b586db0d1903b613e825101da121a13dc3e909cd07560fb814b04be0872080c20503aa04020e0c27b049e070424242238446156c375413783be04da228c6290c4e0fb40b584c08377120c24481bb08a110661ea84de81e303c420c42fd86260bf216dc2db0bfe11da2c4c3c90bed15de1e485948a7719c4318862e81ab0354239414f89da053c04345318d3a11aa0b4c71d031205a43a2452f85760c221ddc1f503ee178a0eac1d502f9074e1dd81d307f104de0a18182825704dc0b2812a8407080c0ca86808a3f119428f41d5840a040402181d50dfa190a293c44709a5147e1db825c87b30f64168451580e61acc10d44e786fe0e5a1e9c433055e0f4c169851e85f70c4c17982fa845718cc29886e0810b02140ae822a878b0f4c1c3417f878a05fa1f8c43307e108ee21c823a88df0c9423744df88661a5213fc27f0b110d7621c835c89b310fc320448b886e1cda22ac43f0bd105fe22a817e88f700ec29d40a5841e0292230c4330ee5107e13186ce883300ec28a417189be05c220bc7a507351056014818888230fb436643f586760fd20ffc23703fe107c3d841ff83fe08da206c2050c250fd61ee847a87a3117423c42db86760f8c23d42d785ae0b6c1c543c7810a057411643ad8ca61a5a1c6c43509150e2e1c58411071905de1a38176875310dc3cc435d87da0d721d1c77708a212121ccc0850e19) (q (ReplayFast.packedGroup 6 0x15842b6838b057a1aba017c4530b8e0fb400885d3029e16f413283cb0a2213cc0d381a9032e064c16a804b005e014c2d080198032126c2d187088033171c21c82c9003217cc139834d0919014e1f683cb0aae15e434284050826126c1018273003100ce00d85fb029e16f42fb85c70022174c1e58135029a089c0f9842d08f211dc33d83e5059e0ed419f82c900320dcc1b685f304e60ab424782b503b617f435783ed0ada18a4288857904060bbc203401b8bee00442e983cb0d26006c2fe8497088e014c2f8826700b6164c2cf85990c5213cc2ad800b0b96171c1bc83ed0d5e0e1c15e8734801716842868267088e125c1e5814303be189437284f10dfe0dec09d80eb07161b34211842100961c3c00580ed0eee00cc0948039064e120418b4053803617f42fb8657026a014c00885d30b8e053c3dd855c80a700442e985f70d26006c2fe84970cae081c1148017026a111c1e585cb02be077c09685210bca014c175830f059216c42f980290d4d014e0ef86bb00b209c42c285bd09d6020c2c885b08037006c09785f0803700442e982670c421a4c2fb83cb00361274175805b0e6a1aec31285930b3206f40ed81e10b9614cc2ad85c70f660de41f4814d027a0e1c15780530be60c342d885770bae16f2029c37901460d0c2fa401b8022174c13386210d2617dc1e582c90be6021c0ef85cb0b8e0de42ec82b500361a1423a855708021d8a00dc2c90b8e176418780530be616c4310847f0022006c2e94087859217cc18785b10c4211fc34985f70022174c04385cb0b8e014c2ec808f003704d40a6813d00361794102829d0a8a0a4c081873280370ad41bc81fd084a02540b7816107660bcc17a84a30a86006c06084a906aa0bbc26c851d0ee103060fe83790e36039c283856102fe028a00dc01b004a064425480e50dad023e15a837904ce0f2c34284750aae15842af855b0c4e14cc31484f309b616640bf8397034e11cc1ff83ef032a0f4c17d877102e2135c012871b0975021e23f86930bee06040a180290e9a021c2c7818504960c42043c14304ce0f2c27084e309ca14cc277855906a215f40d381a901d61bfc1c580c506f604ec0c982b10842021c20383f30ae615c425184d7011e0bf2043c04b057a1d141a7405b8d260962028c0110bf611743c880dd08f1013e10382a5054e1b5c2c080f508ca095432b865f0341010636c8125039d00e606080c30c35006615282a702361b5a00ac5fd002217ec35a85d50c9219ec1f282cf067d004600883bf002a17f432485fb0e86162200ac011077e054402081ab00fe00542fd858902b61ca4217820b07260064044401582a2010403f85bd035616c4035801500220efc0b985f108fa11dc22c845b064610b41688227066e0564087828b000e17940318703007207b4333401580220efc00a804f0bf9005600883bf0c9217ec24e858902b61cb41138371024a10b4328849280230054008804f0bfa192439685fb093a046c09284f50ca20a92027c497093617ec31b871508ed00460088015009e172c0aa802b03d6016c156404f82a206ac2d88041002a05cc0c0824b0bca081438186f502b2001c03380630c86090c33381cb051e15fc1d08051020a06dc1de862c802305cc2f880110bfa114c0a881ab0b62021c0ed81e703d613d42e5804f0e060a9c2f2827303fa10f413f870507d600a4020806b0a0602542f982c901ee1a8c24440f78992133c2d084c505220ba4205404182a208b40208228809f076c229810703961e5c08d80f70b7a190c2f281fd087a09fc13c872f074e17dc01482eb08161bbc2bc85850b060ac431385a1096a15440ff824f0d56035c0274087802217f40a881ab0b6200540b985f1054a0ab402d810702b2056c0aa80070b96082c27682290b7a01ac04385fb08fa11dc191831d08b20b441b9803905161792043c69304d21de42cf84b50a81004600a81730be219242fd872d02a206ac2d880110b9603e42f280870bee1a4c09385d7054a16f413481ae824f11340ed81e7098e072c3cb84950b7a0f9c13481cc81f30a4c14f84b680231034008405b837206d402881d080730b34152828f00721b6200ac05b0bf60f8c1ed82d108b611e418d8333063205cc00a849b0bfa124c247872d0ace19440a8839f00a2068c3a9804182b21c9a00ac05b0bf607042d883e307b60b4422d847906360ccc18c82db07be05cc0a88015000e082c1138613045206c4031830b08fe0ab415280f9024e01041508243086215fc1d0430b8bfa123c3a98385073d00560a882db0b7a043c23c832302e617c40ac86f5045a17940358015051617f424981a38e5a0a540e581a2851709e435585490aaa168425a86f7049e09762e385ca838305440d5405b80b607042f280870756172a0e0c15b0de9021e04385b10eae06aa043c15b02e617c41d380870b7a09a42ca836080b705cc2f8844d0bee1a4c0a881ab0b62016c003800902b21bd41138087045a17940f9842d0b7a01ac13481c10bfa004439685cb020e093c265862b09a612741b081250236176c022424f849615020e0c1730be209a422681a5092e0d8c13c843d0b2616641eb850d0b42156c060824f03821bc427385c707d6172c09d819880b705440d585b10d2617dc0b985f100b6082c27682270b7a04d40aa81b104d2172c15282ad04e6) (ReplayFast.packedGroup 6 0x12142e9402b8056174a0abc52d0ba5055627a85d282a70b942e941518a26174a0a7c2990ba500de01b85d2806b00d42e9414d835a174a0a4c1e70ba505061ed85d2827b06941f24135833a174a098c1eb0ba504be0db85d2825b0f842e9412987c6174a093c1b90ba5048e0f685d2820b07641fc410380e6092421a847a81cb03942e941018336174a025c04b024503c607980f081ff113c38f40f98a02162a07bc0030bbd01f6315807c81eb077c39840ed8796151a075c6d90549017e20581bd08050176075844b00ba0c9402f40eb83ea0bfa02fc6190b3213dc286862703ea1264223827904c619c4112867d0652017a073c3af0895039607e865881bb0dfc0bf40c5869207ea061c329028103061c081650f4102ee38185d2817310f4140871702ce1e3205ac0b90079007e15a84db0bfe10fc212809502da05bc00f401b8466005400d86be8147028c01f82950da502ce076870f009a0fb42e340a3854e0ab414b86d6813714cc179851b062a17d204cc4a3013212a2020c04106d5020e1a2876480830c4c1b440118ba6026c2e580410106174c0ef80030bbe04fc01d80d10bee19cc1e580a30af216142bd85330a0213ac2ac858f0d960e24044813b0b62008421182bf061a088400885f28147174c2fb83cb000619cc0ef85df014613f434d85f108ba0f443c8867b06720f9417583b50816126c052c5c30bf9028e1e581df027e12c430f84df0b1e1b2c1c4853d011205842d882c106ee0c3420382b90c2d026e020866300061efc2e385e50bbe17c40fa825f098217dc041c0fd01060fd423b833507b1010604d80030146172c02087b70139028e00185df049a027618785b08137026c2e580030bbe0bac0ef824d048e16c42f2811d061a067c15385f30bfa09cc143849b060a17c437c83a70b5217dc262853e8137198c00185c709721d7c3db86510b6217f4047c30d0585022e26287748113052c1c5404b809616fa043c32d0cdd021619080ff06bd0136202804d0805020e07e847880ff127c152404d809a079203ec32f04de1e240fc84490a5501e60b084bf02e9019e1e48435093a18542ac862b0d7a04ec1d483c10832063200bc16b002d019622185330c5211c432d839b012e1b02005c26708660d8c2c9859f0b3213cc2ad800a80c7098c15182870be1014e21b805280b7108c20d825080a707dc0294059861a016404e85150b8e1b5c2508063061d016618780590cd200fc02d85c700c717cc18285fc80b7063c2504059839e012c05a405786320d7a029c25f0d5901463008478809707a401f40498092012c1b44041839e010408d86d70549013e253835280330f5400c4033893a13ea017c14500ea1992016c4af0c65006e0a4858c8033052c04f401780761b2200ac023031100460ab80788007000c00b80110b6201f41e380068023000c1d380190b9600542f2816b0022174c0ef80170a2e092c00d85f1040e195c114813502ba060c00384e100ce018c03286270c52148c2fe83ed08a20e7439c8095056609cc2f982a5054e095418481c7098d006e00a85e50032172c1258003074e05ac00885d303be145c0fe8607082a17cc27084e50592189c2be8383046a08e42fe8273011614bc1ad801b093a17ec07e867b056e19241da82d080370bac0ef840900b20f9c15b85fa80330eac00140178eae000a00ac003040a0eac1d38015010a0c3404d830f0be6001c18281530bfa1ccc0598544802b000c00a83ab074e1bd43898757071e057408082f901110056389875700fd0026199833705a1000e2fb8011003617ec00c85cb005a17c401782730012089c114800300d6005c0af812d026200542d880890066013c2f2819f014a178c36c83070606047c1d2821307f60ab2027c0110ba6077c0a181fd0496163c27084e309d2189c2ac84d109b61adc37f85f3095a0b22019c0190e99005600c874d061a17cc00d80090ed2089c00880190452005c0af8131025a00bc139802d0be217dc2e585d303be0f2c15c830f074a00541f38453093610ec3824009805e09cc00c85cb003617ec2fb8011085e07cc216820b040a082423b867b0bca001c1f28009076a00cc2d8874d0ede05ec1d240338022174c0ef814304960eb42c784e109c613a4313855909b61adc37f85f3046e08d416485ff02c20acc1d2402f805a17c42fb80190b9600442e981df003617ec1e582a5054e010c08380570d0e07c415b81c90bfa114c017842f085a081423c84770cf61794191837307ca09e424d82cf0a6a0cfc1d2811d056618142d8402f803617ec15280110032010c1538687056e17f402b81f10392041c01685f10bee172c2e981df0286089c114800300d6005c0af81310e9e02ec2f285b101120f741278121074a133c15984bd0add00b600d85fb0022081c3c8845d00a219ec37383e48033006c00c85f100a2013a00cc02d0bee00cc00c402d803617ec0a785fd002a17543448373055900662e380110ba60f2c00c81db054a09cc01782eb005900be00c81db054a09cc00885d303c2053c2de85c707960b2402085f30bca07f4017855707160ac435882030a2215b2017c6290d6100b624d85290c8a1bda00cc4530b8e0fb400885d3029e16f413283cb005e101c2bc85850af616842798559034e06a40758197032600b400c402f8b8e00442e983cb005e)))) (q (q (ReplayFast.packedGroup 6 0x47c0e8404b8096008c2fb85df00b203241e5853d019e15842ad84eb0b3215f404d824d03aa04dc2f88161038208b429083e70bda127407a409b8b6a026c03985f081931ad402c81810bbe012c2fb8631018e0efc01a822d03d60eec10180cd091610742d740598bee177c0a5804b004601642d683cb0a7a156c2cc80c90ba21274136809b013e134c2f8841d088a073409940c98bbe17dc02c853d0ac2140402585ad029610dc35a80c70bbe00d411683b904060b6202cc5f7004601642ef83cb0a7a156c2cc80730be217ec04dc49d044901ce0e081cd045a07b415382a501f61a1a02cc5df009617dc02c809b0b62183c03980530be1026e29e85610a0210dc3d585b10f6e067a02cc6b5018e07ac0ec81d10dae087a025c0030e9a177c06485f70a7a156c2af84db0aae10dc02c804b0be20eec02980dd00e217942fb837900460c342f982b50a12026c213818c819303243a640cf886e173a066c5df04e60734101822a8193047415381ef034101560948054812708fc3d782448047008c06486b5054e024c0f4836f08f103260e88125055a032409140cb8c02038c06780e08193008c35a847903c2031e23b867b076a04f205ec7910cf604f2030c67b05a1008e011806103d2024e15382a502361a1a040c1c70729008e01181e70dae0184152406d84aa0854066406183a2082c0114039841e0902016c1cb054d008e00185fb004619cc2ef802d0bee02742e58039034d008e01685fb0ce617dc01180610b92072c0a440618bbe09bc0a3809d049a067410d803989fe13f4268861f049a051c13783c908c21b141e0813b064e0b242f9802900da0632011c0230b9500de0e082068047177c33985f70072091c137863309ee189c27e861f028e00ec1e487b30d8a0f0416b8037064e17c426b86a10e3612ec0ee80230e7d00e62ef82470bee09bc31984f709fa187c0a381f50ce60f243d983890d8a07f41e0813b05ae00dc2d88421064e17c418681ad056206342f98039012e0182016c02d010206ac2f240818b9602742ef80810bee09342fd826d03be00a439f402d800617ec2ef802d049207d404085f7029618e427e84b10eb2172a016c0810bf617dc1ea85df04da07d401d86730b620c342e585f3048e18ec01681df03fa13dc27f84fd0e7e14cc26d861f057e0dec0c34081824208d203dc0eb0bd901a613181c30b9501560a082d0806f070411682310465007e04a801f084a0ad42b5859d02de11bc049827b05da06543264013806e004c06f8055017a0c340344013806e038c06f80cb01920cf40a980130485001e08e82a302aa031c12a8135029a037c040807b000d090e09a8006847705541524239823a08d615682a703b205520ffc0c703fd05660908158846707340f682a903ce0552118c1cf072108b60e681ea8453055415642278c0211f205dc0bb08520522057c64d0c360234057421f823e0ab20d5c1cb035503ae05d8117023e05540754213823e01120a4c2a5054e05241c8420b824a1d720f7c1ef03a107861b681f0824f07040f0820a806b072c0f54013806a0b8c16e8013024d08460e582aa8417040412b41bd8c32156c0de42098a0a159420b4207839a07b20e8c1d903a20112102c1cb03d9080e2f8825f0bbd07fe070814d04a907f60a3867f075100b60a3802c82170ad416240b585d611b2026c3ed0b26166c31485a1098a1844384804d0de1024e049810b069202d20b6c029028e126c21b8073021e149c354816d0996133419585590a9a0f043b3803c83f7043c0b6410586820f9c0f440d183e204140f640cd81a2033206fc0df0b79038607085bc822f045c2de4037806e16f2040c0810b79047e08f85bc823b04742de407b80f616f20f9c33b0b79032e06585bc818f031c2de40db81b616f2064c0c90b7907c624785fc83db124c2fe41eb892217f20f4c4950bf9079e1ac85fc83c30a6c2fe41d9852e17f20e8c2950bf9073e1fb85fc839b0a342fe41cb852617f20e3c45f0bf9070623185fc803708c400d409b887e026a0dec4370f0505ce1378172837707dc26a41b9849217aa0dbc4350bd100c61358030832310dc0c840c188720302061c49d0185040e1378102836b110431e402f849a00ba00cc26d003106c612585c4834f09340d34017848e005a0d7c3570bf906b603b80710c3506ae102874f00ff01fc12040a3814617f20d3c0730bdd069623385bc833307f402d825304ea0662071c0e30b79068e19a85bc83431e542de419f8bbe1794008861c833b01cc2ef419b807610f42ee40f382620ab2026c0f30099065e031826d02a9022e045859a832b0f341948538802309ac00885bc819f033c1ba403383be0f3c019407d84de10d430a807c8063077c09f8030824304842de419380860a8a0c8c5f1028e18320c3c2fb06620b4c0c3418f817600fc1478149054906261f68497088e10d401d824703ea05ac22880170e5608ec27085790b26141c1bf82810b76102406185a70ece06ea0c1c1390d7d057e098815e82ff158c3ba4067828e019a036c06d0c11059e0b385d082f7098c07b41758cea1a6a0b9c073043d001600282110c4505c60ed85a10e220a920b6c6ab0e7a15020b3c5ed0b6a181c3014165892e1cba0adc45902b500460d2801082bf0b842e94043834a010a0aec5f90ba5056e33085d282b3) (q (ReplayFast.packedGroup 6 0x16608184f704e614cc22a81050601009e005849707da06e401385b909ed009e0058447037209bc27b86190c4e16842cc870901e2009a027c1e901020812013c78908920cbc027402180160ad409f81f7048e05ac163805709be130c010802709c204ac00e4057801609d41f7872480ab05cc2a58086805b04740164053879e09b439a40518232064a026c02b0382053a024c00b03960704099404782ca002a022c08503a6095201fc49d016900f6106828703490046008805080570e4401240198022006401f400d84c611340fb849d065a19dc03e80e70a76164c2a5800d027201c4286811106d6128c069810904a609440df84a8804b0704119401b827e1d62000c0e5000100662858000802303f4000400b874e0002004c12d0001001e1d580018032000400580030bbe002400880070bee063c2d8824d02d900662f2801b003216c200dc0070002002c00185df0012004412385f709360c340ae85f303220ec42f84019800e000400185df0bca0024008824702da17da009c64d015e058c00a40078032002c00d8007045e01ea003c01b045e001c00980250bee000421c80090932111c00185df07921d2c10b81bb0505009600480010bee001c1f8801b0026001c19180090002126400585f70006177c1e482170376051c04f85f1050e14840bc802b022e0094031402b8426065a00dc01b000d008e08b811f02aa19ac022810100b204ba00dc009000217dc2f285fb002210f41258433088e126400185df0792051c0fa805504fe0bc400d8325065200ac033802f0b161af428284e30b4a008c11b80b902c602a43e0402b801200042fb84f709fa168430f87b10782135a00dc00900021264125844703ea09fc2fb8147079210cc21e802b08d6011c03780750b321414271855b046e02e409d801a800f00f40038019801617840ad8018800f001c009c0110011001e00480010bf6126400185df0bca00042fd819b0b62091c2fb83c9009a000412381f5088e09fc08e800b001217dc0a3805d0be210dc02483450696001c139866b002601ac015858b065213dc2d083a2809b17dc00481e305e2009c2c284eb0d95012608e8009001600042fb800704e619ac29b80130b5601ac07c403f88f2068c030403d801603aa004c00b007a17ec2f0815b001100f600580030bbe00ec00084690b12125c01e85cb02be17c40c581f7044a164c2cd850d0b421314059403d8002125c18785b10016000c2ef85f70302093403481c30be209bc0ac402b8002111c2fb8497079211ac2cf85990a02156c3758220804b07fc0aa4023800217dc30d81b301fe1c1c0f18716803b025c04c40118b96008c00185df002217942e382eb0bee00ec1e480010932111c219846907da1dd439a8579031618a403c85208023000400180110046177c2d882170b8e0bac2fb81f500760f240008499088e10cc005837907da1dd402687410e6a15e42c2857b08d610641a586290a3612d42ac83650c221ecc10c801c8047172c2e385fb0002126c005802b01e609cc08385e106461aac2a4854f0b4213143788775088a1ef200cc1f300ad00462e585c7011e0002005c0f7000200fc2fb8011092e111c21981df02860f2c13680190d0618941e2859909c6156c04482c10bca061400581610a3100661238018802303dc2fd8011007e008c15d809c8023000c01f81df0bee000424d85df086e00ec0a183cb05d603b42fd85790b0a15ec2be8583002214cc2d084f30ab215440de802503520e2410b841b084216c418685f3068e05dc33c803d038a012406b80c5022900fe00180010bee177c01f8447092e052c136847504b900fe2ef805f007e17ec01182c9061e1eac12e85f7029610dc00083cb0d0a014c2ab85f10c5211743c880bd0d620edc2b485e680bf177c01f85fb0bee07d4011826b00be130412e405f84920272011c1210c02089c1e8847908b2008c09e403f8bbe00042fb82eb0b820972011c2df0045009621b86190445008e17380ca8003000c00085de803b02c40558025012a023412d82f68003000400e803f004617dc137857680b3036c12a405580ce15ea00ec01d0097012c15381170475012e0ec815500b1011e3158559086614c2000c0470b6217dc2ef8147007e10cc00e802300960cb413783c9093a103c1a885990af6156c3a58389083605742f882eb0e6a017c0004047807e008c023832d0bee10cc00e85df04de12741e4840f0b36167417584c50aa204441b3805f0d720dac07481e480030f2420f8071079210cc20f83c1071201dc0004047803a08e402c81310b5900fe00185fb007e007435a809b0ce6008c2fb85df00761eac02a85b1049a043c31883bf025205042f082d106460c6410281ed0bca09cc0e681d103ea162c2f8804709ee13fc1308627096607f406c823680ab097435a8631028211e4030831901a100fe00e86b5014618c43a6805508f20c640f881ed039e076401f8228813717ec00e86b50c6204a40a0847900af068c168404b84720076001801d009617dc2ef8437004601cc2f882030796077c2fd849d089a0bac35d401d8096177c01185f70d6a11e40638035045a07c40f5820304e607640e88057008e0c3400e824d0f0900761dd814b086e00ec16c84f709fa189c25885b10bca007411b400186fa0002025c25d0006012a02cc2a5055a) (ReplayFast.packedGroup 5 0x440e5800700320034028801b040a00d41af82cf07f20e540eb82ab016e0912008c0050bbe006c011800d0bca002c123816b09be138427184ef0c2a00c42f785f300ee0ad4032400d801a004200dc30d003316c40068023000a177c009c2bb002300042fd400d8016001400485df086a0cb424e800d0396004401182eb007e05742f886770b3a15441b58367020e0d0402782aa801b001419685df086a001c00985cb05d600fc0ae85f1001a091c2f240138032177c002826f093a10d4003803b003e004c2f886770b3e12d417585270b5e091c0064019861a00462ef8005000e1eac2e585b10bbe1274196824d03f500160058007004e00640088021061e001400d8166800b002c00c830f004204840138009000e072c108804301260724002817d014200e200dc00b0bbe09b41e7803b0b9604fc02e85e70b5e0ad4126801b09c2138c27485330c5218fc26d827b030d00861648019801200f40168009007a01cc2f8830d00660bac01180270bbe00642f680210c0500f6019803d003216d201ec027004600242ef824d0036138c30a8073004e177c2f8801902e9007e00585ad0b92173420e801e806712742ef8435004e0024003803d009217c412c859b098a00cc2e5403d804e001c2ef85cb00ba1792013c0090095004e0058009039a029402280368013002c32085b1002600242ef80270bf600bc00840278016004c2ef8447086a125c13683cf0b0e10440b88592802716c400085fb000e177c009824d0b95004e2ef80130012000433a802701761792009c5b1000217ec07585e5007a177c00480eb024203cc1dc8047002500f6004812101e6172a009c1590be100262d880090bbe004c017c2bb0047001c2e540138bbe126c1758013003217ea009c00b07da111c21a8052801316c400085fb0016004c2ef80010cea0bac182805f000e172c014800b0bbe085c24d8055088e000433a83ed007617cc00485f1031607dc39a83c3004618a42d080c10106120c38782cb00c6168a011c1f709ee164c030821c80130834143803d02a2055c00482d0802700042fd82170bbe000433a80070b96002c02f8013088e126c2f2818903ea09fc04680410992138427b8597036200bc0c140138016111c175849b07da17940c481f504fe0244009837f078605fc0da40098012008a030c13900c1018e08984ab09f1018621a817b0c5e1e2c22484ab05950106005816b07da07d4314804106fe06d202fc00b088e030c1e6808a8083002c24d835d0076017c3b381450db9004e046849b007601d4053805f099213842a480410025017e005849b07da18a42d080c10106186a02ec27d0015))) (q (ReplayFast.packedGroup 3 0x82400b839b0b76025c1c0827709461d54144401d80160ad40fa824700ae11340b5805d04de10d401d81b7089607e403b8071027218d400e85bb09c2138c28686290c5601f413d839d07360ff406a8198803b002c25d8277003a02fc104823d0a1e016a00fc00b001a001400481cd004a029401b802b0236074c0d7806d024d006e00585df000a003418780110012001c00c80150c0e179200ac00b086a00ec2d985e7049a06e40b584f709fa189c25886e1002e08040d88415002a03bc3aa8277050900660058435007617342e485ad056a06e404a805880230b24006c0090022072c006842d00fe15d2006c00b0012) (q (ReplayFast.packedGroup 2 0xa415d804d0be207dc31784f909fe13f4083810d09a2136c2588211015a042c0ed800f02d1001e00682c90be50006005800d061e001400385df002200542d88167005e000200ac00b0012001c006830f002200142ef803b0032005415a801b0b5e0174123816b003e17c400e84f709fa185431386290962) (ReplayFast.packedGroup 1 0x30bbe0014006830f0046000400985b08003003418785b10016001c2ef800504de10d401180090002003418787ab049a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2435500 : (runProg 5 (evenMask 217) (s2435500,get4 s2435500 0) p2435500).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h36 h42 h56 h60 h92 h94 h100 h106 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3921 u42 42) u106 106)
  have u67 := (R (R Z3922 u42 42) u106 106)
  have u96 := (R (R (R Z4070 u32 32) u42 42) u106 106)
  have u33 := (R (R Z4085 u42 42) u106 106)
  have u97 := (R (R Z4086 u42 42) u106 106)
  have u39 := (R (R Z4114 u42 42) u106 106)
  have u103 := (R (R Z4115 u42 42) u106 106)
  have u124 := (R (R (R Z4137 u42 42) u60 60) u106 106)
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2435500 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u57 Z1251 57),(R u56 Z2868 56),Z4142⟩,⟨Z477,Z1572,Z3231,Z477⟩,⟨(R u71 Z748 71),(R Z2195 u44 44),Z3570,(R u71 Z748 71)⟩,⟨Z970,(R u57 Z2503 57),Z3830,Z970⟩⟩,⟨⟨(R u36 Z157 36),Z1312,(R u57 Z2926 57),(R u36 Z157 36)⟩,⟨(R Z541 u67 67),Z1605,Z3319,(R Z541 u67 67)⟩,⟨(R u96 Z800 96),(R u101 Z2317 101),Z3654,(R u96 Z800 96)⟩,⟨(R Z1072 u69 69),(R u116 Z2624 116),Z3880,(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1390 u92 92) u123 123),(R u57 Z3014 57),(R u71 Z321 71)⟩,⟨Z605,(R u36 Z1831 36),Z3390,Z605⟩,⟨Z876,Z2382,Z3746,Z876⟩,⟨(R u7 Z1145 7),(R u56 Z2754 56),Z3974,(R u7 Z1145 7)⟩⟩,⟨⟨Z410,Z1506,(R u121 Z3143 121),Z410⟩,⟨(R Z702 u94 94),(R u101 Z1936 101),Z3508,(R Z702 u94 94)⟩,⟨Z917,(R Z2432 u103 103),Z3783,Z917⟩,⟨(R u56 Z1198 56),Z2798,Z4028,(R u56 Z1198 56)⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z1270 121),(R u56 (R Z2884 u52 52) 56),Z4153⟩,⟨(R Z488 u106 106),(R u96 Z1581 96),Z3235,(R Z488 u106 106)⟩,⟨Z762,(R Z2222 u123 123),Z3577,Z762⟩,⟨(R Z995 u52 52),(R Z2563 u52 52),Z3840,(R Z995 u52 52)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u121 Z2939 121),(R u36 Z161 36)⟩,⟨Z548,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3325,Z548⟩,⟨(R u1 Z814 1),Z2343,Z3663,(R u1 Z814 1)⟩,⟨Z1102,(R u124 (R u116 Z2682 116) 124),Z3884,Z1102⟩⟩,⟨⟨(R u7 Z336 7),Z1397,(R u57 Z3110 57),(R u7 Z336 7)⟩,⟨Z631,(R (R (R u36 Z1844 36) u44 44) u52 52),Z3432,Z631⟩,⟨Z880,Z2389,Z3758,Z880⟩,⟨(R u71 Z1161 71),(R u56 Z2764 56),Z3982,(R u71 Z1161 71)⟩⟩,⟨⟨(R u65 Z424 65),Z1510,Z3158,(R u65 Z424 65)⟩,⟨(R u7 Z714 7),(R u36 Z2022 36),Z3514,(R u7 Z714 7)⟩,⟨Z924,(R Z2460 u44 44),Z3789,Z924⟩,⟨(R u96 Z1213 96),(R u56 Z2807 56),Z4044,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u121 Z1277 121),(R u57 Z2916 57),(R u65 Z63 65)⟩,⟨Z499,(R u96 Z1585 96),(R (R Z3259 u123 123) u128 128),Z499⟩,⟨Z773,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3596,Z773⟩,⟨(R Z1017 u92 92),(R u116 Z2580 116),Z3868,(R Z1017 u92 92)⟩⟩,⟨⟨Z267,Z1347,(R (R (R u121 Z2945 121) u122 122) u123 123),Z267⟩,⟨(R Z572 u44 44),(R u36 Z1728 36),Z3335,(R Z572 u44 44)⟩,⟨(R u65 Z847 65),(R Z2351 u42 42),Z3703,(R u65 Z847 65)⟩,⟨Z1115,(R u37 Z2716 37),(R (R Z3951 u42 42) u106 106),Z1115⟩⟩,⟨⟨(R u71 Z362 71),Z1470,(R u57 Z3117 57),(R u71 Z362 71)⟩,⟨Z652,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3437,Z652⟩,⟨Z895,Z2401,Z3762,Z895⟩,⟨(R u71 Z1169 71),(R u56 Z2769 56),Z3997,(R u71 Z1169 71)⟩⟩,⟨⟨Z446,Z1520,Z3182,Z446⟩,⟨(R u7 Z723 7),(R u56 Z2031 56),Z3531,(R u7 Z723 7)⟩,⟨(R Z938 u3 3),(R u108 Z2468 108),Z3820,(R Z938 u3 3)⟩,⟨(R Z1231 u120 120),(R u56 Z2815 56),(R (R Z4056 u42 42) u106 106),(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1305,(R u57 Z2922 57),(R u65 Z70 65)⟩,⟨Z512,Z1590,Z3267,Z512⟩,⟨(R u96 Z790 96),(R u101 Z2304 101),Z3644,(R u96 Z790 96)⟩,⟨(R Z1046 u5 5),(R Z2616 u52 52),Z3876,(R Z1046 u5 5)⟩⟩,⟨⟨Z289,Z1365,(R u57 Z3010 57),Z289⟩,⟨Z583,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3382,Z583⟩,⟨Z866,Z2371,Z3721,Z866⟩,⟨(R Z1128 u94 94),(R u101 Z2740 101),Z3962,(R Z1128 u94 94)⟩⟩,⟨⟨Z386,(R Z1496 u94 94),(R u121 Z3136 121),Z386⟩,⟨Z678,(R u37 Z1912 37),Z3469,Z678⟩,⟨Z907,Z2418,Z3776,Z907⟩,⟨(R u71 Z1175 71),Z2784,Z4012,(R u71 Z1175 71)⟩⟩,⟨⟨(R Z462 u42 42),Z1566,(R (R (R Z3207 u94 94) u122 122) u128 128),(R Z462 u42 42)⟩,⟨(R u71 Z739 71),(R u121 Z2106 121),Z3564,(R u71 Z739 71)⟩,⟨Z961,(R u57 Z2490 57),Z3826,Z961⟩,⟨(R u57 Z1244 57),(R (R Z2855 u103 103) u120 120),(R (R Z4135 u42 42) u106 106),(R u57 Z1244 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z1253 57),(R u56 (R Z2880 u52 52) 56),Z4145⟩,⟨Z478,(R Z1574 u32 32),Z3232,Z478⟩,⟨(R u71 Z749 71),(R u108 Z2200 108),Z3572,(R u71 Z749 71)⟩,⟨(R Z992 u52 52),(R u121 Z2525 121),Z3831,(R Z992 u52 52)⟩⟩,⟨⟨Z158,Z1313,(R u57 Z2927 57),Z158⟩,⟨(R Z545 u67 67),(R u96 (R (R Z1653 u92 92) u94 94) 96),Z3321,(R Z545 u67 67)⟩,⟨(R u96 Z801 96),Z2329,Z3656,(R u96 Z801 96)⟩,⟨(R Z1075 u69 69),(R u116 Z2627 116),Z3881,(R Z1075 u69 69)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1391 u92 92) u123 123),(R u57 Z3015 57),(R u71 Z330 71)⟩,⟨Z609,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3397,Z609⟩,⟨Z877,Z2383,Z3753,Z877⟩,⟨(R u7 Z1148 7),(R u56 Z2755 56),Z3975,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z415 65),Z1507,(R u121 Z3144 121),(R u65 Z415 65)⟩,⟨(R Z704 u94 94),(R u101 Z1939 101),Z3509,(R Z704 u94 94)⟩,⟨Z919,Z2435,Z3784,Z919⟩,⟨(R u56 Z1201 56),Z2799,Z4034,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u121 Z1271 121),(R u56 (R Z2885 u52 52) 56),Z4160⟩,⟨Z493,(R u96 Z1582 96),Z3236,Z493⟩,⟨Z765,(R u124 (R u108 Z2255 108) 124),Z3579,Z765⟩,⟨(R Z996 u52 52),(R Z2564 u52 52),Z3854,(R Z996 u52 52)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R (R Z1338 u92 92) u122 122),(R u121 Z2940 121),(R (R Z189 u67 67) u100 100)⟩,⟨(R Z569 u44 44),(R (R u96 (R Z1657 u92 92) 96) u128 128),Z3327,(R Z569 u44 44)⟩,⟨Z833,Z2344,Z3665,Z833⟩,⟨Z1103,(R u124 (R u116 Z2688 116) 124),Z3886,Z1103⟩⟩,⟨⟨(R u7 Z338 7),Z1402,(R u57 Z3111 57),(R u7 Z338 7)⟩,⟨Z635,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3433,Z635⟩,⟨Z882,Z2392,Z3759,Z882⟩,⟨(R u71 Z1163 71),(R u56 Z2766 56),(R (R Z3990 u42 42) u106 106),(R u71 Z1163 71)⟩⟩,⟨⟨Z440,Z1517,Z3179,Z440⟩,⟨(R u7 Z716 7),(R u56 (R u36 Z2028 36) 56),Z3515,(R u7 Z716 7)⟩,⟨Z926,(R Z2461 u44 44),Z3791,Z926⟩,⟨(R u96 Z1219 96),(R u56 Z2808 56),Z4045,(R u96 Z1219 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1279 121),(R u57 Z2918 57),(R u65 Z64 65)⟩,⟨Z500,(R u96 Z1586 96),(R (R Z3260 u123 123) u128 128),Z500⟩,⟨Z776,(R u37 Z2278 37),Z3610,Z776⟩,⟨Z1025,(R Z2592 u122 122),Z3873,Z1025⟩⟩,⟨⟨(R Z269 u5 5),Z1358,(R u57 Z2951 57),(R Z269 u5 5)⟩,⟨(R u108 Z576 108),Z1765,Z3337,(R u108 Z576 108)⟩,⟨(R u65 Z849 65),Z2358,Z3716,(R u65 Z849 65)⟩,⟨(R Z1123 u94 94),Z2722,Z3952,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1472,(R u57 Z3118 57),(R u71 Z365 71)⟩,⟨Z653,(R u37 Z1907 37),Z3439,Z653⟩,⟨Z899,(R Z2404 u39 39),Z3763,Z899⟩,⟨(R u71 Z1171 71),Z2770,(R (R Z4008 u42 42) u106 106),(R u71 Z1171 71)⟩⟩,⟨⟨Z452,Z1553,Z3183,Z452⟩,⟨(R u7 Z725 7),(R u57 Z2076 57),Z3534,(R u7 Z725 7)⟩,⟨Z948,(R u108 Z2474 108),Z3821,Z948⟩,⟨Z1235,(R Z2832 u39 39),(R (R Z4132 u42 42) u106 106),Z1235⟩⟩⟩,⟨⟨⟨Z141,Z1309,(R u57 Z2923 57),Z141⟩,⟨Z522,Z1594,(R u56 Z3272 56),Z522⟩,⟨(R u96 Z794 96),(R u101 Z2307 101),Z3651,(R u96 Z794 96)⟩,⟨Z1051,(R Z2618 u52 52),Z3877,Z1051⟩⟩,⟨⟨Z290,Z1366,(R u57 Z3011 57),Z290⟩,⟨(R u108 Z585 108),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3384,(R u108 Z585 108)⟩,⟨Z868,Z2375,Z3722,Z868⟩,⟨(R u7 Z1137 7),(R u101 Z2742 101),Z3963,(R u7 Z1137 7)⟩⟩,⟨⟨Z387,(R Z1497 u94 94),(R u121 Z3137 121),Z387⟩,⟨Z680,(R u37 Z1913 37),Z3477,Z680⟩,⟨Z908,Z2420,Z3778,Z908⟩,⟨Z1182,Z2788,Z4016,Z1182⟩⟩,⟨⟨Z467,Z1568,(R (R Z3209 u94 94) u122 122),Z467⟩,⟨(R u71 Z740 71),(R Z2191 u44 44),Z3566,(R u71 Z740 71)⟩,⟨(R Z964 u67 67),(R u57 Z2493 57),Z3827,(R Z964 u67 67)⟩,⟨(R u57 Z1245 57),(R (R Z2856 u103 103) u120 120),(R (R Z4138 u42 42) u106 106),(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z1265 121),(R u56 (R Z2881 u52 52) 56),Z4146⟩,⟨Z480,(R Z1577 u32 32),Z3233,Z480⟩,⟨(R u71 Z751 71),(R u108 Z2203 108),Z3574,(R u71 Z751 71)⟩,⟨(R Z993 u52 52),(R Z2537 u97 97),Z3832,(R Z993 u52 52)⟩⟩,⟨⟨(R u36 Z159 36),Z1314,(R u57 Z2928 57),(R u36 Z159 36)⟩,⟨Z546,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z3322,Z546⟩,⟨(R u96 Z804 96),Z2332,Z3658,(R u96 Z804 96)⟩,⟨Z1076,(R Z2646 u123 123),Z3882,Z1076⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R Z1392 u92 92) u123 123),Z3105,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z621 u5 5),(R (R (R u36 Z1842 36) u44 44) u52 52),Z3401,(R Z621 u5 5)⟩,⟨Z878,Z2385,Z3754,Z878⟩,⟨(R u7 Z1149 7),(R u56 Z2757 56),Z3979,(R u7 Z1149 7)⟩⟩,⟨⟨(R u65 Z418 65),Z1508,(R u121 Z3149 121),(R u65 Z418 65)⟩,⟨Z705,(R u101 Z1940 101),Z3510,Z705⟩,⟨Z921,Z2439,Z3786,Z921⟩,⟨(R Z1203 u32 32),(R Z2802 u120 120),(R (R Z4041 u42 42) u106 106),(R Z1203 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1274 121),(R u57 Z2914 57),Z4161⟩,⟨Z496,(R u96 Z1583 96),Z3237,Z496⟩,⟨Z769,(R u124 (R u108 Z2259 108) 124),Z3589,Z769⟩,⟨(R u116 Z1003 116),(R Z2567 u52 52),Z3861,(R u116 Z1003 116)⟩⟩,⟨⟨Z261,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u121 Z2941 121),Z261⟩,⟨(R Z570 u44 44),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z3328,(R Z570 u44 44)⟩,⟨(R u65 Z840 65),Z2345,Z3666,(R u65 Z840 65)⟩,⟨Z1105,(R (R u116 (R Z2696 u100 100) 116) u120 120),Z3940,Z1105⟩⟩,⟨⟨(R u7 Z344 7),Z1408,(R u57 Z3112 57),(R u7 Z344 7)⟩,⟨(R Z647 u69 69),(R u101 Z1892 101),Z3434,(R Z647 u69 69)⟩,⟨Z883,Z2394,Z3760,Z883⟩,⟨(R u71 Z1165 71),(R u56 Z2767 56),Z3991,(R u71 Z1165 71)⟩⟩,⟨⟨Z441,Z1518,Z3180,Z441⟩,⟨(R u7 Z720 7),(R u36 Z2029 36),Z3524,(R u7 Z720 7)⟩,⟨Z932,(R u108 Z2462 108),Z3792,Z932⟩,⟨(R u96 Z1222 96),(R u56 Z2811 56),Z4048,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u121 Z1280 121),(R u57 Z2919 57),(R u65 Z66 65)⟩,⟨Z503,(R u96 Z1588 96),(R (R Z3262 u123 123) u128 128),Z503⟩,⟨(R Z779 u32 32),(R u37 Z2290 37),Z3613,(R Z779 u32 32)⟩,⟨Z1028,Z2594,Z3874,Z1028⟩⟩,⟨⟨Z285,Z1363,(R u57 Z2953 57),Z285⟩,⟨Z577,(R u36 Z1773 36),Z3339,Z577⟩,⟨Z864,Z2365,Z3718,Z864⟩,⟨(R Z1124 u94 94),(R u101 Z2729 101),Z3958,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1494 u94 94),(R u57 Z3123 57),(R u71 Z366 71)⟩,⟨Z659,(R u37 Z1909 37),Z3449,Z659⟩,⟨Z901,(R Z2406 u39 39),Z3764,Z901⟩,⟨(R u71 Z1172 71),Z2771,Z4009,(R u71 Z1172 71)⟩⟩,⟨⟨Z454,Z1564,Z3184,Z454⟩,⟨(R u71 Z733 71),(R u57 Z2080 57),Z3545,(R u71 Z733 71)⟩,⟨Z952,(R Z2485 u128 128),Z3823,Z952⟩,⟨(R u57 Z1239 57),Z2843,(R (R Z4133 u42 42) u106 106),(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z155,Z1310,(R u57 Z2924 57),Z155⟩,⟨Z525,Z1597,(R u56 Z3278 56),Z525⟩,⟨(R u96 Z796 96),(R u101 Z2310 101),Z3652,(R u96 Z796 96)⟩,⟨Z1054,(R Z2619 u52 52),Z3878,Z1054⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1367,(R u57 Z3012 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R Z593 u92 92),(R u36 Z1819 36),Z3385,(R Z593 u92 92)⟩,⟨Z871,(R Z2376 u106 106),Z3724,Z871⟩,⟨(R u7 Z1139 7),(R u101 Z2746 101),(R (R Z3971 u42 42) u106 106),(R u7 Z1139 7)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1498 u94 94),(R u121 Z3138 121),(R u1 Z389 1)⟩,⟨Z685,(R u101 Z1933 101),Z3479,Z685⟩,⟨Z910,Z2424,Z3780,Z910⟩,⟨(R u56 Z1189 56),Z2796,Z4017,(R u56 Z1189 56)⟩⟩,⟨⟨Z469,Z1569,(R (R (R Z3210 u94 94) u122 122) u128 128),Z469⟩,⟨(R u71 Z742 71),(R Z2193 u44 44),Z3568,(R u71 Z742 71)⟩,⟨(R Z966 u67 67),(R u57 Z2497 57),Z3828,(R Z966 u67 67)⟩,⟨(R u57 Z1248 57),(R u56 Z2861 56),(R (R Z4139 u42 42) u106 106),(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u121 Z1268 121),(R u56 (R Z2882 u52 52) 56),Z4147⟩,⟨Z483,(R u96 Z1580 96),Z3234,Z483⟩,⟨Z758,(R u108 Z2205 108),Z3575,Z758⟩,⟨(R Z994 u52 52),(R Z2562 u52 52),Z3833,(R Z994 u52 52)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u57 Z2929 57),(R u36 Z160 36)⟩,⟨Z547,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z3324,Z547⟩,⟨Z806,Z2339,Z3660,Z806⟩,⟨Z1098,(R u124 (R u116 Z2675 116) 124),Z3883,Z1098⟩⟩,⟨⟨Z334,Z1396,(R u57 Z3106 57),Z334⟩,⟨Z628,(R (R (R u36 Z1843 36) u44 44) u52 52),Z3412,Z628⟩,⟨Z879,Z2388,Z3756,Z879⟩,⟨(R u71 Z1158 71),Z2760,Z3981,(R u71 Z1158 71)⟩⟩,⟨⟨(R u65 Z422 65),Z1509,(R u121 Z3150 121),(R u65 Z422 65)⟩,⟨(R u7 Z713 7),(R u101 Z1941 101),Z3512,(R u7 Z713 7)⟩,⟨Z922,(R Z2456 u44 44),Z3787,Z922⟩,⟨(R u96 Z1210 96),Z2806,Z4042,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1276 121),(R u57 Z2915 57),Z4167⟩,⟨Z497,(R u96 Z1584 96),(R (R Z3258 u123 123) u128 128),Z497⟩,⟨Z771,(R u124 (R u108 Z2268 108) 124),Z3591,Z771⟩,⟨(R u116 Z1009 116),(R u116 Z2571 116),Z3866,(R u116 Z1009 116)⟩⟩,⟨⟨Z264,Z1341,(R u121 Z2943 121),Z264⟩,⟨(R Z571 u44 44),(R u36 Z1724 36),Z3333,(R Z571 u44 44)⟩,⟨(R u65 Z843 65),Z2349,Z3670,(R u65 Z843 65)⟩,⟨Z1109,(R u37 Z2710 37),Z3943,Z1109⟩⟩,⟨⟨Z360,Z1469,(R u57 Z3116 57),Z360⟩,⟨(R Z651 u69 69),(R u101 Z1901 101),Z3436,(R Z651 u69 69)⟩,⟨Z892,Z2395,Z3761,Z892⟩,⟨(R u71 Z1167 71),(R u56 Z2768 56),Z3994,(R u71 Z1167 71)⟩⟩,⟨⟨Z443,Z1519,Z3181,Z443⟩,⟨(R u7 Z722 7),(R u56 (R u36 Z2030 36) 56),Z3528,(R u7 Z722 7)⟩,⟨Z935,Z2465,Z3805,Z935⟩,⟨(R u96 Z1225 96),(R u56 Z2813 56),Z4049,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1299,(R u57 Z2920 57),(R u65 Z69 65)⟩,⟨Z509,(R u96 Z1589 96),(R u56 Z3266 56),Z509⟩,⟨(R u96 Z787 96),Z2299,Z3620,(R u96 Z787 96)⟩,⟨Z1032,(R Z2615 u52 52),Z3875,Z1032⟩⟩,⟨⟨Z287,Z1364,(R u57 Z2955 57),Z287⟩,⟨(R u108 Z579 108),(R (R (R Z1791 u3 3) u33 33) u39 39),Z3372,(R u108 Z579 108)⟩,⟨Z865,Z2369,Z3719,Z865⟩,⟨(R Z1126 u94 94),(R u101 Z2736 101),Z3961,(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1495 u94 94),(R u121 Z3132 121),(R u71 Z368 71)⟩,⟨Z670,(R u37 Z1910 37),Z3456,Z670⟩,⟨Z904,Z2411,Z3775,Z904⟩,⟨(R u71 Z1174 71),Z2772,Z4011,(R u71 Z1174 71)⟩⟩,⟨⟨Z457,Z1565,(R (R (R Z3206 u94 94) u122 122) u128 128),Z457⟩,⟨(R u71 Z736 71),(R (R Z2086 u33 33) u42 42),Z3563,(R u71 Z736 71)⟩,⟨Z958,Z2488,Z3824,Z958⟩,⟨(R u57 Z1242 57),Z2850,(R (R Z4134 u42 42) u106 106),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1311,(R u57 Z2925 57),(R u36 Z156 36)⟩,⟨Z538,Z1598,Z3317,Z538⟩,⟨(R u96 Z798 96),(R u101 Z2311 101),Z3653,(R u96 Z798 96)⟩,⟨Z1058,(R u116 Z2621 116),Z3879,Z1058⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1389 u92 92) u123 123),(R u57 Z3013 57),(R u71 Z320 71)⟩,⟨Z602,(R u36 Z1822 36),Z3386,Z602⟩,⟨Z875,(R Z2377 u106 106),Z3733,Z875⟩,⟨(R u7 Z1143 7),Z2753,Z3972,(R u7 Z1143 7)⟩⟩,⟨⟨(R u1 Z398 1),Z1505,(R u121 Z3142 121),(R u1 Z398 1)⟩,⟨(R Z699 u94 94),(R u101 Z1934 101),Z3501,(R Z699 u94 94)⟩,⟨Z913,(R Z2430 u103 103),Z3782,Z913⟩,⟨(R u56 Z1195 56),Z2797,(R (R Z4025 u42 42) u106 106),(R u56 Z1195 56)⟩⟩,⟨⟨Z472,Z1571,Z3211,Z472⟩,⟨(R u71 Z746 71),(R Z2194 u44 44),Z3569,(R u71 Z746 71)⟩,⟨(R Z969 u67 67),(R u57 Z2499 57),Z3829,(R Z969 u67 67)⟩,⟨(R u57 Z1250 57),(R u56 Z2867 56),Z4141,(R u57 Z1250 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2435500 ok2435500)
