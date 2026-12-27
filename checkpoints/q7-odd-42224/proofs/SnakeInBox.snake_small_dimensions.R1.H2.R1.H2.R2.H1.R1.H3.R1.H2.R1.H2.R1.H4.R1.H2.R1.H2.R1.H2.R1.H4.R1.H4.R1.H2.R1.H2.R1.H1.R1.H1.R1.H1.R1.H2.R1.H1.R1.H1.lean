import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2482640 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 109963377180726) (lf 1204357) (lf 1204357)) (lf 99517413531813) (lf 140200551866543) (lf 128108608659657)) (node (lf 11879456909) (lf 96218878664867) (lf 128107668971721) (lf 2023543)) (node (lf 17593863946248) (lf 35737416572945) (lf 8191327264458147414166) (lf 141304359002337)) (node (lf 12819112095) (lf 864792845361676440) (lf 15504023779) (lf 116558433779736))) (node (node (node (lf 22541666230281) (lf 138550948364346) (lf 22541666230281) (lf 22541666230281)) (lf 30239724216359) (lf 35738289045536) (lf 1941613)) (node (lf 29139004497941) (lf 33538393350181) (lf 15906480269) (lf 16577650871)) (node (lf 7969822190145161576596) (lf 3959873587) (lf 977398781112287384) (lf 3162383)) (node (lf 35736342732817) (lf 35738222026781) (lf 130307497681093) (lf 117658213859356))) (node (node (node (lf 756688309946753156) (lf 1884262) (lf 756688309946753156) (lf 756688309946753156)) (lf 1035923583082487970) (lf 112713432342661) (lf 1135037413930401964)) (node (lf 99516339626117) (lf 1062946280693907596) (lf 14295916691) (lf 68726792364093)) (node (lf 837756402579759250) (lf 101167217803412) (lf 69825498701911) (lf 3309861)) (node (lf 123705863938201) (lf 68723570745373) (lf 131407277777095) (lf 125355600674856))) (node (node (node (lf 918828892453707908) (lf 123159664394326) (lf 918828892453707908) (lf 918828892453707908)) (lf 97318121824393) (lf 1646665) (lf 60480388137040)) (node (lf 100615985504407) (lf 12819226795) (lf 118761551708308) (lf 572024230804963390)) (node (lf 87971467575444) (lf 9076653869361651826838) (lf 53332690051153) (lf 3277151)) (node (lf 15235113123) (lf 69823216705583) (lf 860263) (lf 139649520484396)))) (node (node (node (node (lf 9463472261) (lf 125356540198966) (lf 9463472261) (lf 9463472261)) (lf 125906229469349) (lf 9371810785588751548590) (lf 128108541542600)) (node (lf 14026940553) (lf 129204227498147) (lf 8560262138234951729288) (lf 974903)) (node (lf 101715094462613) (lf 106114751783085) (lf 9076798001593970114710) (lf 141304291885280)) (node (lf 14966579355) (lf 4501284810151336230954) (lf 15504007331) (lf 126454038577176))) (node (node (node (lf 1188989885655154697) (lf 116561118134336) (lf 1188989885655154697) (lf 1188989885655154697)) (lf 1324114369164197927) (lf 141300197744801) (lf 68726792429613)) (node (lf 86321931657363) (lf 2213825486369090469900) (lf 53331750363153) (lf 8523833403)) (node (lf 1269787) (lf 29140480991253) (lf 16846151899) (lf 3293455)) (node (lf 53330676293657) (lf 68723570860085) (lf 130307497435301) (lf 138548935098396))) (node (node (node (lf 1155085) (lf 117661166649416) (lf 1155085) (lf 1155085)) (lf 26940786663461) (lf 125908377247941) (lf 7449927727)) (node (lf 6641530511650192507012) (lf 3288719399) (lf 981902380739747986) (lf 68726725247036)) (node (lf 1286173) (lf 531458844581576726) (lf 123710025195735) (lf 3162411)) (node (lf 106113677861009) (lf 35738356244535) (lf 131407143297191) (lf 98967589650476))) (node (node (node (lf 1433759) (lf 139652339056726) (lf 1433759) (lf 1433759)) (lf 128104984289445) (lf 57179973951496) (lf 59380607877168)) (node (lf 118209782145171) (lf 16040583343) (lf 1761367) (lf 141304358887647)) (node (lf 2214846491) (lf 101717107974297) (lf 53332622934048) (lf 3252619)) (node (lf 55528357437477) (lf 106115691405495) (lf 7047274537) (lf 1474612)))) (node (node (node (node (lf 10000375941) (lf 105565599039546) (lf 10000375941) (lf 10000375941)) (lf 125905692565637) (lf 9371806279240076607646) (lf 15906726115)) (node (lf 7674638256168252833928) (lf 129205167055019) (lf 1925325) (lf 7986798679)) (node (lf 119307817394327) (lf 106114751766673) (lf 123709622509769) (lf 3187075)) (node (lf 8191210140627843104918) (lf 138001528610971) (lf 7248609381) (lf 94568469331996))) (node (node (node (lf 110510650499205) (lf 126456722931776) (lf 110510650499205) (lf 110510650499205)) (lf 100617059377319) (lf 869299194036617376) (lf 139104127639725)) (node (lf 117108525670547) (lf 130303739125925) (lf 114912724066449) (lf 16980599003)) (node (lf 102815008792731) (lf 29140413874196) (lf 1126021967331868826) (lf 3277079)) (node (lf 88521357631641) (lf 35738221977629) (lf 1044961022799544484) (lf 100066832859176))) (node (node (node (lf 95118293082253) (lf 138551887888456) (lf 95118293082253) (lf 95118293082253)) (lf 468396903785332744) (lf 954875284611965060) (lf 140203773452463)) (node (lf 30238650343447) (lf 4228243495) (lf 6174711828) (lf 17181942010)) (node (lf 51131384569877) (lf 105015777091751) (lf 140202699612375) (lf 3195187)) (node (lf 7084274890716363292816) (lf 35738356211759) (lf 9076843046387410583718) (lf 1409068))) (node (node (node (lf 2214731785) (lf 139653010145376) (lf 2214731785) (lf 2214731785)) (lf 8560118009301034123428) (lf 110514274869385) (lf 8188248114)) (node (lf 963870386419851410) (lf 3288719405) (lf 64877494984726) (lf 140204578693311)) (node (lf 2080595991) (lf 106115288703145) (lf 141302345441489) (lf 85772107743256)) (node (lf 1315106069726691365) (lf 106115691372719) (lf 7047258153) (lf 123157382692916)))) (node (node (node (node (lf 13221666949) (lf 117660227125306) (lf 13221666949) (lf 13221666949)) (lf 8412490009117514285188) (lf 35738356162593) (lf 16846282987)) (node (lf 10403111059) (lf 1053944578930204834) (lf 15906513101) (lf 17114783959)) (node (lf 101715631349897) (lf 864788446912512144) (lf 123709622493337) (lf 3227913)) (node (lf 53328528793625) (lf 137451504222362) (lf 7248584740) (lf 105563585773596))) (node (node (node (lf 92919001391241) (lf 1736788) (lf 92919001391241) (lf 92919001391241)) (lf 127005338427555) (lf 9445602264933327044768) (lf 139104127393965)) (node (lf 117108525703317) (lf 130304007577741) (lf 114912656949392) (lf 17114816699)) (node (lf 120409073885339) (lf 12349513892) (lf 68725718556701) (lf 3178785)) (node (lf 123705863954585) (lf 68723839311901) (lf 64878568865895) (lf 109962437656616))) (node (node (node (lf 112710479093893) (lf 125358553464916) (lf 112710479093893) (lf 112710479093893)) (lf 101716168335525) (lf 127008023060679) (lf 139654017630382)) (node (lf 1252047979033116695) (lf 11879702695) (lf 119311307530437) (lf 69827243532351)) (node (lf 88521223397517) (lf 855785096552431766) (lf 1008928926708973726) (lf 3178833)) (node (lf 11476967587) (lf 69823350956063) (lf 7047274597) (lf 123156845821996))) (node (node (node (lf 5436088337) (lf 138553901154406) (lf 5436088337) (lf 5436088337)) (lf 8560118009301034107016) (lf 119311039013061) (lf 2056419)) (node (lf 18143619768329) (lf 3288703017) (lf 119311441649815) (lf 9445881521099733975230)) (node (lf 6375858207) (lf 864792845495992488) (lf 1153045214564909216) (lf 100065759117336)) (node (lf 125905424130211) (lf 140200686117023) (lf 860233) (lf 139650057355316))))) (node (node (node (node (node (lf 1335429) (lf 116560447045686) (lf 1335429) (lf 1335429)) (lf 95119098552453) (lf 140200551866527) (lf 128108608659625)) (node (lf 14026940557) (lf 102816082665643) (lf 8560262142083443769540) (lf 1040503)) (node (lf 17593863929864) (lf 4362477609) (lf 9076798002144061571222) (lf 141304359002305)) (node (lf 14966595743) (lf 1531963) (lf 15772459235) (lf 117657945423896))) (node (node (node (lf 40134926016521) (lf 139650460008506) (lf 40134926016521) (lf 40134926016521)) (lf 56628003282983) (lf 35738154827808) (lf 8389501029)) (node (lf 46731190542357) (lf 59926672416805) (lf 1062963875027648652) (lf 2056315)) (node (lf 7969822186296669536392) (lf 1378133375436881971) (lf 1008925627905540248) (lf 3211535)) (node (lf 53330676293661) (lf 68723839311931) (lf 125909316706469) (lf 123155772080156))) (node (node (node (lf 900803498022609028) (lf 2064508) (lf 900803498022609028) (lf 900803498022609028)) (lf 1035927981531660455) (lf 125908377215173) (lf 1135037413527748780)) (node (lf 117108525670533) (lf 1062944631225090188) (lf 14698602707) (lf 68727664902236)) (node (lf 981871590655615122) (lf 1499191) (lf 69825498701855) (lf 3211559)) (node (lf 106113677893777) (lf 95509714816837451367415836) (lf 131407277777063) (lf 126455112319016))) (node (node (node (lf 148437157003280) (lf 125358687682646) (lf 148437157003280) (lf 148437157003280)) (lf 101716168335497) (lf 6979977289) (lf 60480388137008)) (node (lf 118208171548823) (lf 16040452267) (lf 972894631594852500) (lf 572024230268092478)) (node (lf 87971467575436) (lf 1107989974220062870) (lf 53332690051105) (lf 3318163)) (node (lf 1017906985415508131) (lf 69823216672815) (lf 7047274569) (lf 100067638165556)))) (node (node (node (node (lf 10000343173) (lf 126456051843126) (lf 10000343173) (lf 10000343173)) (lf 125905424130181) (lf 9371810785588751548574) (lf 128108541313192)) (node (lf 11879587985) (lf 129205167038635) (lf 8560262142083443769480) (lf 8523800679)) (node (lf 119307280507029) (lf 106114751783081) (lf 123709622509781) (lf 141304291885248)) (node (lf 12819095703) (lf 4501284810151336230938) (lf 15772442787) (lf 138548666662936))) (node (node (node (lf 1188989886728896521) (lf 117660629778496) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 96218610196643) (lf 141300197695665) (lf 1639378441399468076)) (node (lf 99516071190675) (lf 3984712917445207425036) (lf 6510223377) (lf 1702429936701104186)) (node (lf 155033153011739) (lf 33538661720085) (lf 14967070875) (lf 3326223)) (node (lf 53330676293649) (lf 68723570860077) (lf 1062977070778040516) (lf 139648446742556))) (node (node (node (lf 147336437301261) (lf 123158724870216) (lf 147336437301261) (lf 147336437301261)) (lf 26940786663433) (lf 117111747289221) (lf 8523735087)) (node (lf 7822230218758660702340) (lf 4228259887) (lf 1744981) (lf 141304224768237)) (node (lf 18143888236565) (lf 531454995955236886) (lf 140202833862875) (lf 3195179)) (node (lf 123705863905425) (lf 35738356244527) (lf 9076870068535266394310) (lf 100067101294636))) (node (node (node (lf 11678236816) (lf 125359358771296) (lf 11678236816) (lf 11678236816)) (lf 128105521160357) (lf 57179973951496) (lf 1007735)) (node (lf 118209782210711) (lf 8781505959783715651750) (lf 7919616087) (lf 141304358887615)) (node (lf 2214846487) (lf 106115288719529) (lf 53332622835744) (lf 3187075)) (node (lf 55528894308389) (lf 106115691405487) (lf 57731273269289) (lf 109963242962996)))) (node (node (node (node (lf 11074117765) (lf 1523770) (lf 11074117765) (lf 11074117765)) (lf 125906229436549) (lf 1581121) (lf 16846266603)) (node (lf 10134659219) (lf 129205167022243) (lf 1925339) (lf 7986798647)) (node (lf 119309428007063) (lf 106114751733905) (lf 123709622509721) (lf 3318163)) (node (lf 1318945) (lf 104466155389082) (lf 59380608049188) (lf 98966515908636))) (node (node (node (lf 92919001325701) (lf 138551351017536) (lf 92919001325701) (lf 92919001325701)) (lf 127005338443943) (lf 1153027620231119024) (lf 139104127590605)) (node (lf 117110136283283) (lf 130303739125901) (lf 123709085556881) (lf 16980598971)) (node (lf 120407194837147) (lf 270245118056103956) (lf 68725987057749) (lf 3293463)) (node (lf 106113677910173) (lf 68723839311925) (lf 1062975421309026468) (lf 102265856147496))) (node (node (node (lf 112710479126669) (lf 139651399532616) (lf 112710479126669) (lf 112710479126669)) (lf 468400752277372936) (lf 1026932878649892996) (lf 139654017663206)) (node (lf 47832447000599) (lf 7449468967) (lf 696340) (lf 16980590828)) (node (lf 2213753419977885646860) (lf 105015777091735) (lf 122610245099679) (lf 3178813)) (node (lf 8265006124671624773776) (lf 35738356211743) (lf 9076870068535266164902) (lf 109962706092076))) (node (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (lf 8560081976655523119240) (lf 128107132035271) (lf 2056439)) (node (lf 1253401) (lf 35737416622121) (lf 119311441748167) (lf 140203773386943)) (node (lf 6375596059) (lf 106115288703129) (lf 141302345441441) (lf 92369177608216)) (node (lf 1315106070263595045) (lf 106115691372703) (lf 7047258185) (lf 125356405981236)))) (node (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (lf 8412526040113556504708) (lf 35738221944865) (lf 16040943787)) (node (lf 14161240211) (lf 1053944579064422562) (lf 14027432077) (lf 17114783927)) (node (lf 119309428072601) (lf 864788446778294416) (lf 119311307448473) (lf 3293449)) (node (lf 53330676293663) (lf 1126004372998013082) (lf 59380608049188) (lf 1277980))) (node (node (node (lf 110511187435657) (lf 1753174) (lf 110511187435657) (lf 110511187435657)) (lf 127005875298467) (lf 1153027619828400288) (lf 1135037413930598604)) (node (lf 99516071190661) (lf 130303739076749) (lf 123159329734800) (lf 16846250171)) (node (lf 102815008776339) (lf 12349513876) (lf 1567305453124878364) (lf 3178789)) (node (lf 123708011454623) (lf 33538661785629) (lf 531485236149411878) (lf 116559507521576))) (node (node (node (lf 112711552966797) (lf 126458065109076) (lf 112711552966797) (lf 112711552966797)) (lf 92919941079177) (lf 14362935495) (lf 7449976913)) (node (lf 87421443301523) (lf 12819243183) (lf 119311307530389) (lf 69826438225983)) (node (lf 86322065875085) (lf 1107989974287311014) (lf 1144037465621479582) (lf 3195229)) (node (lf 15235063971) (lf 34638576148527) (lf 7047274597) (lf 125355869110316))) (node (node (node (lf 5436219409) (lf 139653412798566) (lf 5436219409) (lf 5436219409)) (lf 1400875) (lf 128107132035269) (lf 2056403)) (node (lf 18143619751945) (lf 35737416605713) (lf 122609976631495) (lf 9445881521099197104318)) (node (lf 3468267126628559306774) (lf 864792845495992472) (lf 1153045214564843680) (lf 102264782405656)) (node (lf 99517413499043) (lf 105015911309487) (lf 860201) (lf 102266795671606))))) (node (node (node (node (node (lf 1335443) (lf 117659958689846) (lf 1335443) (lf 1335443)) (lf 125905692598437) (lf 140200551833775) (lf 128108608430249)) (node (lf 10805715081) (lf 129204361732267) (lf 7969930299079227113608) (lf 974951)) (node (lf 88520954929301) (lf 4362477585) (lf 9076770979996205891734) (lf 141304358772929)) (node (lf 10671579287) (lf 34638710399027) (lf 15369789603) (lf 123155503644696))) (node (node (node (lf 40134926082057) (lf 1572928) (lf 40134926082057) (lf 40134926082057)) (lf 56628540153895) (lf 141300197744825) (lf 7315693613)) (node (lf 46732801155093) (lf 59927477755949) (lf 1712209) (lf 8523849851)) (node (lf 7969822190145161576584) (lf 1482805) (lf 1008925627771322520) (lf 3244303)) (node (lf 35736342700049) (lf 33539064504365) (lf 130307766132933) (lf 125354795368476))) (node (node (node (lf 900812294115631236) (lf 2080894) (lf 900812294115631236) (lf 900812294115631236)) (lf 1035927981531652258) (lf 117111478853765) (lf 1957999)) (node (lf 117110136348821) (lf 1062946280693858444) (lf 14430134419) (lf 68727664902204)) (node (lf 981886983952629915) (lf 279253416822489110) (lf 69825364418591) (lf 3227943)) (node (lf 123705863938193) (lf 95509714830349899516968988) (lf 131407143526599) (lf 138549740404776))) (node (node (node (lf 1302673) (lf 126458199326806) (lf 1302673) (lf 1302673)) (lf 128105521160359) (lf 57179973951496) (lf 60480387940400)) (node (lf 118209782161559) (lf 12819226791) (lf 117112082825364) (lf 572022031244836926)) (node (lf 86321998758028) (lf 106115288719541) (lf 53332555735073) (lf 3195245)) (node (lf 1351717) (lf 69823216672799) (lf 7047274537) (lf 102266661453876)))) (node (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 9371810785588751483038) (lf 128108407095464)) (node (lf 14027071633) (lf 102816082649251) (lf 8560262142083443753096) (lf 8523800663)) (node (lf 88520954929289) (lf 106114751766697) (lf 119311441764553) (lf 141304291655872)) (node (lf 14966579351) (lf 4501284809600976371738) (lf 1053968771944571042) (lf 139648178307096))) (node (node (node (lf 84122371432581) (lf 123158187999296) (lf 84122371432581) (lf 84122371432581)) (lf 100616656707747) (lf 141300197695649) (lf 139104127639781)) (node (lf 117108257235091) (lf 3984766962290204688396) (lf 1513262256791027728) (lf 17114833147)) (node (lf 155035032076315) (lf 32988906012708) (lf 14698569883) (lf 3211543)) (node (lf 87045020344130017658339344) (lf 68723570860061) (lf 1062977070778040484) (lf 94569274638376))) (node (node (node (lf 147337511043085) (lf 125357748158536) (lf 147337511043085) (lf 147337511043085)) (lf 216195324652584968) (lf 125907840311429) (lf 69826438291503)) (node (lf 7822230220957683957892) (lf 7449485359) (lf 753749) (lf 140754468946156)) (node (lf 33537319477269) (lf 531458844581478422) (lf 140202833862871) (lf 3260715)) (node (lf 123708011454617) (lf 35738356244511) (lf 9076870068535266394278) (lf 102266124582956))) (node (node (node (lf 1187857) (lf 126458870415456) (lf 1187857) (lf 1187857)) (lf 128104984289417) (lf 119310502125765) (lf 974899)) (node (lf 819742003801809042) (lf 1450033) (lf 64877494984726) (lf 141304358756543)) (node (lf 4228128799) (lf 106115288719513) (lf 53332488618016) (lf 3219847)) (node (lf 55528894341157) (lf 106115691405471) (lf 860261) (lf 116560312827956)))) (node (node (node (node (lf 13221601413) (lf 109963645616186) (lf 13221601413) (lf 13221601413)) (lf 6641602578041397330052) (lf 35738356260913) (lf 15906726059)) (node (lf 10403094675) (lf 1053937981860438178) (lf 15705260236) (lf 7986667575)) (node (lf 101715094446217) (lf 864788446912544936) (lf 119311441666201) (lf 3350935)) (node (lf 35736342749213) (lf 137451705688234) (lf 59380608049188) (lf 100066027552796))) (node (node (node (lf 110511187370117) (lf 139650862661696) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 1153027620231119008) (lf 139104127590573)) (node (lf 86321931657349) (lf 97318390243469) (lf 123709085524113) (lf 17114816747)) (node (lf 102814874558611) (lf 32988905898004) (lf 53332555767837) (lf 3195163)) (node (lf 123705863954589) (lf 35738221912093) (lf 1062977070777794724) (lf 105564391079976))) (node (node (node (lf 112711552868493) (lf 117661971955796) (lf 112711552868493) (lf 112711552868493)) (lf 468400752277356552) (lf 1026937276696404100) (lf 131407344877742)) (node (lf 1252030385236410391) (lf 7449600047) (lf 6174711828) (lf 17181941996)) (node (lf 3394471143134332141588) (lf 105015642742935) (lf 140202699612319) (lf 3277117)) (node (lf 8265006124671624741008) (lf 69823350956087) (lf 9076870067985174806694) (lf 116559775957036))) (node (node (node (lf 5435957257) (lf 138553766936676) (lf 5435957257) (lf 5435957257)) (lf 8560118005452542083208) (lf 128107668906183) (lf 2023651)) (node (lf 18143619768341) (lf 4362477615) (lf 122610110881991) (lf 9445881521099734106334)) (node (lf 4228112407) (lf 101716973658265) (lf 1153045214564909264) (lf 94568200896536)) (node (lf 95119098552483) (lf 140200686117047) (lf 7047258153) (lf 126455917625396)))) (node (node (node (node (lf 7231862348606289805445) (lf 125356808634426) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8412526040113757855876) (lf 35738289143856) (lf 15772442795)) (node (lf 945840594210685075) (lf 1417261) (lf 15906480325) (lf 16577781975)) (node (lf 6789122479188201341064) (lf 3691421747) (lf 123709622395033) (lf 3178765)) (node (lf 35736342732825) (lf 35738222026805) (lf 130307766132963) (lf 109961632350236))) (node (node (node (lf 110512261177481) (lf 1835104) (lf 110512261177481) (lf 110512261177481)) (lf 127005875364007) (lf 117111747322053) (lf 1135037413930598572)) (node (lf 117108257235077) (lf 792728653582860428) (lf 14430150867) (lf 16846119099)) (node (lf 120409073901723) (lf 101167217803412) (lf 1567320846287667228) (lf 3195173)) (node (lf 88521223381137) (lf 68723570810925) (lf 64878166204454) (lf 117659019165736))) (node (node (node (lf 918820095555379332) (lf 138552693194836) (lf 918820095555379332) (lf 918820095555379332)) (lf 128104447402149) (lf 15436677319) (lf 7449976881)) (node (lf 100615582834835) (lf 16040468655) (lf 117112149942421) (lf 572024230805094494)) (node (lf 720662262378037388) (lf 1107989974287310998) (lf 1144036915530088606) (lf 3244381)) (node (lf 11476983971) (lf 34638576148511) (lf 57731273498697) (lf 126455380754476))) (node (node (node (lf 9731940489) (lf 139654889193596) (lf 9731940489) (lf 9731940489)) (lf 163830319906859) (lf 114912455598217) (lf 1859795)) (node (lf 17593863946260) (lf 4362477613) (lf 122609976631447) (lf 9445881518900173848766)) (node (lf 10805829787) (lf 833265998702641304) (lf 9445746397715736690848) (lf 105563317338136)) (node (lf 125905692565667) (lf 105015911309471) (lf 7047028777) (lf 105565330604086))))) (node (node (node (node (node (lf 10872832132) (lf 123157516910646) (lf 10872832132) (lf 10872832132)) (lf 99517145063557) (lf 140200551833759) (lf 128108474212521)) (node (lf 11879456905) (lf 102815948431523) (lf 8560226109437932765320) (lf 974935)) (node (lf 84122774184073) (lf 97318524526761) (lf 9076798002144061472918) (lf 141304224555201)) (node (lf 12819095707) (lf 67624193466427) (lf 15772475619) (lf 125354526933016))) (node (node (node (lf 1188972293469110281) (lf 109964048269376) (lf 1188972293469110281) (lf 1188972293469110281)) (lf 1324087980348211239) (lf 141300197744817) (lf 8389500973)) (node (lf 46732801187861) (lf 59927477723173) (lf 6510223433) (lf 8389615675)) (node (lf 7969822190145161560200) (lf 33538661834773) (lf 14967070931) (lf 3260687)) (node (lf 53328528744465) (lf 33539064504349) (lf 130307766132901) (lf 126454307012636))) (node (node (node (lf 900812294652502148) (lf 116561655005256) (lf 900812294652502148) (lf 900812294652502148)) (lf 1384489) (lf 125907571875973) (lf 8523735143)) (node (lf 117110136283269) (lf 1433647) (lf 14698569875) (lf 68727664771132)) (node (lf 981886983952621714) (lf 531458844581576742) (lf 1576329145188270110) (lf 3309863)) (node (lf 123708011454621) (lf 1564735) (lf 127008828350631) (lf 139649252048936))) (node (node (node (lf 1433745) (lf 138552827412566) (lf 1433745) (lf 1433745)) (lf 97318121808009) (lf 6979919880) (lf 60480119504944)) (node (lf 100615985488019) (lf 16040452263) (lf 118761551593620) (lf 141304358953151)) (node (lf 87971467526284) (lf 101717107974313) (lf 53332622934096) (lf 3285391)) (node (lf 29140078370853) (lf 96114251522628260181950494) (lf 7047274569) (lf 105565196386356)))) (node (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (lf 125906229502117) (lf 9371810785588483047582) (lf 16040960235)) (node (lf 14027202705) (lf 129204361715875) (lf 1794253) (lf 8523800631)) (node (lf 101715631349911) (lf 97318390276241) (lf 119311441764505) (lf 141304157438144)) (node (lf 14966841503) (lf 105015911211163) (lf 1876069) (lf 92369446043676))) (node (node (node (lf 92918464454789) (lf 125357211287616) (lf 92918464454789) (lf 92918464454789)) (lf 127004935774371) (lf 141300197630113) (lf 130307900350637)) (node (lf 99516339626131) (lf 95119232770189) (lf 123709085556937) (lf 16980599019)) (node (lf 87421711769747) (lf 32988906012692) (lf 16846119067) (lf 3227927)) (node (lf 87046200935750735069642768) (lf 35738221977645) (lf 8707908163813707907236) (lf 98967321215016))) (node (node (node (lf 86321394720901) (lf 126457259802696) (lf 86321394720901) (lf 86321394720901)) (lf 468400752277372964) (lf 125908377182341) (lf 140203773485287)) (node (lf 1237015) (lf 4228243499) (lf 6174711828) (lf 140754468946156)) (node (lf 51131384602653) (lf 4353710854812276670486) (lf 140202833862815) (lf 3309867)) (node (lf 123708011454609) (lf 69823350956091) (lf 8781695141208057757862) (lf 105564659515436))) (node (node (node (lf 1140957193) (lf 138553498501216) (lf 1140957193) (lf 1140957193)) (lf 6789194545579406164104) (lf 128106595147973) (lf 1007667)) (node (lf 963857191877664914) (lf 35737416622125) (lf 7919558678) (lf 140204578824383)) (node (lf 6375612447) (lf 101717107875993) (lf 123710025179297) (lf 3342715)) (node (lf 1315079681447624741) (lf 140200686117051) (lf 7047258185) (lf 117659824472116)))) (node (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (lf 8412526040113757855906) (lf 35738356260897) (lf 16040943843)) (node (lf 14161191059) (lf 1053944579064430763) (lf 14027432133) (lf 17114783975)) (node (lf 119309428007061) (lf 797232803100295312) (lf 123709622493385) (lf 3178761)) (node (lf 35736342749209) (lf 137451705688218) (lf 6980149284) (lf 102265050841116))) (node (node (node (lf 110512261111941) (lf 1638472) (lf 110512261111941) (lf 110512261111941)) (lf 100617059360931) (lf 1153027620231053472) (lf 130307497500845)) (node (lf 99516339658901) (lf 130304007577765) (lf 123159329734856) (lf 17114816731)) (node (lf 120407060603027) (lf 101716973625493) (lf 68725987057693) (lf 3277083)) (node (lf 106113677910169) (lf 68723839311917) (lf 1892455) (lf 1376296))) (node (node (node (lf 95118293049477) (lf 123159530176596) (lf 95118293049477) (lf 95118293049477)) (lf 97318121824421) (lf 1026937276964839556) (lf 139654017663150)) (node (lf 1252047977422454807) (lf 11879702699) (lf 6174711828) (lf 2089087)) (node (lf 88521223397525) (lf 135802505322663) (lf 140202699579551) (lf 3277119)) (node (lf 11208532131) (lf 69823350956079) (lf 1908841) (lf 117659287601196))) (node (node (node (lf 3288604689) (lf 139653278580836) (lf 3288604689) (lf 3288604689)) (lf 8560118009301034123400) (lf 119310502125705) (lf 2023635)) (node (lf 13745439023113) (lf 35737416605737) (lf 122610110881943) (lf 9445881521099734106302)) (node (lf 6375596055) (lf 106115288604825) (lf 1013431976446263456) (lf 98966247473176)) (node (lf 99517145063587) (lf 140200686117039) (lf 57731139051561) (lf 138550545711156)))) (node (node (node (node (lf 1122313) (lf 126456320278586) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 35738289143840) (lf 9224444023324234498218)) (node (lf 1220629) (lf 59926672416811) (lf 13758931085) (lf 16577781943)) (node (lf 7969714099905612644488) (lf 3959857203) (lf 1008925627905638600) (lf 3195149)) (node (lf 53328528777241) (lf 35738222026797) (lf 128108474425541) (lf 116558702215196))) (node (node (node (lf 110512261243017) (lf 1867876) (lf 110512261243017) (lf 110512261243017)) (lf 819750800968704162) (lf 125907840344261) (lf 1067481769849749676)) (node (lf 117110136316053) (lf 1062946280693907620) (lf 14698586323) (lf 2072701)) (node (lf 120409073868947) (lf 12148048020) (lf 1826911) (lf 3227941)) (node (lf 106113677893785) (lf 68723570810909) (lf 531485236149411878) (lf 123156577386536))) (node (node (node (lf 918828891648401540) (lf 139652204838996) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716705222823) (lf 15436792007) (lf 7315529777)) (node (lf 118207768879251) (lf 11745452199) (lf 118761551708356) (lf 572024230805094462)) (node (lf 720662262378037388) (lf 1107986675685179542) (lf 1843297) (lf 3211615)) (node (lf 15235080355) (lf 69823216705591) (lf 57731273498665) (lf 138550008840236))) (node (node (lf 10805715085) (lf 163831125229611) (lf 128107668906181) (lf 137455464104146)) (node (lf 13745371906056) (lf 3288702993) (lf 9076798002144061571270) (lf 9408965512754617893054)) (node (lf 10805829783) (lf 864792845495894168) (lf 1153045214162190496) (lf 1245208)) (node (lf 125906229436579) (lf 140200551866551) (lf 7047028777) (lf 1490998))))))
set_option maxRecDepth 524288 in
private def p2482640 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11a248cc35f06ba0b9448c4a978a0611dc2844a9586b2096c19e4a938d760872548c3a912652a3e33e85d4951b02d4545c0a9000d2a2601f8488950f14cc2684a85803e29f2541c31d13e12a060f5892694ff0ea44584a7d843e094a53dc22d11ed29e6069869506910fb61f68a7782620e4a53ac1c3124129ce188830900d529c606980fc94df0bf421147238e46018a536c2fd14a929ae04f832e94d30bdc2114a67817e0cea532c0c50675298633d8a6094c719ec26f811709c929862bf849709bd297e356884494bb06240a34a5b80b60b0a52cc6391425295e11a835a94ab068c21148a58ce6001404988a506be0b941ae4a53841229461b88338949f083c19f4a4d893e16ca525c4a70ad92926074835e948f0e845214a458d12203a151c2a30b21290e0ce841e948319ec3398a3f81ca141251ec5ef0b3528ee0d480fc941702645054a39814e135a51bc0e506b928d60cf8a33804a040a518c1bf02cd28be342887a945b19e430385ac945703941b7835c945307941984a278c0616b2512c09f02cd288e02d8166944312840b3410d821a09ba50fc0dd000d28764b2867b1399286e116835a943311242d94a17873e107250ac21f0b79284e02d82c487b708841ed8346942319ec507c43d0a1a137a506c2df03ba0a6a505c185028d282601280fe940f19e43664a05888e16c2500c3a51401280e14582c294030c7c45d49ff93ba082c13a85ad0b621274007845093fb082c48848c38372230a4fdc5fd094e11a24fcc0e506bd27de2c0869d08b218042e846938d2608941a349f58c0609c24f9c5df044a093a10ec3e9072d085e10b8003043927c61de832c8eaf0724189837708710f9e03183e70e4e1d9c3ab49ef8c461b124f6c20b04e927ae045806a93d308440fe800693c319ec4f049e78892137a4f2c4bf09c9278e2c084430c0216c24f0c4df0d5e1ac44efc44909292776105844f0b61276e45a857a93b3038403549d78326107a4eac1e50659274e1db86c493a30f5420e49cf817a138a4e6c43d09bd272e04582dd00d5272607284590a09271e32385410dc5271618f839d065912ae18284ab0cd1270e22f860508b527061cb852b0dfd26fe35286c4937b183c32b82e905c60e52447c68f0c8e179444749bb80e601c421049b9831214ac2ad49b788ce01d423149b5836201aa372c0a509a51b8e372866b0dc526ce336866f0dc126c634783df069126be18e87b0935b19bc36349ab932e26a603589a782620ff41cb49978506265a4c1c2831305269622185aa9347191c33049a18cf21b4a4cfc6a106b9267638188f4933704d447f49998b0a16b24cbc3fb072926561cf8820932721bc1db87d893231a6c1ae498f8ff60e943e5498d8802100c035498b8d661ae438449898e02261e2a686990df126161cb8983826201aa4c0c1f504dd25fe143839892fb0f1c1ea8975072d25ee05c8979897a13824bbc139092925d635986b910f924be09883fd125d24861f5892092e71504370494d872e0e640c0894c92e30c1c035496f87fe0d724b6c23107f60d6213fc27f055125ae33e84e092d30cec19c80af1129259e257857e92cb1abc4b1c6b1092925863d187a90f56257e380893092bb0ebc1ce87cc92b709dc0eb827892b30fa41ae4957846201aa4aac3b30f15254e1d9842292a30a1c15f494f875e0ecc3ef494d85c201aa4a5c1f904e925262c085aa928f07ec19f4945841e250e31a85ac92831a1434387c308b21ef249fc1fb067124f611a82749277116434e8504927318a43624937800e02b449ac4c109c524ce35386c68b93172437f49318d5a1b42497c35d125b19cc1cb492b888616c2494c22d06bd249e18e8330924b176c2cb492387ea1a6c37b492187da01aa48fc231122d2476116835892370b6c48cc18100d5245e1f88358922b0c2c118827692270c2c035491183f2001a487c1f706711cce25f84e08e271c4c399490d8cfa161448084e28e6b1a6428144d78a6a135a396c72d0eda1cd2485c0ab0675242631a86ce920f146c0568122920b1cb43a5c76d0e95240e1ba83770fcd2406056800691ff130404e48fd8e0220b23a6c7370ece1d3247dc37306ea1ed247cc62d119923de1ad835f031603ba26cc67d09b216c247ac6ad0d9d23ce25e850491e302cc19d48ef8166001a476c53511d7068c2b448e991aa0cf2473c6b30cfd2396260867e91c7130400348e18b02180c2e648df830a026407648dd8a06140434e845c91b7150427648d98a8215a246bc19d084523560ff88d38426001a468c0b3119f031c00348cd8c661252465c4bd09fd232631086c4918f02b426084e0918b14e436348c3839601aa38bc5e9109d1c4600f81008057018c39087110e2e00aa460c0c5067d1cae02882c48e2b018c38a872a917f06dc0e4806a917b14dc2b448bb83ce0cb245cc1dd048922de0e1806a916b06ec0e7806a916707ac19648b1863e0cba457c2c50582076414d48ad8352107a455c20d115307ec00348a7898e19fa452c0070482024c1af48a389861422450c31d065d227e35386c4913b0e3c160489b8d6a1adc24a4899838a06d40354897838e10da44ac1f71127081c003489183b2001a447c2250b752236055800691171a54444c0d309dd221e2f0880a910b110c26f48838bda178443948818bda202243fc2fd0839) (ReplayFast.packedGroup 6 0xed43e64bab8d1e0d1a5d4c6970c9e172a5d3c86b0bea1efa5d2c185013203c25d1c05105792e8633d84e0973f087c1a580cf173b047c13181209737193c2c3861e973315fc376857692e30c3c4b84b97850e07d411681e30cea0d7c1ad80e107f601ac01c830f04dd2e561f4836d172610c41848a7301c22e425c9c30d06ee10c25c8c35906ba19cc34f8395050e09025c7c287169212525c6cb3309292e2e35e85309713160c33f4b8782721af410e4b8597060b0424f84e4970712742724b81965628ba5bfc6bd0eca0e5a5bec13107fa0e4a5bdc3ff16f31ae41ca4b77805e024253bc30906221dba09dc6230f81036e26080db027602723b7c92114ee01aa3b6c67b09c51dae093811d0a1e03c23b4c78f03d61e922e9c31d0691173e2e786750ba51d9609f80068ec71a54548475b8d622dda031c76300c51c6e3b1871a8e8b1da43a2473f8ed21cfa397c7690e5d0c8e3b683228ea31db43b247498eda1d6a38fc76d0e3d1c863b587208e531dac3a446ab8ede1aaa191c7510645018e39480628e431c8403147258e4a018a581c36f160529b61da8a6c93831af44e045af8c0616ba5bbc4bf0a61280e3188a0296eb176c2c949b1864226c248ac36b122922761ff889c91730b7c45c4ad185c62b425b9c4b500d52dc63828b598a9a15e2142c285164b0efc29c8b24850b0a143cd4b0b8d3a11642e54a9181a613b2544c45915111c9e39380629307191437f489d8d361ae437f42859306209419284cb113a2c2c5ac843106d62a4421b870516e21a94409831f075229fc362832d013e029431081e5165e059c0b08a13057e014402b828496e3208c3c68b6f814a29fa5acc3f107e62bd4028816302ce025406581470006005c2498b6e95232c2c44e8a9096af029456c4a9190262a4453f8533014a1e12585c983113a2094265832507d22c2a4c1c983113a204c53f80a50efd260e44e882509960c945ac843106fa260c5ab820303ea0abc003813507252dbe14d82bc96d300bc1374b5996b2248244ec8250d7e22741b68431078e0fd41f483f107e62bd40288ac302c602a405a8147091e124c297852d115e001c310863b0b0a2da45178b431046207c3528b6d8c8e1b7a5b4c69f0cfd2276412889d086e2da438287ff148a0c744228b678d4a19c2142cb67050a01aa5b5c09f150d2da65b1883c96cf04cc0978495000e27a414482be850b0a14140849516cb04dc0034b638a6613325b0c5330d85227641283c7113a0c7c35383a916be29fa44ec89d10252d7e04f816102520e2a5a1c6a707521b125a0ca7f1035227649080511586058c04f80a9016a22743108b5f00a22d045b08051168207945a189e90bf6164c4044b6183ca249c3d84b5f959a001a48dc08b12352d761ad810f06c52d6e1c0835a96a716140f14b0b9666260c5ab805b055e125409c839293072d4c585898296b301445a08b5782ce058c00b8135019517262e4836296ab0c3c0354b0b80b62c2a4c1c98302ce058c15e8139026a18540658495001612640484b53857e284c16282870516015c0038b51892a04d435e8396969f18841614b4d800e2d2e143839496170acc1c9839502722c2a4c1c16313060af25a4c6bb07292d1e14481e2881718dc31784948813102c0348408968b12d42bb4b4380a22b0c5a0809f03ca249a5a0c163071e0af259fc313061610d40d9806a967b1a84075835c96770efc56a461995fa186259cc0e50a012cde01f81269387270c2e64b358cfa19ec30f4b338d760a2c1ca4b318d4a1b0a597c77303d61e1a596c0a5065d2cae11d80069653029456a4b27877e0ea43cb4b25814e2b5239cc73900c52c8e2c0869d0ba92b8e32285d4835b018c0d687398e421dac39c45bf877e2b8a283c6470b7d140628086770a0d1cf63b6873c96431a7422c8506963f007c08f47678fba27dc3ed47278ece1c9a58ec37d086129163418a44963707ac3ed4b198d0e1a244024b179036208c2a08818962b0c741a34b1380d601440ae4b1183d6164a587c31d11652c3622c84fe96171aec24a4b0981be140a2d7c2050b0216ba583c039160b2bd42184b0386ba0d6c0708956960303940904aff8a8213aa57ec23106b52bee307849495f317842fc884e945f1a0c5174af7813e2af40904af587e60fc40354af3863a0cb2578c1ed03ce1f02577c689101526be19a832f03ce26ba38bc7170bfe179c3e147178e2e1ee2576c1e71505244e18989128c331a6c37d86f90c320d6c11a865495d71014203806a95d303940924ac180ca00e45604ae7862610ea572c64f09291bf601c80908df71bf433986fa95c7029c1974ae18c4e1b2256fc03900d52b76253866895b7082c00349ad935a0cb24f6c03713d92b66336832e95af1a943634ad5935a0cba569c6a10cfd2b4630d8294959f0a2c24a4acd83ea0a1c15e4acb850e078a564c13502c12b1e01e8276958b1a943704ac380a206f40b34ac1824a049c04980f0957f08d401f8276957b033c27747198ed21c6255dc6970b1219fa48fc36b123d2ae628285070986156a55bc4e509ce12f42914ab58d4e2ace29b86c695630dc41a04aaf876620d2556c0a102052aae0f585f104a92aa610f8362954f0a541cd4aa58c421b4a551c31f073a0cba550c31d06952a7e33b84de953b12f428684e09537145c2734a998952)) (q (ReplayFast.packedGroup 6 0x18943314d1b8d621b4268ccbb90f99345e0e18ae69a2b0be45e64d13817a2402688c8f90b6529ee1b38a7a9a1f067c07e4d0d86062f32685c5810ba13426067853f11b9341e24a844f13c92f2636a8c0317921b42682c4e50b521b4a681c51b09c534061e98cff8336107a67ec3b307461f9266bc3a319ad33ee0928123037a033267bc2df19ed2d365a68cf9826a0e5a67bc1dd052933d6354882099e70c741ea83488cb7196c2314cf184020ce2677c1eb0b2d33b626f84e10032114a5b9c5790afe153c5b94ceb814233a61d3832e99cf19bc36f4ce586da2bd41ad835d047a2762671c36906bd338635080e511e5337e14981e299bb02fc19f4cdb888616c466cc67d09c5335e1d983b707721f943e68797067208340fd8bc499ab1a342a086dc99a7189c3624cd198561e52667c0e9098a24ea666c0af067d235e18188d698ef1c1463b4ccb8c8e1a2c33182490b75332619083df0d25331e29c8ad68e7f17ec39f4cc58a662b5a65fc84b08b22182656c6a7191f14cc363473f8e7e204a631c37f06811cfe3bf88390e7e318c6418cad0e7f1cfc3bf4169879a05a420f473f9072320c39f8c8f197d330e16982cd049d330635383ad1189323e353862709a6027c0518c8e82d305a41c543db86420f6a1eec32101a20f7265fc6a70d8a0eb41d584d3013e323e3e8879b191e30f465ec6890ffd1cfe39f8c829977093c10f835a9973165c65bc1e5067d1cfe192873f104932d617983d7083932ce34f858904761732658c20f067132be1908ca498c7318c3f44cad87521fa2655c3a307521f9a654c3210d25329e1ef86de994b0f7c1c64c8f991e059a651c58b0c3d328604f84ce993f0c040d28422991f01441b28af5191d32761768662993700942334c9988622cf4539499187ea264264bcc410f4532561078c869927188c41f4c918b2220fa647c341056a10c2646c36518720ce4109820f03fe001c05787908d831b042664c8b907e32263118590899f1b042674c358b0218042d6473f87460c0c35389ef186a108c0d28c330d8a189c26980fb04aa1c9439f81f2990f0cfc642c09f09a5320e3b387b699030fd44c34c7f85fa1eb263ec4c30cfd31ee0d2872498f331bc0804c778a9a15ea63ac5850b6531ce17b87de98e308a412947678ece210a637cbfb04a531b602b800687bb0f741a44c6b8452093a3acc6630eb219a23b3c767107130fe1e78303073a10723b3c77f0ece30fc36886af0d62125436a8bb90c4218cc3e6881d18d307a42fd859298cf1a1c2764c3f98ca30fc2694c4598961f2261fc0a50fd21a0c04f86a9188a30fc4124c6594be1b42631c31f165931863a687c898bf1a243f14c5d85f20c0c3e747678ece204a62dc365067131660cc8c5782ea03f262ac3c715511d9e3b3877e98a707941274c51863e0e741c54c4f8742068c20f4c4d82ce312602d8494988302bc615c0c1000d1d9e61584d3013e028c3b38c491881312e1e78a16989331144128c478e0e20f2622c5fb013e0f3c181833f185e079407d82549883297c61b85fb11fa0c0c61a8c4502ce1b4c19f8c4105761284009806d00bd31163d187010f553106369833f0c4207943348663179a093c3acc2d3095b1c843ac84ac8ecf027c6208766988700941284c418d061aa436b855f0e1a30fe61c8c3d8ce20c843ff47678ece209461dc703108930e61b2833a8ecf297c051809f035217ec1818c2f08460e1c1cf83850da62eec19f81e5049e087c33881e50c421a1c342859318721f4c3b387d69873083c15d81670f4930de381870710e123f647e8834986b0f340cb8c2f860610820a7c14f09a12f7e34e860117bd30ae6148c2b14be30bc209838115461fe438087f103520c0c07e80cf08420f1c1e489910fc530ce17983cb083930be6178c318ff21c0c3f34c2f863e280419881eb185e1c0c3e78c2d105d30be3f08877185b18d43694c2b814a1fa20bbc19702ee03f2614c7e9184f1a0c354831f0ce130960b6816f0dc10f8635483e10c961b7a611c6350fa126864d085b2984319142e64ae3843e2b8a60fc20d068130761e786e098370f3c5f04c198b0a001a60bc003019530563a282289827191c34586dc982302540654c0f819e03f2606c43f0c0216aa605c5e51813191c3314c0780260862602c06900ca0c62601c6af0c5a1b4a600c3cf148d2ffe1e386450ded2ff621d843507e629ca5fdc21f17f3033c1b1496392c61b4258dc1e716352fde24b849497eb00945554bf387ae0f643924bf18bbe164a5f7c6a9079e25ca5f6c60f0ca92fae0d4819d0f452fa6049800697cf028c26b4be585ca09025f1c6a912e52f863548b6c97bf11642c089f70b960b9c32b823f0c1e075c2d64bdd85ba19525edc4a50af525ce346897296db1a2c5b64bd98ee202bc0034bd7844a177c2de4bd58bee165a5e9c1db0cfd2f460c3818f0a612f3e0248166834f00840d38102979b00942fe825497971abc5e4c6b111991d3631c8631092904ae095874d04f928f63128a3c8dd3140428286e90cfa172a5e3c0c102cd2f160038bc3815e0cea5e0c50309861252396c12b0e5a035a5dfc67d09fd285e17b8a16977b128431f4bbb804a27ea5dcc6d10daa1abc3588bb78c7212525dac53f0df12ece0f4859297630be43344baf8c42164a5d6cbad0f220e7c3cb4bad8742) (ReplayFast.packedGroup 6 0x166a743c77d104e2f343da4e8583ae077411c8ba30edd3a0e22280c309c52a6633586c48047008c54c46958bd6089434a85bc9d0305840b2807f00bd2eae1ef8baa9cff18d435886d292ff04e435e897e9cfb1acc73dcc03119a1b4a73cc42d0e7d2de61f78b789cef083c46042638b0a07e413181e29ceb04e40b14e7383fe0cfa738c05705891b7637082d50db939be1f58291072939b60f28cc29cd719e437c4e698d760e62733c2830579399635e8139072d2d2630a8b489cc7070c730c04f02cd397e0c38146961315342628b089cbb02ac0e08ac89cb70f543ff40d98e4e1cc406c4e5990ee0f544044e5783160d6c0f182e1081939561b6835c8e7315342898578835f1ce40d74e538a2e2e62565c58903ea2b2a728cd3509c133ce2ef8cee99bf1a3c6794c21843e30825c5c139171527261bb80390239190e35089c88c7b162c66f431b8c7a12443214315862a019c18d4ccb8bca332a346c68d15fd389634884ee9c0f082c7034be98cfa2fa20c2c36b03092cfe1b58b3e972f179458846e98d2e1ba253dc00514f51d9e123876693ff0dbc5cb49ed93da27fa4e4c5151391386e1b58e24956b0eb455a4d438bb2350a6c1c3ab1b0533ae18f8cea914b0004452413f8d7a04fa5b4c30f16d117762ee85909c07181c7014e0d8d36383251fc6a1147d30362c08c0c97032e045224a498d42292261bc6a11c3523f661b88fc97371ad45cd4ba98b0e2ea206dc0ad01b536b635d8dac9c9f059c0b080571c9b04d40034e4b883a108c1e581ab0e4939260ee82409c8f0c0c1274e458176390e103833c9b1b36340784e41810a011271fc28b073138f604480409c7719cc1ca4e398886138a2f1c4a70bc6118a71bc4a708c538d64908394965314cc1d98b289c67125c25c4ddf8c621b525bfc18f0a4e156a09fc13f000a00042498b7f1bbe0e62718c6750b59381e30384471c0e37fc2da4e2f846a1a7c6854dd586263752716c3e906b52da61018b689c571a846a74e298a1211d428149ed8c0e27b268bc0b1000d2cfe59f8d1715e9342e3018d0a9c4f18b43674be3878e2f8a712c91504620c2c712800d04e13896033804312292cf657a8b3d00d5021e043804304e9388e11883fb06b52fa626f84e100322fa2710c62516e92cfe59f84329c3f178c6a14e1d8b1208bc2e64e1b898a03a428444a9895206ac2b64e19826a05920c5c35f03160d6a70bc9b90a1137c63d280c11be13856264867e9c2718940f68b749c23225419e4e0b889e382a707c19f0a6e15b2706c231080a0d6a705c9dd0186382633e84e49c0f00dc22384869c0b08d41af4de99bd21fdc1d287de9bd30ea41d587c89b9f189c4df4d4f8132373a549c2350b9a0d6c1af818b1a9d06161f4835d06b608c41168de9061a0c4c035876f030a2a4c14a4e03806e380610582789bff126425d4dfd8d4a2db26fdc90f000d37e631189be9bef2b4437f4df58c8a19926f9c0a31b7d37c600380af0f4937be35983969bdb20ac17e87d69bd720c417e87dc9bd322dc2184de788b212226f2c43105d622da6f1c3df17c1378647784e09bbf0b8414a4ddd8c462dd26edc7ed0fe21fcc3118b609bb32bd403580e706b9375e17e87749bab00f413c4dd3816a01640af4dd1835228ca6e7c18501dd37362e684750ba9372e05c851b09cd37262a586b70df1348e69180069b8f08ec1af4dc5808a04926e1c121001604926e0c003048136fe29c84d0997f32fc3df886b0bef17dc6774dbd873a107a043c271010e09d26ddc0a701421e025aac2db16a936e61df83b1106536de3528ab29b6b02841974db3876636c6181841c9b5f1a0c1ea86e093d705f44f54dad8d7a12526d5c2e105ca078a63ec6b70d3231f2526c4a1149936a60ff83389b4f0dcc4854da5898e02542984da38f9636860f387b09b3f07b42c94d9d843e09ba1b0c37706260c2c57a806b01c20d826cdc0dd120d366607286a10a1e23ca6cbc537077e028456a49f193e2365633786c482a305340a8856c99cb1a7c6724d938c4a1f3249ec36f1279364605e80069b1f0dbc07081249b1b049c0bf81229b17027c19a4d898e8a1c92166c2cd059216ea6c3c033000d361611a869f06de0d6a45bc1b3116d360e1de8a530fc9360610483389acb0fd434d8435086635944e54ce188b233826bfc68709d535f609985309af708942de4d798352108a6b4cd69065d03b62a684ff0a0219ec26280ed03161be2374c4590dd135de29985689aeb03142704d6f863a35bc20e4d738d1e174410f8b149ae302e42734d6f868e09241964d6d860235ae0d584229ad3027c2704b118c462c426b3c2e70df535960bf835c9ac70c0c6b0c5f103d6093a6afcc351abb079419a4d5b89ce13846acc44511c5355e005801704e9355625385e31345354e05880c3000d35460cf88bc9a9f1bac174840c9a9b27a43e64d4b81ca1404376835c9a93140c1af82e5031e10326a3c5d91a8b1a2c6a04d438d1a350632385b8982b30541294d3f841a001a69ec3b7083934ee34f823b06c534e636986790b5934de253856a9a6b141427f818d012603b2699c3b1083d34c605d80069a5f140455c818f167934b6390871d009534ae05f84e09a5312f426f4d27816e0cea692c5870cfd348e05e84e3001e048a690c445139d2fc60f58bf09a3f129c2fe86669a3b))) (q (q (ReplayFast.packedGroup 6 0x303c2844b85858218845c2498b9bb6262c5c2cb611071262e43587bf10ae201c3c280a5150123de1d98db3078e2d2c35186c48e9b1aec35c86568b370b7432b447f92fe0a1c74a8ea3107e0a1c74a897f10861d3416181e5047317b42cb408f9d22210c74687e912fe0a1c74a8ea30b363a4c745808f08fe162411c81e303ca0b0431085fb11ee29d441283e91242070c0b3809f124e2e8c40448f78b363a4c74a8e8b050e11fc2c4823903c607941e388f71b66209247bcb7907d2248440781c31315023e143859b0b1208e40f1847f1d263a54746897f1d460bb453b82b712360b6c0b18187072201ac0478b8502ce061c2c481e303ca001404f80b911ee2e6c24a84a3087a3a2474348f78702103c34f88f7171f12f433f4b8588fe0b6c74a891b02c6061c035808f050e166c11c8a7705da0f1c7498e911d1a00144198b850d3e2dec385816701720e0474b88f710de142c2bf4b859d220a1c23f8e951236166c74687f70b1208e40f181e5101a262e5128926847311fc1e3859b1d263a547458e911d1a25fc1438ea3043e075c11c823b057a0bb453b891b02c6061c035898b0fee358443a498b93163584417880907661a246b7498b8fe61f8c3f385f50d1210841a6825301f23a9c3bb447f8b363a4c74a8e8b1d223a344bf82871d462d2c5c783930cf61a8c35c847f03ae08e411d82bd058627ac53b862109322e0c385809f13162e143fc87e30fce2cc41ea8daf185e14fc2b18e9d8af620f25c2ce9d0d8a07ac1d9882e93171fdc43a8a81101911fe1438393026225fc5a586730b363a4c74a8e8b0b123a447468ea303c607944c587f710ea17d45c28a7708fe059c04f80b9124e0e041ad880c970b2ebc160498b9d1a1fa4746897f050e3a54751859b0b12078c0f28b8f169619cc33d83931d263adc5c2809f0172055c4c58eb29d6f0e4c098867314ee11fc0b3809f01723ace1c0835b1d3b0cd449389cb87661ff223fc6730cf6272c0ab85cd1742139423f860c9d2b25fc02d8e95171d3a4e1178aca9d1725fc1438ea31d223a343d787c5027625fc1438ea30f8217b45d14a75876626fa09dc2ed14ee1ed409d83b3137e1f1c35c8395078e10722cdce911d1a0a1c4bf8a7516962e3c1c986790d72016c50c81310b362c743d787c10f8e3a2c66587c49d1725fc53a8b8f00b60a1c1c98131163a166c5a5867914323a4415e81e51d55332e53b87b5076637e258ec9711599166e1438a7507262d2c33c897f171e286402d8e911d1a091c2cd809f0172055c4c58b1d199621cc3fa8e8b1061332e53a8b4b0cf225fc5c78a19107e3a3453a8b4b0cf225fc5c78a191d22016c14383930b36027c05c824702ae262c58e86b9199620d43fc8e8b876607ac19a4ccb9d1a29d45a5867912fe2e3c50c8e9100b60a1c1c9859b013e02e4123815713162c746ee862319952e8e16082bd0c422d3e0f28592963b2d2c339828710ea2d3c43c498b850e0e4c0988e8d14e6262c58e4b4f8fee07ac1238381124e20341ad8bf103ae2d3a2cdc05b0cf6059c5c184e5170a064c161843d05da29dc0f285fd0b362d5643a892510f1166e2cd87f312a620ba4c5c287072604c44bf8b8f00b62d2c339867b14e610dc16082bd131612740eb84df06c6142c6a74a759d223a34143897f1d2a3a8c5aa8a7502c6061c5d186e70cea1c2c1f48e8b02ce07947594ba39d2a3a4453a8e9312fe0a1c7518e8d1d3a0b0415e862103ca2e8c1f481671d67027c7598eb7101a37744044eb7924e1fcc6ee87f69d3b3a4c5aa897f050e3a547518e911d1a0bb448d82db14ee058c1c8818700d6023c387870b1732059c26d867f03b60b0c3108ead17453a4e74a8acd061e246c16d8e9302c52d5674a8eb514ea058c0c38e9d16aa2b3274ece8d1d2a3ad44bf82871d463a740f282bd05da29dc756c3c71d5a1ebc3e28e9f0f693ab61e387e903d63adc43a4e9d9d1a3a5475a8a7502c6061c4bf82871d463a744bf82871d2a3a8c7468621058229dc1e38ead0fe621d43e08eb79b6620ba756c97f050e3a5475185d90b2d3a7675a8ba314e63ab25d1c3c717460ffc74e8eb18f822dd43e14e9d9d3a3aa40b3809f1d623ace3fa892710153ac66d98b750fe53a7674e87c497473aac5d18eaf9d5e1fd46d988309d5f37f47594ead87d2248421d837d1d4f02e45614ba390ea2dd443c4a7592fe0a1c74a8ea31d1a246c5d182bd03ca29d40c983c71d5e0ffc75387af0f8a1ed43d883b315e53a9e7568eb1185e3a9a757c193078e3aba75ac6b30da13abe7558eb11d5e3ace41a8db30ff13ac661788329d5f3aac6fe8ead985e20c2755c7c10f8a37743e14ea990623a9e3f38b97105d3a7641983031d393a963e38dfd0f853a8e0fe840b05853a8618187ae9d3f0ecc20e4e9d8f8a203443a89f310f128660fe863714313a6e18187be9d331a944b94e979d2e10822f7c5fd0bde1f0274bc1a9083a25543bb4e95850e25fc02d8051092a24844c6858b1cd21aec0c389ab081e36ac17482bb0c3d2e8e143897f03ea2b345d1805b092a162c7348dab1d27061c0354e9192fe1acc747c74d0da53a360fd88c08bcb2db43fa45d98bb217c42f288728bb31f042ec87c29d170a1c6d582bd14ee103a744ce890f721f042f7859a9d133a242fec5f10bfa2132744c59b0fe60ecc19a459b8c46) (ReplayFast.packedGroup 6 0x3a260d58e85860a108a738c01b08a539a610f80cf06b138ae18682849bcb0f1c5a54d8b8772235a6c4c37314cd35ae0ae8009008933a631f86d299970c7c6744cbf86b638ac1ac4c0986da06fc218414f9b1208a20a6c14d029d2eae05b8acc9737015c05a8166972f1acc3694b8583ba08fa556c19f15592df629b83c115ad2de61b4833c96bb03741af4b1d83ce0cd2566c369067528de3508a36950300a438c872485f72fcc17d8d6a94ef2efc2ea49f3826a33e41a9809c92ff0bdc6bc471583561c52157c2af0731254e1018e708f1b0efc6db476f86422eaa361c0c5187103b634c80ec87db0d9c19c434d8dae103a09dc18b1c4601aa08ac0cb020e0fb474985891d2a0a1c08a81fb057a376c0458b8502cd0456065813b1d2632fc3d740cb92fe0a1c74a8ea308fe39a424883830ede0d0c5bd8b7d163a1764329834d022a0f1c5a586790d461b0c17680cb03f60ce419f82c31bb60da404f862100da1b1433182d50f1a23de32388408f1b20d43c683e7082e315a43dc7c718121f0a065c47f050e1dbc5bd8e951cd22df42488653022a1b0c1a683c7169619cc1c9897f1d462c7404780cb050e25fc74a8ea308fe1dbc5bd8b7d163a176436188f705da0d341e38b4b0d4621ea47bc7c70f82332c3d7487b83ca0b0c3108e8b0bba1b1433183b30c8e1fe2065c6bf1d560bb4754887b07660f1c06588f71b16059a47bc9eb05b22d72065c003000a032c47b819302cd23de754895310f71fcc6ee87f48d870a1c74a8e690ede2df41a683c716961a8c339849116f6194c08a8b1d08fe1afc047897f1d460af40f281d703f63aac1ad836305d621ec0b38899050e0b0431086c310522d8441646c3850e0af40fd82c10c421b0c4f9853311ee1fb24f9c287057a07ec160862111ee1fc243dc003000a0424065434d9d2a0a1c3b78b7d163a2dec734849108fe1afc047897f1d46194c08a887b03f60af416182ed0c42126438589f314ee21dc42f8a2f0842064c0b3834d013e2a1c4384a778d4a2db4439885b145e10845b08193069a21b243dc6bf10f63abc75549f3906237f441a487b9d4a21ec745411587d204523b7ce69092211fc4bf82871d2a3a8c4f98a7716f22b3416082bd0c4207940fd8653022a24840e18167013e1dbc74488088edf3ac43b789270fe51dbe5408b750fe904561438e9514ee0af40fd81d71cd20b0424c808f000600146f282eb0ede22dc0488167022a032a4f9c47f12fe0a1c74a8ea313e62e5c5cd891b1d0a2c7409881629d0b2e5c74a897f050e3a8c23f89f31736246c3da8b9b05da0f1c74281db02ce3a7c5c287ae97370a1c56682bd03b63a125cbc9f308fe0a1c74a8b4b07261ae40988b1d0f6a1ec43e383d51d4927ce12389f303f62e1419f49f388fe25fc1438e951d4627cc74585dd107e07ac3f18b970ff20f546fe4b9792fe0a1c74a8ea313e611fc745824706061afc35c8ead072927ce4bf82871d2a3a8c23f8b9705821884754830311ee27ca5cbc97f050e3a54751847f05da27cc5cd882f172e20c25cdc47f1d2a25fc1438ea305da2e6c4f9c7f30fea27cc3f14e8b83ca0af453b882f03d61f9a744cddd101539a64bf84951d2a0a1c7348131163a32fc3db4e87816e0d02742c7c10f863a140f28ddc9d0b0f1c14381e31b56090c5bd8ea490f717746d98dfd0ff1177643981eb0fe90d362bd857f0a7e1574562851110f617744294345869a19b41a24ddb857a078c16c8318997f11fc2f884729747134c41c45f18c4617c42c84b85867202dc1bf447392fe0a1c74a8ea3107d04ee08383ed08fe25fc1438e951d4611cc5c281e503d620bc1d9813b078e396435c8b4a970b0a1c4bf8e951d4611fc0838473170a2e6e1d985fb15e62c444044b8587da2092239ce930f6d04ee15e82ed0839041e749847f12fe0a1c74a8ea3020e11cc09d828712fe3a54751883f050e162411d81e316b707943a6c5fb0b2d11ce14385890476078c0fd87e8820f0a1c2c4823b03c607ec34f8b7b07da3a4c4bf8e951d460b04083847308b6183465989bd0e9a0ba469d835b01ca0e02239c107050e3a544bf858904763a4c751869f0c1a1742083c2870b1208ec0f181fb1d263a54160869f16f60fb408384590baa26f43a6867b05d2190c5ad4107820e0a1c2c4823b03c607ec34f8b7d011e3a54001897f000a132433f847307f60e440358165037a032a239c69f0476001469d835b021e03ba083c00312fe0a1c2c4823b03c607ec7498e9505821a7c5be8b7b011e3a8c002816302ce032c4c583fb072201ac4de8cb30baa2e141af80e5020e11cc22d4b85822a1834239c4730121262e34f823b1a7604241ad43ed811e3a541438003000a29dc15e81fb07da262c5ca80cb02cd262e4c582871d2a023c23f8a77057a07ec1f681e508261fa449382851005262e74a83ed1449203e1f6800312fe0a1c53b8e931d2a0af40fd808f1d462de423f800502ce027c0658b9513161a9443b87f90f8e2a04407498b87da023c0018005050e3a5453b82bd03f611fc0b380cb172a027c0f282c10c42104c4c58b61050a1fc24c5c7ed124e200a1f6c97f050e29dc7498e95057a07ec751808f0582188474283ed16f211fc0c981c7037e22dc2ad83eb16960e4c33d86730d462e146a7836313152e162748b850fe2215c3c28cbf014a)) (q (ReplayFast.packedGroup 6 0x121a787c86d1b2e1e9a427c5f51621177678c85dd0bf62c4441f45dd9e323c0434386850d02213c2ee886d10c21e8c2c084bd014238f4665881a8bbb1a1c34286811b2e1e843d384bd0b0238f45938ec90bb9213e34386850d02213c4368f0f10c13c8604f89df156d213e34386851e42219425e8bbb1d82213a790cf191e0203cc2c084830bbb1a1c3408b8f17762122241c5810d0e120c76489e30c022c641d483bd134a20642ee87d69e333c0478c8f211e471d3443a499d8c42267278ccf011e3203b2790cf0d01d93c7e31988f49e3b193c4914f1b93ca125278cc6870d0a1a04786887910ce3c3e2c08b8e9e1b1c0c3684eaf8b0a19fa5fac5810cfd2ebe22486370b6917761588b7a81db19b407687b51d5e1eec5fa80ed1d5e1eec05285dd1e021a1c3de86890f621ed43e286ad0e02261c1ff8baf0f653abe07685dd1e021a1c3de850b0f6a257c3e283b31ca712f477a4031892a01ac018800681db177478080ed1ca61b944144e538d0e20ac2a6868510621a0428588cb08b23c4c4134bf587662cb2586c51116192ebe1ce8ad881db1b940764b9190122dce61687ca916712f42858ef481db1a24342866d060617ec07683b31b66108c1978c9f02da03ec0a7c25305a2053a076c3030bba3c0407688b312be21d45fa885091671a0c4af88b292631c0436848b38d0e1a14336868110ba21e443384bd0a1616047888d6881db17ec75783030d0e1a142ee8f010d0603cc3408b9111661ab438089310a9a261c37a83c70c8a30bc07686670326216c2528e5281db1c0435689870a22153422c88cb01da10145b9879e92631c0435688630d9a24c45d748b38cda217443a8f0f11652e464af8f0d10b91776780866d0bba2e4442b882d014a3c6443783b3065d3c6642b80a50f7e3c6475f886a9e3319b45968dd18d5a0ebc61687d8972317747808b9110521ed40528dd11de32a1c4194dd1814a1ab46e88ebf105d3746052866d0662079c61687ce97231a242ee8f0101e60c941c0868103522e443dd87b1014a374455187b29ba3303c4b74b919ba206a42ee8ef10d12177478080f3064a0e0434183b3073a253c4e5885d104202944ba8b909ba306a434485dd1e0203cc19283810cda1a046e88f1b165a216478c81eb13893c6e1ce83af1e021ab434485dd01e60c941c086811e32029475f88090fb620745c8c3ff132e303c5c84f1990b2200c40b8d6387fe0d6c10f8d629ba306a477383af0d5a163c3728eaa8bbb1edc6e885dd1e2f20bc3a6c1eb0e9917766e885dd0cda3c5c437886b076622ca78bcf0101e60c941c0866d03523c5c77586890d020ecc1ce89cb10a2208401283ff06ba033c0804f179e021a0c7768f0f8d121a1c6dc83b3073a253c4e5887510ce208475f850d12ea023c1ff8cf9013e001c741c44509cd37462ee883d1e0237444124e3d8d7219fa241c4bd0886180428684590912120c7418e3c9ba31a140d48f0f1ba23c4c4274dd18d0606a478786870d0216046e884bd1e2212f4340867f18fa1ad456c809f1e2b277c2724f138bfe326a788c3b3073a20844ba867e9e1f1a1c77383b31e1b3b944334ec98cd618042c088c9134917762ee87b692830e743d945dd8bba3c347648685106225044364ec99e1a177478086ad0d0a1c5c4188ec910d93c362ee8f011e1a3c3c435882d109607ac74d8bcc9e1f3c042ee8f0d104a25060d489410bf633bc4264f0d8d0e1ab434085811e1a2e3c4304f0d8b021a1c35686811e1a2e3c4154f0d8b021a1c3568681171e3742764c1a90606108c1d78ea98da630b43108add0fa537460d4884912830c0c5e68423065637422eec6810bba1ed43df8687128206a43de84bd0a1a14140678f0c8bbb3c041928ea9097a14343428f0f1dca17747644f0f9e023aa428684bd1276033c7728f131e1e3c444354f13905e3c460f58ec89e1f06a4786c0fd1e17027c4bc4ea98d5a1a143438865105621840d48ea910c63c260f585f51e0f2a942c94ea98b1e18042c089a51d523c161d78a689e0710f424a4f018d06211277ec7c51dfa214277fc66b13dd35966b2892296e722645b94efd8bee21d277dc6e510ad3be618789aa9def079c17b8254926307ac49888749deb19b46b44af195e22c6c3d64bb5976a34da779c88b0a8d3bc63368eef165220e2777cb2d10b93bb63368eeb865a3ba60f5883e9dcf0c0c2114ee5897a3b02771c4bf09293b862c085ac9dbf21e41d98830806f00dc2208de69397272c4064abb8d722aea76ec7e1077a21f276dc7b110123aec4014ed99372140a76bc94f10660ef43e74ed58c6e1132018c031088212c42464ed381863b4622584e6889b084422685b49b7336e43d483b30f312abe557887c93eb27f44fa4a3b814a28ea007c20304e6003c00584e693db180c4f64ecf89be00642704ecd9226109c075835893db16044fe89ed010d3b2e55285908a5314a433f4ec98cda1384763c09f06613b161d489ee9d8710b4214835c9d8314344424ebf8cda07ac1984ebd89862e2a75dc1eb0cda3ae605283309d6f18946344041810a0102759c1c502cd3ac622380069d5f0ec446b4ead8886139a755c7d5185a2162754c8630c6a1f5a4f9c4c513e536f61e78dbc9d4f033c1af4ea585fa0e7c751c3c908393a7e0d48a6e9d2f029c5514e958d4228aa745c3af10fd) (q (ReplayFast.packedGroup 6 0x193c56c8c7d1e4105de4b384bd0d121a1478086830d020ec41d7839d0e921d7c0bb886f12c21f6440d86ad07fe25263698397166618e44bb475f90f21e9c3ee881f0d5a3a441ff8e3d185a2ccc2c641779e02259c50781a90d120ec41d7839d0e9212f434384cb01da1a0c0798681161a05dc04f832b0d021d7c387882110a225d41ff8bb48ebf2c442cb86ad0fb621343d2881d1a6e2adc1ff853f0da612745c58b8c8e9312f440687fb0f2a1f2c35686d30c7218c44a4849482ef06a411a80fd019e2d0440a8a4b1a6e05dc2a3875f0a7b1d2429e4b4187fe0d8a593c3ff17f203f2588c5f90bda2132586c5811e221ab433f4a0f835212f407686810a1a2c3422c8605141e13fc5d4809f0aa23c0c2734b0d873a0ebc1d884bd0d121a14340887910161e9c3ee881f1dca0ffc7488b330b1a38f2507c4bd0a1a303c49d49678d0e1a1478080ed01e61a0458c886510ce08d4356870712ce116c4248d0b0bf23b2c43149678d0e1a1443280ed0c0a2b6404f896710c628262f68eca92cf160422189a513ca23e2383c6ad073a20641ff8707072d25262a88b8a8e0f353c1b144db897a283a241c0c31cc503b63db80ed09063c0438284db0e0e0fd41fb86891632153445a85790a163b6a383c0ed09063c0438284db0e0e03cc3358685129228242a689870df61ae44b38b0d014a3b1440b4b0d81e603b424184db1e021a144a487051412153437d89870d723afc4b3c96710e5282634388631d7621524a4c7050d0237244ed854d130e1bec35a89490929276e343883a929319ec2a687050a16298458886511169177635a8f1c89b7120c07685dd0e0a136c35a86b712921bc41fc83f7092a01ac45a84b30af5252607684830bba1c14504854d0df6136c35b86b50d721a24342870701e61a045868949014a276c4b3c65112cd276e53f881e92932c34382854d0df6216c40184950ca225244ed4b0d8a16277c6944a098e0e1a1c2ee84db0d7220641d486b70d6a19ec076848301e619b45048855014a2c9c3d081c70e7d28264ef892394d6139226dc0ed0906177407984db0996248c1f783f712cf22d439f49238e0e03b424185dd09b6029459386870e0a19b434089870df21e842a781c7065e0ef421b8a730fad136e34484db07ea2c64586880289b71a1c34287050d02261c37c86f710ca248c42a854f0ca211244b385170ade2124504809f0142139426d87a09413282458c4967916a259a588c4ff0aea12bc22e4b0d8a161c144c383f7116a2dc226dc4db15cb01ac53ec05302cd259e2bf84b300d51776383848301da1a0c0798a4515ca19ec5c085dd10be029459387ab038e2d044b38853141300942ff86811412033c21b836305da29f24b3c6830d0e21a428889671619177633d86830d0e21a4522866d0a1617743d584e118ee1a0c34388690a1619ec5c081c709c2298404f8b1097031a0c3438869148a1afc209866d1702217c05285bf065e1eac1d48edd038e208c14283e9085632625c0c6830d0e21a4522866d0a1617743d584e1170231de04f83e9065e0ea441145dd8cda02842ee4b818d0e21a42858a450d023b9427088531d9e027c0588a0917022fe2586c6830d0e21a42bc8549161a12525a0c3e90e7d2c9e33685dc95cb120c3838ae501d92c36341866d161a2cb2588c6830d0e21a433685790a9212541978b0d8d7e0ea476e8b3310452b963418a450d7e104c3368ae510be02942df832f0f560ea476e81c710460a1418889aa95cb1a0c3438869145e16044cec681171d1c1e24180ed0d021c1c4ce87050d0a1a1c3448ae5101a21e443383f50a9a261c33d8b0d1df929862858a6095cb1ab4572499d81da120c38386830e9a21da383c6810d0a1a1c34487070e0a267435686b50d6e203443c8867092a0fd42a686fb0ca222d463b89498966126424b806b129203ac2e1836295cb1c1436849238e0a1a1c3428681163221941fa89231b922b924cec7050d121a1c4af880d1902219a383c68310fa1c1c63245dd877e0cba241c6e501da03cc78085dd0d5a1ae435a86b70906215c42e84951b2e1e7c40b83a90cd619b4500832d0e7e1b143ea81e5036618845398a1289073c042ee86b90d5a1a143368483155a26745888b271bce365c0508b409bcf1da41964b119e02177435684830d72208467587a8955b3c3c43c499d9e02177435a86b713be120c35c86ad133a2ab43d18ceb10352ab635c8b271d923b524cec68710de219c3d48aad003e009442886010a1a379a241c4831e02177435c866d133a2c444358f2910352c4635c867b16223b52794c1eb1e470ea41964b118d0e17ec5888863103a14341d48ef4933b120c78085dd0d5a3c8a241cf010bba1adc35a86b90d5a1a144ef848310f23c9c40f44839e02177435a86b713be1ae4356867b0cf226742418f271035120e07984831da93c9e33d8a7f1e4b027c2724ed5977620da4cec9df1042125427280c30162001c50c8a010fbd177678080ed0cda177442b899d0f3e365c050885d1d7e0cbc3818859077624243ea499d81da17ec76a885903d62c442c9899d10b93b56076868510b61a24401868710aa03cc76a8bbb108d3b562c083f50c0227dc22c8b0b047a08ec5d488b70e7e33e45c38b7b000e125476a8ad09e3311643008581098613140038495088e303424c85b1001a) (ReplayFast.packedGroup 6 0x32044308bbf060632ac433870f1d92212477a8db30cf62ffc68f4cab8bf60c0c34388611e021ab4655895503ce3aa2655c687088635c41a987a099032e041d983af10ce30b43eb4c55801e1a243bc8247064a0e043be8f010d0227146b1877a981f18bc2d94bbf801e1dfa48bc36d117e08f448b4bb586de08d41ac49cf889e273a1b0c23506c12d5e35b85510dfd2cfe35c8cf8964f113c10885b285830a6c1604aef81ca25624a1c20512852b7e287897a9533048409380e315bd29161e882f5083928be0de806a9387134c1958596930719ac64749818c6a16ca4afc6b713bd2556336832c81d71ae4075494b816a001a332c9830cc923f611d85d091672bac5814897845a252a41ac20b009e00720e9c06703a51c1e01681268ddf00ec03545478ab21bfa1a9c3b114a906161b78e0482ef00cc6e181231236005c13740fb883a315412640ed92aa1df2075cac31355003e34080ed02ee003c342868906a61c140758961101615341fa836b0df21bec35a80fa81d7003c0bb83530d1203b4341866d0d02151c38381850d121a04076800f06a605dc37785470d061c1c33680eb1b6a1e52383c7050a8e1c1c40683a9077a0efc3fd87cb0f2a0fbc18688968e0f1c1463243538d0622cc42f80ed001e29141b58681145e08d4716882302ee1c1c41a835291671a0c076800f148a0dac3408a2f046a38b441181770e0e2d5c41ac3a7167e1eaa383ca4506d61a0451782351c5a208c34388691492104c2af866b11fa3b3443e89f5075227bc43b40fb9c1a1952075c50b038e2dc2007c0eb02ee28bc342895f10f203ec439800f1dfd03ee075868502ee28bc4b0854d001e19b434080fb165a216a07dc50b097a232c760845c81d7003c33680eb01f61a240c2cb2d100503ee075800f02ee22cc58c40eb801e19b40758f01030a03ec596882881f703b411a81770cda1a04383854d13023bbc33688350bf20cbc54c846708c603ec32f8422906b19b459688468e0f1a1c383475f938617520c2c0eb001e03b411a81850d0e19ac433875f13de218a075c83501d52606288860508b22efc2e847078cda1c1a41ac95f02ed1c1e59688548b83193c2c385d481d71a0c007866d01d60d4e341868710d20616459817681d72cb442f400f801e03ac3428aee81d71a0c0078a2f12c205dc3408b810d0a20c476f839d0e02207c1ff8986801f003c0758689139503ae341800f148a2b640bb400f82ee03b434180f30d0220d45578b810e0e00dc1ff800e806f0c9401b8cab0766204201bcc0f1065003e6dc8ed7001e2fa42a683250dfe193c3288899006e32ac1d982851df2204201bced71b7220cc1ce8821169a26ac1cb8057005e0c3c09c81850121003e2a6850b119612f401b823511ba03a4075800f0dfe1014575835311320c3c5b48577000e02244c0400f8ca217040358899061e15dc0078089000e07d413947078d0e20ac1d98706906b05dc0768683106a2b663808c64955b2ed44bac3b1073a1e5a41ac6bf106a0ec41d7839d0f561f8441189751d2626ac0e2830f00a2058c09c8135000e080c5bb8a03030b12cc24a417781da1a0478081770d0a1a245938c8110b6202c0528ad906d6326443c8aad0752061440f4c998e061ab46b24c818d121a040768f01164e151c3ff4c7790ce0ea440c4b2990ba0ea440b4b2782ee2c9c77d4a5994b226aa593cb2716ae05dc41c4b278d121a140bb8f0101da1a0c3408b81164e216c418880b1dbe2ca41d883af073a1e9c3ee881f08fe0ffc5998cf9072e001c4d5813914b3080c1878a5909292e0619286790cf61ab435c8f1118ed2c9e34480ed1702272c11a8b2698ef20cc6558810981f0e744104b2782ee2fa4052868913963c043408ef1014a06a4594839d164e20825f4c829076621725c0c68902ee2fa40bb8f0117020ffc3728bf990520e7440b4b818d1205dc5c08be98dca200a5c0cf0101da05dc3728b80976b20441d387988e0f1a1c383882a970320a41d883af073a1e7c3ea881716f63a4c67c8397000e04e44d58203159e0c3c31c872a82ef05dc586c68510812586342868710c905de34481771e0225843ff4a0f916e059a4b3ccf9000d258607686810a8d21b63568f0c8ddf1a0458c8547846a0fd41b5835a82ef20943428177108113e635a8b8882ef1a243ff868101da3c044ed8235097a05dc1d9866b0a8e27bc27c886a8a8f1a04076803707661a0c0d486ef1622151c21146ef81da08d425e868109f3180c2c08d0b17ea173435a86b70dde2b644ef8363013e13e43b64037846a12f42868ccf08b2181427f85d1175215442c48007006e1252236c4e108da13923afc6811d92116c685417782ee2092383c6870d0a1a0458c886510ce08d438341778d0a3c04341896702ee1d7c43c886d0d5a06a44b08af908462c346f549618cda1434785832e8ebf12f43448f0101da1a043af880710de08d43568961109617e45fa8ecb10d5258625e89608ebf1a24780868301e61a040d4875f101a1ab450788010bf2108c53787cb161b30b42a3c547083d283e25e850d08b239423afc1a90ebe283c211841f16221a0c2a3c2cb03521a1c1828b0d02f21c9c3b08546961b34dc2b5884d0cbe1642507c0ed046a12f434089618a1a1164302893b0ba216245f4475f81da08d478080f30d02180c2c089f70b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x230e0de8918916b046c48c480f898a03a404e89b9186d1e1626280e91db202723a4c367046a16240fb8e568e731abc69246f18b1223f2367c6b3137a1b3a007c00f16191ba64838123017a19b64948006801f003c65e45f7826a02722eec36f06bd009e23389b7004d06162418800801f2efc34089db01ca061400745578c4a164227bcb69000d12c6072850f1a45003e00787b6890717e471b404f8bda18946cf40318c720b12007c48300623c040278689001e2c643bc8513039a2dc2241c0311e020fd40078687009e1c143408dc909060db40e6843489071c142ee83f5048e1e0c24a854d130e1bec35c8651116a298439f404f997a120c0188f010d020fd427b8f0100620fd4241836d009e1a1c340886709621ae435a86b71caa33941ad849501ba282c0e4823b000e17dc42a844b0aad17de343866d0b7e374c3d045578d0e3c0435c8f27103112c6343804f10ce2184258866b0aae323c42a45578d0e013c433866b096219b40188f0113de218c2c0886107ea120c3408ec908b60cbc04f8cd30fae0cb436381e50a6e1bc43d08739037e30240b0813314e512c6780803107ea120c02786870d0212c427bc0e51ca912c64338c77077e0ef43d087d7037e2e52241c04f0062091c7808689001e19b43bc878b090612c427b8b2f065913de00787850cd613dc0078f010d721dec35b86b513be3c9a258c00f1e0200c43448779009e1e2c24187850cd627bc3c384b109ef323c3c044b18b02003c343899d0f05120e1fa841307520efc1de877b0ee21dd435c821d101e2cfc4cb8131000e26ac45b8a73050a120c3c040ed86da3262027cf0110da00c6007803113b6013c289877e809f209441e8031009e03b45df89db0a1e2ea441c40ed81da013c77640ed93b600c407685150bf620f4226ce37106d03b678086ad009e003c33688bb185a1dd2027cf010d121a0c3408b81009e03b401b8ed71b72272c1ff8b4d135602d456140ed93b600c4027851501da1a2422688090bee2002226c9db0062013c076839d1e021a0407284b1089a07ac58d881d12de045c075444d81da013c4ed80e5006214542fe839d1e021a04181824f043e2d0440a8bd5103903b64ed8031009e14541d786810d063c045c085fb1ba20c0c754404f873a0ebc1d886810d061a247808b8113b600c4123800f064a0e043bc80ed0ee21dd43bd896f07fe2ccc5a5839701d213dc1ad80070272227424a85c30c7211343c38b2f18a900c678086890d0e1a0c3368681177e00c4027882b0ffa153458480e50e6a140433d84bd09861d242e488291186101c1ff8aeb028e155c37488330b7e0cbc2bb8799013e020c0af455795b200da027c6810d061a247808bbf009e00c44ed85570ffe1a0478089db0a9a039439a85010cf617241e38db08e93194420286fe8aaf272c07285568e73277c24a86370b651bc62c085c10c5e08ec2d9844f029f2394003404f80622efc78086810d5a1c04027854d0dea19440a746e98e02053e4618738809f2efc018804f0d0e1ba478087010d5a1a1c4aa81e712121f5a027cf010e021ab434083af073a013c2a686f50ca2230c2bc404f8e021a1c3408b190fae20646ef83ff0daa37245db403180623c5c3448749009e053c40389cb1305053e02786f100622efc1238f010d061a040728557029e2fe22abcb8117fd013e3a486f100622efc78086890d5a013c7848808809f3bb40728f010d02013c258c3b1048e25d43d28769168217d42ab404f873a0ebc0728f010d02013c2fe84b103d62f5440a8b410aaf087c72344b18d5a1afc3ed881d07fe11fc59f89fb000d013e1ce83af01ca3c043218ccf164217ec261855713861ab435f87db103a0ffc4cb847f00d6001c5c6804f088218e425884a28e9300c45df8f010d121d247768be9139636e401b8ed7017203aa3a4c6f100621d245b54bf9974e33bc4354b6b8cda0cbc04f832d12f207ac42c47498d7e1bc40188f010d120ec41d7839d16d61d244014b6b8d023c045df83b1075e03941818b6b0f4a25d46b0821f16812dae4bd885917f21f5475f809f01d51bc601886870dd31d3443140318cd61bc44ed86e9105a2dac0188c8f106500c64ed86e9105a3c045df86890ffa00c441386ad19012dae7808bbf0d121ff401888270d061a045c08c81106600dc6dc8ed716d603aa640c5ff094e1b4c5b9c6210c6a317433446e98de23c0434486830d021ba44038b731902260e4c1880c9903091c78086890cda1ab41968c2d1b452dce5c083af16e6272a374c9db177e1ba46404ba99306210a018c0e508b2190c667860113ee2c845d484c3047a08ec2ab8030990320f40a7c0e50d121a1433683030bf63b9c1978193033606ac04f811f003e053c6d846e9977e276c0728f010d061a045c086e917ff00dc6dc8ed707fe2d344fdc9ab120302d40168857837a047a374cf011ba21ba41d783030bf63aa2374c0e50c021ba436846f1977e3c0434486870d02215c41587fd0de220a242bc58f177e3c04341868117fe240442b8c810d12200c0728f010cda32ac4238303065e108c04f8193023e007c4fd4cab88b2190c30089f7175208ec78c4c8197020ebc7558be89203160478086830d02320472946f1897a273c2c080e50a0619fc37884e11a762402640c4bd170219fa5ffc68710aa1a0434186871e02) (ReplayFast.packedGroup 6 0x159e561806a835b1b742b48567184a01e40d648a3914620f2754c41d083e0c040d74ea78f3e1e3442e48a391461fa24aac53312a9228e42282f30a1e20e442288a31d23210c6e9c3b31989228e45188249ad706c40ae48a3907a21146b188a3107931b61d782f71bbe079c5348cb507b20954038c071035d05a6354831f073a36f46198169035e0f3c03b841c9147228c4224c459bce374a5d4c7ef0f4228e442a4b0d97521eca4f9c7ef10aa20643548b0c8c9b27cc3f642fb875e311406a87310e5e0bec62286e3083e19345b8c1ab0e4d2cae1fd835905be0e52451c8a305e52c4e09a8b1293e72dc43ea495587b21504633856901aa06ac3978bf291471a84451835f00920d74172824103be145422e8b6b165610340c785090cf6391a451c7b7022e012428a845d101e143c4aa89f3047a1acc3508de7078e0ff4636828711460e624f9c9550236045c024851508ba35ac4f98b2a9caf0f3c40949f38d42395c4f9836303be391a72bc67b1cad391e33f84c31d1d27ce350816713e6391c748840d030e0582748cdab0cfa395e2848e5393720582728c63518e9391e15d86d29ad71a8406586b31ad6379e1b181dd072935ae35989a70d420d441fd806b1bce18f40b081391ad6059a6f3c6b3042e076c33f84c302ce300c6b5c05309292556024850f12aa35ac11ecde71c1a0f3c3f2823d102d38360d18c4f083e381655687e49bcf1e4c11e879e9ad71a846b548a39372228c0a14d6b8d66374c1e3879b034634cc6b887ec98db35ac63687c9076a1e4a636cddf165f0ec43c84955822e012428a845d101e255408d811702ce31b4595c50f16562cbc3f6495588ba203c35086b3134e374c1fd8955000d377e1d782f7083925564aa806a9ba70d8c1ca82df0481374600981669b8f1a7c11a8ce301ba0da47084049907a01244224db587722aca024c2f3009203941b489a91ac9361e1dc8cc697d3107c0d18be90f3d35c629a84cc9ad7107420f82f703461e426b2cacd1a6302ac6984d6381ca0bca691c6df0dc61a942a088669a3f20ac2a08ccf846a1a7c565cea709d913de0678c668093012441e413b86de08d434f83b507421f243f2835f159613dc09d40498092211466782f299fb361c08e44f781ba13da667c36f046a1a7c4fc40498092209265ec11111c90126024883c995706540d0872499032bfc4334c778766210a024c049117a211262acaff0f7931161ec8cfe97ff2bfc41d4bbf883a0bdc34687d6917b1454179c68d107501261a18049177e0bcc3fc87f70f2612a629b83b915ad0bce6dc8bff0f8e214c3d5887d034622f429b8a55083e05e425482f3156a0f9a5ffc79b0f1a210a5fcca3917d333143d44bbf80922dac5df87f90fca26743c94bbf847a211441c850f155e068c6de8812955f1e845f78796933b0f3c627499b85ee295211eca390f35012611e899d009227ec4cd8bf90ff1266e42288390a1e1d3e3a78ad710260f3c6de856315891d3e4338bef104101263f4899d047a1edc1c183430092214c42f8aaf0bfe1d3c3f082f703ce29a420e824f033606ac45ac2d107cd1d3e05c899b011e001c02b8ac31c9e059408d839080930e0c45a8cb5107202e45df87d105ee079c2118193033606ac0b3804904fe018c3a74bbf8172266c0478ac3135619ec35d86bd09ca001c2258494916b1a7c5f4894f076602e44cd847f000e015c5618167022222d2597cb2f177e1f1a597cb2f1072143c5c087d717de1f325fcc7e50fda143c5eacbef0fdd2efe3dd87b30a1e2ea65f787bc933b2dac11e88390172260c4ce89b697032804409499d8d3e1ac4461899d141605824c1c11b136e02e40b386af0d62260c53189df093e114a5b8c3af0d66052465a82f703ce108c20e819b03560f1c1ca827b1a5a0aa25b5c70d1d692cbe3f08a0110452cae59587af188a1f92595cb2b102508f611e884496571aa41e78b0d9b7a2c8c3704a6193962c343db49cb873a204a11ec4cb0a3e039411e8117015202d436749a98d3e371a367c69f16560d7a11ec9cb023608f453084cb0a3e039436781151a760f1c4a78cc5083a31cc3e2494f929e1fdc1db87c88d9f276c34f84cb1352147c07286cf0d761af402cc059000d2c2610f824e8de31ebc1d987c48d9f1b3c5b187f68d9f3b5c5618908847b272c08d84cb0a3e0394367823d1a761bc44f9c0050d62397c0b046f18b12147c34f8b090cfe13cc30686f0847b1b3c4e5811b0996147c072869f13e6131439c809d026e04bc24a81670942016c02986d300d61a8c11e8363078e1b8458d841f1647158c2664b1b92ba1f941cf87c893e7272c08d89f2961b17f4775831f19de2072584c5810cfe130c73d49f3936e001c4c1c6b10d5e016624a805902cd1b3e35f89cb0236132c28f80e50d3e1acc4f98b090b1208ec23f89830cfe085c2798b230e1a1b3a584c6b3000e39844844a6193b627ee67e80370fed276e6628842805b00b400349cb8996147c072899c93870e743f4494192821eba4dbc70d0da1267634f88c306be0d7408e823d047626742068065030e35aa4cec3fd00d600b403e899d000d0e46098869f135601ac1c8823d06b5230e08888c29353037409a88e502c1267609a815c933703744cd49838476078c69d838f02c125560de8e60921326a447ec69f047a0fec1b148e58236)) (q (ReplayFast.packedGroup 6 0x11c43b4832f066a19bc0f387d104921e7c3d080bd015a25cc6f280068ed31acc126891d075e0ec42a087d10f3e02f4056800716960f1c76d44718d66027c35089f3066a079c3b481a3083e0f1c2384249866a17a452a82490b791da63598769145f30b43c849f3875e0ec43c8879f017a02b425e80070a060a1c4dc8398849b02e441c40cb819603945ff40cb81960934326cdb90f3611b66db884288af2b1420f81a30f51093606580490bd227cc08c8bff0d6616dc35087d1132e11c41e383fd15721174377811f0326107c1d8879f097a11b2065c11906d216dc32685b7009228fc5ff80cb0d4228bc126836308ae311251fc94f147e2ffa4f9c2f703ce3c144f98254947f1a843e880fb85ee079c78280fb13e7064c58f464d8d66269c1b4804913e61934065899700d606f408f8b13005927ce4bd82f290af1fdc4a78cc48233321408c456b8fbe253c58e411982322092280c833006e3312238c6b31889115e120867b0d7a01a42ad8502849b0ff41fd806b0dde215a08ccaff023220ea0afc9f3079e20620acc193037a3c146de87d710321acc4d5411986d21fa408c8d41147217a43c741199516093402485b7145e056401a8457007604646b186a10f0a03942b5815e849b056422b81191ac60ff40afc5b70d42039400f8dd3049a01a40248a2f007600d41b1821f0482077c0af84710b6220fc128c5db0b79057e2db8a2f01ca1a8451f8a410a02130c4dc815f04a22bc472387c503d621d22b5c6a106a2063c0c385030cfa130c00381e302be15ac1448a23178115ae5788e06849b01a41fe8363043e090423f8b6b0fbe1f1417b81e70499115e02485b7145e056401a81191ac61a843c280e50dde001c11b83631b5619f47298a9682b3358c02485b7145e1a843c280e506d2132c08f8193036206f40358159000e08dc1b18dab0cfa1614281853f0ab6123c22b848d094a15aa0acc6a100d6064c6de8ebf06c6087c16c82df02b21ecc2f485bc82b3064c0ac8eab15e23b7476fc9250f813b7678289250fb5056622385b5091a007424c81591d8b36b44a64ebf83260f1c48d82e107f6107c58d8eab80ae0af26b1c0490b6e28bc350878501ca07946b180351d56001c0eb836307fa07947034eab806a039435086ef000e08dc1b183fb1c0f27143d98dff8bd235026b1c5b7145e1a843c280e506d2047c0c981b1037a01ac0f28dbd0d42358c003823706c60f1c1fd841f163607f46e0c9251039358e350801b00261234252856b0a7e140c33e867b0986358c10b89ab028e05926b1cdff0b5509464e282510f66177c40e415f8b6216b421f840b00be057a128c9c504a21eca691c1e512492a2e2eb8d40945f0394350845d147e2ae4280806900ca06c45bf811f06c63704022404980922112206ce130fc1074e0c081d3081926d61d0839d0f2524763f783b10f412396019896d060e080c118826e8093012441e4835888e20d470346dd905615044da44f786de2b344878d30809301245ff86a11d7d0b96562884280931b741b7804905ca1f9c27b853f0a8220ac35080e50a1e1454494882908ba30dc00388e5123913de17284f7019e0394276882a89ef0b943f389b50a1e13dc41449b589d620aa27bc6dd06de1a8427b83c706b925b601980b5101e26d408e44f78092145422e86dd0dc21aa440884f7123b28e43cc44f786de1a844b68e9507fa01ac494880f11ca2a2a172c2e5145e358c17286dd0092117417984f712392f565ea854110752f5669186e1079e2f52691c6a917ab13b440c4a2f8a3620e248ec50f0fda1e7c0d183b1083e0f1c74a48c397aa1f92407c039037a047227bc36f0d4224a454688c285cb0b9402484f70fea374c43c44f785ca203c28a8a2f162e150427b891c962f1fbc6e98866945f255c51c8ec492af1e4c6e987a8923b1b7401f851506de28bc48e811d036206f458b8956923b0dbc546891d162f0f1c58b4a2f807e0dbc4b68d23151a04740d88a2e9a4724741e386471a45203e17284cb0dba0dbc024845d0a3e1a840728929101e14fc61b835d000e0f1c4728eab1d931e4c762c7f7077214d456b4eab9b722fa2472c0b51185203e36e836f0996147c35080e512520b94024845d11ca27ec755880f099a14cc29a8ec50f51239607286a11d2a3b7c1e3819311ca2b1476485689d5703941b7866d1dba0f3c41087971d561f9276fc0e50d420dbc4b68e9506be0ff403583c7045a00e4562811d0fee2a346dc8bf89dbb2b1447687a885cb22f41724b179db6306c58b495792ae0d6276dc6470dc50b9664286dd06de132c28f80e50d420d741af82e5045a012422e880f000e00cc08e818116d6103276cc7f514721e9a336c0a9016a1a843364ec5800e0dbc019811d032606f40d8806b04620d6467ec3c7083d307640f86a91839230e07286a106de0d7c461880f045a33f236ecec50dba0da476c8a6710bd3b6676288710dba0da45d587ab0a6a134404f833a97cb2f946714ec5907a2bfc41d86dd00923b1276ac563083d266e05580bb017e001c49f899b0fa93b3619d80ab017602fc003879f127e0ed43ea4ec98a6a1ea2762c6a106d20394671835d05ca09040eb83389d7f0da419d833902163afa760c7a1000e0ed449f87d69d7f338c0eb8d649d770d7c5f2835c9d570ecc6db48a385be392236ec8a31049) (ReplayFast.packedGroup 6 0x35ea024c02d06f2044c08b84610a3e11740e980490ffa1ed4112876f1022056419f864d03ca24944174049805a0de402485f70db917764018cc51019012601683790f6e17ac2ee80490ce60f1c3a78159072a0cfc0ec88d2809335ec20e82f700911d3e1ea83cf0ff5074e0e988248c9b235419f41d3805a193433b833f03ca074c76f85eb1af6249440441d3949e074c10981ff0bd635ec3e58007073e027409a87fa8c9b118422e85dd0c9a1b763e085e71971193601685f78bd635ec4048cb71249177619f821303fe122e00384c51c2e02720e9ca4f067e1eb410981ff073e001c3d98159898a17da024ca4f0f9500b6422802d009205641b7890b00660dbc6fd4177990a049a024c049005a0dbc0ac8177112a0ce20bbc0ab01ba048a0acc83d03a6056441987e702ee1e646dc8db682ef00b402486dd0d42122a0acc02d009205640bb864d1075094611a869f0bb905660e9815905e508f64288dd3108d0566016836f00921a8407289f302b2122c494845d007e094411e8ec90fd908f66dc8bf91d4d074e016836f009208f40e981771a3d074e01681d30db909464838d9083a720c41b780490d4227cc0ac848b08ba0dbc35080e500920d7c10f81d304a220ba377c60313fa24f2326c541005a0dbc667423d809200b411e8177046a1a7c1b7883b0a822b2a0bbc2350d3e0dbc0728a49176a24a40bb800689170dbc4f980a90ddd08f611e86a117fd122601f84430c0e122217dc8730c0e122444b8eb0847b2ffc016836f09160394326803f06be087c17d89290e9e094411e448b805a193401f836f00921b3c377836f007e1b3c41d854118ce033c494894b02450bee016804905f619343c2845f107e00fc1b78607112e122c2448447000e0374092808d12311e1601f836f009203944f9892903a61e943a787f3147221623a7c0e5097a241c25841d386de00fc07281251456074c48d874f1c06241c4aa474f8c0e0dbc01f80e5024a1acc74a8919123602347018279091a03342d180970cfd1936016836f009211740ac82f285f700b402482fb0c9a20fa377c36f01ca27cc494894a8c9b0dbc01f86cf0c0e225c003864d016a117c41a46cf81ba02a4091464d951a27ca17dc02d06de012422e815905f615ae57f886285f70bec238c63508db1c3436a42fb809200b41b7845d02b203cc38683431d6a230c41d8541183a20ec2a08bef0f9a0bec5ea44579d6a2c6a126ca85024905660728d2e805b20f40168824820f02e423840cb8a5a1322016c7b7019600b40248107015602dc05d80bf02b20da412687a7133a207a0acc36902b2093636780cf01ca236c37741598f4e216c0ac88ed0a822192083c0cb005a041c22b89fb08da276c126879a88af11b412480b9017a02b43d488410f26001c1d98ad713160f1c76a8456849311b412489570f3d092605a80a904921fb4003811510ad092641c809f1ba62a3423f856a820f041c5ff423d9db2216a083c0cb005a012427486a1047a02e405e80ad097a001c08382490b8f38343cd4249878e0f3c4c5881e820f239c2c487f5020e1e9a11ec0cb013e2e8a065c0cb0f6d06c610981ff11c6138a065cacd0195057e0ff80068197032c0af81491cae38320afc79b17fe032c024815f13f6276c4bc883882bf01244bd80cb047a03943508049136e19ec35885031372156c0d8816081970124065836902bd032e01680cb009211b457f824888db11b425487f688db0ec42364249820e1fbc6b889790fd9041e0d18a390762107c1e38841107220ec34f80e506c623cc25e85c711cd032e57f80cb0f3503ee5bf839681971fa40168b6b1076012435080e50f0a210447e824901f6032c6e989790faa041c561800700d6015c0d88166819723f406587de849323f44a780cb820e001c02b890100d604c46b5402d907a209451f802d01960124326809f017e02e43a78aaf14822a2c586824913352a2e40c8aa30fdd29061d08e048e9f1a8407284bd1a920d72326ca3f005a032c024864d12f20cec4fd874f0fd1193601684cb0c9928fe01680cb0b6e01245ff86a101ca12f41af835d1d76140c11b8e4907fa26e42ad86bd0731255635080e5097a0d7c00381df11cd057e4f98bfe805b057c01680cb12a9266e5f787e492ab32143dd895517563b344cd879e92ab25cc3f646ef8f423b0400381a3127e29a43eb415f809216dc06582f302b31a840728d2f1d760d7c1ae845d000a000c11b81d707fa01ac377833919f500b602480cb005a27cc0ac883913e60d0c0798acd0fde1fdc4aa8e9882b320e41928aff162d00b60658049005a056419d80490fca2fbc4f987ee82b30cec3f689f30d661fbc2a084ed11da033c3c9812103620562016c0cb005a0c9402489f315fe057a016c049019600b20acc12302422cac042806a805b27cc62a89f30d660c9435f85e915fe2ea40ac8121024e037400f802d1dee1f5a016c9ab08fe00b24f9c6a101ca1da60918121010a2462065c0cb104904665d086d2819704641b480cb0ed225cc3f687e501720f3c706879292e7027c48ecaa310251da6065811906d201243b487ed0fca2fbc4bc87ee8ed3032c08c8769006e012441c89790e9d1da608c864d809220e4238cba1136d032e1b480cb0fd104261da8a6881971edc08c83690092032c084824d0c9a16dc126809f0d66))) (q (q (ReplayFast.packedGroup 6 0x81c0fb8843198a0edc43c8564927b0dd442b490786ea374c3f149019202202c011490192021fa2482c31d0ce12406089831d136e23f635186708f0b240c3c287e691e71afc23f8181000d23b63f488db86ea349a461c3751b0121e641a800690630dd46784307860e399a405c3750f0b243c19d8e4511191cc64b487948de3068c1da841e88d30f542344023907a008c41246dd9a121b82349c9251061023e047867b097e130400383951da62b3a2fecb67108515861ca85610731171e24a8c030fb5008e01182f288af068c1dc841e820f125435d84568093006c00340238046041c02484bd1a561fa22b2c7df07461f32207c067081d041e0168565020e171c405410782260f5408385678ace1e6a083c049020e008a2b2c02d064a15942e387b10de21f142fbc6a507aa2b5c76a8dae8b8f1ffc42183d510b515960248023005a25ec3ff83250ac9159e0d18d328acb0f545b585c68ac3061c0a1450381762242245c0bb183d11a65b6866f0d25060635980a9026a33e41cc82830302058222bc1351c7e1252172c6b3072a0e5c14181310acd008e0118824847b20cc3528b610c4233142808ed7047a04544a5424b99ce0d1a124c1fb12a1008e41c8d710045074e698833e80471e6c01182f281f7019402f40238f6e20e41248113009203ec0e980f30bd602dc1ea82e50a7e008c2818840804717f441b854307aa13a41258347068a19bc36f80d70e62008c19f8e6d0e4d0b961ea82e483a717ac1ea88c303a611a4245853f0a05074e05b88c303a615844288457102915861ea85ff0496293c3c2448b90f2207c22bc3a31989074e1ea8ac519ea36ba07dc0f3022617ac12480b707aa01240e9845708c203ec234853f0916140e22c85031641122e2f5887307aa0cfc0f28303091511a61ea8daf13661b8c35483470692191440f821f019e1a7422c8a8f127503ee23083d501e617ac05b86b3106a0cfc234845901f6140e06786dc88d30794439848b05ee15943ee445787aa02dc22b869d08d221342fb88150ac2285c4d8853f0fa6033c4a38503098a234e0038739841a0cfa2fbc0b701e620d419f81e509160bdc3e98565928e34fa234c5fd08d21ce42b0cdaf0d52204a234c5fd016e1acc19f81e50da618842c9883e83a700b42f580b707aa074c5ef88c3103e285c2fb41d3816e0f5452788c303a60f542ff85650f0a092e26685630ac2108412584688f0b1dbc3e6833f05ee314a2b2c5ff07aa26cc1a385650999115e2f5884084930bcc22b82490f761ebc6e987c48493115c089802d00920de43f483d51ade337c01b80cf049204840c98c2e88af1edc08983d5009217ac22b88410d3a116436e80cf164224ec29f867d13661b8c57183468dbb1a741a28349043e19bc4d986df0a7e191453b40fb964224ec4dc80fa88af044c3c285eb005a115c5ef884088af1b741ea84570fd51b762ff86dc80df01bc69648c3816e193441ac0a91069012641e88bd009220f244bc6010b022512416c2f7076a1072024c04910491c5605388a08a8b066c38a4049809200b42a2879b105a0f5440683b90bb920b65f483b910851516024879b02260f5462783db96d6204a0aec4cd1071044e01687fe809300b407981490092143c05c88c3100e1efc416886107aa225c4378ac50d1a216c2a287d90fe20cec08d811302ba206c1d183db1d51057605c8cdd011e08340ae4897918620b43df8049029203cc44b8a650fe205a45b5881a918722f4024480b8f621ef43e28541101522f628782f2912f146c4c14865802a114a024c0491079216e1d98d6e809301243db423d822a20d4003821100ae0b0c162816702ca0a0c4f54049904a01240168e5a80930124693823c906b037c0ac480b8d4a36ba11ec825117a08f441c456588ce118c1258565084108f601687ff101617f42ff87eb08ae08f2405c80b1d221fa20c0c181081d202e41b86dd0f0b1fa45b58a608dbb1c342538b730da9115e6b7870d08ae18d436a4049809220f20aec15d000d1a3617b8d3c855f04e40b0407980f206ba024c8250f6e1a34024415d826a02740ae867b055d173e0b386d30942017a236c645043e173a024c02d1cb601220e9c815142e1f4a024c049005a0de40e98db108da20ea245c5f50842093c12a819b03560884540446d8ffe044c08d811701e6145441c833f03ca17f4192814908da122c14e81fb0dba150c39c8007098a056404e881502520c8435489b107b60e3406b890504f91ce6266856108c51b766d786e3158a1aa466183c30eaa30bc0cd8b70891708642c481d70fa20bdc2108b230d3a36bc37186a30c8a19fc27985d488db374419f41d3805a1ffc2368117149e0cfc10981ff177e044c08b841d05ee1f5466281d30fbd11b608b8a4f067e084c0ff846d0fae0e7c1db881916d6219a236c113022e074c003815908da0e8c1db87cc88db208475287de83a71a742c081d309e619fc39c86b1092a18cc23641d38d3a122a024caff005a0de4089811b022e01243e1883110ca216c405851507aa117438b81d310e61b74339833f03ca164c26686210a661b4c43c46dd899a14cc0b088791372142419f867b03ca3c1a0e9c1d3083a0bdc2fbca4f0fb9074e19f8a4f042607fc3ee8007073e056440f4049805a01240e98515100a1ef42f5c5e91af5074e40087b90e2e) (ReplayFast.packedGroup 6 0x204c3c283b110f21b041e3824707ae0f545f98745044e22a42f08712915316f4389487990f207ca448c5fb04a521e61d880a7066a1edc35981e703d621ce3e88c2d107d1b663bb83670db11e1672b81f3078e1dfc3f485038d660da456683951216140c19c46d98d7e224419c46c1860a190e0d084228b77067469941f383e6210a263c647078e1b642dd8e6909d907ce32183b3098e190c26581f301e620d20f9c3d503e61ffc1e386c10e271dfc6c288408e171e2443c87868db71dd474a87d68d83191c2f085b88c871fa456281f3190e082410087db0bda322a2ecc2010fa113c634f835a898f1a9436f8b6b0d890e46123839106de11cc3c987c9038227fc4e84473961a0ce21c8c7770ee21dd41b3820113b507ce42181f3072236cc3db43918f6e1b9418183d907ae0f541e783b30d4a0f6c2af85fb137e189c21188c500e201e40d7866700da191c36d8c710e8e1c4c3bf87ff10821e6c3e8881301aa11944d584f1106e19ec321883a83e7210c3db83910d4a176436b84130e160f6c2af830308e617ec0f98c2f0dc210740c9853f0d8221ca0f9cac50bf6163c18183d507ae0f6426381f306060084360866882032fec08044c7958a362c07984cb1dce064c269873f0f361f4404f8b1e88e71b5c209870b098e17c423987f2898f1a9418185fb07b630bc37081930a7e324c4394473958a362c1e785f1162d0e4635283910f5e1dcc2398d870f1e1b7c3708ac50a7e131c5d587b30f620e8c751865d137d11ce1ea87b106d2349c6c3878e87231a942ec86d708261c2c1ed855f06060e442c785fb118a2b143c286df0dc21074210864b0a7e0e8c0c98c2500e221cc12a81e511521ddc3f287c90f2611cc4e848a999420cfa3c2cac50d4a23142c7855f079e0f543c288a90eee1f943e4879308e607044e8ca8d163d22a645489fb0f951e161ec83d707aa1a9456288c50606108c03881f384a6095411487430e7a07ca1c8c3030d4a17642fd88c507221e1464487f28f0b0e8c3528ac5118a0c0c2fd86d708261c2c1ed87850dc2108429f819310e6188c58b487397b619a23c2c6d7191221cc3c38e590d3e0da419c81e50f090e4656286a50d8a274420e84230c4620241e781930fe621cc3c387a50fb60da440e80b7072117662ec88430d4a37fc3d78d8716da2b141e787ad0f66083c59549fb8ff61e545898cb0915322a41b487750ef61dc44cd8a4e8bb3210c2db85d913f60ee41d18ac519121fcc58bcb17103927ee6fc883e93f31a844fc48a987720edc4fd8acd1756242c19c80bb11521e425eac6bd114e001a503c635140e250a5e0c40b0b591636308858c977f33c43eb4a81832e2a025dac9650da12e2e31c86d4898f1e3c5958ba91516131c5c54ba98f1e1eb4595899d020e2a2a5d1c7cb162704545898b7f066e1af409c8161038a25325bfc7950f960454589820d066e001c083ce1900b6041a5b9c16f035d2dc60cb8c7a94c31ea40578a60963b045458e4b6b8cba1072595c99d067d2c5e3d287db022a37c458b4b1f822a393a58ecc41162d0086010802509592c5e19f820d000e04d470c816100b601444a686bd020d2c4e3ca8ccd19a20cfa073c0e7025e0272586c90b15152bc601c812695c70bf468e439195860e440b041db83b6001a565c33912162352562c3b71b9d23161dc88c49573239c19c833b012e2abe00b800689d713ac2f386db0b752a5e3e280070d6607641ca48918ef61e2c19d86b31bde005c1ca809511212a4e0f48e209127224c3c745df8bbe2eca547ca1b000d295e34f8a569517225445587ac950306943914a778ede308436f4999829211fc64b485783fe26621edc83d0dae104c265885707b61fa2530cc2b0f5128fe40683670f890f6e1ed8a2b83ca321a00ac01508a10f6e36b841307b527ee1dc8771076e335c19d899b0ee9276e4cd834087b70f6c5b1884287b70f6c41e49b986ce243c64b833a936f31043cd499d8f1e1eb44cdc1151881262e30e829492f3187467b447186ce0cea1edc471079e0f6a2ccc36719e111c64bc870d0352108436a82fd0c421f4423885989307017c73a45998b3220fa4bdc06703a925e6011877e92af375c20e495585a216ea4a8c5811525251631986d2927b007c13949078c620a2c15f49038d6622f44bb49018b0616b245ec6390da521e634f823511c1215e011883590721b943bf4785878e105465d45f78cf61af435d8f148bbb02ec10983408363110c0d889e28047008c42245bf817a2432011c0231079044e055833c805b180c2d84023904a00b401181130acf0dd405f834111e2243c44945018ffe12a618e85fc8227044c3f4423d8da21b5433d86b10d5e2e0c24a41ad900a387c4004113835a044c01682f312f60f542b341ad917a00b6011802d120206b4401882910ba12a43cf85f707660edc3f6893d0fa906b64808023005a14042df8833047a06b22dfcd7105e616fc74887e906ea21e22dfce9110ad14063fe880d0d4a14046da87948a0320346e987e3120e02dc1a082010f960edc2ee423d847a1f9c4818b7d0f9e08041a0809f09ad08f618e85be835b1e1441985330d4a1e64079850116c206b42a0882b106a08f4311882e927b0dd41008e8690f31fa41008341013e02dc54387a890af215c3d487910d4a0edc647485790ae24f405b834110ae)) (q (ReplayFast.packedGroup 6 0xf6c2af841f032601dc0d789b302d613b41978819013e144c5804291864e1e5a114c3db03e61dfc031807500b204ec745822906de17842f685f905221f6c3e987910fba147401f86cf0ddd08a63598d410452269c3e88115132e171c03542298d660dbc3c887550f4e3a4c4cb83fd00d61a7c11a8b69143e0d7a09dc77f00ea018c3f4836f048e2eac19c890b121e224a03ac13b00c61dfc1ed855f00b207cc2098229064a0fec556895d073a25040e085fb19de20746018e7f185a125403a805b02ce058c0548e5e87f710746d882f50f660c9e03b86a90dc108a609d80630efe0164114841d0fd22eac1938bac84530c0c7508bab0f1d04ee031877f03e60f6c359813b0bf617842f685f913f61e3c3e187c10f720ff41fd81c10d3e160428e806b1806251433f84b5092a149c2bb40638efe08a41b781f300c61e2402c8413083a0bb417e85e50bae17842fc84c708e60814503827912a200fc57c45e58bca029c48e45e585fa1d242cc87e50d521b7c2f286450cba1a7c11a88e10b221fca3a4c6d708261f343e48c1b0fba1d643a4888d1b8d08a63bf80630f120164114841c8f1305245d683270f1108a618182fd0f6608a474b8ea080ef107c20e807716e5260e5d1879492a31a7c4a848b38d3622ca43cc60510f11e26209878892df07f4728470b8d421c2a4abc4990da9254630189508b931a6c2e4494b848e39e24a4c68b0a0d1d2634f874892071a7c5fa44b1897a12c2462c6a11a951cfe123873e91530da419c43618d3e0d8243cc515151121961b4890a805b160401647a58a3634823c4c14914811d661ba8e448e271434670470b86da2bba36dc69b1c791b660e489c88c6b161450c45d3801e174a315c00f162917be34c8b568b831a6c5a0447f8d3625ba1c8c6970b810bee23085ee85cb127c43241dd85be2e1209dc06303e61acc02c86bf07b61dfc09d8e8b03ba0a4467782e50f1d0a4635986bf05220b9623f862a85231acc14841dd87b607cc02c80630efe04ec74587d082771afc0ee813b064e1e4c0e0847f13a104ee09d87c883bb0a743f4813b8d662eac1b48acd0672242c05d800703b236a42b0848f092633a2031c06305f60ec41da82e5048e077411485e102761fd2172c2e50bf608a43d742fb80c601640f9841305f60e4443f841d0bf217842eb86b305da11cc61684c786de175c4418abf162111ce176836f1bd62afc3e943918bae17842f687890f0e16044a1895685f70b942fd85e10bda17e43e187c10f720bec3d780a710fe1eb431a8d5e85f70da456542e58bf61dca031c0590efe0b94123806307620ed4114813b1a821fd2031c0590efe0b9420e82fd05f6029c197866f0dbe19740538335083e065420e82f5060a0bf412380630e8216440f842fb848e08a43f442e585ca0ec417d87e9064f0da449f8d6485f70ed43d68303029b053421042e5883a094e18187b684530da423941dd8eee16643ba405983e60f6c2af83c7079e0f541eb83d90e2601643bc87fb0f2a1acc0e08cf903a61ec440587e303ba1f2c1d782fd0452108c2fc8881110e06bc40089fd128a1604016806d1cfa111c4c141dd99f22d2c0ee4229875e0bf443c41d38bf61e543598cf90ef2157c0e987e318da1f2c5a5894b05c9074e73281c10d66074c05b86d31cfa059c5a48bbc80b3395c02c8713078e07cc1ed86d70d6608a42eb85e10bda094c1b78e9514ae117c57c87a70a3a00fc67c82fa84a71acc3b8870b0f0e33e44de89fd1a7108a61e383cf0452094c1d783910eaa1b641e3839106de295c36d87dd098e19c419384d28eab0dbc52b86b30f4e351c14843918d661dc43ba8cf91cca2d2c5998a59000d094e1e383d907ae0f6c2af825307221e6c27b86d98d6627fc315c9ab0b8f2a3456144f785fa1f421c8c55f0c55094e359877119f239944d382530eea265c5a58b33000e1254101863900d60c3c509425385fa108c03c86670cd2191432386250e1508a635983db0db20dbc27b8a570f261fd432385e1072239945718e7b0fe5016602c8e5683bb2e6c0034075882619e433986af0d62125402d816302ce282c05480b506c6051c003806503ae07746ed40598e260f1c0f983db0d6627ec1298059075e01d43c789490f5901d61ed83c713f601641d786b3045201b403a82911cca26ac1e14075882a1acc5558075118908a65f98745075e1acc1e38229052239943a883c38b8e25143ed4291945e1e92114c4150d660f5c1ea8d61154a2fc41144059882a0f1c359839507b21afc3ac85030f261ebc0e08e6519f2269c73d87f3078601b4035828d05222a3402c43c3882a0f641eb83d5079e2fcc39387450eaa0f0c54981e918d51d6635983970abe1dc43b98e650da618845a48669120612543ba86330f0e07a41278255147a01d43ac425387b607cc1e3871313f60f641eb83d504a622a24fdc6b30bf617b43c787c112ef0e5c4a28c0312ed094e35986bf0abe094c3c78397027218ac17e87ad0ea32ccc3a1c8bd092918ae359887884a70c0c2118c6d00f201c433386691556094c32382290e861d4431548a98e260f641eb83c703e60f6c2af88a90a063a843d784230bf61acc4edc079118b2a9433448a98d66157c3b983030bf621e6369862108461e1603c86688e271c4c72d41d38d660e545a581d30d660ac43694713879e) (q (ReplayFast.packedGroup 6 0x235e1cb813119f2235c3e548f7978e001a18ac49519a2288a023c1310fb21f5c3e586990a9a1bfc03583010c362b4465f849500060d9c2598053062a15dc0488511008d224e0108193033a1f443cd888d1cca0e54145849500b6230a096c021025a0b1e35c8844825b04b40d2819707060f1c01088930d0e22241f382c7004221140ce879b072e04c467c80f309d2353c0c987ff11af1a6c6f388d691e70304476c213067d235e003806b01823982461cc8502cd224e09681a9033a064c1e38021107a1e6c422883b1cca0e5c1ca81310d32153437f82e30c36125403584d300a62892446c6b90d761af43f087ab092a045402d8b1f02c6025461547db892a001c39dc05b178d0ab635c8e6519f21bdc1ca84c915a2078433f404b80960ab238ec69b14350c0630d8cf6825b108c17e8df3025907be29c84cc825b04b41658422825b04b4269415395162caa096c3c703de0f4c0bc802101e635dc0a9809f08263b9c3c7871d0f7e07140964153813e1cdc18081528e6f188c390c5ed0b210c065278599101107be180809f0706008420980f307ce0d0c0f7824707db0dfc19d41ef8e421cec04f83250fa2293c0f781ae8603027c1e38021082603cc03683ed0e3a0c04211471d8f1e1f1c3d686b9167e26ac5458c6287db027c09dc13b0fa1054e3ed83ed0f9504b63c787ad1cca2ccc626404d8e421c743938737009a04b40a948318746204a2e7c6bb0b9d1fd60b2816100b6014476247dd899603cc3d3c8350fd11c1e1dc87068acb15943c4c3b713291dbe46187c50f1e0edc05b8a4f0f59005624f80148eab27dc420474986ea242c4878749016e38423a4c89306711c1e1d887f68dc3008441c46dd86d228da367c20106fd192e78184de8c8719ec2608c45134e03ba2f2c67d0b120f6a2e7c6150731171e1908a7887db08241f645bf98de03fa276c2e509c9131e35e867e88e71af44ef446d833a1082235c68f14ed11a61db87ca87af0f5c270440f8186059a204c6a90dba26c21fdc8ab0fbd0f6e7678de087af3b3c68b4345876e24e2065c0d3019611b41a243c38886181c49585bf19b50e3605e8e82856b113c15a43278602190a15ac0bd09cd0abe25f89df09ce02f4003863509290a4633d86bb0d7a277c26f4253817a1c1a02cc5e70bb62132010c05901e6132c41a802084971a7c11a8362804300843f4423982e20362110c19d11ae31fc21141f390261aa461e40218042134c04f833f03a7079410481af847220fa010c0210f6d06061b38a5682d30d9c0b483390676243c0748aae82df37bc1b383390676243c00b8095000d05a61b3899e8277080419f40cb8d1e339c53c402180b203cc2098247004201d61bf8c8506750086341805900ea30bc0c980f309961cfc1a183db0abe17ec03a8c2f019616dc0108621172e018a010c059032e0c0c33486630c962dc40108c14825f06743cd40cb80b230bc0c980630d7e03cc2658767060617ec03186b30da6188447b866280eb0f3c40980750d3e16dc1eb83d9078e0f6c02c830300c617ec06586b30abe2a94010866881970d0c63c8c710e8a2dc204dc0a309a501de04d80ca80eb37fc42040638d0607ca02cc68300ea01641f0881280b30f6c02c807500ee157c09d80631396107420f830504a606ba031c05900ea05a41ed855f00c604ec0c0877f11da04ba03bc12f00b20f6c2af8063027601d43bf87fb0d520f843708077073a1f8c1ba8730825f01641ed855f00c604ec0b4807503021dfc0e086d7082610243d887b30d520c840e987ad0ede0f8437086df043e01dc3228941016e059c0b089471586015c0948007071a3334097827b02dd074e14e82fd083a0e7c58d877b11b61eca0c0c4130ee21e543cb878f0d523a94370879107c201dc418832680eb1dfc36b83db03e601640318169082608840e080750bae17842f685f903a60fec14886b30fba1f6c3e981810785074e0e086b308260a74745824b11b61fd43f987eb1cf606064a2803f055e39d454680b503f208bc02f808104e501d60f9822107b61dfc03a86d700b2018c09d86b30abe104c0e987d10302045415a43fb85221eb215ac00703822e6a0e9c2fd08422a940e9864b0cc5092e0e086bf0f5e02dc1258e5d02ce0cfc0098a96844304ec3cd41d384a61e1203ac6d707b607cc02c8063027605a420987950ef21ec40e080751d160a443e5416982760f6c2af805909960c0c0e9816908d217ec11084210326094c03c80710cd2095431081e50e7e0ad43f48c3f19de207c40e8c3508d62052193caad0f250ad63cd80b7067d05be15a82eb00d505a60e983030276018c1ed855f00b21e543bc87fb0bf61aa437083e102d210840b787e300e202dc65b825483a70c0c09d83db0abe01640f986b303a617ec110842104a6276a148c8f3016a2c7a129c16b184a19bc1a441d383e61acc09d806300b20f6c36b84130f2a1de40e085fb03a6092c3f18e8b19de2e42125c6b3016e1b4c0b3833f02c2004c15d8131081e173a114c0a707622282110c64b0442092a0b9c17302e226cc1a4413b82760ec40538063029b22843ff413b8efe04ec1148059029908a602c841d0efe04ee129880b0fd101d640587e280c708a409d89cb00b20f6c2af8063045204ec20e830505ea107c0c9877f00ea0dbc14883270d520c7c5af8aa2864f) (ReplayFast.packedGroup 6 0x34c07e809f0fb50e160258951003e0084343838509960f1c52f84e915b2065c4094387870e30f20cbcdef0262065a1c2c387070a19c20cbce65032d0f2e0108ad91079007e00f87e880df0e843cd401f92a201bc00f830597ce1e6a00fc021078e007c27e80f981361e8a037c021078e007c025895109fa105c20a806f073e0f2c1e683c9078e20ec07c869b02d214943db87d1025a321419f894703ca0c1400345258bc217ec2fc85ed0f861ee43e088970f590c1612780e9155103e60108a5f082603cc3e5880701f201d418284ab867e1b3c19d4305813e036407e40f98bae221c2fd88810b02250c3d8406f902601bc34d8021078e007c4a884fd14be132c73289a701f2065e182854681f30f1c025806f167e00844a88a5f003e13f420b841502d212ac07c82d5032e2a9433140f9878e008452f8169134e2cfc1ca8343082603cc0cb807507ce316404f833f03b21b4c0038b490562004c07c8294832f175c2f085fb0bda1f0c0cb87c111aa3b8227dca210da512ae52f8b3f0d360aac19f809f185603f40678de6855705a43df85fb167e0e540ec8007025a23cc3ec886b0c4a2eca037c06f0d3220ea037c06f102501d655284aa80df052401083c7003e012c4a884fd14be105420980f3072a2cfc037880700da091c1bf833906760764668406d878e37bc0988e65072a05243d88895067e027c668828d1cfa2a94035888100da31641f382d50cc501be4a883c70042297c6f78131009639941ca8417082a104c1e883d30a4a1bfc03a806f0ab101d620980f3048e01d2037c39504f62cfc0a486d30c4213ec19d8339013e0794545810300de0aaa27dc3951cca149407984fb06fd149630d8495117a2b440ec8c8689f70e547328b3f0dfe1b4c3108b49092a251445e8cf709f607860f080071856081c19f44fb91ce13ec2ea8883192113f652f89891271055634d8395072e05546a7807706c625e436d4477872a379c0f084fd0cfd11d61e4880c81f325ec0b3404b809625443f483ed00421a6c3438ad909de0f1c067835d06ce03e40d481599dce1eda07cc7bf02b23a6c07c43ed91161ffa182cdef072a399403b861b05c6239c0f0874305290b7630d82e30ca908e630d8494834b069474241df83be001470a4155825a2d32025c04b079225440aa87ef100a008456c886103523b9c21187bd05fa0d9c5df415592a2012c3f483c70042297c4c483c907960e0c0aa8181835220f20aac3c70302008452f8989003e3b9c0b48159047205543c742399dce008452f84cb01e6320c3698621032e29bc3d688bd185a18c424a87c10aa2130c2988b4f02ae0cfa0cbc5e10bda1f0c3e089450c5a160463e84948303008452f89890996201c0c0879502ab028c0d48a5501fa0c1411c8154830305244c4880703523b9c3d8869901e61b4c0cb8181092a15442f784c318fa14c409b88df112a1cd4284833f0a4a171423a847719a219540ef82dd04e506063188180832f18e40c0ca6f0f95013609680068097012c1e3801f11a61fdc3f789890fe206a43f28ee70f5e108c17682fd0f922d2c26980a30f262cfc00380570406254c5018639092a154475e404b9026007c1e3891d009601344338861035205bc2df404d8686247400f88d3078e008402681690302065c0d281a908321efc1f385fb05aa198c3108b968303007c469804d078e05a46f7812902b223dc773878f167e29bc0a941599dce1efa026c01f078e21bc0d483950d36104c3878ee70dee1f1430d82e303021952025c91d009621840d484131dce108c3de8ded0402321a025c91d003e234c1e3841301e625441ca804d033a06940d4841917d6201c59f83d115021c7c02581d9112a325c1f6404b84f60cfc4cc87d9154a012a026c951078e007c6f7841301e601341bf833b0672025400b8ee7152d01364a883c71bde04a448e815901460554051880707a20f4c21182fd060a01320acc3c701e637bc46f824708460bf4269809f067e080454581590f21254600f8842923b007c469891d127324c4433491d803e0f1c46989870e02210a47bc0a302ab14d40aa48d7967e2252469c6ad0d72208200fc6e5003d2236125838108fd21c60b68c56803f007c3f4417582ea05e4633484b8f5a24e43e0473b8042211200fc01f0d4e0e8c4f786c5107e189c64a87d08b7f3b9c3de44418d4e30f200fc01f10250b7e1468293092a2264572412d81821ce200fcb63003d011e04f80fc803f04b41db83b9078e008400f86b9111a21c43f087ab11320454141839302ae04d4469401f825a0edc1dc83c700420e5400f88710fc21eac5a5828b0506399467c8007092a226439d401f878e04b41dc8417082a16fc3cd8395072e0edc1dc8e6519f204c402387d9100e2d2c145828300d61a6c64b8007092a0144527820d06820d9c3df8ba718f2007c012801d0882212a023ccf91cca0e541db83b90d7e03cc0238b4b05160a0c16f89ab00a2226447b43158c8a227216fc8990629011e1ca83970f96011c2748d4f0b820b7c44c88d6808f1f2c7328395072e104c4a887d7008e1534171889c8b7f04b41dc879b078e16fc0798343072e055c67c891c92a3264c3eb86990a9a1bfc17188988b7f0f1c2df812c923b104c3edc33b067e22541bf45bf99f239941ca83b70fa22d2c14587da81f303d407c85fb0b7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c0958053025f04bc3ff415587a20bbc69e412f9632222441d406f91ae2302029c41301e604bc4a780530f9601bc1e383c9130e1ae43e6406f80de107a029c0f300a501be0c9806e80a7104c2a686990c4e1b14351806f00a6261c37a82e9113104be28584bd1aea014e285854d097a1cd4037857502fe014a095c01d107103d631789008137382c00340758792107a037c50b16b1014e04681d0803f20dc2f18840803b0084422801d003e03d4037809b0f2d007e00e80f5003e270c4094031915e0144035402f8aaa35f200fc02100a62b640c080f50062007400f8c2f005e04aa036c7cd0b321eca018c7dd003a00c420980f3032d00c607a87d1005f0e7c409401d80a603d4097869b07fe00bc00e803117d601b40f04031803a06a4017812f00420ffc0298a5f01ea104c0798e6500ea26243f883af0ea21f6200ec02f0042014c52f812f01ea0ffc1cb869b003e00740f08997166630bc036815507621e8c3c7842114760bb4067847f0b82092c12c8655113a062403589c1171a0154018415581361e4a036c701171637245c6401d805e04bc1ff869b0042014c52f801f082603cc7328c2f02aa265c03680cf003a029407e401d803a1eba0aac01f005e055c37287c880eb0ffc1cb8d4f00e900be010805314be04bc07a83ff0d36132c368870102aa06740d4841b17d608e401785fb05560cfc64b8aa508ee0c54331415580a6008452f812f003e132c0aa8c2f02ae026c0b4c78f0b321e420aac3ff0da21c040a48cf9005e05a4617815702a504be0aa812f02ea1f720f0c1e1165e1f220f0c3b5075e1e4a0bac0f3082605540ba8197990a12aa0bac01f02ae026c3c8415785fa1082051c0a309a105560aa81a9107a008456c805282ab1f7420980f302aa045462084aa82ab007c27b842080a7210c02986b902a9014e029884301ea0ee43cd405380a6210c0aac83101e904b620585b280a703d463b805281f30a84152859280a71fa402980f9025a045420980f302aa055c19d837f07fe259a0abc99b01f1055609681150402333400340f981ea055434c869b061e222c07c415581ea264c20980f302aa321419f833b06fe0d0c1ff8b7b03b22b4437f853f0352007c2108d7718e605d20aacc85067e225409a8cf9131a01fe0b2807f02c103e6234880c80a7014c58e814901ea132c20980f302aa1a0434c869b061e0dfc07c8bc306760ce40608a91000e14fc0ec8e3b0dce055a0aac4cb01e63214209833b06fe0ffc5bd89a71cca0b7c56886ff0a9a0552029c053053e03d40a4869b01f203d434c830f0d0222220abc69902ae10044c68899070d055e34b83950df60a4c146865480a72c740ab84cb00a6065c2008899190a097a0cbccf9072a399426481e10cfd014e2a68053032e22641a4898d1309065e200839505c61bfa029c54d1d7a0ab420086eb131a22640298495032e097e19f8161040e07dc7264197818202bc228800703ee243c149858b0c7a187c13285b10635014e259805302ce058c06080af071e001c0fb890f032e161413181e304be0242156c54d1d7a0e541cb86ff05c60c04098861b15a2226403584950caa000c2598053157615dc2798d0b032f0c6c22a84a282af065c14f814901ea132c07982ad08020ffc44c898d02ae148425a857b0a7e0c3c3b180f981f20edc406430f90ce0edc3eb4157931a100444c85791732152c37984b3010612540b3816302ae0304057838f1946001a0cbc9870802153444c898d0af6020c46141578c22173c03b867e805f1a6c1ff8196803b045467c83951cca0e5c003828305161254098805700d60c3c4a98499093a2ddc0ab802f0406007207ac02101ea21121c3c57b0af212d429043858d360d8c37f85c90b86121a164c58d0cfd03d616480f487031424714845c8593067416443498a222d121a3c4070ab10c1618e831f0ff50b2600f841e81eb0e1c0108ad901ea1f7214fc115025a001c0578ac9167e100444c4175947e25a43e240f582ea03d211cc9b90f7d05d63cd801f1b62007c43f812b8f6e0d9c5e18a8b067103d61f680f481f31f2c3ca8983047103d642180f50ffe0c84353801f0d120f741a3838b0712107436282c9053e04aa07ac0f50d72204a07ac01f102603e40ba862106921bb407a87a910ce107475e82fd06061f7c5d481150402298419f40f58dda007c07a8805060a1e521a4c401003e0d243d48867070222b443743818d3222642a686f51d7a183c24a84990af50d261c3801f0702188407ac01f0d12107c362866f069203d4269417581f20e140ba4387907a007c45643858f361bb400f841d05da0bf418187b710761f441008ebd14262b3c15f4381900a1e542a683059d7a21fc3e58b7f047304540968bc482eb1e6c00f841f035220f441d801f083a0bb434c854d0dea3af417e83030f6e1f441008a1304720afa07cc01f083e107417e8892803f008400f884480eb2dec23f83810b8208c434d89a71cca01b418086ff0dee1c042ac406d872a0a2c1cb8131111a11fc2e08c4504b2097c0358bb70e55007e372801e80970e041ae401f8fd2254400f83050042297c49880f8803f012c00f8687070a1a6c1c38813070a1a5c34d804b082e007c4a88021078e297c1e58175082a104c0798b3f09fa221c0368075048e0f9c1bf82d118a60ce227ec41301e6) (ReplayFast.packedGroup 6 0xdac1168cbe880f300c68343ed8172059a168c40b18e9095633e812c80e31074127825502da0b4403843dd83ee23021e8c43d1b950e8e1de81e707450f2e08a8d53163d0e8e31389f084eb00fc302827487231604513438f807e143c1b786a101ca1ba21c4c52b14b90e1e26280df0a090e1629b826286a3370c6e2434982721fd21a3c30506590d161e1860713ba244218dc0d30ba50c5600786870fdd085e10b81d70ebd0c3e2218d5d0b650bbe2f68d9e85c71ccc24a42df87be1022164c6a9194d0b060f3824e85771a9c338429f89e6116a146c4f508b5099635d847284c7189c12fc3c10d9108e634e8b8e84333564273420182da01c20f4c6630cd2192403c41db874a0cb20eac921169107460d183b50845065e70485b2830723342d9417f85260e520afc48f092618fa095c0b3067d03ee0d483b90a6e2b5c6bc82cb156a35442b6817900f61c9c1f387611de503a62728049067d023635986b1028d02166c6812280df203c0354031879232a2017c0c5067600c41b483670d36031435688c10da60134042802f0c62184430a867f16f612f4260808d055601bc00d821903ae0d8c203817f15d501be06288c1010a1ab43698369005e18c434d86110cfe18545bd808d098212f402686d10e0201bc55b408d82c2059c0cb801301f500be0178494810b1ab402686d10e021b4c1b480c51706127425084bd09822adc0b3806f811a0212017c69b0d5a013436887010da6230436180c5091e12fc4f2863f0306006c15d802f02cd013646080c5128a300c7718d0480630da41b3869b0d8603140188e77009a098c037858503fe04ac0af867b097a12fc0e881d503b61c5c30585ad0c4218540f1821f01d21b143538819102a05d440f41db88862a6c14f41d5818a1a6c0af84bf097a19ec1b386c313be16cc2d8860b15361c3c37b86f917da01a42ac41d18b0a1a6c4f1823b08b6078c1c885d505c60a5a0afc4e509f2257c33f412b806201bc0ff85851cee01341b3869b080a0d440f182970d6a2e2430a84bd10ae31d4221845b0722182a074c7c50f16326c428406f80621a6c062806f09ca138427c8443089e001c4ef8201026e23fc11c80e90a960742037c4c111e6001a026c3ff0d72230467c88f302bd00c61b483670d360314018806f009a0ffc35c88c1072a0e5c67c89a71cca076c32182df1a9e001c48480131d650136018804d1d1a2304106812b0a2e238c6ba412b80de0da434d80c511c613946ba82e504ca05940b38d4f038a0a342b9856f00d6359c1b1404d8fa21b0c1318367018a013443a87c50bea04ac3128594809b0d9c0ea881d009a1eca0eac6a70d8a18a441f404d8c5231a2018c0c5009a12f427284e10a1a0b940ed8031000a000c229848f02ca059c0be81468063013425e80c509ca00c400d833e8063013425e81db018a1394270850d05ca114c132849117060cfc1b483670d8603140b3821903aa019c045803083b7031427283ff0d72230436d8cf90036076a026c36906ce1a6c062804d09ca13842918445087a07a44608183043107a60628e8d1182097c132816102ce014444d869b0cfe07a409b88aa83d31a6c2ac84950c2e2bac37f404d8d8619ec26084bf1182013434d81e907fe0e544d381d90ab237da0f4c1e904c7159441987cf075620420f4c36906ce098c16081e90f661f14353884a83d30b243e881e90f0e25fc43541e98bea0bdc0f4841d049e0f1c10f8abd06c50b2643087d712fe1e0a160c66b0d0e218c43383450fad0a7e34d85b30c1e1c3c37b83470de909661b38e4282570d0c0f281e90255060e44d8bd2811b031454d840707fe1a6c361808d197a0754272817f832e01fa046c0c509cd0216062808d010a139a046c259018a2a6c34d86c302fe05f40c18363011a19ec37c870f11821b4c0b281d70576301a046c25f03ae2302042c69b197a0aac0628a9b0d86075404289e50ab10216033869b06c6096406280850482075c19f4085811a021469d83850cf60a7a156c8d513c50136746804c855705fc077426390661f3c4088263105d0a7e0628a9b09c6143412f428d880e10141ff8259018a0a7c14682e508a6123c248849d02ca051c002891b05820862146c40506d20314146429f880a0da4062801b051b226455b42638c52227a12fc0c514ca0da412f826284cb039c003425f8d36097c13288c104b229941b480c50d86139421e889b003607940c9869b0cfe00bc30e8b7b16aa0a3476f87c2851b0a7c1468693105d0a7e6e0881e851b0e8c77342658d5a0b24369425f94ca0da4062825f04c7148c270425f8d3623045328369018a1b0c12f84e5003610f444d802f892a00bc0ea8b6500fd097e35a8d2484b3031423842398d6e14c2100c48f0d6e114c2d1867e83a30cf41b48522832f130425f81468303075c1ad4023839622fc01141758d0e179c2de415786ca0d6a095ca3f067901be25e850b1ae9014e3ff806f02561a6425e80530aca253c1db83b90d72055a029c7d10256014c209870f0a16153434c8a6f0326189c36286a30aee129443f83c708321992029c84300a61ffa037c88b1075014e029806f129e1f4474f883c80df014c09587d103020f240ba806f0352206a0c0c3b710fd01be1e3817500de2faa0bac3b714dd055e3c8867f118207dc44a8135167e0e64200898a80a7)) (q (ReplayFast.packedGroup 6 0x246c48ec6b10d5e233633c88cd0b55246e35886af119a297c35986a30daa311c305891b13c23b9428d890d0f05246e40b87810f76191c664880306da2db466a83c7146e215248bca5f0d661a8c33d86d51236311c48b88170f763324401491b81e6297c35886af0d661a8c339867b0d7e1b546238917102e1eec641831f19d6280476183310f3e1f54505809f1892059248bcee509ca027c198831f103224362a08c128a5f297c35187ed0daa311c30586471dca33543f7452d8f5e30e419b868711a914a625a84848a4f149c29443198a5a14bc33f408b8b0a04546028903063212545268a5b0116058a18ccb4705120b6416180510631240e2978146811730140458902921300743bf4903850201aa2bec4b5039e15f2089c209022524060e68120855b145c15648ff8c0216044d244ff88b213fa47bc7090da113ae34584ea88131a3c20448a5882638aa41ec3b71d3d15d6247857482e71a3c0b9410d86ee04321e1c51b0785192e28b864a87db06fc1f64749848e1d223efc37711490e1e28a83868e1f07243ef42c98d1e0b222e2c36d0b8911561b584548e13145c50e402380ce008a1c6c51b0719157e2af87088a3f157c28f45238abe148a386c55f0e191c162af870e8977157c25d44b78abe12da2adc55f0ab515662af85588afb15f441e45778aee20f22bcc579107915fe2bf883c8397072c41e41cf839e20f20dac1b5107906e60dc883c837706ec41e45498a9220f20e6c1cd1079142e285883c8ae715cc41e45138a2620f2288c5111079147628e883c8ae315c441e44b5896a20f22a7c54f1079152e2a5883c8a9b153441e44af895e20f20e0c1c1107907160e2883c8a33146441e47018e0220f234ec7051079071e0e3883c8a2f145c41e45d18c5a2692235c6330d39112e33284590ba1023e08a808f07ad05ae1ef846a811b0234035808b02c503fe061867b1b5a112c27240d9820603fc0b580d891e7110c28d890c8e73031c39c48ed86e6122a470c53f0321043645f8231021a247a46bc66508b234d203fc07f129a0582469c0dd08fd233e1b3833c9187196471648b986ca0cf213ac22f04e922ae19082ba914b072457841b18a3606c2451c1c90d3d22761b4891f0db222fc57a8a950239226e6ca88ba8787110c1e1848903f2082c22f8007097a02b427144d98886336c26c84e49133160433f489787be2db2156c2ad016606c2449c373129513ce10684f2870f11641c3488d817623b22eec3690bb9222628789f2910f0ed453748838a1a19b2440c039024921ee57a8b02868b146c1a24879917e049243ac58910df196433f486b813e27921c7c38f08ba3662430c31f074e0cb242bc0cf1c49212e490839690830b5c4f548318c5a23d2160c2f905810a9e15382a10cc5207e1bb84271226206e0708358900f191c00782c880e30ebc21181e700e10cce1d38332900b034c4d847f5817e13da3f8cda7000d1f7e18986fc8ac3001414381150ac11f762a08a9083ab398c0ea47db8a6e1b2227fc50d09fd1f660508d0e8f970be433147c38bce35123dfc0a1077e22822dbc5b717b905be2db816e883316dc20c42dd8b6e0b72278c4f11081085e10b884087230e4442042398472210213ac27510810ab615688408f4716dc5f643818b6e0e0200fc5b7003d11ae23588408bcb179442040cb81962102125c24b10811e5670e88408ecf295c42047659c5e21020d8c1b1108100b601688408ddf1bbc42047618b6e3112389c71310811d7e4d4884086c30d8442047518b6e25823a1c8e110811cd648b88408e57240c420472790f22102128c25110811c7e2db88a28e2f16dc43d46f396422102376c9f510811bae4f688408dd33a4c42046e79b9a2102372cd0b10811b6e6b988408d9f2c2c42046b99a76210234fcce510811a7660688408d2f30d44204693996621022d7c5af10811a1e2db88a48d03278c420466d92762102119c233108108be1178840847708ec420445988b221022e1c5c31081194632888408c9f193c42045898b12210211ac235108119ae34b88408ccb1a7442046038c062102302c6051081196634f88408c03180442046558b6e22e2121c5b7048509062db82408ca716dc32a42458b6e09122eac5d5108117362e688408ba3174442045cb8b962102321c5b70ca518a62db88828c3b16dc32c45878b0e21022c0c5811081117e2db845e8c1316dc304445d8b6e1172305c5b70c15185e21b8435061a0df224dc49b097117be1078583181d025604a83888b9f02f476844c98d4e13222e4c3bd1b9d171601f80e50aaa247c45f45c186da10c41768a7301c2047454283588b7f1acc5ca8997117d168e1f483948b1b08144c0457b917e044448f44898a3612221a9c30306a515d609c8e808adf00fc1bb82788acb039433645558a2a2ba22a8c43b086a0c444904547860635e220ac3e9082a0872292c1a9075e29ba290c31f1e4514160988dee89fb0fa460444f98066380227bc4bd09eb143c27044f381760cfa26ec765092913261d58cd2896719d473544779b5223c446a846888e723c4455893f08d3233c1a044578d7e1d9a0b7c5030d6637bc1ca816f114632fa22ac43b086a0fcc4894451923e22fc08e4255897e137412a441b81f6115a20cc369000a03745f2835c882f0dbc06e880f1165103e02b840e882b) (ReplayFast.packedGroup 6 0x76a120c08d0fd1015604687e917962594120812901b2022c0f286b10d5e1acc3398055102e0c7c19683a5074e1f543cf8ec704d50156409831f10c22804198809f014a01543c887750d3e06fc53e405584d61dc434f806700aa0c44457426b8daa016c1784241811a1fa452f86b3001e07ca0edc1d7048104a6094896483071d9411a8a4908b504a6046828d011608140f280d90d6604a43f688170faa0c7c0ed412994be060c13586030c0e04a2135cbcb054a19e42d5843f035b120c3f5418397960a9452f808b041607e4003820503ca036435986a30ce619ec33c84d3013e029405381ad0b56127c21f849703060c7c135827b131e0cb213dc52f1c36283c3b84183813e060c518877a84d70f7c5b6816a835b08140f285d70c06181c13582c904f6304c403853f035a1de406f838084f71f343fd881504f62bca164c60304ba0d6c1e38b6c851b02343d7808b03ca03643dd86b30f660c7c164828c885717e43dc435195ea3952164c31f06622184196809f0f1e0e940df8a230f590a3675c8772811b023414642a5988e1b52146c08b04121eda046c08b041e1f44046808b03ca23546d38d150efd062e0e78af4811b02340458209064a297c35986a303161ecc3dc86010a5a225c3d8418b8116297c359820f03fe084c10481e50d0607cc2eb867306ca30e40c58601000e1f4c04982f916120d7a0c5c3650d0e001a046c08b041e07fc1048bcb03ca036435886af0d6619e435f85ab009212546d3843f0daa311c6418193085a0cec5e1809f011a1eec3ea87811a2a211a046c08d09ae1e3c5198770811b135c3ce408b811602343f441298f861faa046c08d01b2297c35686af0d6619e435f82c912ca18cc52685b30b5a10fc2eb86d5188e04a40c583a51c6e1f4a0c5c815094e062a13dc4a70c8e355415286668317175c23141298bae1a8c3398679058a0b0c1868a73062210bc21584270b3609ec506860b1906062c2ea830508b6038c1a8828d032204a42c68ca50c9738dc40a458d9c6e2002164c6b10d5e0b2424a452f8e1e0b5a164c0d90d660b24197831f09a6205a164c6790c66293404680d90d621acc339809f05920c7c18281830daa0bc60b2816714163b0a16bc67310f50b2652f868311f9060e40b80a70f2d023606c808b0d621abc359867903060b2424a87b50fce20a44088633149a0c7c50087cf011a0cbc04f80a70f32284c52d81651082059a046c6af0d662ab416282c3180a0b5c14d800501190b260c180d90116297c0d3c6b300421fb440b8c3f0f75060e0c18a5f0d621abc24a8633145a0e443e188268307036452f86b10d5e1acc0108495102e18cc60d839082171fb440b88071005022e19f89650c66036435986bf06721b540458a5306e610b4641408b94be0ce44b286330216022c35986a300421ed4408839106ce225c3fe410b92ca18cc04580d914be1acc40b87bb14a60e4460d8828811719e44b286330b6610fc06c808b0156027c3598457032632144238a330f01022e04f84d312ca19e431985b314be036400c800706721acc36a8893048e2934358881710520f3c50b87d5058a0bb4045841d07421e7a06cc6b10d5e19e44ef8d1103061abc35889df0d6619ec0f2858d09ca192c08587b30f5e0c7c06c87b512820cb2085c1a70b4e1b5435786b113be163433d84e50c96027c16482f101b2311c08580071aa602b43c98a350eed042e35786b113be163433d84e50c96060c17880d9034e169c36a84cb0a5e1acc3f28c4713c20794164846114be19cc33c896f03ae1f2417c8bcd0eee298c287810b08b61fbc3af85d50a821f8c32283df0dc5192e0ff88ee85e31abc35889df0cf61394412809f03ca1acc178833516362ab405889e885e31abc35889df0cf613942c68a5f0d661f9462587c912de001c6a980ad0f2630043bb42c98d5e1ac44ef891d0d5e1ac44ef86b30cf619e45e585b303ca1634164881505e2001c27280b301621fac430879c85e31acc5e582c9102a19e435786b113be16cc33d81ff12de1fac3e9831f074a248a164c6af0d62277c33c85b30b1a060c26586ad0cf6180432582f103fe0b222c6c67b002e1392178c6b10cf61abc325860113be060c26586ad000e139405982c98daa1c3406c852e834f1abc35889df1199060e35786b113be19e40c189308193052406441838d5e1ac44ef86790306180c35786b113be19e42c6820b03f2097413582090d5e1ac44ef8a5f0d6619cc33d84e5034e1f94003864701260d7c16487e2834f027c0f286b301b220944ae833481b3246c35786b113be19e468889390d5e1ac44ef867b09ca02c405c8911123a245c230809f13c21acc2d386d5188e148c27481e5124e0cc418f877b0f6627a40128bcd034e1f3417880d892731abc35889df0cf6139404f86b30cf225943cb8633063e28a42d949118d5e1ac44ef86b30cf2163448889650f221e5c31983a5063e27542d9493191f216aa488c6af0d62277c33d84e50cf2344405880c31221246e35988130d5e1ac44ef867b1e4a332a48bc6790d5e1ac44ef891b179616cc0f286b3122e218440a49179796245a48dc6b111f21abc35889df0cf6139404f86b30cf216cc00b8917102a1e7418f80b1000e25bc19783a50fa5245e30086070996246c35886af0cf2277c2d981e5122d246e35786b113be))) (q (q (ReplayFast.packedGroup 6 0x1204304420780262dda076c0ed06c2087c103822d87ea2112103c685045903b60088231117e0d52030c36f00c2245445f826901da081c00384ff01ba1fb4199809f01521e7c130847b06b1098600881e507d2098440b447b80220d5612b879c840f01840768915117e00441b0836f0416005c0098333096e0384072891300d609dc5bb83550eae15c4103851e81db09a448a88bf00220dbc076801706660384489859d04ed09a6008836f03ae256c489825d87e6206a076c499000d01861b0801106de175c13485070b8a181c22f820701da146c6cd8061090a129412e847b000e00440f2836103ea13ac1e383e90aba16fc31287e10d0a191c2c945bf90ee2f8440e455d96ea268c43b44eb83921e7223dcaf5153e2a3a228c36f08a109761b783f50d362a3a030c36f1b36146c30385c500220974134804908f610f40ec81f509d601841fa871c80c317141b0801103ca01840e488bf05ae2bd41758645072a249443b8863103a15463548cd480c30dbc34580b900c21c3c58244eb86c20dbc0e684eb1b1e02e42bf857700c21a742ae870f09262bd4035864305d503b61b080110a0e1714303820704ba215442c80ed0aa1167e2ae857681db00440f2836106de2dd46ee862510ba1f542df81f5102e001c07680dd10be2f8c1ac455186de0d8400885070c0e081c0e6810d01ba225400381f50aa1081e1038203071a154642c87ed1c261f52283c01104ba0d842a886ef0a0e167a377c36106de03741ac8991078e0fa442f8be1102d186634d83f506de186421c8559039915462a884990b3f001c008836103f218222a8c3610022141e105860889d7073428c812689330374056833288a3247c43c433386de1142130c31f0665096e008836f04b600e457a8358845b1784283410d807e1474092401180221154377810c80230d840088499046222fc2cf845f096e08b413084eb0aa221a22cfc36f01ca22042344551813e0dbc4c8869d0e06231406e8867000e2a1c05e885489d7004424c8231117e0984275855106de03842cf459d86aa10c22a8c36f1322154409244eb86c2126410f817484c309841b0885709d5098624c8231117e0dbc008812504c22c1a275c4eb0022126411888bf06de16740928d8f0b3f0d5448984308b3b0dbc01f803908d22122275c3610bce1a1424c821f0a0d12de45f836f0fbe2764090449986de207c137803915ea0434218401980723672008c57b06c20dbc008869d0a3a1464623801908622bd401c826f04f208b41aa85d7023a027c36f8a8d084e211c3e1885e884f36fc6a287aa862721a45f0881880330044623851d0af60d841b78913103e109c0708261023a321427540118af60dbc3d6801112260c4c40f80e108d208b4130811d1a26147a008c3610f5a15ec1b7843115ea0fd401c855f04de09e4116835506ae182408e80550022001c04b867f0b3a167c4d04011803200445bb84b7093226823d6c51b007e15ec1b787c912260c4c40f80e11166087c116811d18b60d8420985e10f5a157a3e4c51b007e0d842bd841306de10c42b7826f15ea0fd41aa85d7043e08b436c855f18b61eb64a487a19862217c5468a390f551e662f08d4489d728dc4c883590abe087c28c885f10ba211c42a86a509d62db236fc87d0f8621421b0c36f046a0d843cc86df04dd1e663cc86df80721a7a2c9c6df0b261aa46c9479d86de10c23ccc1e504a206ba044c4e71c6601940448127023e231c27b836d01e11e46435833489b3181c26c478f839606e403544fb89f612523bac4cb0dc2297a379c589045e112a2c6c44b0de6087c067858c8ee3146446347318a3a2cda377c30b117d1b8e28d88848d2f16042d644898fda1ddc3d787eb09121fca345c03f0a36049a1d3c4e90d122ffa0ddc36b188e11541d381bb122610ca343c36b046a230a33cc3bf1359166e485848b127e001a2c6c00f1541154601f88528a5f181c495452d8002001405983db09ca145c22944698d422bd457e8b3c85b323c4487889508d1091616c824489ff02ac06e889c81cf0374054880f01ce01aa089c3750225094612880dd0ddd135e2f385b8893f0714035449786e62b2a22bc22f000d0f3629f88eb0a990e9e57a81cf08a90e061d5889e8663083c34b42f1879a33fa164c48f092618ea152c3b914850a360dd81cf00d5022e32c808a84f708942f486850b7909ae2a88433039e248203fc6bd027201fa120c52b0ab5085625f8884834f199425e84fe825302fc4a3410b8e621f8a046c5e50471022e06e8ce280ab01544128a5f011a0364045810b025200843f64129841200843dd410b8216022c10780d914be1acc010881718961f52085ca5f048e03640d3408d94be022c0f280d90d662714010881680ab1ac4357849500aa04a406c808d1796022c0f28a5f0d660a94120827b021608546dd8771014a1e7a10ac331063e205c26b87968217079435886b30ce61b5422b8193021608540678ec3060a0cc210ac0fd0ef60c7c198410b8daa10a42168247013e042c761818104d6282c10a801302c9042e08580a50ef633243bc427b94be015434586b303e601540948247011619cc13d80e504822f2c1528a5f00aa04a404581e50d621acc33982c90a820a32164c819063e280443083310fae1e8404f826a851b297c3518c1284f70db41af8e5507e2) (ReplayFast.packedGroup 6 0x1c39981330aea12fc2d485a50d961f4429181d502ce017c033808100fa07d43508eae83eb0c94436841108620df413985e3045d07566018461047a04740af89df0e66148c20384bf0b52169443686cb038610b4217804304f207d431086a10cca179c1ac415f98063c6a08ec49d09422e0c27383ed05a50026230823d02be21b431f835509ca139c33b84bd09820a7c29183ed037e0584004800700be0194040807d028e13f40bf84250ed500260df81610c22183c0af862100060754004814714160474034836d06ee08fc2ea85e70fa20d662538bb10f661ec440387c686ab118411e86cb05ca114c0b38165000206cc45b8e6f028d0bee17d846283db354c05c882510da0b5c3e881ed06aa0d7c36986210bf20d621afc6b306c10d66253809f08c219a433082f90c8a0d643ff835f1aaa162411d86590baa116c25e823911ce0d8602a881c86bf1f1c52f841510450d6649382a111410d5604f831283db07b451e416b8d5205aa16bc2d710490cce06284e5098222544604313874a22c2175c6d10da60314175863f092a12fc682833e85d7127425084e70ae6059a16bcc47038e072c75a867b0d5e1ac424a86d512ae2e0c2508e9d01620e240b142d3897a148a0bfc6bb02fd06661f5839681a306641f280d081e3130425e80f0828712f446b87330285085662388f68313111406384e282f714ac0c48558828719940a14173897a142c27041518a2e0852014c029112101ee0d18421083e26ec03d81510205034606881730a8605ea155c0bf09cd0a6633d870900aa13b213bc61b0ba909a608e80cf0ba509060c48240809303141ee837115622f0c024426189ca2e0c738833e832f1a9c464819684b71c0478f422791be237210cc5ff1885081e02a8898813b08d4302809c828712f4286814283eb13942d0867e83c30fb405c8c090102101c02f41cb988e1b420cbc52114fe079404f8196831f1c0447a41878a1634a20bbc5b90b7a0b4c11340ef81de353c0348aa682d3145c10c83da8297181437941458b0a14ba0a1c4590cda232c0c6855a821b146448040ed891a143422f40e78cee130425e82ab06b902ee65f892c8157142c046409d86d60fcc57a8913158d01be2c3861e80db1c0436840338a321dc402484e680470da43b4401186de20ec08685150022117411a89f8802320ec086850f006602741b78a49046201b4055809f01ca1a840a285090a7e0f1c03780230176052c00889b3065d02ee019883b013a0dbc524823100da02ac076810d0a1e01bc36b8011107205a43c9403390760394350836f1252001c41d80e5021a143c073806f00460dbc019817712da050c0c981a3023a1e7c04f80bb00421e4c3d5847f065e0c7c3cb417790760434287809d00de10143708844828701bc41d8143013905a6073853500de20ec01080e50d42051428483cd1089051641d810d0a1e1314350836f01ca24a4003875913f208c44b6803301ce02741e3806f0046107c0c981a3023a1e7c3c9809f00422114551847f0f2d043641d810d013a064c0378143804633f2086c09d107603941b78125007e00e44fc8231046a050c03540e7813a20ec35080e506de144c4fc8231046a039c48c806b021a050e0c7845d1671039e01c81cb0249027674a883a80df0034412406d86de27cc28980e5098a039c04e8c37030e14ac120847f0289008e405806d0d420394006836f0fce003c03788111d2a11fc711835f07fa08d4035838f0072008c4148c85023901be036836f0d420394494800d07060e9455681770f9d01b61b786a101ca24a4036838307420e7c03789b502ee2c6a037c24711b605a2036c0e506de091c037814314ce1b84422847f00d9050e1b786a101ca24a40a187e5163625d40bbc0ed11ca001a0a1c36f0d42039423f835f046a0e3c0a183b102971b843fc41438d420dbc072835f046a0e3c74a83fd1c4601ac01c847f1252050c0078023023a052c3cf80210f55052e1b7856482871e4c546880e80df0dbc35080e512520a741da874916360784711892f151a01ba02ccdbd00b2052c5514061947220e2008c061002103b61b789f9098a08c4073406186de00e442288d312e603741b7869b06ba0f1c4698417023a25d44eb40598d520f3c628401191662112006c3610022018401f800d03f201641b0806104b6033c0728011001a07e4103400d8022018412d80dd001a001a030c01106de03b403080e50d4229241998929155d018600881f508a203741308aaf04c207d422880dd00222b6c0fa87df05ae0dbc09381bf032612dc008845101ba0984024806102ee0d8422f80ed04ba244c13b8609090a129425d848f0922001c0a1820304d21864381856d0a6a14cc3d4426987e2190c175884b0531098600881f903ea114406780ed06de097448982770bae0d84103c68503ca13bc2cb886282ef07d4030836f039a05da0fac0ed06de097448982770bae01841b0801103ea081c06e8b5d06662644339809f0152098428e86090b4e09a421386de84d3311c366426181da0dbc0fa820701ba0d641f483c70666264427f857b00c2132c1b0841308aa0c4c2af89c70f4107d600881f703f207d42bd80ed06de0974489827706c2182428e8431078e0fd41f485bf0626271c20687f8840f15ec076836f04ba244c13b83610022001c582820b040e)) (q (ReplayFast.packedGroup 6 0x1f42255ce8f0fa10d861b087d080a70a74029449f89561f42183c3070fa103d607a87d086030a741804221853a0882157c2af0fa112665e087d0892322f43e8448f920e1f42246c5990fa111fe14e8b1a88f70a744a7446d853a3b5a228cbaf0fa103ae07587d0822b04543e8444f949e1f42205c40b0fa111165a587d0885f18d43e8413f853a04fa216c29d19ed10a64f487d0884f32c43e84417853a317220acbb90fa110465c987d0881b29cc3e84407972a1f42142c2850fa1101614e8ad087fb2ccc3e843f595861f421f9c9970fa10fc64a387d080a301443e842b385661f42140c2810fa10ae615c87d086130c243e8428b85161f42144c2890fa10fb614e8640856f0adc3e843eb8c621f421eec62f0fa10ac615887d080af015c3e84287850e1f42186c30d0fa1017e14e805e862f0a7418b4295853a0a52161c2c30fa1016e02d87d087b718dc3e843d18c721f4215fc2bf0fa10b1616287d08407080c3e841fb83f61f42106c20d0fa1084610887d086230c443e843cd86e20cea124c2490fa10e962898578871f0ba432943618b162d1a147c8a50fa108ae2c5822b051e078a1acc37700d206dc54c428385061f4215ec2bd0fa10d5e04f80b91b722282047c08f0fa10d5605f894700660cfa199c373091604a43f843318b361f42049c1250126049a096c12d092e1fb2096c44302a204b218ac67d0f4a23ca168c2d10fa10bee1b980bf11d10bbe43388511dca2172175ce8905e2392c17a872485bf2bd4219409d813a1d9a16bc2fd14de3a2c0c983c71d3a1bec2528df4841f083c3e842d58426180450242d38a2e221215dc93f0fa10a9e2f787d0854730b43e84145897a1304471845b13fa0512102c607040a15ba150c0bf018a1e1c236879a853f0cc43e841fd83fa1f4214bc589000d09fe391874b1a5a09fa13cc00f057509de10287d084e7189c33142418bf22b7211fc4af092908d65fe87d08307060c11a86ea847b23e4366421b9aa61e4a10bc4010729050e25e814283eb0dac00683e90d66168c10e8cbf03ea30b46018cf683eb00341b583e90d66087465f821f19321a1c3148949108907b62f98423054624920eac50b1195042e3bc810b06ea1f8a085c10b0f6106d616a895482bf05dc013871b0e8d051e72b88448287142c16f413380aa30b2091c1b5093d01360908e410245010e33e8677097a130425f88d50b5a16cc4ef8443089e001c22d860b047609dc5a9402f801220dc0178bb510721f4402182150e121b4c026882f026603140b483dd1d6e1ed2099c5ed0c42367c3f3404d8e12054473d4043904a010c01788390fa201340a18133026e1b4c3108a9d062a21b40a382ef0ad621da0a3c31518622bfc3f741378cf61abc3588f0309c904ce3e881430ffe25943e880b10186027c36986210c7e18443078615000e168c09b8c310fca1aa409984bd15a504ce3e881330cb208ec10b81e2826f027c09b414398061ffc0a180550cb23b8c44c41438886057c3ff809f1dca300c0f68495170e204a073c1f90289013641c886d008600bc3e8804d00aa110c0af86d30fd2027c06180b10c420c74197892703ca079c15086810bc21c5c0a28006809b1f4441c804310da013407381430fd2013c43141438686143454e8adf0286027c31486470aae1fcc45082a7124d039e1a187f910d221dc709850d153a12f456f88d6809b21b43e883a70fd2013c43b404390721f44062804d153a039c4368043028e07541d381e190c63adc3de41d590ee3adc3e34165874e1e0a0a3c6c30ffd039e41c804d005e259441786d30c4217b42ca81e5118100be41c87d109b60f4421e80e71056051c0b2802f0ffa0e9c0ea8c3106660dfc53241658fa2124438482eb0da625140b287e6805f00bc0ea87e6805f00bc38641d58e1a1ab4369894502cb1884177882e828f3ad436886d5102219ec5c1809f018a0c4c3f340e787a2136c10a886d087a1f440ea814701ce027c06280c30162001c0f688130d6607844a2816483db0c4c3f78c310c8e15420f0c86d0fa21acc3698415128a18840f087f30bbe1eba0f0c7d11c2621dc3e082f91815039e4368491091e139433d84fb128a10b42148a6501ce05963f48e1310ee218c1d38808828f1f440ea821510da10f41e884db0922123c23581e109ce139433e86770cf6130427d86d3036610a42508165028e26f41ca8cf70dcd078604f80c5018602c418a80070fd221b418981e10d661b4c31082ef0f0e21dc43187dd0ffe196410e83e91a9e379a0f0c04f103907563688eb517921b5433d86211706027c06287e9026f0c4c177881c826704cc48687ee82670c4c709881c8013002441c411d8d5e389a07bc7e3074e1fba024c46701ee13ba004c82500120b5c02487e9009b01540264049823a1fa4021c04906650026412886d05ae118419281ed047a0024369867b0ce61acc02a86b117421394172816702ca0fb40d988b7038610b421782411416148c48185090002001422e804304360474119826e823b129c17d400988c208f443686cb023a002460184071d02057c4ef85a9097e15d409b800702662b7c1f6805f00ce0a5c0ea8305174a1b640f0881910460e9c3fd41e18fa20e943e8832d1176368c3de83a70f8d07560f08eaf06ae2d4a099c461047a047400484071d02300c0af89df026e) (q (ReplayFast.packedGroup 6 0x210a06bc01d1072036406b40a181720694024804b0b1e007441c81a91af222b42a382f501422a8c450810310e21ffc3db884306be00ac2f18144814302e445683c71af20bd40d485470a4a0694024804b003a20e4209809f01420a8c09987050f8a09dc07f84d910a234dc0bc853d0e4503fe2b48a4b0a7e2144259852e80ff152c422406f8c423652025c04b009e20fa025c83f0096085c0bb404b80961e6c00e8839017220fc39b82a300fe0c7c0bb80d701f61ac424a83d100b601bc53581670ae6046203fc04b0f36007441c883f0e6e0a8c05c82a9104204546a9807f000e015c20780ff02460fcc183880d161e1f12154c07310250a8e4228413035236f442180730e1a3462025c04b107d085e35680d68097067405c804b084501ce35980d68097067405080f301720c9420985bb065e0f1c165831f063a0cd4081887101fa07ac03980cf00560f9c3ff87c3009505de39b884281af1b4c310872110e502e61d783b10f3631dc05c80d513961acc5cb80d70922111a06bc1151aa60d2206ac909107102e663b83b10f360ebc19280d50172035c1d8879b01aa06f41d7805118ee0c9405c8e750d66166205cc1bd00a201941fa8163015202e448180750dc201b6036884481ab0e7406a881281f71abc1f586d281b71c0442240d598ee0ebc06a80d787d62e5a06ac3b10f3631dc35983af01aa04e42cc40d587621e6c63b86b3075e04546f78399129a2634141884500d61b8406d80fa813715640bd8069052a0e6a03ac83902ee1fa4007873b0dae035410b8075075e134c3ff83290ce229bc5228ea50a8a1aaa03ac21701aa1fa4075807510721cec3ba8a390f3600743bf84d30ffe35fc04f832b1a02026c40982eb07921cbc06b85d2842f035441c87e901d61cec3ba8a390f3600744e282170ffe249c04f881301361dfa10bc3af15e61ffa06ac8390fd21cec03a8a390f3600743bf82170546271406a42a381d620e43f48075042e1dd415482a31dd21eda154c839003a1dfc6bf8010842f20e41d78217033629ba10bc3af003a1cec3bf83430dae28e43cd84d31afe027c00887b71bbe3c1417b8a0103ce35b41f38193059e2f3c15440eb82ee210a03ac17700ea210a06ac4d31026027c075407590721fa439d877500ea28e43cd801d01aa1dfc2698813013e026e04d83f5042d03561d78b2314dd01d641c839d01aa13343ff856300e90356007839d05e200741a1877f07660044175872f01aa13ba1d9c4cd0f6e158c773421780d62634282417796c620e20b8c7811b2e1fb2038c2f700e1026e1418216811f05c4396406f87a21b52029c28b00dd012639b83b3034a01243cd819d0142362c2dd842314de0cd443882cb03e21cf43914049801e026c39b883f003a20e41d986bf0292012431383a3158a1b1436487b7108a1a8c29d80530eba0d0c0a287450bc205da024c01d1072026c007827910260ecc04785170a160f2c41b883b032617e4231804908460cbc32f8d9481f7103c003409b803a20e439b883f076622b407d81a9078e1e6c77385250f6e09dc13c8813022a18a407a845116a2026a314c607003e180a13cc31f04f1189623380250f6d186e0078b668c3313bc41d454d8a9a2112004c0a1014a00243cd459f8e02167a30bc2db09c1182625f851909c117be732879a8bbf2e9408f448782ce1e6a0b0c1610f3503b607684868b8f16140ff892a8b8b0dcc15d45c18d861e6a2dfc3dd09f916f60ee861e8b5f0ef44df45a18a7e16822a4c4bf0d6221ba129c8a306da094c34f42278a92089c298446986d611a2204c3df0811158639b883e849713042b0404b8cb2092c02545a38bb617a43e045a19afe20ea2cecc471d69166e007868f0fc5080e27182030579166624884948b2b003c62f430784060c1a062c0c50f35164e460879a87570eac656458b81ba01322c4c44302a20b422bdc6e1104907060e0879a8aeb00dc0478db88ae314dc1ebc4e7020f02e43cd408f822a023c1eb88e30186015c20784e70246006c083444787d61252017c3af005d0eee2238726868b110c1a280ad0982340a0a5c665029500be1dd802f0f3505163b286030b021cac4ee814485031e3c09381210072276211bc23705022d4a078c49f06fe148a022c04500ca03c20e3c1c70f3515be3c588670b8e20822b6c81303d621822b5c41306ee23ec3d74565875a24ca239c37108e5158627e800685f7110c28d80bf126a0bea170c4bf05c1141e33d85068abb12f44414205861a08120a5c14b070e001a04bc58100aa316c61c886f012e235216bc54b05ad15461e38c9d0861150e451840685a307f416845358166113a291c0c701660aec003451f876e29a228ac5bd0f6e08943ff42898b160a2430f45138ffa200c00e87788a130b6c2724507897e12aa170c67b09da13ac47142db87e20cfc10688e2820f0b8416d82bc80ff01fc0834355893a137a199c3550fa10a7619987d0825b04b43e84205840a1f42077c29d01dd00be14e802e80130a74004413382661f4227fc29d1bd109ae13587d088e711cc3e844fd964e1f42083c1070fa104a609487d089e713cc3e8448b89161f4227dc8ed0fa113b639c87d089d715843e844e392e21f4226dc5af0fa1095612a87d0898b1ba43e844bb8c2e1f42207c40f0fa112de2e087d086930d243e843cb8796) (ReplayFast.packedGroup 6 0x46c1a040d1882622b41cf80a188c6105203ec033108601f406884130142068c2318d190742107a050c6e106661dfc600881280fb00cc01588430dc2104c35980a101a213b4170849108a601f475a84630da60ccc0c382a907d61dfc0038a8b092a06741438bd108420bb415e805d00ce0d3424688750f82350c3de40d1876a21fa050c033105a00cc37080a102521dfc0ce8c2e8143210c37084ed0d661244015845311a2142203ec6b31bde0e5422280f8806700ac42186e108260f1c1ea807d01a2028440087b10e9e1acc6f7839501de0cec19f837f03b200cc0d18109041a124407cc28b09b9028606883c70dc2395c35985030efe0674050809f11a211141da8a690f721f040f680fd019e1ae2050c0d1078e395c281877f067e0284359839503b237bc10683fd09221372077c0bf0abe1dfa068c3cf078e1b8406280d1159a0cfc3bf81e501de205468687b281df031419f8acd0d6637bc1ca8b97026a0ac40ec8b4904c210b433b84bd01de0d8a068c0c5078e104c3a786b3072a3ad419d833f06fe0764231803280fb0f54421807d0ffd02362b1813a80fb0f3c1e383670ece05bc409402b8dc201f4015807b86ce0b62015c84300fa05a404684610dc21a0c20981890bb60b641ba877f0352396c21080f9059a00ac062813708dd00ae09d82d906ea1dfc03d8c4f0352091c209809f0206162c068802a831302343708809074e218c28684bd031207842b3880907aa1b84209877f03520a84456842106be207417683b50bb21244247849508c6346a0f0c0c5153905a604686e102d207842b3877e83c3396c0d4860508420bb416c81e1013e234419b8103045e24f20f0c1a9084203cc20982fd093d05a604686e1091a0d9c3b383c70de2031419d408d8dc207dc0f087090a2e05a404f80bf11a21dfc487819d06ce20243cc86e1011a29c443141f7818a05a60b481f7067d07862f687091d9501f642185830dc21c2436986210a2e01f40f0877f08260b2c050861711a2141c07888750b461642165c0c5067e0b2c5a7458390861a0c57f81e10efe1b842c1867b0d661abc35884951e0628442728819180203122c1c41308df118c36843f18a1a0232150c3cf07e2069203ec7c103c21dfc03e81a9082630bc23183cf06be1b4203ec7c103c21dfc37085170e121b4c2fd86210606198c32385e505421964437854900fa0314167850680fb145c2f284e700fa3c0a150c6e108260dfc40482a10675078623781e10b061b8405f8413159a1ec4625858b8ff6118c75a446f83c21b8428d80bf0e66046408a896b1e062b3419f807d1a4620221c6ceb7103907862c186e10a3602fc1a183d503c20bf408c87f5071a10f402f407d82d21c24369833f0c1e075c2ea846f0b99017e210841d03260ed4243816100be01f42ef41e18b061b841d387f503c1160e370851b0aeb02fc30b45698a2e19ec4e68dac8ac71114468455f813e03140ce8a328ab70b94243454f826a05821fcc54d05ea0fe20eac54d05ea07522a5c6a71025151e19583f48a8b18844df453d878226fa29dc39d073601aa297c2f1045a0fda296c329060e1252202c42d080a17320c6c55d031a069a14ac493027204fc425839903860a5460b81608a4b0ddc0df843a81f306a445680f908410fc600e8839148e22b4062839f07e11416028816289ef146408384e089df0a242e1836089d3041c27b40c38186238a26bc6210c4e09dc2d6438f80fe0e3a259c0b10186001a24dc345081e0b741ca4499850e13ac09c8398881f0b1c1a283fe831b063420740778cfe01dc1cb4035806a02d409340918b0e0ecc1fc85d50a9a116a01ec03d096a0144048438f87f20e3c1fb40a98152001a0a4c083090d03360a480cc80bb052402e4141829205020b1c1630f3507160e2879a836706cc3cd405180a21e6a02bc0570f3502d605a879a8187030c3cd40c181821e6a0e1c1c30f3506f60de879a837f06fc3cd40a981521e6a058c0b10f3502be057879a816f02dc3cd405b80b61e6a09cc1390f35056e0ad879a826304c43cd4135826a1e6a231c6d70e19111e36b855e881f1b5c2ad44038dae1872200c6d70cad0ffe37f884487f31bd442243f78df221121fac6f710890fbe37d88448797153c42243c98d3a21121d9c64f10890ec62008844875f100c422439d87f221121cdc3f710890e1e328884486930fbc422434587fe2112195c66b10890ca635b8844860f1ad442242f58d322112178c69b10890a861ea82a082871a3c0a14071809201c2110c59f0afd02861da82208003000405042eb88da15d216bc5fb0f95060e06b818285ab1a4426b42cf833a221a157c4c1055d08f602a823c85030dbc14042cb8bea1eda155c1fd0931042e08587b08553130429642a3817236c212ec6bd114d014e35d8052846f07f411b409d86d6027212dc58105a909662c185d0842f02e457941a591c637820c7c5830b7d05e61b6825c82cf031c12c41478cca0e1a041c0830935048e4688b828233146415541158cee34aa07fc3150689036656e878481af00443b284e908b50286056858a8097048c3cd4049814201240258e8b01ad028600e804b078e04640ce811501fe03640a380a1009602e4380825b031e20c424a862105ad036641c80d912ee1e6a06bc0d71085046605c8a6f022b012c06b80ff8092))))) (q (q (q (ReplayFast.packedGroup 6 0x7ee0a182151085050e0a1883f075e00140fd829d02ee1a9428c82e5085a1f92172c4fb0b8a0692164c7e5075a26fa0a1c00503f614640a187e8853b0a7428141fb837620fc42785250ad901761d782e109da142426f81fb050e10f4164824905860c4402e42c9875e0b2431d86bb09d5050e1d78617018e06940fd82e1050e050a002c005061606ea0c5cc3906ca148a0a1c3af09be0d5417282c2800b0ebc24c850303161dfc0a181bb02ee0ebc0c5851709da0854406888f086e26c4410856906720014284433987f6001c19c8287088a13ac71a8399084a14ac2be418b98720d9462d80b30316311c1fd414382ee0ebc292850d028514962ce88428a23014457a4499907e1d340dd410d815a037408642619742126413041bb83761eda286cc470829142627681a4837706ec283c83f02ee1cdc00941bb8ac206ec412402b9b5a00aa0a1c143101906ee0bb86831086311c0dd8eb503e5140e3fb8c471a36318436a44f3800e04d44a6446989da04ac00342e785ce1d3c15242e78ffa0b9c408444b8fd20e4e024882485073754234406b80d60a0c1c9414390420f7c0a1856e85cf20140a1882a853300343db41e18d9e0a6422582e70801016602c81e0887705dc009882488670dc43db434f88660c4421d840c824b10e41e3853b007209bc1a7812489e314ec21a44a380b6128a26ec32b0b0e0ecc2e644b5861a1492255c1eb035d05ee1ff817b02c110de06780d30aba219a145cc3b18c909ce1a482c706560a2c210864504e60bb421b81e183660782250c2c70515103e3dd800d10050c062ac8301081d10ee29d81b3086910ce219843b038614ea24fc9b706750d3e067834e892335c441c41038686040c19f897d026a2252229c77900921f8a1a7c21f069d05de2298176891f041c0de445394be282441f4219816e2b32029c3b300a506f60de816882030094080821885b7031465c411b817e185c28d82db09ca299c279811b04ce114a0dec1bd05c510861c3854682530f24210812907ad11f62828c11090d11d62f6883e82130bd4084446f861a0f5a1aac35519d90fe61e4843905da244c1e583ef0c8a09ca135c30d04d5073e0e7851907f1110626487fa885b0eb44f7409580a2141404a848682830ca425f87331b4a05042984421879209b21fcc37715810fae0f7883887af071c21b43d186560c1c1d983f4824f0f240e68373024d0f3e66087e4877701fc24a438d858e0e52150c3c9039a0db41168434851b0f241a480bb051a10dc150826c83db0db40f641b994be036c36683d107d60e3424a807f03721d6a023c0d3008e04ea1d8c0c5093d0ebe41f85ed0aad03661e980d8873f0354412417782ee20fa09bc5d906ea04da1cbc1c102de02ec271806b00a212d437e41b98a321dc40dc416782ce233c1788a7b11dd0e3616386d086bf1104409435d868a11121a6c45b01f10d2e024877e81230cac1838090868320fc19bc74d0fd10cce1638498861717c441f42e3817605bc035416982de02ec0b4848685bf08b41b582f115fa0a3216cc34509e1061e42b8186859b0bc41e481c7045a0dac21c891307960fdc1f783070b6e1d9a165c1c707920d2421a42b186920e52093c43b086a0e742064099861a0dac218404f8a32041c1eb804f024e04840b0847d01320e242bb426182c2121c09a8260809f1464083804e85530fdc21b82a18796103214dc0db18c906e62bc81b902810a66308860f0d9d0a5e09c850502c624841598392840714442a6858c8007000c14d820285170d241fa411182221cd211ac53b07ed069e03f852e831708d40c581a684db0b1c1f7839507ee0b74195426780b6121a130c057000d09162f0864704e507de34480d3069507b611a81b30386103416f41e1838601aa0d3c433086a0c241464189839e2b9a0c3c2f1068a0d720b7c2c7075e05ba05dc2c7076202ea0b7c131072d05a6028806a825b1fb4221831502a204b40fe840b09fa24da0a5c3c9039a00e429d843912260c2c136826707960fbc3d186531c620c1c1fb4147845a0bc41fa4137816e0d02046c2c7011904a61e58912821315341fb410388ea208207ec621058903ee41580490fdd03e619583b3060e16f42ea40d18b020cac34b83ed07660c1c2e583f908b502d602b80b5090d02ee14183948143000c6ab824509f101f61dd814a80b308c405d8e228057014402b8921088a001c09a884a8027210c009802b0fd1013e2ad83d6805720fc0158413009e0282015c0490efe02e43708519107e013c03e802b00661acc02c402b8a3200ac33d84f680fb1b84024877f0ee2146400380bd0b9e03ec1714059972e12ac2228621097e1ccc1e3809f0e42228419788090cde2db443a403380b2204a015c1070e6612aa00dc4bd0f4a06340d381470cca0a5c2934013908600ac019807d0dc20314209801b1d6a2e5c19d8261067e188426084bf05c2079444a82fd0c1a118c2108193090e0b94250801302321254471877f06fe183c3498b75109a2f343e0401b8dc2006c06280ef01f21b4406884c105b60cfc44a82fd083a0e7c1c687b281a3139427082e501a103e633d826081df1b4c36a8ba1053203462b9848680371b84062881301a21dfc00d86d30cf62e8419d84e50236156a00dc6e10826006c33d846e8037031427284e117060b9422984870036) (ReplayFast.packedGroup 6 0x65c002405580aa00120a8c1510009109626c8004882b1b8c00241138226001214fc29f0009004e009848884a30944002425984b20012205c4f900090f0e1e18004855b0ab40024409911a0012200c5dd00090fee235800487e3180c00243e18e8600121c8c39100090f762c0800484ab095400243db8dca00121ecc60100090f363408004878b3ab400243b18eaa00121d7cb5300090b461688004805b00b400243998bee0012132c26500090e2e2058004861f0c3c002438998ea001207ac0f500090d763b78004856b0ad400242af855e0012148c29100090d6646a800486ab273c002434b93be00121a0cbc900090ce67728004866f113c00243238dda0012185c42f00090b9e495800485cb36a400242e19c06001216dcd8300090b266a68004857f23e4002429d991a001214cca53000909f64ee800484c30f74002424b8c5a0012124c5b10009086e2d28004842b169c00241f983f20012105c20b0009084e109800483ff07fc00241f1802607c2106c3db00090826319800483f7112400241f58b5200120f9c5ab000907ae2d68004839316cc00241bb8b6a00120d8c585000906be21f8004834f110c002418d8c0e00120bbc0050a363ab20b0c3610802175208cc3c90652069a04cc005058e03e41ae80990cfd03e625f84c6813b001404e836b0305034600280bf0c12054c19585670b02034422d811913be0ecc07c85a50b95054e00280bf036104ee24b8004826f001422782e10cfe234413286bd05a104d6002850f06ee041c0df835902422a6448980df04661bb2044c1cd0a32041c0b088c704c20e240448576825700142c088ff0c02078203dc0050b02180c104807b0b621a0422d84490a5a08e2047c0050b02023a03dc005065616043018209072216c42e5844907660fb202dc00501e6016c123837f084d016e002820f0d0203cc078813505ce13b4095807b00b504d620d819f0a6e292c41341298c4e14f2078c005018a113a068c0050b020b1c11c40998816092a047c5b10892034202cc4770009006e3d787e500330d2409440138b1e00160098019075e20fc28388251072006c0c587e9000a1dfc00687b703d615b44928542800b141c1d78825003220e400d818b0fd220fc009800502ee365c4218c27102607d425587b6803700642838839104a00140bb883f075e1ffc1d3883b00b21dfc28782e50fd21d343db8d470ffe01643bf8019107205dc00283a7003620ea02cc177000a1ffc1d3883b003220e4341883f002607cc02c87e90fb2033c23a8d470aba113202cc177000a20fc28383a71076006441c88250d060ebc047883700b22f5c09a87b6811f141c412883f0be6119c2cb802503ca29443db4001801a0db4287871301ca00043af84b0803705dc1d784bd0a1e006c20484f5102602f4056807b898a001a00dc005003605da02cc00502ee0fc435e818c802700640028177107e016441c8683104a004c03d8107011e1fa43a6861b0f6e0c743ff836f11122ffa047c01900b220e403d810702ee209400986a5075e2b3409b80990f6d01ee02c8825107e006441c83af0efe01243f480c5076201ec19f8b5b0f6d016e07887ae80b3006441c8177107e1a0c02c84750b2218845cb81f3102617046144059803220e441f884300b617043f4808f00b233cc3db4059875e006441c805b0b821fa40068059023709e4409408f803220e4421805b0b821fa441f8177184e204c343874d0f6d016e0bb86a5107e02643db808f0bb616440bb86a50d0618840f980990f6e023c1d7830d0ffe05dc341883f003220e449281e50ce20afc18e828700b502663ff81770d0620fc00c88390bea19c418e85970fd207942c9408f8ffe05dc341801910720ebc33881f3063a131402dc7e900b604ea027c04f000d016e062821a80b30dac1f480590131006626583af003203cc047805b0f6e20d424687e880b705dc26586e1104a023c00c80f302ee1a0c002805b09960ebc42181f3106a2f9c3f4811b133a04d62ec8a5082370f3419d841502a6109409a8dee811f0d0451581ae80bb072448c4019800a35c40bb84cb0dc2209402e8019075e023c3bb8c5b18720d9415d820d17b1023e02e80190fd202dc61c405d82ee132c37088250efe006408d8298803300643ff805d000a05dc34183e10d52016c26586e1075e0e9c19083df1362023c657838b04fa0f14394875280bb01740bb84cb0dc200140dd84631d6a20420ddc4d300321dfc04f87e906e60cea00cc17709961b8441281770d06046c1d781af03ca1ffc3db81f30efe06fc00c411b895620fa02ec84300b72d8c002404f841a030419f402b8056103409881628057016c0154005800a15841d7850d108500661bb830d08220f1c49080190c5500160bb857b03760ebc41f804f000a046c19b4005800a0d2c3f481bb107e17d416d804f809e06ec41f805d0a321dfc3a6800502ee1a0c35f83b918020a9464f8cb507aa0f6439183230bf901760dd805d107e0cdc1d78574828706940638d5a80bb06ec02781770efe20fc3a687e9075e142400283b9180206744df84230c420bb41248812800b0014412404f887600160bb83af00ba00140e68519020e0984027836d05ca166c0f9405d837620fc0bb83af000a146417281fb0c46213c1648143042a07ec0028519037620fc427805d0fd1)) (q (ReplayFast.packedGroup 6 0x83c5bc402d9086010c02485c9005a188402180090092016c04483bf137d016e22381ed077e1f6a016c04300120004216845b07ba10fc2a1804906da016c086802d011d016e223878d03d90126004836d0fd2210c05f85c10316100435288b9078207fc559810d000d010e3ff88430d06010c41283d500921edc02d885b0fd1016e3ff83d5001202fc3468336809300242b384a90fd1010e34180090ffe17f418e80259b121fa2004c77f00860124412809d00f60824012809d1876002411683d112c5010e012809d0536002404e865904ca002404e8055028a10b4021805a813b00243bf884301421fa40248825013a1edc095842d0c4203ec3bf8009004a02843f48049104a02743db812b085a02c4106826102321252050c0a1106e060c215862481f70ef444d40b180120094058820d04c2009407d8ee308ee00220b0c3290cfd05661d4819681f70ca424a40b1813a02ac21680b117762142058c3dd087e10b411686591b2e03bc33f830706520b1c1a581c905a23c9c0f28007102a125408080b10326099a055c65907ba1f14055843f01de19fc1838329058e0d2c79387b281df12fc471830b047607f41b084948157188410682611686125407c87b2804b00243bf802500aa03bc0a287b701561fa412c812a8157009400483dd0a920afc02140258efe002442180fb0092209404e87b7004a04ac1d180aa804b00243bf80fb0092209404e87b7004a04ae789883681f7210c3bf80090fd203ec0958ac5104904ae004877f0fd203ec42186a50b820f0466940fb9086062c078882501420ee40ce818302b1010e02a8145008611da077c05501de0c2c11d81fd06c23b8c43a40ef87ba112421f8659040d032e0f183190566058a055c42d079a113c106826108d5023e32c83dd000e08dc11d8160805b0b240f28520804b009421686210b5e210a012c00f0256125c6404009804a210c02a802d001201b2016c77f0ffe00944218055026600b40b2808f0156072c41d845b104a0b3c07d83d5018a03bc10a80ca805b1ffc012884300aa0f741d38239107500263bf84cb026600b4017818504b200244d74259899600bc0d383d9079a0fec12c81e50f2212520c2c4cb005e0cac156800911420612004c04900120a2c41342ad87ba0fc413e80e7040d00b6099832b055a0dec016839303fe084c103439381f60a2c3da8bbb104d0d9e61d86d0805b01541ee83f104fa074c1c8802d04960d2c25f88a706cd0dee19582ad0359081e4718206855b10b4132c2bf044f12fc10341cb80aa072a07dc2cf0b25023e09981650efe132c04781e501f61f8c2298801005e002419a40fb81f60596216815107f6092c24a408f8efe0f3404780fb0fc636843d88d15100103ee26581650fd20124132408f8efe0f3402a83f1005a0e44125834b011e03ec22981cb0ff903ee22d84cb02ca03ec06583d5044e0996017831d00120cba113c05503961f9a07dc055039603ea0b2c0550fd601240e58826811f12fc2858226810f05943bc407b80aa1b4a02dc7af0eee2eec3f540258efe1ffc1328025055a009402d82650efe1afc1e688371e261edc043808f00f60dea012c05b065609943ff877f004a0794107827707261fa2012c68907ba0f3441b85f91156204c23380250f6e0fc426284b104fa2f5202dc2650efe1ffc02d8469055b07941568a830fd10ab615681d308e620da234c6a50ffe1a2435f83cd106e17f418e87e908d211ce78987b688d30e4414c862113a6209202dc6a50efe1ffc344805b041e24143f4405b8ffe1a2435f83cd106e17e42fe831d08ce1fa402d802508e61eda132c7ff0d121dfc1ee88ab1116204c41d8665097a0994163867e84cb222c41d84bd0cca1a2445588130d7e0f742fe831d0cfe1fa435e826508d22df406284e488d3083c168846889b30f241a74393864a0df418e84d9042e0e4c3be44d987920d3c1df832c810f0f3419583dd07e209f40438249045e07ec471852d0cfd135e1f8832b07ba131c2e5408f87920f341f8808e83e709dc1ee838b03e60d2c18383b30b7a13721a6c1c904c2125210dc3dd09ce13841a5821b097a0d32157c51907ba041c27b86090cf6238c15784b1071613ba263c3f107ba0e44124860f03f60fb2044c519020e0f1404444b1849203d41a544378d7a10da215c5fb085512ae2a281c880af015c243449987ba09740b58814892f10b41e6820d04c207f4235c21111c6069c24a800702a21e3405884e486cf10dc003418386ce060a091c34b092a08340e440a1885a0f341ec846b04b6083c47184770246184c1f64005814200120a5c14b0009123626b800489133064002407d80fa0012096c12d000911de395800488eb279c002423d847a00120c7c18f0009035e06b800488d7171c00244639ce60012228c535000905160a2800481ff03fc0024097812e001217dc2fb0009113e2c48004846f08dc00242118422001213bc277000908161028004862b0c54002442988520012224cc230009083e10780048887136c002443f89fa001221ec45100090aae155800483fb07f400242a7854e0012177c2ef00090b4e1698004826704cc0024427884e001221dce390009060e0c1800484b7096c00244379d5e0012217c64d0009039e0738004840f081c002442d91fe001208ec11d0009010e0218004832f) (q (ReplayFast.packedGroup 6 0x12c01a87e90156027428e803f00fa00dc18280a481571fa403d80490a3a00fc03e839708da16543ff804b063a0296197809f023e033c30c4035801e002403d804b006a210c00c803d05b61fa4182808501372cb43bf403d87920c34237803d0a750026000857b0002003c0e3803500121fa4182809b100620343bc828f077a2cb201ac1c706ee147401f8093006a001c0fc827481370fc404d88430b920a3a04dc00107ba205c3c083df0636215433284590db5002600488430c4e16bc3f440098012021e029838a808b0cac00083dd058e0d24158807703ba0ec2007c00f00021242007c09b014a000404380450156144c05b832b001d02ae0008087008a026c052832b015604cc41c83dd0162007475280d1016e003e02a83dd085e229c00740d186fe1dec1728ab88163021c41240ab8002074c6438838814b021c000806a810f0114145809a80f70cac1c380fa80e32ad440b4045800201142bd406b80ea2092026c2e5000d011604d80450d062ffc14c807b0c421124026842b106e129c33482f90f6d011604d80ab008a1ffc34183dd00d601c41ec81e117fd01c6215844c80d7092c104868317fe120c1ee83f10cca05ac03e8377092a205424c8071122601aa022c09b0156112412582090002021402a80870ef21f8c24a80a514720c4c02287fa810f026c055844904960824000808500aa0e9c05880f7010e125451c80a50626011440c40b1815601340008835035902ae03d809a80c7000441c806310490276000839e81370004075408983a60e42042c001107100b60008277061a00b422140718d7a130c5e881b701c6154c09e819080d70fc420584570645014e09c8297038606cc490806a809b0f741ec81e0809300043d34045852a04e40cc402d802a0b12004c277072100060008009001e1964113400980020024007c0550065002600480010656089a004c009005a146415a800f017e118c0d2400f800201540078033857e1b4a017c2b509c20214022804c801f000401680090a32003c2658733013e1fa4017814c805b0bcc000805507ba08e2007c133000300b4007800100660124029808908da209417e8343065603441c18345058e026c2118e8b02da022c3e28071064e22d4160409b87ba175c215842d079a0e545a481d90809014e00780330092022402980d080b71f14500882080a700cc000800f005a0cac00483dd01f20d1416382390e0a0f441fb85590136038435c40498066000402d800e8067210c016800f001201243f4811b06560f7407c82c70cfe03bc012c18f087e083424a4001801e00b400482a1108600b400780330002009404480b0800308b4004800106da0cac1ee80f9058e0b644ac80e106020e52019c843001e00b4012822d006600242a18089085602741d483bf0f6606fc029409d8012150c04e825310260c7c0778d68813b08b40198089085600242a181110156014c032cab51025014e08384b6806700241b6851b085a0f340fe8211056e238c218843b020a1cd2012c00f005a08b4004832b0fd202fc20088b91caa07fc50f400f801e00cc0328843005a009404e80530066003c004851905d60c143ff832b00122a0c06f81e50f1e131c07dc23307c1037e1ee83f104fa002407f851906562a0c19781e5013e131c26b83e10f2a116c00380df17390276016802500a600cc007809d01a302c4421409181220f6426e40b1877a0e8c313889f0f650276004808f839a0f241bb818909e1014e019800f005a014c032c08b108500ce012800f005a00243f488430c4e0e040688812804b003c0168025108600cc03286270219019601983a30f6e014e163832b07ba0fc413e8053098e07e40a7405387ba172c00480ff016100ce00487e9108620940a982fd106e189c12040259086003c016832b006600941de830500a622ec26487b280a70e141f8800901fe0f7409a845b0b96131c0f28a83088100ce007802d06560d24012808b077a0f741f8848d0fb60fc4004837701fe0f740df81350862116c1ed85cb04ae131a012c0250011003e4218033005a00241ee800f013a14641758065011e014c1828347065e079404f8609043612c2029c0090a320cac1ee80fb07160f74004832b0a3203ec21f805306960b444718475092903ee25f825d086e0d5400340658012146419583dd01fe0fc413e827701f610f425882af097e0ca403f81410a6201940be84b90aed0276019802d013a046a086cb4310250276007832b01f6209405c809d06a61eda04ec2c7065600241ee8333013903ee1ee83f104fa09dc2628bd50961003e1958009001e0734021811a814301fc2bc404387920b1c1a482a8801f010c047842b001e0ea41df864b091e0022007c00f01420c142a58670816308e422d40a1865600241ee82c70692111404ec09d087e053a04ec6210d9214dc247408f8012146c1ec83cd03e607f410884bf000e02b421d404386560f741f88277096212fc0b04033805a0cac1ee87e90ffe210c09b868906bd00b6021802d0066210c02d808901170e8c3db4089801203fc06b405b80121fa441281530ace02fc3db840105ee20dc5bc85ff03ca07fc003824f043e022a019c8430012010c02487e9005a19641ee805b0a32209453a8621087e03bc33f8291006613da02dc009008601243f486830f1a13a45ff4049817e) (ReplayFast.packedGroup 6 0x13459587ff0f6600f4013c3c9038e009c01b8e9d090211e4124403d9bc60002001c843001a000c01e805387461fa201ec1c700a61fa401e841300121cfa01ec053038e018c000824706fa200c44784d8800700343f48003007a0ef43db8dcf0599000e01e8003077a189c362866f0135000e1de80030f761ec40d3851709ce027c4504003877a189c4df86c5003219bc353832f102e027c001403d838e104c029803d00120a3c03e403d80a600f43dd4053834e145c22784e70186137a01ec001038e17843428d410079010e6fe8647048a19841f183e505fe12b2006c00d0276010a01dc36d0d4203942aa803b06a1010e006884316c6010c035885c809f06fc027404380a601b4123806b00861fb2036c06d01fe20e2036c6270f761ebc0d3851b077a15c4364406b8a36041c1e24053800206fc102804f0fda1eec2f48053080e205c594831f065e027c2438511096d014e0008205037e013c3dd827b1005013e0d3851b020e0c5421d82670e661304214834c809b01ec0d8804e801b210c5b18839001a069c062802589ca003e260842e801b0034012884300a606c43f4800f077a069c0ac83391026013404f830f00de0cba007c1a705a2003c0ac881280a7069c3f481590672204c259804d87d213941cc8677000208746a78760804b00040068461004a1e2c3fb880d0f8a0c7411281f705dd0096006802506720124097877915da1dca012c00d034e01240ac802503fa0b441c480531025009625981a709ca19f425f802511c5012600087e304f61eba015c36b01ce0634186827705c209c41738dd5000e08c433a8dd8801b039c259800381ce069c21284e50416238a000c00300560134001802b001a000404b839e80472de401180dd06b100ae015800d00aa012403f806c80930004035802b801a000c024802b00ee020c3f48b810f6d020e099800c80ef015432c800107ba1c2c1f48076801b000c0068083009b10041b488650099020e4218083000220e46f9877e810b0d945be84268107000c0068219001a000c00080d5104a01161b28044801b000441c800d0fd22c94421400d801a000c024800110721fa4421802b0f6e09e42698813013e0e8c0de400d801a01fe000857a8057035c01f8250801b0124001800d108600ac3fb80010fda14e466087e504c6150a006c00300920db40df8083045a00341e48434801b0124001800d01060004042807f10860ef402180878a662b82042c0030092020c00086590fda1fdc042807f800608b403f40838092000c3f488430b92000441c81bf010502162998627001a1ebc11681bf09a22d841d5809f05ae1a8c3f286450e1605ea03fc1bf06da01fc218408388260a1403fc3110d3d015e51c805680c7018c39f407d8e7e1dcc5b787b280c7003c1f4808707fa12540d784af0945015e0b8885c801f0fa42f74003801e000c14d80030002003c0e5857a8097015410486cc802b024c06640039086018c0078003002a012c0018015003600d2025c0b708c607042048081000d00d605b8336802b018c0078003006a012c00a837f008b0b9424f4015800220e400a853904c6000441c8539051a3304051877a802b0f24022842b002a13241398812802b0f2419583dd051a005402b81c70792009c74e808302c60c645fb82d080af071c02b807b815e0cda022c07b0c4e0e04022881280f70f640e383c906560f7403d82ab06320ca403f8505046901ee14f820d07b20f7410780f504b60cac00384950652229a025c001001e000c01a883903de012a031c00107d5012e04483f107ba074c124849d0656012c1f683b30f2a26dc19f404b80f6012c04483f107ba074c124849d065603d424a8329114e018c02bc0070182015a031c08903a60f7411780ca806b210c0008003006a018c1e08cc71071018e04285390d4a2cc436384cf013e0cda01ac003006a003c03181c7010a00043db807d190d0206057854e80fb07fc10980071b4e02bc2a7873e806b000c14c806280572c9404240038fd2000c42187ff077e1c54042401d964a20e2001c00f000600d43f4802b06f201f421587b70ffe000441c8825003a02e41518ee7148a0f4c41b820100f2119203ec5950ffe0f6400083dd040620d40e0851d104a0c7405c832f15ee20ea015c7e9006a000c00783c9038e00ac045880d0f8a0c740f388bb09fe208449382c706920f5c04f8421090e020418b404387461eea015c00f038e0f241958043069e0df401380371d3a1474015401587ba0ecc1838261002900de0e383c9004e15e2016c33302d202d4054402b822e0522013c1c707920f2c04a840d0a760f5a00ac5bd0121002601582848007003c0048035000600b407987e9002a11b442188250ffe0bf431388370bf229bc0aa80d91d15005642187e901e6091c00a8037060a20dc2fc8026802b1fa403d804b002a02e40798247106e17e403e8027865a07c4013871b0e8100560008015107101f613b866f02de0b8c36284e300a203f2016c09d0007003c01a83c90032000c25a8843003713244094003801e00d400c8009048e0004001801b060a210c00c807c80371fdc264801a8007003c00c83c900f6012c00084bb005a0e7429d826100a2000c23e401580020a14271813102c6005415c844280fb0b6c04d8838806b165428087e880131654007800900f6)))) (q (q (ReplayFast.packedGroup 6 0x83c00a800b033a059c023880c801b0094009802b001a000400a800b0d0a0094002801300560a941e3845d03aa083c0b3808d06bd002e009800f1086004c01b80250016006a012c77f004a00545368025002a106c00c40258efe00dc00980c5002a06a40078039007621440d380248077000c00a8013000a00ec3c4833f067607940e9837f0f8a0bc41a281008077004c00a841f14d21f142388103101900e600a883d006f03c4009402b841e069c0a88517089e0a9c4688cd9024500763138d95065d00660998842801f0154062833f0da6003c0fa84e4801703142c98399001607fc10981c509e50056001882480271dfc001844a80130004249838e8007002409d80028013004c004400b818a0204231800f01d1002600182990f6d000e0058005002a0a840058015039a00141e4800900320074001854d074900760058005079200241a0880c8007000c0e5800110a21f1434a88668033002c002808f00290026000800b002a001400180190012182c045801d0692046a00ec7ff039a0f2418e801d077e1c5441c832d0a3202840f280f5087a125200ec0010bc207341e483d705da10341e583ef0c8a199c2528e9c8013002400e83490035007600083770bc200aa004c00106ee052c12381cd0792000c22e8009051e0c341df8439078e14ec01b801d081d00de450809f04d1006602483c906ee006401b81890a7500de000837700061fac2f3802b839a0fe200cc00106ee1f8c1e4868500120c3413b826b00321f9200ec1d5039d00661908377039a0f240928cc10a321fb200bc1750001005600580150396210a00ac00b000a0f2400a801705be115200bc003001b00343db40158fd200543f480050236002c00c837d059500563ff87bf0efd004e001800d82561dfa005c0010006007a004c001061a09dc1bb81bf082214ec01c805104de195415e4003800601541b380058f320002001c843001600140068009024e0bec3138003107214e412f400d801600141b9800302520cc2002c00b001a004c00482a10006001441c8b25009100160008009039a1474001818d06ee0012009c009054200041e185e10d0a1452006c00b00120734001800d0025001601f8731000a0052009c129040a004c2038839164a0f3a009c001003a1ebc44787e2801b0c540d384cb001214740018129025a113c1df84ab0422238c169400b80160fac001400b8002002419c845f0016004c1e4800d0a2e05440d382d3153e0f140a1867d0cf613041ac80c70712005c11f8485008215fa00bc0010c2a183c0f1814707ea0e6c12140138012145c005800305a60f1433e8012801b0dc4015400b80020ce422f800d00120f2428b8151034e000c1698a9f078a19f433d84c10192002c00b8529090a072429d84af15f60fd2006c0010672117c00480030a2e05440d382d3078a19f426080c90016005c24284af092a00340c740138166069c4688359089e00361e084aa8013210c0018009001a0bec29b815c801b0024001800d002601843f44013834e146c18a8013077e0f041d687e5080e22fc11b83f31a261db2009c1a70a6e2b5c1788ab30d921a9c31081c903ca19e431380990fc90036000800d0ea2004c02187fe80270034004800300260114001803b0011004e000845f01e6118426581a707860c5400987b1077e0c743ed862113aa0722006c8430012000c0068003006e0dcc1c28330806f000c01e8037008a000434285e9009a1f8c51c8802809b35ec00040458f5e28e43dd403d800600ee29b82630409003617d800d006f0db401d86a101ca0172006c001153a027c1e1853716760122004c8430012000c29b800d099a1e02006c0031be620e2004c001006e002400687510efe0004001803d06ca1edc21385e916fa0bc41168a1506b500f6001819f0a6e2ad441d88d9070a114401e80430ff60b1c1a484ed088a001a021c5eb000100f62198058806f0a64004402b83a6039c468833c8013210c006800300122ad4015877f0002365c6a887ef0fca14fc2a082c705e2126a015c0491b2e1dfa004c003001206340018537001a00dc131802a806f069c29b80370ef21ddc18e83bf065a1b240f28621037500de00081a7033e365c70787ef0fc61294069871101d900364218003001a00dc19c803d0efe00043508085045a055c38f838d1be601c201ec365031a074c1414037801a000c3bf800100ca354429f803705ea0d24163838d05ba0ffa01bcb7d084e10cc01387fe801b000c01b87e91b76003201bc003153a027c3f4800d877e14dc56a400980ae1fa2001c0030276210c00680030012014c000800d000600242f4851d038e104c027803706da20e43f4828505da10340bc80e1049900de3ff800d00060024013c27b000100260048027003600643db40278012071c00086470c4e17842e48dfd0ad61542004c0010a3a071c2098205009e1ebc3dd828500120c24188840d0f6600dc1d486a7100e26fc3d8862106da2bd40bc80e10e3e076c09082c31826056c4704003801a000c4218045000200f42f480270c4e0be426486630c8a191c40983c909420d2413682f50b41009e01e804d041e010c14680268087000444787fe807b011414c87c5007a11843ff862705321dcc1c087b300860f241a4826d0a7e15343b187bc8087000431385e1008500f6107829d0532) (ReplayFast.packedGroup 5 0x1202bc4010009014e121800080a3001420c8000809f00340f48000809b003c0ef40498e920012023c6dd000901161ae80048087003403c402180420042020c80b000900fe3248000807b1a14000403b86ea001201cc4d5002100de1128000805f1784000402d8a720042015c0a70021009600187b48047000c3fe401f86d2001200ec0031065006e008800f000a005403a81c1004200b200cc84302361fa2009c087002320e4007c0050002004400985e1017e1a140078519022a008c28a40138ace0012008c00500021a1400a8013013e041c00885e906061fa405c8aa31142108c0ca81a1054606d46a083e680231edc0028001002a1fa405c8013013e041c36085e10d0a228455183c3106e004417e8e8b084606d40b687c307cd004600280010786004c04f800f003200543f480b9106e0cbc083807303720c1432382d50021006600180050002004c04f80150fd22a8c1ab80190f8a208440683c3106e00ac0084019800a00040098107002a1c1c04f87e9066a07942f0832f0cde02b405e8489003a1b1412a8621082a07ac30588370032004432d82d48033000c00280130fd20d5c3ff40138002001400785190c12006c123801f00aa1dc411e8013056a05cc27384e112d6006406d860b000e07ec1a58677057e07ac0ec81d70c3e100c174806700d206041b184b9021e088200fc005002a006c1818247001e182428c88c7056a139c00f8007069611ec20e83c70fd20e8c0bf805a8033000c1bc801880370014000800f0c12006c11e801302e6036c32380250f720b543de40258002001400786090a32139c1a5823d01b6138415f81fb0ee20ad4003817300aa00540fc822b0502100c59a828905260bf43a7805e8037006c3db401f800a000400786090a32004c46382b512d6182c15580068037006c002800d00020f0c41b85e10d0a057a00dc843002a1fa410b81e50002001418e800f0c121a1428c88c7056a139c003834b04561e3c5cf863d02350066002800f0a32231c0b9802e801f0094099800f002a068c1da8a69003d003e00d8843001e007c00c803705f2074400a40378032007c00d801502660d4c3fb40198002007c2f4801506061fa405c8423033606ac00c81e714020b04111827e8033006c00c401f8f6e001400f800080570dbc3e18186804b210c00dc00500021a142f0801b020e14dc00a81a30772108c364865d0b71007e1e1801e8037000400f801382ee0012006c0f30009002e00085e105fa189c5378d3d02da07a2002c01501aa1dfc00a800b059e0094009802b0266003442880051e261f12002c001002604cc012802b001a001422e81d510ce)) (q (ReplayFast.packedGroup 4 0x3c421800b00060bf4017800d0c4e0edc69e80130022147a006c00d001f002c0078842801b000c00582fd005e00040228423083a05b4006801b00321f1200dc04900010066313804e801b002c0098842800700bc0058001003a01040128003001a003e0168262801b01040128065000a0cfc01181e5006e093a005c133001e002c00080190042006c00687c510420c0c1d080271866107421186c1101a32ac1e3801f05e20d6c38c8047043e00a400b886680370064010800f0002083c19b80bb00ce014c02f8287075d00660058001003a00b419b809f0071003e000805d00760aec0318006801b00b42b28812801700d4000c03d005e0054010800d05fa002c1da86c1083a108c0b687e90056016c000400b802a003417e800f0042002c06d8055005e3ad4366847f0c42107421180118cc619a40b6803f00850036099800b802a00bc01e80210fd202e400682fd1d16108c0b6800b0056016c3608001954600041f3400b802a003c3f4800d0172002c421400d8fd200340088842801b006c00c400b801a002a002c219000900d601a800480cf22a40024011964a0042001c003082d019605b8004801f003c03a406389160012014c00d00510186006810a800306d4000405f9a62001202ec113000900c6018800080b708a400840598812) (q (ReplayFast.packedGroup 2 0x134003401181b6012c136811d0775003e3ff800b002a0bf40068021000a0ed452a800301b6015420e83c70212108c0d080370062291440c8cab002e1c64014400d800201043db4005800200143ff8027000201940018463000a0154005832500c2003475280490f660164003813f0065003602080248007) (ReplayFast.packedGroup 1 0x2c000800300aa001400a802105fa0ed452a80db083a0f1c084800d048e0044007801f00ae0bc4028800906b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2482640 : (runProg 6 (evenMask 217) (s2482640,get4 s2482640 0) p2482640).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h33 h44 h58 h64 h89 h94 h110 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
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
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u56 := (R (R u33 Z4095 33) u120 120)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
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
  have good : Claims4 f s2482640 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,Z1594,Z2676⟩,⟨(R u71 Z363 71),Z1050,Z1861,Z2999⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1199,Z2218,Z3293⟩,⟨(R u71 Z739 71),(R Z1446 u124 124),(R u121 Z2516 121),Z3951⟩⟩,⟨⟨⟨Z158,Z4063,Z158,Z158⟩,Z922,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2753⟩,⟨Z452,Z1087,(R u101 Z1941 101),(R u121 Z3041 121)⟩,⟨Z595,(R u57 Z1248 57),(R Z2273 u124 124),Z3382⟩,⟨Z772,Z1503,Z2573,Z3972⟩⟩,⟨⟨⟨(R Z188 u67 67),(R u33 Z4093 33),(R Z188 u67 67),(R Z188 u67 67)⟩,(R Z966 u67 67),Z1751,(R Z2803 u120 120)⟩,⟨Z483,(R Z1126 u94 94),(R u121 Z2100 121),Z3178⟩,⟨(R Z646 u69 69),(R (R Z1340 u94 94) u122 122),Z2388,Z3495⟩,⟨Z797,Z1520,Z2626,Z3993⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1002,Z1818,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨Z525,(R u71 Z1169 71),(R (R Z2166 u110 110) u122 122),(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z701 u94 94) u110 110),Z1392,Z2437,Z3754⟩,⟨(R u65 Z856 65),Z1568,(R u60 (R u56 Z2652 56) 60),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4044,(R u65 Z62 65),(R u65 Z62 65)⟩,Z905,Z1601,(R (R Z2694 u120 120) u124 124)⟩,⟨(R u71 Z367 71),Z1056,Z1868,(R u60 (R u57 Z3003 57) 60)⟩,⟨Z575,Z1210,Z2222,(R (R Z3311 u120 120) u124 124)⟩,⟨(R u71 Z746 71),(R Z1469 u157 157),(R u121 Z2529 121),Z3955⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z4070,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,(R (R Z943 u3 3) u17 17),Z1642,Z2771⟩,⟨Z467,(R Z1097 u150 150),Z2029,(R u57 Z3118 57)⟩,⟨Z599,Z1296,(R u101 Z2316 101),Z3388⟩,⟨Z777,Z1507,Z2586,Z3978⟩⟩,⟨⟨⟨Z247,Z4106,Z247,Z247⟩,Z971,Z1755,(R u56 Z2813 56)⟩,⟨Z487,(R u7 Z1135 7),(R Z2112 u97 97),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z652,(R (R Z1364 u28 28) u155 155),Z2409,Z3517⟩,⟨Z801,Z1554,Z2639,Z3999⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4146,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1009,(R (R (R Z1843 u35 35) u44 44) u164 164),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z535,(R u71 Z1175 71),Z2170,Z3245⟩,⟨(R u7 Z707 7),Z1423,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3854⟩,⟨Z877,Z1580,(R u60 Z2656 60),(R u33 Z4020 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4050,(R u65 Z66 65),(R u65 Z66 65)⟩,Z909,Z1605,(R u101 Z2732 101)⟩,⟨Z386,Z1064,(R u101 Z1892 101),(R u57 Z3013 57)⟩,⟨Z579,Z1222,Z2254,Z3318⟩,⟨Z754,Z1489,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z3961⟩⟩,⟨⟨⟨Z180,Z4074,Z180,Z180⟩,Z948,(R Z1653 u94 94),Z2788⟩,⟨Z473,Z1109,Z2050,(R u121 Z3137 121)⟩,⟨Z628,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3427⟩,⟨Z785,Z1512,(R Z2591 u122 122),Z3982⟩⟩,⟨⟨⟨Z287,Z4112,Z287,Z287⟩,(R (R Z994 u28 28) u148 148),(R Z1760 u97 97),Z2850⟩,⟨Z499,(R u7 Z1146 7),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),(R (R (R Z3207 u94 94) u110 110) u122 122)⟩,⟨Z671,Z1372,Z2420,Z3555⟩,⟨Z805,Z1558,Z2644,(R u33 Z4003 33)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4152,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1018,Z1848,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185)⟩,⟨(R Z545 u67 67),(R u56 Z1186 56),(R (R (R Z2196 u35 35) u41 41) u171 171),Z3253⟩,⟨(R u7 Z716 7),Z1431,Z2478,Z3939⟩,⟨(R (R Z887 u2 2) u17 17),Z1584,(R u56 Z2660 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4057,(R u65 Z70 65),(R u65 Z70 65)⟩,Z913,Z1614,(R u101 Z2740 101)⟩,⟨(R u65 Z424 65),(R Z1074 u69 69),(R u101 Z1934 101),(R u121 Z3037 121)⟩,⟨Z589,(R Z1233 u120 120),Z2262,Z3353⟩,⟨Z765,(R (R Z1498 u89 89) u94 94),(R (R (R (R Z2566 u34 34) u49 49) u58 58) u178 178),Z3965⟩⟩,⟨⟨⟨Z184,(R u33 Z4085 33),Z184,Z184⟩,Z956,Z1657,Z2799⟩,⟨Z479,Z1118,(R (R Z2060 u103 103) u120 120),(R u121 Z3144 121)⟩,⟨Z635,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2348,Z3469⟩,⟨Z791,Z1516,(R (R (R Z2615 u35 35) u49 49) u179 179),Z3987⟩⟩,⟨⟨⟨Z291,Z4134,Z291,Z291⟩,Z998,Z1799,(R (R Z2857 u103 103) u120 120)⟩,⟨(R (R Z519 u3 3) u9 9),(R u71 Z1161 71),Z2145,Z3227⟩,⟨Z680,(R Z1388 u89 89),(R Z2430 u103 103),Z3689⟩,⟨(R u65 Z843 65),Z1563,(R u56 Z2648 56),Z4010⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4160,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1022,Z1855,(R u121 Z2939 121)⟩,⟨Z551,(R u56 Z1195 56),Z2205,Z3260⟩,⟨(R u7 Z725 7),(R Z1442 u124 124),(R Z2484 u110 110),Z3943⟩,⟨Z894,Z1589,(R u60 (R u56 Z2664 56) 60),Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4041,(R u65 Z22 65),(R u65 Z22 65)⟩,Z902,Z1595,Z2677⟩,⟨(R u71 Z364 71),Z1051,Z1865,(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u56 Z1200 56),Z2219,Z3294⟩,⟨(R u71 Z740 71),Z1447,(R u121 Z2519 121),Z3952⟩⟩,⟨⟨⟨Z160,Z4064,Z160,Z160⟩,Z924,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u56 Z2764 56)⟩,⟨Z453,Z1089,(R Z1957 u110 110),Z3105⟩,⟨Z596,(R (R Z1256 u9 9) u17 17),(R Z2274 u124 124),Z3384⟩,⟨Z774,Z1504,Z2577,Z3973⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u33 Z4099 33),(R Z189 u67 67),(R Z189 u67 67)⟩,(R Z968 u67 67),Z1752,(R Z2805 u120 120)⟩,⟨Z484,(R Z1127 u94 94),(R u121 Z2102 121),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z647 u69 69),Z1341,Z2392,Z3500⟩,⟨Z798,Z1525,Z2627,Z3994⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4141,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1004,(R (R (R (R Z1839 u34 34) u35 35) u44 44) u164 164),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z526,(R u71 Z1171 71),(R Z2167 u122 122),(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z1393 u89 89),Z2439,Z3756⟩,⟨(R Z859 u89 89),Z1571,(R u56 Z2653 56),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4045,(R u65 Z63 65),(R u65 Z63 65)⟩,Z906,Z1602,(R (R Z2698 u120 120) u124 124)⟩,⟨(R u71 Z368 71),Z1058,Z1869,(R u57 Z3010 57)⟩,⟨Z576,Z1213,Z2250,(R (R Z3312 u120 120) u124 124)⟩,⟨(R u71 Z748 71),(R Z1470 u157 157),(R u121 Z2532 121),Z3958⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4071,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z944,Z1650,(R (R Z2778 u38 38) u53 53)⟩,⟨Z469,(R Z1099 u150 150),(R u56 Z2031 56),(R (R Z3129 u45 45) u53 53)⟩,⟨(R (R (R Z621 u5 5) u9 9) u45 45),Z1305,(R u101 Z2317 101),Z3390⟩,⟨Z778,Z1509,(R Z2588 u122 122),Z3979⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u38 38),Z4107,(R (R (R Z269 u2 2) u5 5) u38 38),(R (R (R Z269 u2 2) u5 5) u38 38)⟩,Z976,Z1756,(R u56 Z2815 56)⟩,⟨Z490,(R u7 Z1137 7),Z2117,Z3186⟩,⟨Z653,(R (R Z1365 u28 28) u155 155),Z2411,Z3519⟩,⟨Z802,Z1555,Z2641,Z4000⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4147,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1011,(R (R (R Z1844 u34 34) u44 44) u164 164),(R u57 Z2919 57)⟩,⟨Z538,Z1177,(R (R (R (R Z2191 u35 35) u41 41) u44 44) u171 171),Z3246⟩,⟨(R u7 Z710 7),Z1425,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3866⟩,⟨Z879,Z1581,Z2657,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R u33 Z4051 33),(R u65 Z67 65),(R u65 Z67 65)⟩,Z910,Z1606,(R u101 Z2734 101)⟩,⟨(R u65 Z415 65),Z1067,(R u101 Z1901 101),(R u57 Z3014 57)⟩,⟨Z582,Z1225,Z2256,Z3326⟩,⟨Z758,(R (R Z1494 u89 89) u94 94),(R (R (R Z2563 u49 49) u58 58) u178 178),Z3962⟩⟩,⟨⟨⟨Z181,Z4077,Z181,Z181⟩,Z950,(R Z1654 u94 94),Z2796⟩,⟨Z476,Z1112,Z2052,(R u121 Z3138 121)⟩,⟨Z629,(R (R Z1313 u58 58) u154 154),Z2341,Z3428⟩,⟨Z787,Z1513,(R Z2592 u122 122),Z3983⟩⟩,⟨⟨⟨Z288,Z4113,Z288,Z288⟩,(R (R Z995 u28 28) u148 148),(R Z1761 u97 97),(R (R Z2853 u103 103) u120 120)⟩,⟨Z503,(R u7 Z1148 7),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),(R (R (R Z3209 u94 94) u110 110) u122 122)⟩,⟨(R Z673 u142 142),Z1373,Z2421,Z3598⟩,⟨Z808,Z1559,Z2645,Z4005⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4153,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1019,Z1850,(R u121 Z2935 121)⟩,⟨Z546,Z1187,Z2198,Z3257⟩,⟨(R u7 Z720 7),Z1432,Z2480,Z3940⟩,⟨(R (R Z889 u2 2) u17 17),Z1585,(R u60 Z2661 60),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4058,(R u65 Z71 65),(R u65 Z71 65)⟩,Z915,Z1620,(R u101 Z2742 101)⟩,⟨(R u65 Z431 65),(R Z1075 u69 69),(R u101 Z1935 101),(R u121 Z3038 121)⟩,⟨Z591,(R Z1234 u120 120),Z2264,Z3357⟩,⟨Z768,(R Z1499 u89 89),(R (R (R Z2567 u34 34) u58 58) u178 178),(R u33 Z3966 33)⟩⟩,⟨⟨⟨Z185,(R u33 Z4087 33),Z185,Z185⟩,Z958,(R Z1658 u94 94),(R Z2800 u120 120)⟩,⟨Z480,Z1121,(R (R Z2061 u103 103) u120 120),(R u121 Z3149 121)⟩,⟨Z637,(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2351 u38 38) u45 45),Z3488⟩,⟨Z794,Z1517,(R (R Z2616 u49 49) u179 179),Z3990⟩⟩,⟨⟨⟨Z293,Z4135,Z293,Z293⟩,Z999,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u56 Z2862 56)⟩,⟨Z520,(R u71 Z1163 71),Z2147,Z3231⟩,⟨Z683,(R Z1389 u89 89),(R Z2432 u103 103),Z3743⟩,⟨(R u65 Z847 65),Z1564,(R u60 Z2649 60),Z4011⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4161,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1023,Z1856,(R u121 Z2940 121)⟩,⟨Z557,Z1196,Z2207,Z3261⟩,⟨(R Z728 u143 143),(R Z1443 u124 124),(R Z2485 u110 110),Z3944⟩,⟨Z895,Z1590,(R u60 (R u56 Z2665 56) 60),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,Z903,Z1597,Z2683⟩,⟨(R u71 Z365 71),Z1053,Z1866,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z573,(R u56 Z1202 56),Z2220,Z3300⟩,⟨(R u71 Z742 71),Z1448,(R u121 Z2523 121),Z3953⟩⟩,⟨⟨⟨Z161,(R u33 Z4065 33),Z161,Z161⟩,Z926,Z1639,(R u56 Z2766 56)⟩,⟨Z456,Z1091,Z2011,(R u57 Z3106 57)⟩,⟨Z597,Z1288,(R Z2275 u124 124),Z3385⟩,⟨Z775,Z1505,Z2579,Z3974⟩⟩,⟨⟨⟨(R Z190 u67 67),(R u33 Z4101 33),(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z969 u67 67),Z1753,Z2806⟩,⟨Z485,(R Z1128 u94 94),(R u121 Z2106 121),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z649 u69 69),(R (R Z1362 u28 28) u155 155),Z2401,Z3501⟩,⟨Z799,Z1526,Z2632,Z3997⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4142,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1005,(R (R (R Z1841 u34 34) u35 35) u164 164),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨Z529,(R u71 Z1172 71),(R (R Z2168 u110 110) u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨(R (R Z703 u94 94) u110 110),Z1421,Z2450,Z3811⟩,⟨Z864,Z1572,(R u56 Z2654 56),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4048,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,Z1603,(R (R Z2699 u120 120) u124 124)⟩,⟨(R u71 Z369 71),Z1060,Z1870,(R u57 Z3011 57)⟩,⟨Z577,Z1219,Z2251,(R (R Z3315 u120 120) u124 124)⟩,⟨(R u71 Z749 71),(R Z1473 u157 157),(R Z2537 u97 97),Z3959⟩⟩,⟨⟨⟨Z178,Z4072,Z178,Z178⟩,Z945,Z1651,Z2784⟩,⟨Z470,(R Z1100 u150 150),(R (R Z2033 u38 38) u39 39),(R u121 Z3132 121)⟩,⟨(R (R (R Z625 u5 5) u9 9) u45 45),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2320 101),Z3424⟩,⟨Z779,Z1510,(R Z2589 u122 122),Z3980⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z4108,(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,(R (R Z991 u28 28) u148 148),Z1757,Z2824⟩,⟨Z491,(R u7 Z1139 7),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),(R (R Z3205 u110 110) u122 122)⟩,⟨Z664,(R (R Z1366 u28 28) u155 155),Z2414,Z3522⟩,⟨Z803,Z1556,Z2642,Z4001⟩⟩,⟨⟨⟨Z334,Z4148,Z334,Z334⟩,Z1015,Z1846,(R u57 Z2922 57)⟩,⟨(R Z540 u67 67),Z1182,(R (R (R Z2193 u41 41) u44 44) u171 171),Z3247⟩,⟨(R u7 Z713 7),Z1426,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3868⟩,⟨Z882,Z1582,(R u60 (R u56 Z2658 56) 60),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4053,(R u65 Z68 65),(R u65 Z68 65)⟩,Z911,Z1608,(R u101 Z2736 101)⟩,⟨(R u65 Z418 65),(R Z1072 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z3015 57)⟩,⟨Z586,(R Z1230 u120 120),Z2258,Z3328⟩,⟨Z761,(R (R Z1495 u89 89) u94 94),(R (R (R Z2564 u34 34) u49 49) u178 178),Z3963⟩⟩,⟨⟨⟨Z182,Z4078,Z182,Z182⟩,Z952,(R Z1655 u94 94),Z2797⟩,⟨Z477,Z1114,Z2055,(R u121 Z3142 121)⟩,⟨Z631,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2342,Z3443⟩,⟨Z788,Z1514,(R Z2593 u122 122),Z3984⟩⟩,⟨⟨⟨Z289,Z4132,Z289,Z289⟩,(R (R Z996 u28 28) u148 148),(R Z1762 u97 97),(R (R Z2855 u103 103) u120 120)⟩,⟨(R (R Z514 u3 3) u9 9),(R u7 Z1149 7),(R (R (R (R Z2142 u34 34) u41 41) u58 58) u170 170),(R (R (R Z3210 u94 94) u110 110) u122 122)⟩,⟨(R Z675 u142 142),Z1384,Z2424,Z3602⟩,⟨Z809,Z1560,Z2646,Z4008⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4156,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1020,Z1852,(R u121 Z2936 121)⟩,⟨Z547,(R u56 Z1191 56),Z2201,Z3258⟩,⟨(R u7 Z722 7),Z1434,(R Z2482 u110 110),Z3941⟩,⟨Z891,Z1586,(R u60 Z2662 60),Z4029⟩⟩⟩,⟨⟨⟨⟨Z87,Z4059,Z87,Z87⟩,Z916,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u101 Z2745 101)⟩,⟨(R Z436 u89 89),Z1076,(R u101 Z1937 101),(R u121 Z3039 121)⟩,⟨Z593,(R u57 Z1239 57),Z2267,Z3372⟩,⟨Z770,Z1501,Z2568,Z3968⟩⟩,⟨⟨⟨Z186,(R u33 Z4089 33),Z186,Z186⟩,Z961,Z1749,(R Z2801 u120 120)⟩,⟨Z481,(R Z1123 u94 94),(R u121 Z2093 121),(R u121 Z3150 121)⟩,⟨Z641,(R (R Z1338 u89 89) u122 122),(R (R Z2354 u38 38) u45 45),Z3489⟩,⟨Z795,Z1518,(R (R (R Z2618 u35 35) u49 49) u179 179),Z3991⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4138,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1000,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u56 Z2863 56)⟩,⟨Z522,(R u71 Z1165 71),Z2152,(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z699 u94 94),(R Z1390 u89 89),(R Z2434 u103 103),Z3745⟩,⟨(R u65 Z849 65),Z1565,Z2650,Z4012⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4167,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R (R Z1046 u5 5) u17 17) u53 53),Z1857,(R u121 Z2942 121)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u56 Z1197 56),Z2209,Z3262⟩,⟨(R u71 Z733 71),(R Z1444 u124 124),Z2486,Z3945⟩,⟨Z897,Z1591,(R u56 Z2666 56),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4043,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z904,Z1598,Z2689⟩,⟨(R u71 Z366 71),Z1054,Z1867,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z574,Z1209,Z2221,Z3306⟩,⟨(R u71 Z745 71),Z1451,(R u121 Z2525 121),Z3954⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4067,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,(R (R Z938 u3 3) u17 17),Z1641,(R u56 Z2768 56)⟩,⟨Z459,Z1094,(R u56 Z2028 56),(R u57 Z3112 57)⟩,⟨Z598,Z1294,(R u101 Z2313 101),Z3386⟩,⟨Z776,Z1506,Z2580,Z3975⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4105,(R Z191 u67 67),(R Z191 u67 67)⟩,Z970,Z1754,(R u56 Z2811 56)⟩,⟨Z486,Z1129,(R u121 Z2109 121),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z651 u69 69),(R (R Z1363 u28 28) u155 155),(R (R Z2408 u39 39) u45 45),Z3505⟩,⟨Z800,Z1553,Z2636,Z3998⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4145,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1008,(R (R (R (R Z1842 u34 34) u35 35) u44 44) u164 164),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z531,(R u71 Z1174 71),(R (R Z2169 u110 110) u122 122),Z3244⟩,⟨(R (R Z704 u94 94) u110 110),Z1422,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨Z875,Z1579,(R u60 Z2655 60),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4049,(R u65 Z65 65),(R u65 Z65 65)⟩,Z908,Z1604,(R u101 Z2729 101)⟩,⟨(R u71 Z370 71),Z1062,(R u101 Z1891 101),(R u57 Z3012 57)⟩,⟨Z578,Z1220,Z2253,(R (R Z3316 u120 120) u124 124)⟩,⟨(R u71 Z751 71),Z1487,Z2541,Z3960⟩⟩,⟨⟨⟨Z179,Z4073,Z179,Z179⟩,Z947,Z1652,Z2786⟩,⟨Z472,Z1108,Z2048,(R u121 Z3136 121)⟩,⟨Z626,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3425⟩,⟨Z780,Z1511,Z2590,Z3981⟩⟩,⟨⟨⟨Z284,Z4109,Z284,Z284⟩,(R (R Z992 u28 28) u148 148),Z1758,Z2843⟩,⟨Z493,(R u7 Z1143 7),(R (R (R (R Z2139 u34 34) u41 41) u44 44) u170 170),(R (R Z3206 u94 94) u122 122)⟩,⟨Z668,(R Z1367 u155 155),Z2418,Z3524⟩,⟨Z804,Z1557,Z2643,Z4002⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4151,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1017,Z1847,(R u57 Z2925 57)⟩,⟨(R Z541 u67 67),Z1184,(R (R (R (R Z2194 u35 35) u41 41) u44 44) u171 171),Z3252⟩,⟨(R u7 Z714 7),Z1428,Z2468,Z3872⟩,⟨(R (R Z885 u2 2) u17 17),Z1583,(R u56 Z2659 56),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4056,(R u65 Z69 65),(R u65 Z69 65)⟩,Z912,Z1609,(R u101 Z2738 101)⟩,⟨(R u65 Z422 65),(R Z1073 u69 69),(R u101 Z1932 101),(R u121 Z3036 121)⟩,⟨Z588,(R Z1231 u120 120),Z2260,Z3351⟩,⟨Z764,(R (R Z1496 u89 89) u94 94),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z3964⟩⟩,⟨⟨⟨Z183,(R u33 Z4079 33),Z183,Z183⟩,Z954,(R Z1656 u94 94),Z2798⟩,⟨Z478,Z1115,(R (R Z2058 u103 103) u120 120),(R u121 Z3143 121)⟩,⟨Z632,Z1328,Z2345,Z3446⟩,⟨Z790,Z1515,Z2594,(R u33 Z3985 33)⟩⟩,⟨⟨⟨Z290,Z4133,Z290,Z290⟩,Z997,(R Z1763 u97 97),(R (R Z2856 u103 103) u120 120)⟩,⟨(R (R Z515 u3 3) u9 9),(R u71 Z1158 71),(R (R (R (R Z2143 u34 34) u44 44) u58 58) u170 170),Z3211⟩,⟨Z679,Z1385,Z2427,Z3610⟩,⟨(R u65 Z840 65),Z1562,Z2647,Z4009⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4157,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1021,Z1853,(R u121 Z2937 121)⟩,⟨Z548,Z1193,Z2203,Z3259⟩,⟨(R u7 Z723 7),Z1437,(R Z2483 u110 110),Z3942⟩,⟨Z892,Z1588,Z2663,Z4032⟩⟩⟩,⟨⟨⟨⟨Z141,Z4060,Z141,Z141⟩,Z917,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2748⟩,⟨Z440,Z1080,(R u101 Z1938 101),(R u121 Z3040 121)⟩,⟨Z594,(R u57 Z1242 57),(R Z2270 u124 124),Z3373⟩,⟨Z771,Z1502,Z2570,Z3971⟩⟩,⟨⟨⟨Z187,(R u33 Z4091 33),Z187,Z187⟩,(R Z964 u67 67),Z1750,(R Z2802 u120 120)⟩,⟨Z482,(R Z1124 u94 94),(R u121 Z2096 121),Z3158⟩,⟨Z644,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2382,Z3491⟩,⟨Z796,Z1519,(R (R Z2619 u35 35) u179 179),Z3992⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4139,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1001,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u56 Z2875 56)⟩,⟨Z523,(R u71 Z1167 71),(R (R Z2164 u110 110) u122 122),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z700 u110 110),(R Z1391 u89 89),Z2435,Z3752⟩,⟨(R u65 Z853 65),Z1566,Z2651,Z4015⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z1049 u5 5) u17 17) u53 53),Z1858,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u56 Z1198 56),Z2217,Z3263⟩,⟨(R u71 Z736 71),(R Z1445 u124 124),(R Z2487 u110 110),(R u33 Z3946 33)⟩,⟨Z899,Z1592,(R u60 Z2667 60),(R u33 Z4036 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2482640 ok2482640)
