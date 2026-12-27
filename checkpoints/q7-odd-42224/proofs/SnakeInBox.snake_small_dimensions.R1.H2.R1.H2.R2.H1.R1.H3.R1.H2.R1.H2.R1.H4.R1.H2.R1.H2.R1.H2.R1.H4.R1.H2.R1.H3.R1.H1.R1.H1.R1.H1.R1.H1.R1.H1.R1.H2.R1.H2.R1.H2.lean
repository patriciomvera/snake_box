import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2450344 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14362001487) (lf 286725) (lf 286725)) (lf 129205167055019) (lf 123709622493337) (lf 3408193)) (node (lf 1302663) (lf 12282388627) (lf 15504023779) (lf 3408241)) (node (lf 14563877015) (lf 55530236715013) (lf 130307900350637) (lf 13087473688)) (node (lf 1351717) (lf 13758931085) (lf 141304224751809) (lf 12214460470))) (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (lf 1062944631225090188) (lf 14967070931) (lf 3539273)) (node (lf 14026940557) (lf 855786745484361882) (lf 130307766132901) (lf 3416479)) (node (lf 6375612447) (lf 56630687899719) (lf 7449976913) (lf 1278019)) (node (lf 11342749829) (lf 6510223433) (lf 3514795) (lf 14362820694))) (node (node (node (lf 1122313) (lf 16913465464) (lf 1122313) (lf 1122313)) (lf 1450033) (lf 139103053717661) (lf 3408215)) (node (lf 1286297) (lf 106115691405471) (lf 9076843046387410583718) (lf 12214919222)) (node (lf 53330676293663) (lf 1477224663142137864) (lf 16712130775) (lf 11274838056)) (node (lf 100616656707747) (lf 14295916741) (lf 3424537) (lf 136352327729216))) (node (node (lf 7379454313395251101828) (lf 91880723694654925561987088) (lf 1008928926708908190) (lf 3539297)) (node (lf 47832447049751) (lf 140750441922736) (lf 1117020816129196200) (lf 14362402902)) (node (lf 123708011454621) (lf 1925327) (lf 140754200477928) (lf 13087637548)) (node (lf 1333091880732508168) (lf 8191327264458147414166) (lf 3309867) (lf 15436636262)))) (node (node (node (node (lf 1335429) (lf 15301640271) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 136904298930377) (lf 3522881)) (node (lf 1695919) (lf 1499191) (lf 15504007331) (lf 3506545)) (node (lf 102815008792731) (lf 97926681079912863791333380) (lf 130307497500845) (lf 116558433779736)) (node (lf 24741763391493) (lf 1695823) (lf 141303889002688) (lf 123157516910646))) (node (node (node (lf 1351813) (lf 126458199326806) (lf 1351813) (lf 1351813)) (lf 7449485359) (lf 1810525) (lf 3260747)) (node (lf 14027202705) (lf 102816283967642) (lf 1044961022799544484) (lf 3441023)) (node (lf 86441664369572614550798358) (lf 127008023060679) (lf 1657385143260282928) (lf 1695900)) (node (lf 15369347237) (lf 101553310987325458780586000) (lf 3178765) (lf 16644522104))) (node (node (lf 22541666230281) (lf 3288719401) (lf 9298167940976811344028) (lf 3539287)) (node (lf 1745053) (lf 105015911309471) (lf 128108608659657) (lf 12886007872)) (node (lf 53330676293649) (lf 7969930299079227113608) (lf 16577650871) (lf 13892911144)) (node (lf 127005875298467) (lf 990910679573217476) (lf 3277083) (lf 1695811))) (node (node (lf 95118293049477) (lf 106114751766697) (lf 53332690051105) (lf 3457381)) (node (lf 118209782161559) (lf 1597507) (lf 15906726059) (lf 15436144742)) (node (lf 123708011454609) (lf 1053962173398220994) (lf 141304224653533) (lf 116559775957036)) (node (lf 1044931881915957412) (lf 9076798001593970114710) (lf 3326257) (lf 2064579)))) (node (node (node (node (lf 1335443) (lf 16643981391) (lf 1335443) (lf 1335443)) (lf 90673421238057828838834188) (lf 9150593986187843240136) (lf 3211591)) (node (lf 2214731789) (lf 170427993604118) (lf 59930162274341) (lf 3408249)) (node (lf 981871590655615122) (lf 125907571875973) (lf 1067481769849749676) (lf 126454038577176)) (node (lf 95119098552483) (lf 909391) (lf 3252619) (lf 16912924726))) (node (node (node (lf 73735) (lf 126458870415456) (lf 73735) (lf 73735)) (lf 11879702695) (lf 139103322218715) (lf 3342673)) (node (lf 1728659) (lf 4362592311) (lf 61029808136231) (lf 10200743943)) (node (lf 12819095707) (lf 1646665) (lf 2023651) (lf 15302099044)) (node (lf 30239321546787) (lf 14698602707) (lf 3260687) (lf 109964048269376))) (node (node (lf 79790579942186610048679940) (lf 3288703017) (lf 1826911) (lf 3211615)) (node (lf 17044108140563) (lf 1581121) (lf 128108608430249) (lf 13422362631)) (node (lf 106113677910173) (lf 8560262142083443753096) (lf 3080313) (lf 125355600674856)) (node (lf 8486322024707295297670) (lf 188022797295638) (lf 3227943) (lf 14228676692))) (node (node (lf 647185) (lf 797232803100295312) (lf 1585320401457250336) (lf 3408231)) (node (lf 7895918115861830975622) (lf 1630403) (lf 1071986469458690218) (lf 2064519)) (node (lf 2886000675) (lf 7315529805) (lf 16980476124) (lf 126455380754476)) (node (lf 1044931881915941000) (lf 119311441764505) (lf 3506487) (lf 117661166649416)))) (node (node (node (node (lf 1089541) (lf 117661971955796) (lf 1089541) (lf 1089541)) (lf 130303739076749) (lf 9150593986187708924056) (lf 3408201)) (node (lf 3288604689) (lf 1107989974220161174) (lf 1603340847750348836) (lf 3506553)) (node (lf 14832345229) (lf 8412634141899923931268) (lf 7449927727) (lf 11544002604)) (node (lf 125905692565667) (lf 1958095) (lf 3350935) (lf 13423296584))) (node (node (node (lf 1122439) (lf 136354743648356) (lf 1122439) (lf 1122439)) (lf 16040452267) (lf 139103322218709) (lf 3473749)) (node (lf 14161240211) (lf 4228309023) (lf 1612349146650951718) (lf 11274616839)) (node (lf 14966841503) (lf 44535120437257) (lf 1859763) (lf 94569274638376)) (node (lf 56628540203047) (lf 186923151433796) (lf 3358995) (lf 117660629778496))) (node (node (lf 110511187435657) (lf 35737416572945) (lf 6376054815) (lf 3440993)) (node (lf 47830836387863) (lf 1441187619047702560) (lf 136904835670185) (lf 1695879)) (node (lf 106113677893785) (lf 1679555) (lf 141303956300009) (lf 100067101294636)) (node (lf 10920688686960707141640) (lf 122610110881943) (lf 3424553) (lf 15033983072))) (node (node (lf 1187975) (lf 1466531) (lf 8302034753247350751392) (lf 3539303)) (node (lf 153933775577110) (lf 46734412161093) (lf 7315497005) (lf 100065759117336)) (node (lf 15235063971) (lf 14027432133) (lf 778303) (lf 105565330604086)) (node (lf 102815948431523) (lf 119311441666201) (lf 3326269) (lf 136352864600136))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362992726) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 136903762026697) (lf 3440961)) (node (lf 1433735) (lf 12550824099) (lf 15772459235) (lf 3441009)) (node (lf 972865490711134344) (lf 55531042086981) (lf 139104127639725) (lf 109961363914776)) (node (lf 24741763391523) (lf 15906611405) (lf 141304224555201) (lf 13893025846))) (node (node (node (lf 1122437) (lf 16913170516) (lf 1122437) (lf 1122437)) (lf 1062946280693858444) (lf 14967070875) (lf 3162443)) (node (lf 11879456905) (lf 104466155454634) (lf 130307497435301) (lf 3359103)) (node (lf 2080595991) (lf 98530627489893313900199942) (lf 7449747505) (lf 1597596)) (node (lf 15369314469) (lf 53331750363153) (lf 3547567) (lf 15033909344))) (node (node (lf 22541666164741) (lf 26941189365801) (lf 139103053652125) (lf 3424599)) (node (lf 1253509) (lf 106115691372719) (lf 9076870068535266164902) (lf 1523719)) (node (lf 35736342700049) (lf 128107668906183) (lf 16712130743) (lf 13087604776)) (node (lf 127004935774371) (lf 14832836821) (lf 3473689) (lf 16913006656))) (node (node (lf 1155085) (lf 97318524526761) (lf 1004422578034032798) (lf 3375461)) (node (lf 100615582834835) (lf 140750441922720) (lf 1117020815994978472) (lf 15033491552)) (node (lf 106113677861009) (lf 1794243) (lf 140754200477912) (lf 109962706092076)) (node (lf 1333091880732491784) (lf 9076798002144061571222) (lf 3391789) (lf 16643981379)))) (node (node (node (node (lf 1597573) (lf 15302516836) (lf 1597573) (lf 1597573)) (lf 90671650296583557193433100) (lf 123709622395033) (lf 3547567)) (node (lf 927837191354318982) (lf 34638307581975) (lf 15772442787) (lf 3539313)) (node (lf 102814874558611) (lf 125907840344261) (lf 139104127393965) (lf 117657945423896)) (node (lf 55528357437477) (lf 663631) (lf 3187075) (lf 125356540198966))) (node (node (node (lf 1613957) (lf 136353804124246) (lf 1613957) (lf 1613957)) (lf 4228243495) (lf 53332555767885) (lf 3342667)) (node (lf 150634838016019) (lf 21206925373) (lf 1062975421309026468) (lf 3473791)) (node (lf 10805829787) (lf 7896134315035445444742) (lf 1657385143260282928) (lf 14228357204)) (node (lf 15369281669) (lf 123709085524113) (lf 3162383) (lf 2064570))) (node (node (lf 40133852274697) (lf 4362477615) (lf 9298167940976811278492) (lf 3178845)) (node (lf 1745029) (lf 864796144299262110) (lf 128108608659625) (lf 1597447)) (node (lf 10625612834976808763408) (lf 8560226109437932765320) (lf 1117028512710705334) (lf 116559507521576)) (node (lf 127005875364007) (lf 1761367) (lf 3490079) (lf 1597519))) (node (node (lf 112711552966797) (lf 97318390276241) (lf 53332689952801) (lf 3506533)) (node (lf 118209782145171) (lf 565315) (lf 16040943843) (lf 16643981319)) (node (lf 8264866511433774596240) (lf 1679437) (lf 140754468831452) (lf 117659287601196)) (node (lf 8560081976655523119240) (lf 123709622509781) (lf 3359031) (lf 13422420040)))) (node (node (node (node (lf 1597587) (lf 16644694136) (lf 1597587) (lf 1597587)) (lf 130303739125925) (lf 8265118743802991411352) (lf 3227975)) (node (lf 2214731785) (lf 1396149973036613654) (lf 195720318328900) (lf 3424633)) (node (lf 10805813403) (lf 125908377247941) (lf 1135037413527748780) (lf 136349643374616)) (node (lf 11342749859) (lf 1712335) (lf 3260675) (lf 12886425664))) (node (node (node (lf 188423) (lf 136354475212896) (lf 188423) (lf 188423)) (lf 12819243183) (lf 123709890977949) (lf 3375445)) (node (lf 10403111059) (lf 4362592303) (lf 196819964190790) (lf 10201653272)) (node (lf 14966579355) (lf 44535120453701) (lf 2023635) (lf 15436316774)) (node (lf 30239724216359) (lf 14430134419) (lf 3293455) (lf 12885549120))) (node (node (lf 79791760605864921497911300) (lf 35737416605713) (lf 6510338135) (lf 3318163)) (node (lf 30238247673875) (lf 35738356260913) (lf 136904835899593) (lf 13422878792)) (node (lf 123705863954589) (lf 647245) (lf 3080313) (lf 126455112319016)) (node (lf 1384489) (lf 188022327394326) (lf 3309863) (lf 14362001475))) (node (node (lf 647199) (lf 864788446912512144) (lf 1585320401323032608) (lf 3424615)) (node (lf 1253401) (lf 1728707) (lf 1941613) (lf 10470227992)) (node (lf 11208532131) (lf 6241755205) (lf 140754468831452) (lf 136350985551916)) (node (lf 1400875) (lf 123709622509769) (lf 3522871) (lf 123158724870216)))) (node (node (node (node (lf 872488965) (lf 123159530176596) (lf 872488965) (lf 872488965)) (lf 792728653582860428) (lf 14967087323) (lf 3424585)) (node (lf 5436088337) (lf 1107986125593821334) (lf 1603340847750348836) (lf 3539321)) (node (lf 990879889489084556) (lf 8412670170696942895236) (lf 909359) (lf 12215091254)) (node (lf 15369281699) (lf 1712209) (lf 3416479) (lf 1523791))) (node (node (node (lf 1237127) (lf 16913301604) (lf 1237127) (lf 1237127)) (lf 12819226791) (lf 139103322218701) (lf 3490133)) (node (lf 1253523) (lf 11732417495893667069982) (lf 9076870068535266394310) (lf 11275395112)) (node (lf 1318945) (lf 1477224663142154308) (lf 1728691) (lf 100066832859176)) (node (lf 88859811084653856798556166) (lf 22817767509) (lf 3522835) (lf 123158187999296))) (node (node (lf 110512261243017) (lf 4362477609) (lf 12913153249393488019486) (lf 3473761)) (node (lf 47832447000599) (lf 1441187619047604256) (lf 1117020816129425608) (lf 14227767303)) (node (lf 123705863938201) (lf 1794253) (lf 141303956299993) (lf 12483657772)) (node (lf 1333091880732508196) (lf 118211661586583) (lf 3457321) (lf 15301640259))) (node (node (lf 1302673) (lf 1466515) (lf 9445746397716005126304) (lf 3178861)) (node (lf 153933305790472) (lf 55530505183301) (lf 59930162339885) (lf 12483493912)) (node (lf 11476983971) (lf 15906513101) (lf 7449862207) (lf 12214362166)) (node (lf 129204227498147) (lf 136903762043033) (lf 3277119) (lf 16913072200))))) (node (node (node (node (node (lf 1106053) (lf 15033172047) (lf 1106053) (lf 1106053)) (lf 1053937981860438178) (lf 119311307448473) (lf 3473729)) (node (lf 1433759) (lf 12550824083) (lf 15369789603) (lf 3457393)) (node (lf 1269787) (lf 55531042021381) (lf 139104127590605) (lf 10201194520)) (node (lf 55528088969251) (lf 14832738445) (lf 141303956119745) (lf 116560447045686))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 1433647) (lf 14698569883) (lf 3195211)) (node (lf 14026940553) (lf 104466155454618) (lf 1062977070778040516) (lf 3383707)) (node (lf 4228112407) (lf 98531217785703672605851654) (lf 202317522370640) (lf 13423050824)) (node (lf 125905424130181) (lf 5436416017) (lf 3178761) (lf 15302344804))) (node (node (lf 40133852209157) (lf 3288719405) (lf 9298167940976811344076) (lf 3473751)) (node (lf 1745049) (lf 106115691372703) (lf 9076870067985174806694) (lf 1523847)) (node (lf 53328528744465) (lf 128107132035209) (lf 16577781975) (lf 109962437656616)) (node (lf 100617059377319) (lf 14564368581) (lf 3490073) (lf 13422362691))) (node (node (lf 1207006482650996740) (lf 106114751783085) (lf 1843297) (lf 3391845)) (node (lf 118207768879251) (lf 1153027620231053472) (lf 16040960235) (lf 15301640199)) (node (lf 123705863905425) (lf 1925315) (lf 136905708339416) (lf 11543371820)) (node (lf 128104447402149) (lf 9076770979996205891734) (lf 3522861) (lf 16644595832)))) (node (node (node (node (lf 1204359) (lf 15435874383) (lf 1204359) (lf 1204359)) (lf 90673421238059478307651620) (lf 136904298930329) (lf 3178821)) (node (lf 1187857) (lf 170428463505446) (lf 8634112179769926238370) (lf 3252619)) (node (lf 120409073885339) (lf 112713432342661) (lf 1135037413930598604) (lf 123155503644696)) (node (lf 55528088969221) (lf 647239) (lf 3195139) (lf 126456051843126))) (node (node (node (lf 13221798021) (lf 16913186902) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 191321466445900) (lf 3178833)) (node (lf 1237139) (lf 21206900780) (lf 1062977070777794724) (lf 3506559)) (node (lf 12819112095) (lf 8486430125394151096454) (lf 202317522141232) (lf 14362574934)) (node (lf 8412490009117514285188) (lf 1008921229322190992) (lf 3211535) (lf 12885450816))) (node (node (lf 40134926016521) (lf 35737416605737) (lf 9298154428528259072156) (lf 3195229)) (node (lf 954848893111255172) (lf 864796144030826654) (lf 136904835915977) (lf 1105987)) (node (lf 10625756950164884619280) (lf 8560262138234951729288) (lf 2039929) (lf 117659019165736)) (node (lf 6715398561535624495238) (lf 52232641372183) (lf 3522847) (lf 1695939))) (node (node (lf 918820095555379332) (lf 106114751766673) (lf 1585320401457348688) (lf 3539301)) (node (lf 118209782210711) (lf 581699) (lf 16040943787) (lf 16644104312)) (node (lf 1335331) (lf 5436448837) (lf 17181941996) (lf 123156845821996)) (node (lf 1044928033423917192) (lf 119311441764553) (lf 3408183) (lf 13893173320)))) (node (node (node (node (lf 1597603) (lf 2064463) (lf 1597603) (lf 1597603)) (lf 130303739125901) (lf 9150593986187843240088) (lf 3342663)) (node (lf 3288473609) (lf 855784546461073558) (lf 195720318328868) (lf 3449251)) (node (lf 14832345243) (lf 125908377182341) (lf 1957999) (lf 16912678936)) (node (lf 125905424130211) (lf 1695943) (lf 3285391) (lf 1523779))) (node (node (node (lf 319495) (lf 16913268832) (lf 319495) (lf 319495)) (lf 11745452199) (lf 139103053766869) (lf 3391829)) (node (lf 14161207443) (lf 4362592287) (lf 196819964190758) (lf 1277959)) (node (lf 12819095703) (lf 40136939708425) (lf 2023603) (lf 16644276344)) (node (lf 56628003282983) (lf 8043744303020015894674) (lf 3326223) (lf 13893107776))) (node (node (lf 110510650499205) (lf 4362477613) (lf 53332690001951) (lf 3375457)) (node (lf 47830433718291) (lf 35738356260897) (lf 136904835899561) (lf 1695751)) (node (lf 106113677910169) (lf 181424653697090) (lf 3080313) (lf 136350717116456)) (node (lf 26940786663433) (lf 1540282755446259734) (lf 3375401) (lf 14362894422))) (node (node (lf 647215) (lf 1499315) (lf 141302345441489) (lf 3457383)) (node (lf 18143619768329) (lf 1859779) (lf 7315693645) (lf 92369177608216)) (node (lf 11476967587) (lf 7315497029) (lf 909407) (lf 16912842796)) (node (lf 163830319898658) (lf 136904298930391) (lf 3195197) (lf 125357748158536)))) (node (node (node (node (lf 2483101701) (lf 125358553464916) (lf 2483101701) (lf 2483101701)) (lf 1062946280693907620) (lf 14832853203) (lf 3457353)) (node (lf 5436219409) (lf 1107989974220062870) (lf 130307497681093) (lf 3187075)) (node (lf 2214846487) (lf 8412670172895966150788) (lf 131407344681134) (lf 1523868)) (node (lf 11611218085) (lf 5436448841) (lf 3449251) (lf 1695930))) (node (node (node (lf 1368199) (lf 136354877866086) (lf 1368199) (lf 1368199)) (lf 16040452263) (lf 139103322218653) (lf 3539285)) (node (lf 1286291) (lf 106115691405495) (lf 9076870068535266394278) (lf 11543085063)) (node (lf 35736342749209) (lf 1477220814650114056) (lf 135255098540210) (lf 12483625000)) (node (lf 88859811120685952352403462) (lf 22817710148) (lf 3375385) (lf 125357211287616))) (node (node (lf 6198790635083801870468) (lf 3288670225) (lf 123710025195735) (lf 3490145)) (node (lf 30238650327059) (lf 1441187618913386528) (lf 1117020816129425576) (lf 14228185172)) (node (lf 106113677893777) (lf 1925325) (lf 141303956185305) (lf 105564659515436)) (node (lf 10920688686960707141640) (lf 122609976533143) (lf 3506473) (lf 15302418532))) (node (node (lf 1433745) (lf 12550856883) (lf 9445746397715736690848) (lf 3285391)) (node (lf 1261025489527685128) (lf 55531042054213) (lf 1639370194458083372) (lf 105563317338136)) (node (lf 15235113123) (lf 14832738501) (lf 210014103650366) (lf 13087719478)) (node (lf 129205167038635) (lf 123709622493385) (lf 3350935) (lf 14227767375))))) (node (node (node (node (node (lf 1204357) (lf 15034081376) (lf 1204357) (lf 1204357)) (lf 1053944579064422562) (lf 136903762026649) (lf 3506497)) (node (lf 1695903) (lf 1458340) (lf 15772475619) (lf 3482023)) (node (lf 18924945435) (lf 97926090784102505085681668) (lf 139104127590573) (lf 13892780056)) (node (lf 55528357404707) (lf 15906480269) (lf 141304157634784) (lf 117659958689846))) (node (node (node (lf 13221601413) (lf 125358687682646) (lf 13221601413) (lf 13221601413)) (lf 4228259887) (lf 999920078253867162) (lf 3244363)) (node (lf 11879587985) (lf 104466155389082) (lf 1062977070778040484) (lf 3408255)) (node (lf 6375596055) (lf 98531217821735768159698950) (lf 202317522370608) (lf 1278031)) (node (lf 11611185285) (lf 6510223377) (lf 3227913) (lf 15436562534))) (node (node (lf 40134925950981) (lf 35737416622121) (lf 8265136760400524181660) (lf 3490135)) (node (lf 1286277) (lf 105015911309487) (lf 136904835916005) (lf 12885426183)) (node (lf 53330676293657) (lf 8560262142083443769540) (lf 16577781943) (lf 11274936360)) (node (lf 127005875314855) (lf 14832804037) (lf 3522841) (lf 13423370312))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 53332690051153) (lf 3424613)) (node (lf 100615985504407) (lf 140750441808032) (lf 15906726115) (lf 15301927012)) (node (lf 123708011454617) (lf 1925339) (lf 140754200363224) (lf 13892943916)) (node (lf 792726454291169416) (lf 9076798002144061472918) (lf 3211569) (lf 2064451)))) (node (node (node (node (lf 1335431) (lf 15436734566) (lf 1335431) (lf 1335431)) (lf 90673421184014633310388236) (lf 136903761928345) (lf 3227973)) (node (lf 1140957193) (lf 170428463505430) (lf 1876069) (lf 3375481)) (node (lf 120409073868947) (lf 125908377215173) (lf 1135037413930598572) (lf 125354526933016)) (node (lf 55528357404677) (lf 778319) (lf 3227907) (lf 136351656640566))) (node (node (node (lf 1105927) (lf 125359358771296) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 191321265045580) (lf 3244369)) (node (lf 1269907) (lf 1564735) (lf 1892455) (lf 3539327)) (node (lf 10671579287) (lf 8486466157489704943750) (lf 202317387923504) (lf 15033663584)) (node (lf 1368103) (lf 14430150867) (lf 3244303) (lf 13087801408))) (node (node (lf 40134926082057) (lf 26941055115281) (lf 9298167940976408625308) (lf 3277149)) (node (lf 1237015) (lf 860289795624386718) (lf 136904835915945) (lf 1597575)) (node (lf 10625756967207516225552) (lf 8560262142083443769480) (lf 3080313) (lf 123156577386536)) (node (lf 8486285992611741450374) (lf 188022797295686) (lf 3178785) (lf 14227767363))) (node (node (lf 253969) (lf 106114751733905) (lf 1585320401457348640) (lf 3359079)) (node (lf 6715326495144419672198) (lf 1614019) (lf 15772442795) (lf 2064391)) (node (lf 2617548835) (lf 6241787981) (lf 17181941980) (lf 125355869110316)) (node (lf 1044931881915957384) (lf 136903762043093) (lf 3473719) (lf 116561655005256)))) (node (node (node (node (lf 873787397950718084) (lf 2064591) (lf 873787397950718084) (lf 873787397950718084)) (lf 130304007577765) (lf 9150562459341049888920) (lf 3375433)) (node (lf 5435957257) (lf 1107989974220161190) (lf 195719848296484) (lf 3473785)) (node (lf 14832378013) (lf 7822338331541218279556) (lf 909415) (lf 11275567144)) (node (lf 11611185315) (lf 1827023) (lf 3326211) (lf 1597626))) (node (node (node (lf 581639) (lf 126459138850916) (lf 581639) (lf 581639)) (lf 12819226795) (lf 139103053766813) (lf 3424597)) (node (lf 12013756563) (lf 4228309039) (lf 196819494158374) (lf 1278087)) (node (lf 14966579351) (lf 44535120453641) (lf 1859795) (lf 2064540)) (node (lf 56628540153895) (lf 1744981) (lf 3490065) (lf 116561118134336))) (node (node (lf 110512261111941) (lf 3288702993) (lf 6510338079) (lf 3408225)) (node (lf 30238650343447) (lf 1441187619047702576) (lf 128108474212521) (lf 1105999)) (node (lf 123708011454623) (lf 1695949) (lf 3080313) (lf 16912810024)) (node (lf 26940786647049) (lf 119311441748119) (lf 3408169) (lf 15033172035))) (node (node (lf 9961593105864873607174) (lf 1532083) (lf 9445746397716005191888) (lf 3506535)) (node (lf 1261025489527685128) (lf 1613893) (lf 7315693613) (lf 94568200896536)) (node (lf 12013838499) (lf 7315628109) (lf 909375) (lf 12483739702)) (node (lf 102816082665643) (lf 136903762043081) (lf 3277117) (lf 126457259802696)))) (node (node (node (node (lf 4630585349) (lf 126458065109076) (lf 4630585349) (lf 4630585349)) (lf 1062946280693907596) (lf 14832853147) (lf 3490121)) (node (lf 82209907429036952849055752) (lf 9076653868811560468630) (lf 130307766132933) (lf 3219847)) (node (lf 4228128799) (lf 1630279) (lf 131407076245678) (lf 12886179904)) (node (lf 125905692598437) (lf 6510223437) (lf 3482023) (lf 14228602964))) (node (node (node (lf 1630343) (lf 16913317990) (lf 1630343) (lf 1630343)) (lf 16040583343) (lf 139103053717709) (lf 3359063)) (node (lf 1745043) (lf 106115691405487) (lf 8781695141208057757862) (lf 11543830572)) (node (lf 53328528793625) (lf 1477224663142154248) (lf 16712130791) (lf 105564391079976)) (node (lf 96218610196643) (lf 186923151433796) (lf 3408153) (lf 126456722931776))) (node (node (lf 7379382255801213173892) (lf 4362477585) (lf 123710025195679) (lf 3514795)) (node (lf 47832446984211) (lf 106115624206496) (lf 1049465172316979368) (lf 14362001415)) (node (lf 123705863938193) (lf 1794255) (lf 1153058410315186392) (lf 11543273516)) (node (lf 1333088032240467976) (lf 9076798002144061571270) (lf 3522857) (lf 15435874371))) (node (node (lf 1695889) (lf 12282388643) (lf 9445746396616225063072) (lf 3375473)) (node (lf 153933775577096) (lf 46734143692805) (lf 139104127639781) (lf 10201096216)) (node (lf 8338730055520019054755) (lf 15906480325) (lf 141304224751841) (lf 109963377180726)) (node (lf 102816082649251) (lf 136904298930389) (lf 3375425) (lf 14228774996))))))
set_option maxRecDepth 524288 in
private def p2450344 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbbc18d451d8732147228fc3990a3d123617a848c88c70e5c231432f85e20cba195c2f106550cb6178832c925b04544964919872e2462448c03b1121229628b84b48ca3151419484ba8bf7036c1e845b18652264a22dc5b100ed0aee2fd82ba86ab116c1aa88a50ca116362c68002938f03ac14c49c583f20a8a4e1c54901da0a621c2c383070a087a4e0c0e907c126b63ce89ac937f09f40fe82a2937b116445345cf8b9e01da0a5c0770296173e2d5869d0b9d26ee0cf84ac80fb01f403d82ce93730e5c1c9847c87cf06dc28b84b887c30f8429983e6936f151419483e68bf717ec03b45b18cfa16c24dac7a308a61e8218ec2ef063922f645e8552936703941f149b1858a0b0c04548cf84de233a4d7c63f0d1d113e24084ba8893113c1ad8448935b1b140454191832207e410d460f8d1a183a349c6930d2a1a0a4d5c4c9097526a606980fa8b4f1a342d348bd917a0ee24d3c32110cb0cec1e7863f0c2d190e4328642934b0f941f383b108c1268e43685d48c5718ac1aa49a1926a267e4b28494933b13cc2b843a387460cfa4cdc537098923161d08557118a1a4a4ccc65908e5265e17e83bd11a6124a4cac535050d264e02d834c932310242b3498f81ae034c2c8498d85fa124a4c5c63f0ba926261fa856283830704451498781b60a3a150c2c102120a824c2c4d50951260e13682650115170634a85c08b8f03fc2d1c5a30b8d16b62d6807693030c8425948e3899a157a2edc8e30bb525fe20785628b3f167c2ed497d80ee18b434e85aa90e321c42aa497b8d1e15524bcc1c7052d25de2a78853092925d62c0856091cb076c47285da8bb31a542ec4381870212aa4b9c89f08e525c60f182db10c7218c2ec496f84b625b61d0814706820b6c4b5c8630c3519961d084728b37166c17e866492d303ac14d46278c4e0d52332c665092d259e12d804f03c603fc43dc5db0d0e170a31ac87b0c69259635085d692c70604143496181d20f924afc46901f1257617e849a92b7051c07c495989ee12524abc2fd07792556074829892a70bdc1df495189a6157a4a7c04f01fd25362068562929716042b949498996129a314c18903c516561aa85950c5125160278557128a03ea4a3c55701f2251634c85c58cbe17124a1c3110951250643185c0927f09d414d493d87420cfa49dc4810a8a0ca426484c0923f14fc266891e927306dc14642e580fa09b416782e4926f00cc01a829087830f0418b4935836e076a499c1b703bd24c628b84530a5a0f3c33f863f8d4a18fa497c27d057a0a92496c0af1257107c088492984ee0a1a2fdc5b10cfa17ea311c45d07620f7a2c5c58b0c460d52493c51708a615f2492c25f12470e9c297492189ca147411f82390545247e19488e10a6e130248ec517108d246e04a809305b52466099842308c1245e19e8097067518de34a8636922b240c045810905920a92481c1f71205244e06087169223145c292490f8a920a62486c32907d1242e21e86f292131c24483c0c90de5241624284a68c4b18941aa4903858e0a8a480c1f90551235615f88d491f304ac15282a9025a23e2131c263011523fe0e282c7052923ee26c88fa91571c5c06086f483eb07d4105466f915619ba47ec5430ac923ee207856691f308dc04548f78902129247ac1a911e7141c25348f1832e0a1a477c52d11db1a0c2cec59d0d26153a475c37f06fa15aa474c1a3050d239e20688ba8cd319a4472c55111c7167c34b48e1865215141f248df8c120b7246ec53f0a820cba187c30f0951236e0b3840d0205236600b88d785de0bc41a648d58582022a469c6690d0e18e214ec5350539234620788b890a7214c33248cf84ce022a466c52f0936232e34086a18d421992464c193050d231e13c828686f30d3c1a683790639231623988658b3a196231dc55110ca0b6a304c6090c7615422f1c6a10bc5227644e8634918709a40ce81e69183141c2b648bf877a22f642e86908fa31f4400b48bb8afe159a45cc5810acd22de36e87ff0115199e34a86668f2f1e5c3628016916b150c2b148b38a7e131c2af48b189aa159a457c8990ca922b62a083ef0ac522ae352867e8bd717ac35285bc91531464453c07706aa16b4452c69f0c49228e14b829b026a03c2450c53f098e158244fc6070cbb197c32e489d8d42195a44dc3af07c921fe44c867e8d4721fc35146738d2a19ca2f9c5a30be5226635286a2912f09d414c48958d2a1a4a449c86d0d1d224609780b301dd223e28b8526911b0f44445c6a911131a5432148878262109a442c4f3073614a2441c4f30ad922060a382da90ff1a942ff487d875e0f7a43dc6a10b7d21e603b80530b561a742d245b58c2a166603b85990b6921de0bd81d08c77168c34d42d9828e0b622d0c5a10c7521d6203856290e71c0c060872490e321ac347486f831606dc24a84b50cc621b6352866e90d71a942f54869800e00440d648678aaa0b64432c69310c71a543014591800601dc2c6869f0b59163e00185910b1d2186343866890bf168c304485d8d4218d242dc00306aa163c346862690b3155442bc69110ab166c31a83ba8b2f000c2cc859690a71a843484851833a0a1a427c15f02a6022a426c7990f4a1e7c425c2fd077121260ba820506cb0d9400b4847836e12d2422c0db07a506e60dc85190969210e070845507a1) (ReplayFast.packedGroup 6 0xcc01880fa9497292c1f24a6b8bfe22642be4a6985660ad42c94a678c72218424b4a6590ba212a3eac7d50add298e28b83210cf212ca52fc5df0b46297a530c18b0929297e13a81e1035e0a6c06780fa94bb0a5c14d813514b702b407849fb8ec627ec3924a4f828e1cba4f7c783002a002c009868c90c7096c0a389ef05b51f562bf85810faa1bec3bb87930f46096c52787a1136a051c13a85431466060452980cf05320a6c15781af05b6218c0ed4a5392b60f4431f85bc949f16043c9857f0f46051c12d8543149e1e9c28b8a510f3228e452987a494b31a8424a4a5384ea150c51981810052294c14c8a57853608ec52ac173039d294e06780eb12b61e5c2df89930d4225643ad4a51874214b434585a3129d293e3c987a3028e09d412d8543143e1e644f782db055e225c14b8a3301d607240148796949b0a6414d823b039e05cc5194a4b81da11841ef4a498cba1a22521c275033606ac34380eb1485291e1a08619148b1a8424b4a4385320a6c520c23b039d28fe24084c7094d28f60d589429477004400480cc9473134c1fb856493df180c2e089ee946f033c4ad49f98e5e031c4fc4a35830228ce13a8286946306a41434a2f89761304516c23d0a3928ae1948481127612ec11e851d039a13940b984a69117222c1e748cd84a213dc1d088cc945310ac3154a278d421a044474a2582e60a1a511c4810b6e16ec297852d09e6145425284bb05ee288618f833a943f0fdc50ec4cd0ac927f60cb81a713fa1bca3eac7d50f55286e2c986130649286630d8682942f0fdc4a847d58faa1e4c4e887a893c7002c4f14a15899a12f24eec00b13b9284e22b88a6942301240a280fe941f013c0f1499b874e229a1f4c99b07d1282e50587728b5f034c2d749ed801627b2506c0150026002c34347d58faa1ea2505c7351326282606380bd0d291f563ea87aa940f13dc4ae4a05899a280e1fb855e92df013c4b747dd8fba0b6a500c2790d3d27ae4f582da93ff02f434f47d58df615bc2bf87a3028e0ac412d87d493fb02f434e49fb932602f432349f9932602f400b49f7932627d605e86b693e70e7c45349f18a7e238a4f7c147129d27b600980150c9927ae30185c1129d1f5616d85ff0c0621ac43685c1123a1e9c4a78799130e0a3414787d50f4127a6279852e93cf051c12d82da92cb013c12d895d12ca078a4f2c3290691278e00a80130f2d278600a80130ce9277e027893c8dc7005437149d78366275a4eec01500261a524edc5810afe1eea4ecc7370b021c7a4ebc1b11241275627b886e93a7062c4d049d18b0215ba4ccc5c11331273e128852e939b14bc4e5c5d90d05263e0d8818303bd23761c685b5064d235e0c5895890ef14fc2a088288fd3131c24087e58952129c3f0c37f062d1f764a080fe8fb301ec13847d5819e06bc48f47d18316078a132c2bd0fa20b7c132898301ce1f323e8c26905bd1f3613e82950532151c15181f9039d0f8e1f083e30a8a0cb23e5c4830a791f1e142828306c51ebe38082a48ec3099413687608efb14d4152476191aa022c08482a68e47107c391874385060aa2391c3630e020a1415444bf897e14c42614701821e0d8a371c0130d6d1b760fb81f90c4a022a359c08111ad005e37180168d3f1bc434f469d8d661a7234ac6ed0d291a36360868c8d0f1b2434346b78dba1f42342c6e10d0919f6374867c8ceb1adc33a465f8dce197a329c6bb0ca5193635f864c8c8f1b4c32343c180560f021b4c6d906d1187e36b861e8bfb00bc2fe42f1807e0bc2174c6cd05d11b3e11f898e8d970e5446e46a5807a21da197c395065d0cae1ca832a865b0e5419646258db21892193c38d064d0c961c6832486470e34191432785da0c9a192c2ed06490c8e176832286d31b3c1b44015802a0da2005c00b06d1004e0098368802f1f6400b469f8fd2005a34ec701002d1a563f280168d1b1df400b46878f5e005a342c7d5002d19f63f080168ceb1c8c00b465f8fba005a329c743002d19363b080168c8f1f1c00b46258f9a005a30fc7cb002d17f6365801686c70d8c00b42f185e2005a174c2e9002d0bce179801686b30d6400b42ef85de005a17ac2f5002d17e62fe85f88bd317f42f440778ca601da001c67d0005174634685d08c271a34309461d8d3e18922c6c69f0b19182e34f864c8beb1a7c2fa45ab8d3a16aa094c60b025102ae30580aa8bbf182c2ef45e58c16179230dc6950c3516ce32f85b2813f197c04f45cd8cbe191a2e5c65f0c3d16ee34386848b731a1c33a45b78d0e18722d7c6a50b5d04a62e681288b67172c09440ab8b7602aa2d7c5b90155027e2db809e80ef16cc03b45ab8b5601da2c9c5af00ed000e2c98002931f139428e49218066263a172c07b05c9245613e891491f30e6449048d7810e23e21bcc8d706f121e60188878939309f415243c185de0f0248fc3f7123d240e13e890291ff09f447f41bd806a06f20ddc03503750c261758308860f0bac18340538062014a028c03100a10c9e01b8326864b00dc1924323806e0c8a1d4c38b0751225e2a18896932709e447848dd85e2237218bc2ef062d018601c806080bb00e402e405f8072017a1d6c393075903c601d80f081df00ec0774877846a21da0e7c03d039d073601e81cc83a300f40e84461872e11821dac2f307690c6617783188637)) (q (ReplayFast.packedGroup 6 0x145c1908b5f96be12ca4cdcb570f422d540db899b0f4a134c3cc83210a2e12e45afc6770b9a0f3a4b1c9630929266e0db8b570f4216045a587a30d861e543cd8517134212d43ad867710da19cc5a2865d0cfe1aa42b6879f124e13cc15b82b912222a6c4cd4b5d8926199c341891096b7057413782e696b315bc21b8b350ad92d5e2a085810ac622b41fb879f0f321c742c08ab70ade06045aa8581085215b427984a110961e92501c54114052d2642e8b4896a70eec5a983ce96ab16045398777169622e42b0856f0a7e150421487a70f4226d41e1879f077618cc31f85fb079e1bec190840f0f312d4e42e864096a310dc4f14b4f8b4217c25a5c57f169615ba5a6c66d0bbe283a5a5c43d0e392d261db884c968f15b421ac4ff086a15ba5a2c56d0ade140c21a4b43828e096c02783a101fe170c2e085bb0c06196429682db0af611c24b3c96312cd2c5e0db851705222c5c25a4b058afe2c1221fc1b91241070613c81c0886b1e7421a843e96270c845894b1f84b6145c58f4b418b9a19da59fc25b028e145c5284b3d9482225a59dc4390afe15ba59cc5b70cb52cde12d8a0e966b1e7427f850513c52cce24084c0887f10fc4f14b3189b21592597c5bb0c092cb6435828c965715041f7887c96531844191484b85fa212c469849a964b08d459249c585062712593c28502160a92592c17b0409148617e8321132e0ef4319863910da16dc259852106752c8e0ce8928964300a40664b1f836e0ac458f4b1d963a0b6a58fc2db096a2c762dc86049637184c3134b19896a12cc0da85b50645295e52b8896962f16e42f7431980560c6258ac54901d2226a06ac0d901aa16424d0c18b04a213dc4d04b13836e12dc588c6790be624e2587c0db0c692c36519819715711f563ea8a3296170efc584c2f9114d2c1e29f84c1097608f611e81cc960b15041fa855e8c6b0ef431a80fa960727e43b6499189a62642580c4d3081223f257fc87f0a5928e62a08a3895fb1ccc578c0c715e12bee38d80c70d192be607583b311c12bde1c5838d1556286419f48a98a5e149c1d3839f11512bd6333849295e721741de4af18e6602f433e4127823a049c23749f5818e27d2577c6b50e42229a576c5470912072425e4ab7850e09ec13c8ab695d71a84574c305031a125a573c25902860b72572c72f15c702f4063801695c309d456fc28715bb06ac0d4819b15b7193405e871895b30e2c1c7846c953b0bac1dc4309953a0c2256bc38b0722149256ac4810992129a569ca6d152a229a404c8090fb61b944534ad181a21cf2567c3b10a7924362a2890c959b267449241838306163c314c0430c51060e0c181b103b52b2e14689d7051d2b260a1859294ef29dc07e4ac7808606340f14ac5818e1a7a561c1e302de0782560c1bd03c1034606887aa94ef29dc0f04a8d951a13d430e4abd837a076a2c3c4650b0d2aee24883bc956b149c297822d12fb25f41d440d181a21e7a548c5150ca11f560d389f68dc71ffc37140d181a215ba318c25104b61d72068c0d10fa9165e15c82b70b59034637d86310f26160c3d185530d221a6c2d18a110d321974350868f11321e6c3618a9101a209242b885970b5a115c09f8a808b2f09443ad879b0f2a13cc55d85070eee1e9413a8963151903462a9869110ba1a6c2d186970b761a6432e86a10f361e543618abd0a362ad422b813f08e22a6c4a7894701fe1484315862701a2010c1de85970c1e0c2455fc18509292af64ce8526956b1e6c3ca86c3133a2a3a548c7930b061e8c2a9869b0b46284434b85bb0bbe0abc55a8a9104820b7a55dc2510eb609243cd879509e6141c3d28a8d030a06340eb892101f52a46548822b056e076c51a877695231e4c2c187a30f361e5436185ad15221d6c38e8993157302f455bc0c70f2d2ad609f8125128d18c637d85530d36168c55886970b761a4442e82d10f361e54361854d04b616242328631154a04f44ce852f0a4e0dbc559c51b114d18c62a9869b0b462ac434b85bb0d2221742ef879b0d862674159825b0a5e149c1b785170c612ac6024814301fd18c615a82b104b629a42cc85d10c620ea40278a0f03c205bc0de4a8f8a5e2a3c1d385ac885b0eec54c842c955f02f4063869c955b00cc01880fc954f17145534aab87160e44296436f86de2aa61b683be954f1a642a84aa584b618ea551c59d0cb12a8617982f50a792a7e1c5838f08e12a76021802103c52a6e1cf842b08d92a661dd8373077910b62ca864f0859192e2d5864b152f0ef41dd837308590f361e684b2952b0bac1de4a2b8a8a13245154a93827a049c07c409f828a027a306c5ab0c1a0eec1de83730611053e2e7814e813f012412e83a7013d2a461288a8f09f21872547c52f073e1872546c49b060618723eac7d50e79002e3a4800a931315044c44a8b8a0e15c2544c0c70ca5294e06d845314a5004e27a86268017002c00a80130ca51f563ea87aa949329242964a1d881228724ffc1a7032e27fa523c3a1148d2a1e0b9802913fd2a162e881bc8fab1f543d44a838ff20ca42624a8188e2148e291857c94ff14b4235857c86170c2c26484a494fb13fc2b84a7b94121cd2371c00b0dc529e617382e3058a260a53bc1af019e0a7a53ac75914e7150c2b04a0d8f6a2832538c4c5101d29be3dd83f50f71278600589e094db) (q (ReplayFast.packedGroup 6 0x229c33c87a509aa1cf412d89a70cde1a24190865d0f4211c454d8147126111ae0a4825f149211c2234c4351696266c3c9839b0aca1e8c36286c30f2a1e6c235873d099e136426a87a7065a1e643d28517074227cc234825f049619e435786ad0d5619742dc84b5035e1a9c50982f705fa11b43cf8429109b0ebc1e446af8a2e284c2be4679874213d417d8b5c88d31e641d085170a5a19fc34586811132217c42e857d05b611442348b2b109911ae1f18777086a2d2c4cd8793073615943d186c504b611ac3d284c709a61e9c19687990a2e27cc4d3867f0d16226442f857d110211444e086fa88d7266c3c9843504b60f8c3bb8b4b073615943d186c30f2a1e6c357846b0a2e146c3d384cd0f320e8433c82db0c061814303861b0b761974297847109ea114c22b893d161919e621a8b4b0f46266c3c9839b0aca0f8c3bb86af08d6145c3d384cd0f320e8428d825b0d861e543cd8141029219e416b86050b762c4429746798f36266c3c98b4b0f46050421a839b0aca0f8c3bb86af08d6146c36181490b5a17d428b87a7099a1e641d0825b0cf2266c3c98b4b0f460504361879b02920e843ca86810d061a24350861b0cba2c3423684290ae2229c2798b1d85f6124a586c45314262374501c2fb067511ae12d87a30afa11444da846b0f320e844d3868b0d06217c30d888105b61bec09d80e907c2040c18f8041067d11ae22b845304b61b0c3cd8331099a1e9c235852d0cfe1a2c436885f1632052416d446b84b60e9c2358b1d16311abe12d86af0d56217c2dd82db05ae05040a4871d1406149c27b8b0d0eb5280e361879b0a2e146c3d385ad099a17d43cc83a10cf314bc27b82ac87c710d45a5899b0f260e6c2b287a3056219e426384cd099e1cf412d83e314061aba58ac5ad0bea0ab21f1c25b0f461e643d283e307422c5249ec627009a184c193893c962b146c12d82b10d861e543cd85751406198434584710a5e05040a48b1189ea229a501c85f1102246e37d88af81821c721f1c7a30f320e8415886c50a5a15f433f868b0d0211444da886b10be217414782db019e11a41f183af109919e621a899b0f260ac45a5839b0aca1e9c28b867909b21cf40db8b11096919e621a87a70a2e266c3c982b116960e6c2b287a30d8a1e6419683a113e619e448d80c516561bec22881470afa22bc23846798a2e19e433985f30d5215f4228828f019e0f8248dc79f0f320e8428b82b10d861e543cd81b9096a06bc0db873d09aa1e9417e86a70afa11441f080cf051e17b42f7886b10ba16dc2ff884d068210ac48d8a128d4f1a9c35686ab0d42172c2dd8497068214b40c080410482079a4f9c7a30f4226d44938321111524c637d8b150f3d15661d389f287371e8c36285430a7e150436585590ab61ddc3d387a1136a0ac449386ab0b72247439e87a3124e1abc2f986ad0b9a261c37d86ab0b76145c14683cf035e0c843cc805b069e07bc1cd82410a59075e0eb80fe8d4700b418b4435886a1cf44cd87930d4609543ad819d156e1c72351c4350e7a2d2c3d1899b0f261a8c3cc83a111f61e9c49885430a821ddc3d08517056214b443f892692631a8c3cc84350e7a2d2c3d183a113361e4c2b084d50f4a24c437d8147140614b434086890d42197423889b5115a1e7c5a2c8831319280e21a873d11f6145c3d34931886a1cf447d87a70ac61a8c3cc8b4b0f460e841fd87a1064224c247dc53f099e1582337c66f0a59227e44f82da8d4710d439e899b0f262d2c3d184d911f6280c37d87a1028e29cc2b087770a7e1e9c15882db0d46249a4d3c3a10a59157e27b8526886b2d1c3bb899b0f262d2c3d1855f0f3e2d142b684f3134e10d43d249a78eb6096c0c589a10f4e14fc4718799074214bc34585df134d238e29f840311c5157e38e8b650f3215b45ac87a50abe2d9c3ce856f0a162d425b3c56d16ca1e643d2855f140b14444c5c3830add157e4cd8793168e1ddc12d84e50a06139c3ad818b13421e9c29f84cd140a157c25d84bd0f42103c18f81af0df6076c4c5884496cb15b4279899b0f26096c5a587a3074214bc38e868116b21a844c687a4969310a42b74b47910629cc2a1899b0f26096c5a587a3168e1bec2b18875081e1e7c3cc83a10e3a14bc2b7868116b210a45a44b4793361e4c12d8b4b0f462d1c3cc84d3099a1e943d3888f16af1a043508b55946a12525a3c14704b60e84027852f0b8f171c34549a7966e21d437d499b8b022d544cd86fb134e2d142b6875b09e62d1c3d28b570f4e133c266873d0f3209440c58b63809e267e4cf81e296af16045aa89a7168e1e945a2875b095e2d5c39e84df080622d44d0877696af2d5c3d085810ada13cc5aa8b4b0f4613643cc83a10642145c488866f8cde12ca4d3cb570f422d2c3d18b550f3e2d8c39e84d509b2133c3d289a70f312d8e2c08b6316aa2d2c2c08b5713362d943cc84cd0f4e1e7c5b38777036e15bc2148517096a21543384b678f4a16043cf856f04ea10a41dd863910c2220c4b14b6583a60cc426f84130a7e158a4cdc58113361e945b1cb590e39266e4cd840f0f322d5c2c08b4b0f460e845b186370cb215bc21489b508d92d8e4cd84070f3e103c4ab879896c312bc26f49a78f4e0bf41d089b5134d266e5ab87a116aa16045a588b50ac61ddc29f89b50f4e266c39e84d90f32) (ReplayFast.packedGroup 6 0x27d439548c984f223225d2cac50e6d2e8e2048b64974302fc3464b9f8cbe02f43984b9d8e3602f45cc8b9b84f22bea5ccc71b017a0a1c0c98afa972f2abc3794b9386fe0c72291c4531726145c0d78522972b1edc12a87689727145c25a812f0ce6033c3548299055e249a5c8c7b70b02208a5c7c3c9017e0bba5c6c4ef171708dc1024b898d0e02f438f4b87857a0b825c2c56f022e0b9a5c1c86d11492e0605e872a96ff1edc2b4c0c90e3d04be2298517096a15a433b40f1825e03c21a1c4bd068613125bec27f03920a6a030c06102052dee011810296f309fc17841e983d2028c0f640b585020a5c11f829b016a2de429e4969850225a25bcc4870a392dde17e852d148a1a02542c2770549278639489e087730ee4236429d8a7e2a1214ac29d05292d7e190845316bd2dd640984ff0a0a2772261c54509a20ca42614b73846e08ec0bf4381870e0e02463c19b118d2dc61d0846c96db17442c9415d82ba2db25b7c93b0f412db60a8808a96d7025404b852e8127025c049847095730fbc2b24ab7956e064c55c4b698046017a5b3c58502c20b9a586cb0d0c912d962c2856696bb18fc5acc45307a12d5e0a2825d01fa14bc2dd85c28b2306cc0d8859081df04dc0774a1f8a7e287a5a8c585131118d617e86349697036c19083d30c9217cc1484b4784f209ec3cb4b3f875e171a58ec3af07de15042e34b1181b60c841e94b0d8b4603ea50cc52f14320d0207bc04901ed22762a0889c95ff13542b24a85899e1592524c2af02760b7a511c5410ac527ce29f84c70ac9219617e88649387115445346a382ba05444d886a29333266407f49c18a8626ee26a8560936b13644cdc4030ac926064a080fc92db008c01481ec805b009401681ec927b0e844884931899e130a44ec3f71661223628b84b290ff145c4c040b7816e1eaa362c1e115862a12356c4d308121592353c27f0a8e072414f46a393060b82337c3170a0a0df42b845c787ca171c1ef465b8afa21fc4d345c7826e02b407745b58c06196434186a905b615f40a081490a36229c547855906ee11b22d4c5f10ad317341e8452b87c20f944d2853b0272270a291c29705360abc067888d0af91296240835d09fe10d651f86a3094901962d585a900c90f8e1d084708737217c12a82da83df0b6c597852a816f10d41f1855d1696266c3c9839b0f461b0c3ca879b016e07bc0a0814702921bec20784070f321e7c1d08469114e11ae159851b04962bfc2be446988560be454d83b9913a0ee20f7c6c30f2a1e6c0f783a1074e0e7c3cc840f07ee1bec3d084690bfe19e42b4846b11121aa445382b50a460b6a235c79907ee1e8420786fb0d861e6c23583d1064a03642da45698d861e543cd85690d5a17341e880d9114d15a649382b5114d11a61d0879907ee1e8420786fb073e0e9c36187950f3618fc44c846b07a203642348325124e0acc45344698c2a184c2cc8a690a3615f20f7c4710caa198432c886b0c7e217c2ef861b03de145428b87a70ad206bc234873d04b6076c16d81810af30ac451987768ad31b1425e84bf09020c7c3d2846b0f320cac19d83ef05fa1e7a235c3f7079e1e82234c1af038e1ddc19ac2b1051907be238866110be19e432d85bb0cb2186c2d18655113221b4235857d0a5a0ac415a824104b61ddc39e81ef00820cd43cc840f01fe1bea19ac5250d861e543cd834106ea229a0f7c1ef035e071c25a87a6816f10d41f1855d1696266c3c9839b0f461b0c3ca879b08a226d41fd83f707de1bec3cc879f028e0e8423485790cde0bdc17e87a5066a1e9c24084a5095213cc59a85690a4a0ec421385c70a7a013c05b81770e7a06943cb433585fa1e9417b879b0f2a1b0c5a587a313361e4c0a384690af20e8459f873d0d4e19fc2e3886d066a12ca353c52d0a4a095427989bb0eb519be3cd87950d862d2c3d1843507c626d41fb879907de1e7c4cd879307f61bec0a3839b0aba11a42bc83a108ae19bc59f873d0d4e16dc43085bb068214b4020824104aa092c0f8875b0b5a06040cf8a8d0f491a9e1d081470d861e543cd86050cb619e423985ad0d1310ac30e461790da185a337c79b0f2a1b0c2bc83a108ae114c33786050cb611cc2158a130cf30acc12582da8cdf16dc2dd833b0a5a092c46e45798742115c22985170a362374509842b05f211cc59c833a88d30e840a3825f0096171c29685170af61e9c16d896d0c0a0bf451187a487c72d2c4cd8793086a0e6c3d186c30f2a1e6c2b283e30eee11a42bc879909a6133426c87a50f4e1cf428b825b0cf2114c34483a70cde14b41918b570c26004a344c25b0a2e0acc15a8a690c260c8c2ac866e8cf3266c3c9843516960e6c2b285790f32136439e84cd0f4e145c26987a508d20acc15a83e30eee1e8c36187950f3615645a587a313361e4c235825b05660ad436187950f3614b434086a116222d52235c3a708d515e64cd8793086a11a45a587a30736159433c87a7098e1e94267873d0af215dc12d83a105660ad436187950f36269c23586810d42229c27a8b1c8cf30cc421a899b0f2611a415982af07c61ddc5a5839b0aca1e8c3ce86c50d861e543cd84af065a1a2422889b507c20f7c07480ed0a761bec14b8b3f0e7a13540e287a5011619e40468a128d130cc436284af065a145c1d082b3056a1b0c3ca879b08d6)))) (q (q (ReplayFast.packedGroup 6 0x29c2131c429050e060459b8263077529c60e9839501120e6429c827504f21e0c0e68b4f14e12e162a681d306be022403f836106ae1ea44f08929017a2f9440b827117092ff60db80db025d2fee2a183f7099a200c291880e8cc3297c3304bf987ee137a5fbc17b03992fd65f3898710052cbe597852c889f131c2274bc1978227825f9c92d0ae125562a4895497e309dc043892d05492fbe0a38be097db05242cc4beb840a069c36e4bc1832e069c5e04be9836e0a4a5f3c395072e0e6449c828d051e203c0d780cf07d12f960cb81a70c492f8e5908a3297c31c1c4f2c35f06c20d5c4f24901920227825e0c0bd0c492ec6350898c972724b41544b73872a02241cc853f0976144c24481cc96b7154c409444f872a0e6429f844e94ff0a6c0568624944f10f44f04a1581a60a4208dc11b02162ec21f4c54507d1279606089e093030304383495b888610dc00a49018b06058421e847a91e315fc43dc43d0add1d865ad88d517811d0e55c899b065517c620483f5065516864ae86670d060e8429245098ea61d5428b85510d26149a1a8ca27092909ae4c082da84c716842ee421b809e0bf40f085d7042f1a8424941f9809e078443d80fa83330a0c4784191823a229a051c4e50a7a131419483b480d714fc50a401983f201ac10d8009001e24040fc806b033203241358b9304c62f7c42084f305061d8410b81910f8620ec41181f914661e440608715056228cc3e1801905061e440e980a3107e06dc2f840a38f861224266817f046209cc05180a90e8614241a88649105a10242d180db12b620d22f8c28314661e443e1801913ca09040f0804103a60a342f685ef0be21a842dc85cd09260bdc3a188a5107d1d0e24484cd02fe08c413980a90e8527962ea886b13ca24e441f49e58bae1a842ea863f03a61224266817f046209cc05180a909260bdc3a1c509069620b418f88448a130fdc4f243358c061a0c53f82da84d707e4035826a84c707e4035821b0482065c131800f001224040fc806b050608842798bdf066906463ab819102120aa219ac5510d1e1a5c43585bb0a4e145c41f848902fe06bc0e483350f21098e131800f001224040fc806b0f862f7c135c1970441098e00781f900d61d8410dc197043501ae03589c48323003c0c8826b04c5122e10f821b09e6060424a421990a6125a0ccc1990432088211fc25b0e9d0866280850880d707e4007800912020a0c0358067002a23542458743026224541668b73047e08642784bdf8a16140c00a45098a1200525cdc3fb081e0caa4c5c98b0ad90e8e02683a2920304343e38900973309741248a1293d729f42b8850513dd176e2ab85db141d0a8605e8bdf17362e640638afb0e7627ac0ba88c70eee0a843c5875909ee0aa44968a610f221a842b786910b02153c3c749af935e153a5cdc0bd1735233617e88cc97bf2e6c1434bdd84061d0a596c10d023503de0a280f684030afc10082a293d702f40cb868c93670434152462189d20a8a2f5c3b31365173e158878a829b173c0a640198ff6096c02783b7102a1bbc3f38791056227ac09e8143165a06cc2cc86150bd60bfc0db87fb009e20fc00c8a0f0bbe177431085c5067a03ec06d83268bd7275c07d85eb051d00660c08019031a1fa441d4b2d83c22cb42ea49eb84b627aa5edc0bd11922b125ecc197034e1a7a5abc0fd0bd60a4a213c10d084d2ad601a8ab495df012457744358a7e10d2337c1a30cdd23360c588cc800f00340034513872a0e6425f450f8a1e0d7428945b588a616d2585ca9d16152ad65558ab48c970e3c3254aef874e2d5a454caab1151290e1c8885a8cdf152452140b58a8e02d218dc66f06352ace1c88ab28ab30e2c2ac49c3871e270a2c8c0350b21035601980d4937b0e3c4de4a13871e284a525c72715dd03460e980d09383152452541c1801e07021e2c9c1078925862a48960926314fc498430b89020c2a50ec53f1439237601b88dc8d6701ec35949698a9225a24fac0c913e92abe0608aae942f150450b49ed8ece27b24f1c79d13c5277640989dc968f09dc5a346cb807e1b2a197c03f065d0cb601f832c8f5302dc3d44bd78a6a2c9c42482a297ab05ec0e744638836118a5e9c05b06f107c62ef81da83a307c411881d0979f2f3c331430f8a62134c1874bd18a0615b24a0c94101f12e2e098892c969f06dc5a547af969e261a1eec60305b50f661ee83d906910a1609c842108c1043e15f82a902ea0812003c10f050a004400383670f5e2e2c1544bcf864218fc1e94bcd8a62129a5e5c2bd04fa0a5a5e4c54901652f1e27b82450a4d2f1627f856c97870af45e148a3975a228a21ac481097628bc1ae84e508690cae01f832a978709f449780b305312f0617082e304ce05723f0c51716bd0f1626a88b11376068c298896d0952129c1e287e092db0024011896d005607c42548231090207425dfc489038612f255cc5411571070600881c096d30bdc25441e983d22da2335c2fd162219ac24b4bbd88a60f3a5b4cb6903d92eee015831697731cc40638b9e976f032c33a4bb58da61c9405e80c70382191a578c73311922bc25d9c8c9017a2ec606386248cd717343354baf817e032c34e4bad807600f414d4a5994b21a02078c1c7053502ce05980f0975723245cb48bb881222ea5d1c4d917452ea60648674974f) (q (ReplayFast.packedGroup 6 0x1a72465c0870dba005432f48718eda140c18a484f898e2cca40bc1c90981204e12d89a6901f133c26c832c901710dc22189dc900f13fc2554803876614f21f5c28116f10c4e1f5831310990c5636e8087002a005a189c31506260da436e801505dd1ffe0e488a28fdb096c46f47c9802a191a3dac03b007e0f923cec03b007a0a52351c6a30ce51e0e40d843d0e551d9e3fd88c10ec51d8609280fc8e9313cc394c4290ae10f7e157829481df03bc1ef407f80fe256a383c07f0ec11b6603f88ce8dab01fc5ef401980fe0062351c07f0d4514ae03f852a82bb01fc0ae467380fe29e2325c07f1305005603f801484cb01fc132462580fe26c22d4c07f1349144e03f891488f701fc46a408b80fe022a23bc07f109d109e01583c886330f244758318847308e428e43818762109a013c02707020c5a200c56f087610c45e889dc87d309f414d439984ea23a21cbcb110c9217cc4c3439588a616a21c9c98d119614921c4c57f13110d8659782da86bf14d447443578b0215b219ac57f0ac5056e00f8878822723a4428851080ff1ca45d9807f0e91017e02f81e681130c841e74087818e278203fc15b10260d7c1b0835702261ed403f87830aae1a3c43589e30112021c5fa8706810f09dc1af808706c202ec060892902222f94087c10f054902261b0835f06ae278c13b8087055e0a9419a808903a601fc1b0835f06ae278c13b82af05462fdc152815b10261e0c2ab868f10da21ac079889107120a4406d8577100612d41ca880e871301fc1b0835f06ae278c13b82af054a03cc448808903a60a8c5fb8783056e0ae40ad88130726201c2ab869b0b461a3c31f86d5071206dc145880f01ee0e542c988030c26114c1ea894506490e561ca839707320fa21c9c1130f6a205c1af836107260e5c1ab890086ab14442b8407f8f3a044c03f87b483230a5c5e48294823713cc107407f857a09f415182a50db20224043807f06c228cc0ba80af17d5044e40b815b10260d7c1b0835704b606443c18355055e278c13e82a50546155c34b85bb17e22784089811a842b10a41dd411b81120d842b884f30a4e145c40785470802081410a811a88030e541cc817d02f613121aac81703221004232815b1026096c3e4838906be0d841c9839706ae27943838557154a1a3c34d8697027604f40a188990bbe16ec4f0843d08f2144c3ff847710060fcc3f6804f03c22b0c23d85270a5a15f41b8835488f71b541c4847a8a27056c40985570d2e16ec34d85df0daa0e241fe85710fda13cc027852703c22b0c23dc5170a362db40de447787960e5c1c9815b102606443c1881713ca2a9409d840106ae0d7c1b089e1087a11e42ab86970b760e6412d8395076e105c23b880b0ae213cc2938517101e151c24089aa88ef056c409881708020d5c1af836113ca1c1c55289e1087a050c09e899d02b6204c2ab869115d61a5c2dd86a110ba1a3c31f88170802119412d87c90daa0e242938abf0a36035432583d0889f10a442c440182b6204c12d85570d36217c20082db17de201a200c15b05a20d7c1b08357055e16244f18bf10add06460ad881305a2205c044808705120b340c88871100e0ac40ad881304b61f2436a83890aa222542da8be710050646158825b07260e5c227868f0d3621b442f85df123a0b6c407813b03221ffc21c847908020ff41f587070fda144c4018a71050d0646158844f0d1e21ac12d869b10be0b6c09d86970b7618fc1c98397076e11dc23c8be7100611ec20587ed133a096c3e486d5071214bc293809b073a146c4de819107a1144e0ad825b03a606040ed81af0a2615c425084e288f704ec0e9835f06c20d5c568827713c20a8c1438b27005205d4312447786be0d841ab8a26889f056c5ad43358e0e030405d8110839b2afc0de415b902e11dc0e98089039a113c0ad82751466231c0d5898082b70734227880f02b615fc403847b0f6a1e0c4f28707028e2c7a0e6c15b0afe201c0e6876708f61ed412d847703a6202c27b83350f060ac44e9880f16e613343f683a10a5e1a2c42f888117c10cd61b083570a2202240438275146600a40d6817502e60a5c1658bf3055107361af836106ae288c0ad88170afe201c23d87b504b61e0c15881cd101e06dc28b84b50ce61aa419a41cd82b6205c2bf880708f61ed423b81d3072a02241cc8b73099a264c3f681cd098a14e41438be501762d0c3834a23978228ca4c0c1cf14fd1b7605e89e088f711ec0ad447782b611dc3da847b8b02205a23bc5430a6a153436c8089010e01fc16882cd0f520a1c3be82a3005202bc36e884882b70d7c1b0835702b62782131c4cd14a9056e23b88b502b6201c1318803170a1ed412d8783056226e44c0447782b6201c1318803170a1ed412d84770f060ac423d8707137322044b3c5ff0cc321ac4c3447b970a1ed415882631006114c12d87c90daa0e2420784070fda1ffc1d087e108d616d4407861b1112113c421880b05fa0d04234804d114d11de060827514e6056c4038bfb02b6201c13180c90825098e5c287b504b6150451183f707f61fb4383804f10c6051c52882b10af61e0c33083e282b72e143da8393072e2624401826302b61c1c23d87ed0812045c23b447b94e204ec4b342639312200c5c287b507260e5c4dc847b08120ffc20687ed0ffe1c1c1318a718a6a) (ReplayFast.packedGroup 6 0x12b4240831f09520bdc01583bf063618cc515863f177a1c2a1a3c10103362e5a02ec379063a017405283469027299430086570d0229fc4d28ab31025222635886ff0e0a0c7c194870b177a22242da4c11820216245a488590e2512d611584b4981f142c5064c0d8a0a15c2605c443086e2832521c39f1485302604980fc83d701040f54c07808603fa2f5c5eb0281301626c88fc965b10dc5964c0386060efa600c42b073e11ca125cab3114e092c3934bff8a2e1abc2be824b8496119c0f74a818cf20b6c453845715012fee5f8810d119d2fd62218437119d2fc62218bef8a1615c2489c50712252fb6026859097bf145c43684b2900f120c4034b9b899612a25becbdf0e592de63c387e10efd2dce4648b7896e302ec34f4b1b81821c62589c725113a1cb2584c0c10ce92bd628b857c934b115c4d24a7f82920b6c04e847294d723245be49d3919229fa080cb73020124fe05d8674922f0e441c7857c922716242b945b98b7614b2235c2b10b7211aa080c101127d22562298b708cb70a8c32d82a8911722544704101818a0402256c4c7090214fc11e8a2f09fe28fa188c31109591aae3558011082104060808b2e80d7133429f806b0982145418f888b0af9210e12f82db0c06186c48b41018202244a393cab30af91aae13b8411050e05e40ba853d05460aa41d8865b826204422f5c51704b6114c22b82db06c217fc1d083a710da2c621dcc1750d19050612d851714d60b6a080c9d307720404060872b02821144229872d0a8217ac15885b90e6627cc50f87310e4a23345f887188b7316e449c414181821cac08089d307720502234c1970ce9050639087270d6a0ac40a0872d08d61ccc29f856504b613342da87251112210c23441418e421c9c35a83cb04b611ac3998a1f02821c922dcc5ef0b7206dc599446985621d2432d846902922aca32cc32b0fd111ae15885170afa1aac2dc891c82830ac43a483a10cb605040a4846b0a2e23742cc83a114522dc432c861b16120cea511c3b10221274e060873701821cac39a855310ae26de21489b0924f066c0d58694913f21ac4db8895819e0a3a203c19b035619f2142c9b711c2246429d8284820304041f8c0c10e350ee6060872f01821c7c1dc83f1076e030408084068e93096c44f83e2880f1c6c20387170d6a1c9c390872d0562155c44a8b1a877303041dc872e882309dc511440f8992120447a43b981821c7c06087170182040420887371736103c1fd854d0e36101c35a87270e421cb439282b108a62c4c39987e90e620bf412d83a10b6a0ee43a48af48d1305045f6441181821cdc06087350182249c15889d30796104419886890e55274e06089d30e590a4e01980350525274e2a9868f124e274c1fc872517de1c645f9c0bb17e3030c4c9867497df1ccc2a2872b119a1c7439889b1090227941d884470b12262a493c1010e351fa629f84c70fd11a262a989270d1108f626084bb02e608f20a6c09b02992c1e250856c93cb09dc29e49d390d60ac449c47e989022c1c260800902e61fa24b0c09912c11a261e585530d1e18fc4f28bbd071a0c944e986890c212fae46e8a0297cf1dbc17e876297cb06ac0cd865297c30ac43bb42198aaa0bf410c45b78b6e1a5a080cb73020129c608a82a8944f15bc2b6862110152896449854e9347268c2a742cb807600f404080830f3a0fa416549a396b61a3a295c087062d148e4d184b889e3120c2784101818a04021efc5230f7104061ef8101016e09d42a1852b144e28940088a3302f205d45384bdf8e661f843924bad84fa06645d68aa087bf0f7c49f4bd5824a0f421efc3df130514ae13a8547144e0a1c0088009091205d42958a718a7a0aa4528c42507690f7e1ef81010176030406187330a56154c347863f14e2033c4d58a508a57151c074852b13560bc2142c28505490f7e49f88af130612bc51280c1095e1544347863f07be1cb2512c27d0a9203a45208a2507d1258604e847082f709f40bd43eb8a760fac4b046178c2e0cf25e4c0bb0186005a5e0c19303421a1a5d9c19303421ada5c2c0c10e652df605d80c30d6d04065b9810096f302ec061868496e703045b6c8c914a12d6e31f83ce935f26bc1e84b338aea12d2597c0c10e3d0406080893f81821cba080c93f0a860402526c0c10e55256e0608736927f256c06087350aa61a3c31f893f07bf114c1e880cf018209d414380bb01861ccc33a892702e60f7a49fc0c1127e1524396493f81821cb413a80e91499040613a8287020224fc0b98a26948309f41f48a410531101e39a84070e552b4611a8bd482f705ec5684b1f86421c921eac033006e0f52493c68f1132249a58dc25b0b6905ee14f817b05452b4614f82a3046a073a53fc0bb01861a1a53cc197034e005a538cb590e5929565ac882c94a302ec0618674944f09d45d68a238176030c5504a1b871a286a4f2c63f13c70bb45de87d28dbf00cc01b83d30dbd274e34c865d0d1e18fc2298bbd117a11b4192836d163526c62c4856e9357151c5be49a5828211ba4c1c0c10e69260605d80c30d29256e06085470176030c080893f039219d221ac4c7086907c60d781f10c79205e24488168fff00443ff4915817e032c5504901805612a2467c087002a233a479c02b095523ae0b18155011523564058734833f067c47948cf8dba))) (q (ReplayFast.packedGroup 6 0x12445342d985b2195c39e43db853e151c2a4882885b3051c31b82b3056a0ac440a86f110821dd439b87910f561fb415685f708b60234289420f820200cc1078714850b0664504420f841e1d5a108c89910be19741c0420f828e2a9442041ef8dee03f60cc8aae80d70abc1588789009702dc13a8a8503de0a8a019c04b00661cbc07e806b03b3232457140fd855e0ac43c480b704ea2c9c10882a280d700cc025806b02022c0c10787a30e9e09343c4872f01fa050c09e846b10621e243a787d7100a076441784f704be283c56381db159617b42f7885d0b762a6455a425f8baa175c4358aeb1595076629f87890e9e1f5c40284ad09020c7c4f2824b04be209406d81d907a6010c32485f31595097e2638a2b0762129418a424b888630320ecc0db161a0f4a07ec7d7100a0b6c2ff860310d617042ec80fd0092010c56540fd81fa076406780db035e06dc4128831123e283c3f9420f8e5e150c13a8a33017a2b940ba817302f2066c14d88a3105e1d3c12687a30552279427b811507b60d442b8883111f2131206cc94105b5012e019804a80cb2324572404b9066154c348885d0fae2014216403380ca01ac0258033055e0ac406c80b683df02bc10840d984ee0a8c54280af04222bec047c175050d00ce05b808f028e095416d86050b7600cc24c84291599023e13b8209028e095416d86010c06181c2f185c10cba03fc07c80cf01b212641d382590126023c21484530ae213cc0f7820f0a2e07cc43b82a9015e092c4648afd15f6071c1f4424b84be1cea06cc1470c06170407c80cf0c0e19746008aad0bfe226448b8277102610a42b884f301b223241748b9d17fe150c14d81c715f90366214857109e6033c48b814704be1dec39d85eb0496218c3c680d90efe0a143c3425f84ee150c519829b059600a40b981ad154213fc28280070db900ce0a386030b8203e406b86070cba30042ff8899122e180442e8033102610a42b884f3152a092a123c9171595012e032804b055e0ac405b827705462a1405782110eb2271457d42118a8628cc165802902ea2a82025c06500d60844025824684b3051c50882590b820f72025c0b7085215c4279814704be0e9c16d81ef0bfe180c30385170b821974238845108a618cc07f80f91422012c06782d90ea61cec3a6874507ee227a123c06b00ca091c10842e98e4202f406382e8848f10a405b857109e609dc0a3863310160b6c2ff86031132170455680f9048e033c48b842b028e218c4218a5301ae11ac12587df0fa61f14142c3f70509210e48b8277028e1dec3ac871b0d82092c2f58199017a031c06c88771541202e05b827704b6091e32b88c91646091c14346578e2e1ce40cc80bd151118ce13b85431466094c014863304b60b6c30185c10bb203e4067829b035e076a319c7170e7202f45d6449984be0e9c4b982da8423084405b42d991922c4c06380bd05e227ec34283f707c1094e4648a330e1a091e0148ada8423051c108825305b2091c04e809513310b6635e8b2304b61ae2129c2531349091e108827705b2091c4648b23050e1d640148a530c9a1dac05780b10a822a141548b8d13c90b6610882770a8628cc1658029048e23244288aa1015a02bc05883e9055227942778b24848f091c129c8550cad091e0a38a9f10260b641238741180218ca123c247162900ce0198031006a2d5a108c14710260b6a08dc917114d019624c82b1055e01ac0a386371016219c421842b08520acc15a82af028e154c34d86990b46179432e8a9f02360b4c129824d01fe01944448277054615c40f984f30421046e2a9869b0bca168c21482af028e244c50880ff011e046c444c8890e39244e0a385530d32197454f869110ba1a6c2d1842b05660ad45694889956e1cf2032c01b00c9046e13b82a30ae207cc08d486789320ac4157885910871e3c3d482750e6a1624513480b936e126415882af10b21e3c3d48773137e23544d8470d84ea214224cc4990e6a126403581470aa618dc347869b0d32226442f865d05b61c3448b842b0e420e0224cc06b0b121264405877304aa051c16d8b4910272154300480b8ade2f4440544998b12051c2a986370d1e1a6c34886991132217c350865d05b6204c214842b0ae60954279891707021d7c48984989027051c2a9869b10be0b6c386c2550d13154c34c865d028e11cc348885d0d1e226448b8867153a2aa433c449985d612643ed4679855a17e431546378dd62a9c556463385b619e412f88a687030b6c12f8a8086f310dc1c041f1815a2cf44b4406b82021bcc18d86f502021c34608837903e21bcc21486b10dfe1c1412d8aaf118e1c3c31b870300d628cc37c846b0e2214fc24484cd111228bc25d84e50ae101ae12d81010e1a18cc0cb817302f21c2c37b845309ee01ac1a887108c6f096c21583a105fa2ddc28d85171452189c34486130e92114c509832710850de615782b10df2150c13a8897052e0a1c056817300521a720f8c10103e20d1e5d586f48637232455741f19822040438686b10dfe1c1412d831b0e1e0d1c38583790e0618cc51987050dfe1ac412d83470e160fdc2a086f908d61c4426688890b8e14dc26081f1077518ce12d8101143e1c441a884f70b6b27f437b4379909613d440943478b6a18dc1dd431b82021c341a381d314661be42358711098e) (q (ReplayFast.packedGroup 6 0x63400c8351043618e432c877f0562145c4c380b70bde2c8c2dd87d30ec518e632c87f084370d440c6801904362e7431e866a843715fc28b87d70ed621444c9821b04f615b42b786850a061fb21a8c019031a180431c870d0ec6095427b83510c7b06044024639831a148428b870d0c7118de00c81f90afe262400c818d03f2196431e8637003215fc1908bdf0cc62d1232cc4d9117518de25786370e0518f65b9870a8c731f5c3b5460188123012019c13d006507e612c818d8c0206340fc80190afe15bc2b6898b086213fc005418d83f200642bf818d132218060fc8019016e15fc43d856f0ada262c21882770c02140c36e865b0c37084c49446018a2213a413b82a9015e196a0c6c01903f218040c645ed8a0a27b21dfc6dd010e1f220c6c18d003207e42bf887b0e4906362f681f90032196430d81f9031a00644788730831b00640fc857f0319086e21d850b0ae50636027825b15ee0bf42b7856d085213cc4b28a19031a06141d2821b077e06cc31e86390b46218407d88131241186e079857f0c361e2c41b854304ea26243ff8bb88c37186c478871a8c3728cc0c0861a8cb317b4027801903f215fc25784df160a11ac32c8a730f15196617e8a730f0e21fc19086168bdb00640fc85ed0c0315fc478856d0ade262c27f843113c117ce32c83f5116517b600c81f90afe17b42f9853f129917ce26f88e68bdb006447886f28baf177c126862910be168c2ef8ae71586035407d459f8be61dc21cdc13d15910cf65618ac0850b18f454b41f9850a00641db81f90be220ea0fcc019050a1d5c42b81f904b60cf430082da867b1d5c19e8019050a215c0fc88630f22096c40a87e70dde050c2eb85ed0bde1a842cf8867073602da433c25b028604f40ed81b3151a16b22ebc0b7102a1f9c1cd88670bae1a8424a887389ea13dc33c4867958e2b2a30dc2fd166e29142eb439b8e6e062c1cd433d80320a143ab885703f2218c3c8825b076e0b5c30185d90c36219c41d84c7090221cc4168a2b0ff610d40278b37063e06045b4833c90e7259c16b486784b60b5c300c601016d0b6616c87368c031cdc300839b87361dd2300c6010d42235a431c25b0a7e0edc2f88a1d10761fec02782fd14be19b45198181092d07e612d853f055e0ac405b879104ee225c14b8a1d019e06bc0fc87fa90af256c38a481385d6124a2f8c53f13e61ab42f8843486df00c41b7881287e30fc437c4843809e0782139c223044207dc13948138092013c4be4523806e00c401a852303c10a161428757107e11ac3c8480b906e1e8e4638afc8be7066457e451384ee28c2142c757107e17cc00c825b016e03cc2a183b7050a109441d8b010ff6013c52f8a63105a1cdc2898969118e2e92142c27d0a861dd41428a330052065c06680ad148117ce00c87a30be62c0443945f391561c5441f883b04b610942f987748f47006419887a30e2a030406180bb118e19d23d1c5430f46103438a4805925202da3f6c431010d07464c1871280ff02ec03f402d83a200b21afc40d06be2bfa31bc40d01860edc197863709b22f4a3ebc7d309ee2ec434047d384aa157a3d1c4df0ac91b562a1840d15fd1a2649480bb061119260c0895900fd18de05d88c90c8d18ce060873085db0bb425945f3946602ec5ec457993ca24a4058802905e512f64c08175054512e637d8a8500520a8c05781750d39129619083d3168212e2212c18b09ee0d421c0c717034219d2184c1a317c904062a3897880ff01fc0ce81930342193203fc739034e065c329401982020064032874e8067050c2d6401985a2040400c88350f461cbc57289b100fe04545ee4019820200cc00c818b105e0604519878903a620d423588310a7e28fc263848109fe141418a80b704ee279447c8425097a2a14154823b17ed006605b81010eda0c2400c8ae48613040439741fb83362412019c10105a20edc019883483af183c18441018af217cc08081470c6e075c2a9868f0d22226442e8917152a07ea0ebc5f303ae083e3aa8735119228220fdc1470d32197434d885f0d1e226442b842b0701075e10785790be6040416881d7136e12920ebc1471082154c34d885f0b46075c4404119823210dc03f86d503f608822f9c5f3016d0406107818105a204041438279172d17ce2e0820e8af3083c0c085c10af117ae3ac85e38e3602f40cc8afa8b830604494420f85a20edc019820f07d31d5c12ccbdb0e6d083e16883b7041e096405b428593fe0a1a12cc2d1076e00cc10781010e2a17040a388150fce09dc39b8513017a0a1c014869f04b200643ba824d1102036414280cf0f22150c1f445c1855e0ac43d5879104ee150c14b87370a2709dc5438286895b02bc54244a59026279a24cc76f03322e7a142c5ff0c060a142e08c06850b21ac5654211850a1dca107c1010066083c10882af05620f7410487150de221043c887ab0aa609d4347869b0c7e168c24c8a55019e1cdc14c88ff132a00a45eb449984ea152451b829887bb1dd43d587370737066416cc0bd158903f607e86f68423084438a81471082154c1cd869a8423084438a4285850a1cd2108c1470c6e1f9c40a88410d12154c215868f0d36084434c40fd8df603f4379420f820200cc107871505b21d5c12681470c6e0acc15a87e7102a21042a9869b0d32177c32e8c0103c6) (ReplayFast.packedGroup 6 0x62c4b287f9065213142448a0882f70abc54280230a8e12bc15982b504ea01fc12d80f301661a9c14f81af007a05ec2a9868f0d361a4434b863f0b46177c42e85bb03c22aac057804f1542031c16b872c82f7008c157807f01e60634076c0ed0e6902e605c8a5081db2a1405986a71411008e01187a90d8607bc3d34023855e00640c6827503a6178c011854902f600ec07580ed072e154c34d85df006a07bc399843d1366092c53e8087002a2a82076c1d3055e008c2a48275054607cc0c6807f04b603b42a9869b0d2e17942ef85bb006a2aac0f78837043607340c584f7041903b60e9854902f603ac0768a85107a20e42128773138a26fc246869513ca031c5114023855e09d400c818d00fe096c0e88023091e0e5c2a9868f0d361a4434b863f0b46177c42e85bb0dbe2aac0ebcab1077a2a640eb8a6883df096c03f85530d2e16ec555869b0b461a3c43682b3056a145c17681ee872f178c39a832f887a26cc1258a7d13b9008e0e882af03a609d41518ad100fe03cc54280b3065e0acc15a818d09ba008c41e880d07b6154c347869b0d2218fc2d1885d05af2ac454c85f109720f3a011c5e305660ad41578019031a01fc12d85170a46008c2a9868f0d361a5c43685a30b760bb455581ef8a4e14b41b88ab1114d008e54288390ff210943b989c5080202bc34a802b00460d2c23a834c83a30abc0e985e304ea0a8c568807f01e62a14059829f0a62063412d83b7066213840e888f505aa06042ed81ef10790b5648087e483df01fc12d804f15ee0acc3f1882b0ee6298c2eb85a305aa253a0e8c07f031a096c0e8883d106e176c0c5859e83a301fc12d804f15ee0064232818d0a2e07442a9868f0d2221b442e82ed08590746415883910fe0c8417e8616829b1e9c3d28b6f0f3101fe16b814d018201fc37d414d8de604865b6871680ff0484060807e82430b5c38b8b6d00ff06340e886090de607bc2f186f3003210f43588121031a01fc0e8846504aa0b6c2b884f30aa21a5c2dd85270a361544347869710d616ec08e814d0a5d0b5e00c807f0bc60edc12d82d703f2154434d885f05b604ec457890b01a10b5e12d801908ca01fc2f1818d024207442a8868f0d361a4434b886b11320c6c42f86a10b760a4c48b82d705b604740a6852f09e609dc1cb8571087a10ec21880bb0186278432d82030ce9047608e828e872f1bfc3798aaf118e0e5c387412182420fc218dc86b03660a320cfc5450902200c493412390d6048c14740978996025a090c31b0242067c0e980c1125202ec4648380833f067c18dc8af02431bec2f186f300fe0c6c09040a3890e028a335c251084901ae168806a8beb151c2fa45b189a216c2051c367014519260e98648829b0e2c0a6463d834a25b22fac27f0ffd16c61fc85b0897b12045cd44b9806e286a1aac547102d0b763658742846b08d45fb419f8bc601fc090819f01822fca0cfc27d018217d449480bb0592030c33a8175118e0aa432d892b06b60d9c1aa412184fa063400c84650e261bcc37a843d04b61544347869b0d221a5c31f885f0d4216ec16b82db0de61c1437f86b10ae213cc293852f0a2e146c0a68711024204742a3839707a21c3c385824b14fa120456788ce812f12040cf407f85620fc448d8097097a0abc03f84b8812f246c25e85e30032154434d86910d2e177c35085bb012e0b72169c43d087610c438c89bf13c1025e16982af04fa0ad431c8096855b0b4c15a82b3056229a422d85d10bee0ab41b5c42509ee2afc0c58abc812f0a9423286f30dea10f44d9857109e618842978bfb119e1bdc1b585050e1e062c0ed81e3140e025c55a42dd897a154434d85df006a12f415a82b3055e178c00c82dd0c7303042fa42dd88ca1c1437986f5087a096c2b8855109e61a6c34b885f0b760b740a6852e806b00c401a86b904b6078231bc5270a5a0dc41d4407f83a61a2449480c3119201fc05d865f0c670604300c4f712ed12e613e84b88beb09f454282a301761e7449480c302ea0d8c088808501ce1f3442444b9897224a225ec2b1031a1c4c3d4878f04fa0abc25e828686bf0bdc1af45f195262b4a2f7c547052d01fe03f8a328bc71f9c40a818d1082006423285cf8aa21a44234c85d0859073615a82b304b6154434d85a30bbe0abc16a8a77009216b42fa8a690ba20ac434886a1055a062c27b81cd11c906f655f852f037a0dbc0f0439790e62984297849306da19e21afc4291179086e2cf87a683d307a43ac41f9831a1c4c0c6898283d3178c3bb41e588d21c620c6c18d03ca00641db85f10f4506360c681e5003207a42bf8659078907a60c681e509aa00641af8019031a07940f4821b03f220b41cb818d03ca068c26a80190f221fec356853109520bdc3d783bc872f086c158877f03462654356421b89aa150c30088fd0daa0fd45da41e9831a079400c81e90a820fd457f41e9843603cc19881e5031a0e5c41681e9035e173a0f4c4d5034607a22e7cb4b0f210e5e0c6839903c90d7e2a083f50ac9086e0c681e5003207e61af871483cb086c0fc81e5106d07e600c81f90afe23ec0c641e5843600640fc857f031a262432c88270fea18cc38781e50f16173c1cb421b83f2086c00c818d0afe23ec43d873283cb150c53980b704ea24a40f28a5c86a32e14388421b83f218dc00c857f1312))))) (q (q (q (ReplayFast.packedGroup 6 0x9d452e8173033107be2a1827514ba021411d8a5b112d07460c6825e806b074401a81ee849709340c5897083a300d40e84225878615ba01ac035044a1ea40e988c9019224a405f8380844b00d40c681e58e5606f606380bd11921ada0ccc18d174d056e27482a8806b092c0de822503ca00d402580f30f520ebc2a0819913ca2c74240832c806b012c0f281bd044a0e2401a8255031a206c12d83a102b6051c1b0831f0a2e10d440f425f903e11ac3c242258496012c01a825f04d60324112872484d70954027801904b6207436d87cf103622040a383a112de18144b8874906c20bec24885bb08ae2494559425f837a0e240f2425580321fba125c18d02621d2a0dec03503ca012c0de87a8844b03240278a4f04b61f720fcc72d0e362d3c39941f3831a206a0dec1bd16760b44079827703f207cc11287450fe21fcc12d89b8844b06f459d82d101e609dc0fc81f3044a1d3c11f8825009e036c13580c9149d08965a1874d041b036c1ca898683e71cec3bf878703e61e220fcc54314660b2c52e8173122906f60c6874b10321fbc0de881b03e7051c2298748837b23c43954199875e0fbc2a0827d0a7a120419681bd0872066201ac035006507be00c882083cb07340ebc019104207460648734839b06340bcc179104506f62a183af0f6a09f4196889b16562704056841b109a109c29e848505dd06661d786230f960c4a0c1c0c90e3105f60d1892881d706343a5403781d61da2018c03700620cfa0bdc0bf01961a7a0bcc0c90e6d057e2138b8e82b7096c4ef896b1101054e06480bf019607920a1c47116720cfa09ec0bf176d04c6064871682130324399410181921cba078c28704f227d2075c72b01b306644fa40d58afe10e432c80d50669011e0238bec81ab14cc18c404b809603140fc8a4d009502e6062882280ff14f40bc8914809707e44844023830e125200cc01900462adc38e40238032008c39e4019809601fc00c40a385d6125c3ed40198aa61a4442e8a950aa61a3c44c89170d22217400c8465085901fe05185e304ee012c03f85530d221a8434d85a30032008c15782b1056a0acc54282a301b2040436087810e361dec2f5843d13662c9c0848209133a15c44f588f90c421e2c5928afb0926263405c816d03fe0c143bf808b0986023406a878681b309dc15187470e2e1cec21e89b30a8e15c432b84f30c4208240058b2504960a7c3a880cf0173251c07d8493131a050c0ad40ab8a8e03c2051c5e3009601fc2a986970b761a4442e868f11320064232802301e60edc051891701562324174842c814709dc2a682af05622a1405580b901a21c6c44885eb087a0954051857081a3243c2a4828711921e740758029154102e613b82a3150a02cc05c80a10e36152c21e89b313ca27ac277817d0919028613b82a3150a028414388c90f3a00a405783648157153438b843d0ae2195c27982550a11028e13b82a309e61884050888f0f1902863868b250529015644f888b08a214dc548857c8097008c0c6820e806b0b44157804a8047096c011855300321a4434b846510ba16ec5558a95085900ce15782b117c22a1413b8929054600a405783b880470064011807f0bc606343c7846b107a00cc4158735087a1ea439a854504ee24a42b8819f0422282427988f9107212240b980a3150500ce23287a9031a01fc12d80230f1e0ac406d873505a202f440887e30dd609dc49489270422282441c80d902ea050c15182a9020a04c4166822500660e6c305825f030602ac142402385120064232805500462a942a9869b0bbe1a4442e86970b761a3c44c891703a600d405084af01a213cc2f180ed842a15c2068c07f027a096c29785270a360e6c1b786c4814301fc2a9868f11321a5c2dd886d154a050c09e801904b6178c050843d0e66145c293852d0afa2ccc1b881b51495028612d85530d1e226448b86970b76006423285e30ae213cc29385170fbe173a02ac7a901a20634376801904ea178c03f83b70142073416482c701161cd421e84770ae2084427988f901da01543fc80a302a620e2051c18b12c901562a386ed07560ca41f98af908f2188c26280a30a6e122417a89dd11c20c3402a83d881db072450440a18bc603442a3818d0dda006413a807f01e60edc07682c9058e022c39a843d08ee15c410888f902be12045ba89e5165a108450480a108f207241a1841682bf08242b884f30a8e09d41db8839031625943fc8a09017a12240e480a313ca14441ad83b481db01fc0c680d101e603b20a9cb7508ba0de20a6c02b100d03462f1818d107a145c40887e30032119412d8735087a15c4279852708d21a02011c01908ca09d403f825b0bc603cc1db82af056a0acc01184af0a8e05ec3d486c30f36154c347869b0d221a5c31f85a30bbe1a842dd81d1009e012425c85ab0c5a18dc2bd83cf0e3a10f4068813b02be054c46f89ad055a072c0a6417b8046151c25782b3055e00640c6827500fe096c0e985e302f607342a9869b0d221a5c2d185df10ba1a842dd803515560744027804903ae096c5558a690ba2178c15982b5055e1194144807f06d60b4c4ce81bc83a30a2453b833d0ba20e6a0e6c54704ea03cc1db81cd09020cbc0cf89e507660ec40668b7511e5073613a82a30a8e20e439a843d136615c4279862111f227745f88773164a) (q (ReplayFast.packedGroup 6 0x1b2409f814507021b842a986970b761a44350869b0bbe1a3c436886b058200f436686d706620fb435b801d0d76010c02986e912761b9c57581850b222b2c490822703c1014e19e86d7005e24e40db81e1044e166430a8323096d010e19e803d0d9a1b5c0ef81b713ae1ba4575893b0dcd007601e8039001a00740f381a30c921b9a00ec039007a230c35f8241003a07b40c081a312b21b9a00ec6cd005e134426b807b0dce13dc454401b867a154c347886b05821534147829100360c6c20c401b8dae003c002800d002e01fc0a2802f027e08ac22d85f7055e051c364813b067a154c34d85e50b461a3c041808100f20cc44d682ab150a04142d780fb0dae00bc03b85e10b56169419e86cd0036010c2c8401b807a00e435d80531186000400e801b0d7e0b7c12081f48703003c1608005001a15341e58ba908290dbe0a28c08804325dc010849285830b041b5c00f0aa61a4442e8005001a0eec1bc42c1801e0d8403f8553000a003400b82c106d61b82160c03f00760f84228868f1132020c040807906de1ed448c89ad05820abc3be436b8d36168c347863f06d60cf21bcc9f50ce90dbe040803f007614cc2d4436b8bf6036c4af4361801e00340028b0886b72fc42b78bd1086e0da219ec6c1010201e404189ad001e0014006833d057a0d463438343801e00140068675001e00644fa433d8f3a1b0219ac083010201e40078005001a1a1c00c832f916e0c6e064800f000a003433a42c18a8a2bd403d426f82c60b8c137847a84cb099448188ea84db0e9c12e852e849b2a6c0e8cab3049a149a0e2c2e705c609b423d407b8e6601ec1a141a1827e035c4a3419384a218a20acc2b70635042606d8b5880f701ec40540e3850e14e416a407b891e064c41e81a1038a20c403d85610ac6102457884de80f7064c41e81c510620684197877106a205640718535050e0604084881f00f62e8c3fb8273140d01ee01481810ee213dc24780f30ea621a40d68251019a05d44cf8b6702c2013c11987f704e201ec0e88b9300f9086e2a083f70ac507160d08193107a0d440ac82af01c6123c3c68733017a0714106882910ee15845fc85628343064c41e8581107d064e10d863306b506465598bc682d709dc49482c1125a056c087415986b6064c10d833502b20644418415988ca0564104833503420b840538271010a05ac41f81170add056619a81590e650cd617181a1834220fa0e2c0c7119219f20d0c581107a154c34886a10e660d6c05e8181080e0cd441b89590ee106460b0873281c70cf43d382bd04ea1ba449782a306d6038c0e289290e1a0684057884881c70dac19e87a7125e0af413a82950322038c1b08a3286d709d43d3833d057a0a8c5688295125202b40ba80290cf9028613a806b150a0a8c0508ad10321064e0c98afc867b0cf43df43618186064c33e433d867a1cca1adc28704f22bf21a1c7bf067b0064064881e866b069c0cb867c865f264c57e431389022522188c0bd1326031c1b140e5876603941f2416385ce0b840b1847a80c32dec03042d385a61d72186c5570d2614ba175c369002a021c36e82ef05e60f2216dc63f07a10b5e13a8a5685a7140c60742cb94ce255a124c25d0492229a164c60f0c5d0b1e48380190e1109f613e85ee8567161426388b314e60ffc2f942ad8a0a233a0f7c2750a8607bc52e429f965e1bf214bc20305450a1629f85430f7e09543bc428187de2132139c8d312ad09ae313885b0c26037c19283d284c70f441e780e1097106fe12881be84bf276c2b6425590da2472126c57d044e229a016c04b0ee616043ae4025804a00b2125c7bd0eba062c39f42478356066c179423f82e6228a0bbc17302ee0a5a11dc11f0ec107ee1f78ab9101e2cfa068c281138d02ce0638ada814309f415280d1016602820f9c42b180507be0f781ce83e311942c441d78aaa214c4c641d188120eac23f41cd81b626ba0dfc18b03b506660a38aa3153d06360ec874e82ff23dc0fd8afc82832c8c464813195b6031c38c4111837e05fa075c6dd0199039e09d894e80c70064031409f8e3a0e04494407f801a001434e406b8f3a030454286390176232406187010142039c0884063949a1c2202ac17314b9012e01981d6806b07ec49383110d2900ce01a804b080600cc0e988c9017e0324598853507020a1a025c18d03ca00ce02a8131006a01ac51c804b039a015401a806b0192293c03f80f3163a0ca40cc831f00661ea4168825b110217fc30186050c0e21ac44c8bdf0bb216ec3ef878d106e2b1c123808d0092027c492824b12e2018c2798771030209ca03fc05500d615041d7803508061ed4519827500fd01ae01a80550806073402580f301d60504035853f099a266a0a0c74f0e9a294c39d406b80aa032402580f3006a015420180eb039a293c03581d10282096c235888112ce20a20a0c7870f1a114c0a0406b904a01ac11f878912ce0b6a0e8c2b10e350666418846b0f1103ae2a18a3304ea23f452e81ef04c501560f881cd006a06641fb804b01d606340e8881b0f0a1334158825b110217fc435889900a907c601a819901d6012c0798a331472287c01481f1019a063440e881f0faa19ac3b441f1802207c20ccc04b039a07cc0cc818d1032294c3c241cd839a00d4204857f13e22cec07588b503a1066607985431466) (ReplayFast.packedGroup 6 0x35600283628117001446c4083800a0d92040c00505e501e6002872280a700141ac4043800a189201fc00508f500f6002808a80770fac0748b7a80730cb41ed84a8805f070c1bc401b8aba11aa007c2510a4d003607783e4800b00ec017827d001e003400283610036005c01c84d90c8e0e8426a865f00a60cf41448083010201e401f855d0a2e1f843428b1d116e0e4c279856d0d3d00ee0078005001a00bc13e803909b2191c029801b002e020401f803b0fc203543424039801e0014006801b002e00bc19a803d007209f40f68053008601e41d6803f01ce150434287e10c8e0d3c1a58403063a128c1ab869e81cf003c0068005066a09f44ba869e80a700bc13e8083007e00f41cd83c9086a0dac275851c805f0c6c041808100f222dc01780e7001e0034002805281cf0b7c13e40d58a8216a202ec5810d3d00be007800d000a00bc002800f001a194c02e868504fa035450b8647009e01fc19e81b700f2020c04088b700321a1c082864d04e209440f085dd0b8a039c1734105800a2d1c51840d5801e003400280790106020445b80430cbe0c7406a8647000a0034007801b002e19d417e804f07420d0434f86190b36062c1ad864c81ab09f41fb80d480bb003c002800d00ba19d434f856d0ade13fc082405d801e0014006805d0c8e01e4329801b008600fc01c831d049a0eb41a5424d84fa0034002800f0036005c19e80db045704bc1c440d58036010c03c803f00720eb41a4405d8796003c006800501e6194c00d827d06620d0c20981f4803709f419e8083010201e40078005001a006c1fa83ff0812103434288b70c8e1a7406d805d0ca60d0c02786350cbd017613e800f001a001400d840d0d3a01e4041808107fe22dc00c86870b0a10241fa82910d09006e00d800f000a0034160805d04fa003c002800d16ca08ac26a8685049a035434f405d801e0034002827d007600e419a88db0d3a194c19e805d0c8e11741598b4f04561a1222ec27d066a01742c281f58ace158c5b083c880bb09f419a8585007600e446d8005001e00343298043007e125c32f81f50712117402e449784fa0cd42c2899083eb0cf400d81f5123a13cc33886a10f5209dc4b1427d80361bb2050c4af014101ee13e807a85af12bc16b42b3856601ea189c31300f507be25781ee804b12bc01241f9895e07e20cfc19f00f512465df807a891b27c403d40ab815601ea14ec29d00f5025e04b807a891712f403d4489895e2df211ec23d00f5103e207807a890f26ac03d44818bea01ea1aac35500f511e62d8807a88ef243403d40b5816a01ea23ac65100f511ae517807a88d3287c03d445d91c601ea21ac93100f5109e47d807a884b27cc03d4421895e19ba185c30b00f5106e56a807a882f28fc03d441595da01ea203ca2b00f51006470807a87e322cc03d41cb839601ea0e1c1c300f507260e4807a86530ca403d43e1891201ea0e3c1c700f50f6e263807a87b3151403d43c98a7e01ea1dcc4cb00f50e6e267807a872f134403d43958a8e01ea1c4c4cd00f50e1e264807a870312bc35241cf895e073a1bdc4c500f50de625f807a86d7130403d435d897601ea1a8c4af0a3d0cbe243807a865b120403d4281895e136a103c4af0659079e25784e080ff228403d4043840e010c00d86ed001e001400681e7081a0ffc1fa807f0d6e1b8400c86c90b0a0a0414886ba8503003c021801b0dda103403f800d000a0ffc35b83f50dc20cf406d82070da6013c1a186350dcd079e00d800f000a00340f382c08457006c5a886ec83cf0034021822b06f60e0c00d86ed0b0a11fc0b081e6840f010c115837b06fe006c376803f007210241a4404384560dec1bf801b0dda0cf401f8039001e001400680170086081c369834906960fdc26c84cd0dc21aec5fe807a825f06dc097420784560e0c00d86ed066a27440078005001a005c1d08043067a006c3768079010602041a888b704560e0c1bf82810dc2036c1c384f306ba0dac373850f065e1aec02780fb0b7e170c35085bb0a5e0904245861b040d0dae1b587e100f50dae00d86ed007e00f429f884e86a308ac0078005001a005c1a886f10a161afc00d86ed00321b242c086e7074213cc46686bb11f601ec1b4c51707250d4611585050de10d0e198801b0dda0cf4144803f03a62d3c3f486e8865f006c3768083007e00f428e87e112621ba216fc5810de10b06025868685230064364833d01b61b4c00d86ed007a00e447d83c5118601ec37386bf09ee0a3e5e7898c849b003c00680050d6e006c37683430d922e8c5b286d3099e135403d85210dcd08ae007800d000a07d41a8422780320de20fac01b0dda0d5c37841e7801e001433a4105886e110c1b4401b80f2020c040832f001e0034002801b00a700643434043801e0014006802f8cea003c557401b8036113c37885830add006e002800d001e19d406086f1001e00140068797001e0014006801700fe0cf42a9831b0d6e1534160841900360e0437086970b761a6432e868f113221ac36686d7005e09dc021836b085210ac2b888f900a611c41d3824d01ae03d615c828e80a700f4366802f08ce14bc4888b990dd2130c35d40438aa61a4442e84f301d9007602789328037003c1608005001a153433a801b0192106200dc00f00fe006c07a833d01a600140068017028e))) (q (ReplayFast.packedGroup 6 0x8c4335807a83ff207411b876909ee1b6c3e787b7172a07fc3a5859d0c061a0c354852f0a4e018c00f8881124a0e7c2bd82b503a107fe11b8b950f3e09dc40e876909ee154434b85bb0a4e145c49480ab03cb02b45d941e383ca1d2a00fc5510b3a1a6c34886830bbe1a8427b818b04a2078c24d852f16d6007c19c81fe855314441b38408835306a420d4027865a106c01384aa825b04b423f423793262e0435b81a701e21caa102c15702d200f2047c10d13661e7c13b82a9011e080c4fa408f895e1e7c13b82a9046e023c10244af818e27da251ca25108d125e0db804f003a210c4c781890486093c1a94487918e1ada23fc237007911f60e282e102d200fa074c4110add01661eb836d002900ee0748167020600ec02c804312a9108e21183f488f709d41ca853c80671534019415b84ee056c087892888cb14541ae426b86c2158a038c07104d5004e0388012849301c4124446180e2216a023c071008d10b6038842c857701c415d414b80e2052a22fc0711451117603886ae88b701c42c8444b80e22c2a21fc071087d11260388b18888f01c4547414f80e2053a222c0710c1911060388596887b01c4453443b80e22b4a21cc0710b1510d60388594886701c430e443180e218aa209c0710b310e46038845a871f01c42d6407780e201da1c6c0710b550e2e038862686ab01c42c9435380e22482161c07110f1073e1618173039d0cd654a8a9913790c562c089ba810b02143ec422784a2176a00aca0d0dba00540438226860f1dbc5f38763009e291a16bc0bd018e0b2400c89930d0d0b2600c875c85430e841838340848b1464122852c84b70a8438d407180e220520ccc3c9071215920a1c54100eb0d642b1407386da15ca038c073102201c451282c880e701c4164867110ba01cc2a6804b0f6616042b788ad08520eec3fe4073900201d4039865506aa20441c7838b00961ecc2368581169104ee1a1841880eb200403a87b306860e3c1c6856f08520d8c5a987fc80eb0cd40254073871e0e345ad407180e224a43cd407180e206643f5838f071a0e2c0c080731022012c1e487b30b02109c2b1874700ea096c3fe88750e0a013c57b8143048204ec173425b87220e341c582fd0b420cec279894b0c3210a45324075871e0e341c5834b06b21ff4432880080e701c40c08391071601cc3a3819d0eca13dc52c852480e70e441c5831504b61eca038c19900e201d41a9807310120b5c19583d9065a231c179879a880b16041ed856085af06643f582d70e8e0cb4463879b0a2624a41798765030206ac1e482510c3e204405d85db0e090b5e19688e9077223241cc853504f618f4041846a8333104c3d982d707220e2c0cc839704b61d1a1aac335100106660cc8801066a0b5a0ccc4130f660b5c20287fd03320ca41d780c5019602fc1108355044d101620980190f650cd61c7838d13450666202833503321c1216bc2d708270c5440883c9071225d218ac4130ada13cc18a441986c615ba209c3430a9e1a64209865d08522b62209c99d0d2e16ec56b41d195ae074208ec11f023904ae096812a81cb0fe4072441186c61e0a206c4650831102e232844a8813119422343ff88ca11121fec46508250fd6232846087e71194224401788fa005a1f5c47f002d05960b2801682d305a400b415782ae005a1f2c433002d0f5e218801682cf059c00b43b587e6005a1d6c40b002d0eae1d580168753117c00b436d8876005a1b2c43d002d0d8e21c801686c3103400b435b8b0a005a1acc3f5002d0d2e1ff801682c3058400b43498afe005a1a1c583002d0cd61fe801686171414185431d87b20ca41b5431591da2b5a183c5b70aa90bd6204801685af012c3d9425b84b623ba164c38d072212ca0aec1c502a2057408282bf05c102d605a8434825704ac4e4422187b20ca42e341fd83fa1404110427f872a2f2a0ffc36d060e0b241d441d989ae250a0c6c32d0a79005e00b827f0f7504660c58a068227160426c89750ada262c29a8112802f005c3974065850e00a42c08869035a2f8c0b988ad1145005e00b8833106a1604032856e82032d344ae4065802e20cc41a89f90eda06342c08443086e0c542b684ff105e01943c489a1106a110440d8443086e0c5400b88330b0215b427f882f09e610a40ff8181079215841c4884b0fe5019641a8443086e0c5400b88330b0215b4273844103fe02f40ec8543116a09d429e8ae5076a0f5c16b8486802f005c032874f15ca231c19e882e802f1cbc05e876d14f21db418e82f5020220d419a80170232033219ac0c70e5d0c7618e876d13262f2218ec31d105e019419e874e85eb0bd441788c715c90bd6032874f067a1db419a834305ea1cba1a1c83510e215c219ec4f706790cd6032874f106a0cd427985050a1620bc3b6833d8aa21a443508a60866b15c441a40e58652039218ec8c717910c6e45f855484ff0064080881a84df0f841ca827f0a7907fe143827915c905560e2816302aa0412088c28303fe0442002c00504dd09960028264838b00140e24311800a1a8a17ac0050621091e002824682c700140b1415f800a057a179c0050af10bbe00286aa85bf001420842c1800a23aa159c00512290a46002870684fb001436c415d800a0572126c0050ce507b600287c6820b001432540ef800a0bba073c00505e9) (q (ReplayFast.packedGroup 6 0x32c1e1816e80c30fcc05e80c700a603541ff401786c2040c0308017068a159a13cc45517a909361d389610a5906f6126802c826b0c440de412f89ca0d7203ec3c907b604ba01ec2e305ce01f409a8233007909be0b3834305c5099e464813c82e315041ac8170847f0d2c2b142398c26004a117c2bd01420e12110c22f096907fe12b892283a301dc38541bd819200b403d87b703fe20742c08821037a0cf43a5409d8a2e0c8c30a861303a22444293809d073e104c15c845c83a313e41c541c3903201dc3c241838742094427b830c82ef0d0c03d413f89ee27345074121874a14ba068c283052d01be1978a050ad900160378004808713b411c402d8eea00b40c1876900861d643af86bd04ce03442a9868f0d361a5c44c85a30b760484215817701fe035c55981d108ce149206bc13f0572035a0bbc177133903fe0a28b6b01fd04860c181210ed105de0c187690852048642c802c81a303443ae8343024215ba099c3af044101961ec806481af035c0918457025104c61b2856e81a3034438c412186ca1c62068c0c905a20b243b440cf8266108a054c4f3093e127423285248087010c51980a9052a05cc09840a9819e03443b580a9005a15445ae868e81a3010c519854902ee0344014864c8153070c02180a905c60d0c3ba40a98386058438c404383860af43ad403b82ce0eb401d82e305ce0b1402180a90242118c1f54065875e0fb4032422d86ea0dc41a0422b8a2e223424983330a4907061d7853304ea03140e082b2841709bc1594199879a15f204dc39701350196194840100ca21f209bc32f0a7900b60168774825f0cb41ae846b047a139420b40b388060662032c13707e900b61058719045a019413380bd01661ce401680c9018e1da43268279050e060418340b3919202ca016c267005a1dcc10d876b047e1d6406d8065045604bc1e4422b84ce00b43b9821b0ed608fc3ac80db00ca08ac4ba423f8ee602f413380f30a8628cc13a823f026108b601687190ada15bc21b828a82cb2c1c51940658ee6070c1ad816500fe1dcc147834b0ed20d643b5877503860d6c0b2822d0e72099c0ec8763009e0f240798be70ade2c3c1b2875904ea0192147c77303860d6c0b281d9045a0fc40fa41658ee61dd40e182d104be13cc3b9816506961da417a8763051e265c3b7428f8ee60a3c3ac81c306b629d42508a32851f13cc3b9816506961da417a876306b21dac0e1835b04ce036c5a7828f0e720f143b741658ee6070c1ad8267116a1d640b285410ed6036c14984f305521dbc1558769051e1d8c1188b170e710aae3ba877303860d6c20c42a983861dcc3ba835b05260a2c1eb856e85271dd43b981c305a2097a0b2c1c302ca1dca145c4ff0bd9070e16481830ed102964e8835707060aa2044c0cf0cee018408185cd014a070c044426796361bda016c02d0ee9098e1b18318845b109c3b9420b80961d720ecc2f50919070e2288016815709d405541a586da0f5c36e41718b02158a0b7c08301aa014c20582ea82cb0d6c2b1412182ca0eac00b409b87c2070c18e406380c61cda038c41f0e31018e2a9869110ba01dc031871f068615bc21483bb0821018e03186f30aa61a3c158866080c7018c39b807702ce0d0c05d82e7048204842a9868f0d361a4431f85df10ba030c06286750e5609e41438a99030224d403840638e3e03cc062806280e31ad439080c301760ef433a816d118e1cc44ab830500e1024e43581b10aee0a3203bc453039a000442b406f84ce0b02000c0010562114c2a786990cba0ae415b806f00ee024c04d8429074e113434b85bb133a14ba0a4c1a503b1026e04d846e81bf0cb42534091886a193c048409388a61a3c31f826308a61a3c31f83d50d32197423e4091885e11b203bc453039901be00084530aa21a3c16d828b1705011e49487aa800325ec1068453079621ac31f88990526278c1e8857d01c2037c1468553079e08b434c84b10b9619742ac846d00de0e3403b8263087a16942e983730682011c0288001037501be22988990aa61a6432e886b05260f2c31f89e30afa0f44070828d045a0f3c258855908da11c434b85bb0b961a6c2f280df00de1134049814901220d041b98431086a10e41c585f90a5e193c33d842f05fa0bfc27e858f02de05c4155820a8137026c236406f80de114c1e585570d1e1a6434b863f0cba16ec4f1844d079e1564192846d0c2210cc1bb852e88fb052c1f1444d88a6258221dc0bf0196014a20fc99302790e160e3827e867309ec40142a786b611f20fbc3f302ae05a4082803f007a07dc1c282a7083e113215ac54f0d222bac15a88e5030a1a3c4358a150d2e16ec42e8abb0a5e290c29342b58a9e1a4442e81f3034209220d9c1b30aae1a4442e869b0b462a640d0843a852314ec13d800c84fb0d4c07d407b80f61cac06380bd090d09c602587b6846f09542ea41ff918e27d203dc07b0f3d03a60d7831f06f501ee07487b7104601ec410823704ee0d5c0ff898b0c421442118c4d905ea159a0a3c66b079103a603d804a814f29ac384407b903a08dc3cf807b0f0a029c3a582310f6e2e5415880630c76208c0a380e884630a4439541ff846e208c2b6816b0add04ae13b82e105c61acc13e40a7846e0cf43b4407b8f3e207411b876903fe0af45c382e30256029c13e82710e96) (ReplayFast.packedGroup 6 0x6a40d68bb881e30314078403380661c7a078c54d009601e413840eb8ef200643c2405d81d601740d48aaf127e03f2075c05d018e030c379405d8a9a03ac02e80dd12521ea2075c0c5017a1cac00c80bd13b103363d885810ff5017607980c5019a06a44fa805d05ad03160a983b701e201c2043c791010e1c5204ec72503f21bca04ac0c5175d021e4168b4f0ff5014e00c87bc807b006438f40178412065c04a8289010e158c29a8287019e014c04e816702aa0b8c01e82e70332041409c801680a7082404385630a66065c0d4813b00a6057a04ec087032e08242b18535050e00a40d482d9042615bc4c5809d07ae03aa043c34b02c2082417a81a90ff6084c0d286470ade0f5c1b68086834b082410981a50add02561048095116a1e442b7898b04260f5c4f7409586960bd41b0809502c21dfa04ac1970412050c1298094832f082401981970f8506b62a681ad0f510586104807b006601e42a6816104ee1ea20b0c2090a9a05840e287a882c30824143818115be01ec0b0873105fa0b2a04ac1a9041209d42a181bd03de025452e41978ade01640cb825e84131534025835b0a9a01e42b48270822f012c38f402d822e00b2029c053005901be104806e82b708240ad40d981b200b210fcbef00590876153802c810b082404241fd83fa00b20aec15d005905560aa802c82d708240b5421397a200b2102c265005907ce207802c838b071401641cf841221a20e5c2090495025e04b802c835b144c016410f8412043a003c209000d069e47a802c833b08243184105820a00b20ccc2e50059019e033802c832f140c016418984121442034c0690059058e134802c826b08240d64133843a00b2098c22300590496283802c8237065c01640dd834e00b2067c19d005902962718414813b0d0c09840958396081200ec1b7009e007424b8843131e06245f4824f0486163c11d8354811b23040164005800a058a03cc2d70e3d01460ab852c801f13cc283800f005900fe11481350df201e401f8051012a14144c5837d0b021c4c0e8809d0a720cb4474808c813b12ac19c819b03561a7204ac079119e1bec03c803f00a2120c11481350df22f142c0871303a20ce44f28247075e201c384809385ee0c6a01fc0790ae200fc38784ff055901e609a86f9045201e42b7803f0b021c3c38981d107621bec13b88e9031a023604c86f480f310dc379403f826a00fc2b740518e1e04d437d8051007f160401f405184ee262c2b688cf17a205ac310403f8e2600fc0284043925202941ab89d1034e142c1098079081100fe19882290d620b1c37e803f0a2e025414481cf0a921c2c2a784530d1e1a6434b886d11320b6c32e85bb033204941268221057500fe11480430df200fc0e886f5072e153c37d868f10d61be416386fd012609dc046409386520abc15f809d065e14740498378813b0ca41ec836b012706bc146408d86520f6415282a31122033c23b853708ea13b42354043872a073a01fc1d3058e1bf411486b10dfe1be40e8855507b20ca434786910d32217435086fb02661c2401f8277054a0a8c44880cf046a11dc29b804306f500fe157803f011a07cc44c815910d6046c22b8123023a15f42d9809301ba2ba423040958df2025404cc5551126247204ac2290df2000416886b10dfe1544048c5170d1e1a5c43688990b7622340dc8323013a185430985e90026149429383a704c1014611486f905a21bfc38183a10a9e1a3c34c869710da19742dd8051123a145c49e852d037213cc27b84f50866179c13080990e5211ca028c2290df21c0c2a786970b761a6432e85cb0d1e21ac1d080010d621bfc02881590122115c08e847081230e84145804d87420e8c12e804d0a5d014611486f90a9e1a5c2dd86990cba172c34886a10742000437f80510aea024419d849304720c9a048c2fb05fa0242028c5250a5a004c30985a7064e0cec19f8301012a014209ac1cf0e260a4c10f822d14e60e243818bab080a1c3c16886f5052e04d4379429784520a4c466802d06221bca149c5810459087e149870f0ade2f1410f4293839e1c4c2b185611756123c5b083f704ea0a1c02ac05503dd073e16386fd039e08bc37d41cf858e1bf414982751466231c0d5869d015a02c414c829b039e063214ac2510abd0a4e387854f0d221a8437a829311ae00b2149c6fb058e1bf408bc2bd138a28cc05082f3034e12b408b428f89ee273a145c8dd0826280c21842798cd2281a114c22904f215ba141c883092909e61a1822d858e1bf2114c3650de5087e5fa86f283ef06ac1c389428353264c016416f951600b20b4c52f045214920abc51707420e9c1cf863f10da22640ab8b830afa06d421e84b3086609e459441578a2e0e841d3845308ae1122026c32711ba1844026822d0865049e43584570572049c091811d0251054622b83a3082504ce1f68132827f0f5c1b689dc825b06a4016411787c2039a081c54d0a82012c3dc406d831609441d0813e80c3083415b82b901b6114c16d85bd0caa2a6c1b7843c80a7264c036835b00c202fc08181a700a60354064840a820702fc1db80f1020501864c9806080db05bc036811703ee02da036c0c902de054417080bf1326032c1e1843b0206020c2b181690a6a04b40368a310a1a087a0a8c0bf132604140ab8151020505be0e280b68207)))) (q (q (ReplayFast.packedGroup 6 0x10603082750a86010405e889d07bd01860208517053e02f400b87ad0d8e1de403087b902060fdc598873f13aa28e43de4041817a0bd4020873f166214d40588bc1050d01060a78017033a145c05e82f5116a1de40db89d50f7a134c4a886cb050a175433f81db03c206040208bcd110a0d3a05ec7b1053e005c0a98779017a1ef427b898d02aa198c333863f0d062c4449e8103029e158a05ec0bd076e13540d180e282a702f43d8801702a605541cc87bc82ab13dc4c686630cce21b4341887f127a29ba0a9c5430a2e005c45a8aff0f7a13dc1c983a1029f0d243e140bd8e7e053c05e88fd02aa2d8205ec73f0f62054c1ac87b90642005c0ce851717be19fc29384f30f860d2405e4153829e005c3d88b2f076e23341fe81530f79055639f814f0a2e1ec445a87c306922d7c3dc8153884228ca0a7c7b1053e005c0ce8779036e08dc421414d863e0ca442287b880cf218424a400180ce0002034c0690001045608a80008297110c000410d821a0002085c10b00010226044814e8037156c00d41438a6a0a4209ec54103f5048e15c812282730cb40fb4137802e084200fc3d7003d03660088b9081930064008408f80221eda03fc4ff09e1016629683a10ff5007e1a1856e8023078c3cf804b0022207402c801f0191016603d804b0a9a01fa008c82300961e7c2a682d100f609dc0f8801100b215c453e85050dc6023c000405984ee01641eb83650cb6080c35b81ab02990046000801113e9032606c800080a70b44000805301922072097c5530cc21a3a08bc35b03b103f641680770f2103ee1f2800081e710dc00040f1817e032c34240e581962e82063c0f10f8503161d488868183071c1ca88a2817b15ac05bc365000102be02587c081531534054854d015e1ea2059c0c7000102be4948029015e194c058c0bd000102be49482770012013451d8175015e1d5c538856e815f16043ab40a980961cfa050c0770e99027e28a8490813b1fec3f0882c81170b0c07d403d87f20f6401e407586a62512038c36d043d0136064800080670d6c0a1400981820006000872b00e2013439884f700121cd42a986910d4200cc530871680d700a409a406385ee1a5c2dd86990b962884054405b84a2111a026c8c7000204f43954033806600060008736807b0e5c02d809b01ca022a000c001007a1c6c0128001007a1c6c1ca871d076e006438f8385057a00b403580f2807b002439a85530d22217401e82150add00f60048735007a01d402685530d36168c38e80010e421ad4031872d07b20bbc37982b5142206ca03fc2d103e100f61a1803c809b01d40e9828900121cd42a986970b761a6432e85cb0d361a3c38e80010e421ad4398832d00c61cb41ec84070e4a279403f80190e3e0d0c1d0804d085205bc2b8825113d101360ac8019024e2314026808991ba277c0a5407f8ade2f144c5841d13c101d600c871d00021c7c38b80090e6a09dc49488c90282027c05880af021e04dc03183d90e5900961968a3308f602c41234001807a1cdc38e80090e6a000438b80990e360af4050400182fa1c7400487350e6200941a1854f0d2e16ec34d85a30d1e145c39086b500020cf4251801d0e36081437940018e62009400487350686153c347886d114a06bc34c85cb0d221a8416887210d6a1c5c117871b0002024419882fd043226341d08281030213dc1a0816303d5009639880090e6a154c34886a10506170438e401d913221b428b88a502ae06d4296891104ba075427a845d047610f2004c54d00121c5c012807500961c7c03f80890ac200745b0821b12fe1bcc07e871b178602da00ec737004a02242b1856100fe01d428b80090e2e1c8435a84d3011a1c942448251134e0fec33f868b0de621ac2d185df003a059438d401d809e26a400e40898a9a012c38f80750a2e002438b80250e6e150c38d81b7013a2e0c398867f001e0d5a03fc7370a9a012c38f81710e5a01d428b80090e2e009403f836102ce22e445a871b036e027439884d30e4a2c7c252808907cd027644180c480ff1cdc2a6804b0e3e05c403a80090e2e01fc2a1871b013a06dc17a8255117217542698017037e1cc203fc7370a9a012c38f817100ea009400487170ac2158c17a8b6102ca027203ac02500fe1cc403a872b079215841c4872500121c5c00b8251031613dc466826b16c61bca03ac3c9004a21d43798017047e02cc392807f0e6200240368716804b1cdc2a68581022d00262a68117004a0d6c21380090e621c74012812f09ee0d6c118872500ea1504396887f0ce21a844c6803280eb13dc1ad823f0e562634331886d10fe01d4396412f82c60872012c0090e3a009439b8581000a08bc2138883040e1c941d087310912145c58e83930e5500ce133872a804b1364198871d0e421ad439b88b90b0200141178b1308061bcc38d80610e55002639086b509aa068c0198009025e1cac39b83150a8615041e4871b0e5a122446880610de5002626a835b0462109c4dd8a73116214c41a589850fca0024012412f89aa068c55c82dd025e122418789b4825f0f24196842500fe006c0978416820b302c38f4087810e1d5a07ecbfd0e5903ce49481cf164103c600c8822818b21bc00b405d872a09d40e0820a80872b7409284aa802f03cc24780f100ba031400b854d07ba1ea40ae804281e7) (q (ReplayFast.packedGroup 6 0xa24008805109ee002403087450e821ae43a686f50aa21a3c34d86910d2e024406b85a30b7607fc39e800d0e96019c02f8187031e2acc5e3808a80c30024017807d1192018436d80bf019617f2030c05500a2019c0c08187031e24a41438535007e154c34d86970f2a168c2dd80610183146c5e3407d8012015403b854f0d36168c060806700fa060449487a0818329b4358407d80a213dc02a854f0d2e16ec0ff86910d42204c02f869b0b461a3c004802f00ee00440338091030e063c1ec803f01ae0644030402f80aa01dc00880510f5a1b1c39f89d3045a154c0488067030e063c017407594261c9c524847080df015402884f703ad008602a80510a9e1a5c2dd86910d421a6c2d1868f10da21ac27b851712ee00840dc8527030e095c21f80f5011501b6028833d00a900f65ee8b8b01a100ae23c802b0079019e02a860100a101560258039018a01541ad806704a201440c581d300fa13dc00481f501be0d2c06c810101e10156028806704a2062c062804b007201b403a800901820e84147868b0bbe015438a8791009e150c0ee81af17961ea202ac05100ce0e84147868b0bbe03140258039001209440c581d300fa1604456832b00aa0f24037803f009e07740d7811506f5015602a8b7880db019c062804b0072014400480c107420a3c33f886d123a0f24036803f0e2901b6036805081830314025807500ce074c03e87fb019a08940fa4075809600e4062806700a201f406c88cd0ff603343d4835704ee01d4310810280cf03ec0258039018a01f4033835b01820d2c11f853304c602d2060c051018a03ec025803900ce0d6c213803301b2041c29080c1105903c606087fa80cf03ec062804b007201f408b8009027a03c4213829d073616041f782dd00ce1e42078c04b007201f406280fb022e03c409988ac827b012c01c8009051204f407884270267160405a40f182561f8446480f08257232405f80cb0c8d045e06280d9020e03ec062804b00720e8408b84270b02096208bc05109ee0da2083c0fb018a012c01c807d0ff603343d4807502550306062804b018200e2062c04d104201f43fc804b0072014442080c5041e074c46684e30686041c3c78a33039e00a408a84150d29041e128805100fa1fe4466818b03a6012c01c84f7051202140808712810b0d0c042807504dd0316028807d0ff2208427b8517131a198c336866710da177c341888d041e094429483370fa102161a1816704de0b9c0428233059d01f6025803900fa0144083835b018a0bd40608757116a045c4d0825a81830d6c0604107809600e403e884101ff0d0c060405388ea014c516831c80fb013407f807d01b3036403d407d809600e407f800900fa03ec09980510cd60e241e4846912ea1bbc3f3882d020e096c24082d8820f014427b81068267014438a8147007d01f646482d9009600e42c0807c81ff01440258039041e19ac004871301fe096c53d81c904fe1ea207fc6eb0fc603fa083c20d0212036c15b82b90c822bbc209845f10a903fe02884f701fe198c53040ff80a2094427b815901fe19b433380d70d06111a07fc8d700a10256464809480cb041c2d7405f89f6017a006c3af07b20ca41f68065000e003207cc4330881034e06181a916e10186069814500c1034e07c80d306a6163c00980fe82630e242b0409f8e2a05e427b809f03ae1fea04fc39706621f9c27b85530d361a4434b85a30d4216ec4ac81ff030e063c03082d9013e2f1a03ec98b0ada06244648069816201f2017c4f70aa61a5c2dd81ff0d36168c347863f0f5a074c3d8814d005e01861a98068805f0e5c5e38515005e0182045c2c304f901a60d0808a80bf0c0c10b4001826204cc00080690702017a08cc56f0ada03cc16941158ada262c2728188820715b44c5818881f702a43aa40df84521c5201cc0390f8103161ad823080a7139c272847480a320ec02987bd00a20d0c2b7883b00a202da060c0b70add01d62b7816b0ad90146060883900a61ef4062875100ea1e2c5198bb9035205cc2ab868f0d2e16ec028827f0f4901d60608839018a1d443ed86e501be1a6c34885a30bbe2174004804d01662ee4387881d02da068450880fb00ea064c24c87a481f703143a880df02b21a3a03ac075088903de32e85cb017a0e8433282f908da05144e1808880a309443ed86e50a2e014206fc0c10aa220e2060c0c1107503164648bb881832ee406080f3029604544658bdd0f49030602989d10f79012629c8a3d04f62802001c39101ee01240698003036206140ef40bd809e0a8205ac8c902f502b61e38bba80fb02cc041401180320134008406784ea071c05a80c0807300e45bf404181f6031416640398082005c59780391466019c3de807d1192120439f84690f6209cc08c407d805204d434380ad0155019e01c807d146500e601c80670f7a01f60cd806080cf00e40c080bd00cd00e605e801700721ef40e5806780820a7c39f8017033a13dc08087b107120f24033807d07c2018203ec36b06ba06bc28a81bf13960a5201cc77900820a7c1db83db01be00e417b837f00560c5c03e831f06521ee406d83d315e61902033c29f002e067427b81010f621de4020814d00ce191205ec8c900c302cc5c4405580aa28ca020c017165e018451980410e7e0154210866b0f79015613a854300a9) (ReplayFast.packedGroup 6 0x17c0774003809a0014075804d000a000c015808f0aa61a5c2dd86990cba1a6c34781f1003202342b6856f0f5a1b1c39f84f3085206740ac8127088d00ae026808f0122026c014802b009603ac03b80190f720f6402987b100c6153a02dc0ab0209001600280bb00ca030c346806500ee1a1403283d905be1e5a002c003000a096a01fc0cd01a201d2002c04905a200142a9868f0d361a5c31f85bb007e038c36f89e30142035c0ac844f0192267402d403f85a2012400285530d2e16ec34c85cb0d22217434d868f07b200fc06b808109e6033402981ff01120e84018852f02d20944209874108be112a044c5530d2e16ec34787450da21f140ac805a8103154c348885d01d901d62b8809100860df4056400580ee01343e786db03861c243a585570d1e1a6c34c869702b2035c2e5865d0b760014279805b01990016026874b0db615c404084290fde0014332404981360154464802904f6017c0778074800b05140444003809a031c07e83d9000613cc3c885530d2e16ec002871501a6014c3fd83a10a5e09440244005809a208c2a986970b761a6434d868f0fce1bbc27983d905a2035c02987fb074205a4297800500931d5c0148048800b02f4124837301ed000e1e586ef0fce1e442a9868f0d321a5c43585cb0cba16ec001871501a600143fd802b0eae0e8412881590a5e13e41c584310866184c19383a302a20e3c08e83e2805700a404a400580560202001c5530d2e16ec34c85cb0d36177c3c883d9014e000c06f800500521d5a001c07d0006015404040a78122029c06580cf0ff600dc3ab82f70179014e048807d00a502061ec809100fa0ca411e8080819f033c04a40518072014400a40a181421cea024c09b01220122071c1d10df1018e1d0806281bf1fec34b85bb0d32172c34d85df012201dc1d0882d07b200143ab809b00930254031804a80070124001407f80fe000a031c063000503760be8002804b009400140438086000a007c00f0005036e0d3800281a307cc00140cd824a000a065cadd0005025e04b8002811b023400140c982de000a062cadf0005030609c8002817f059400140b9831a000a055cbc50005009e0138002814f04b400140a583fa000a051c1490005027e185800281370ee400140958626000a048c32d0005022e0bf8002810b038c00140818836000a03ec387000501ee203800280f30f6c00140758916000a01ac035000501be0cf800280db0b54001406b8612000a033c76700050196463800280c32dd4001405f8c7a000a02ecb350005016653e800280af2b84001405591d2000a028c4ff0005012e2548002808f065400140458356000a01dc19b000500e62828002806f12ac001402d890a000a014c1a30005007626b80028027134c00140058006094419687fb00b2013c4ef851501d20782001c04d00061e7c0018005006d000e00180051112050432b4003807200a42a683b70192001400180450f85000e01d80390a9e1a6c2d1800314da004a001c0030072153c34886a1146a028a009c00300720144014854f00761a5c2dd869b0b461a3c002801d072a28cc016811b01ba02c43cb4003807600e42a7869b0b4629b401c854f0d22217454a800503d200a401c80510a9e1a4401d8aeb0d2e16ec34d85df0b461a3c06b815900060ad42e48065036200a4028845b0b1e004c136403b8076001400485b5146500ee01d8009068d00ee42b80390a9a0edc0648029000a00ec022c1f1023100ee42b80390a9e1a3c436800900521be403b891d007e0f643854039800a005c0028a0a80530014014804d019200e400b88410686084c09f856e805300a40268823009a00a40bb808e805300a401780ff0fcd00be2a8869110ba10b2014c005009a032403c402384ba0482010c04b0071003606687f8800b015402880050046074c0c582270cd609e4010818301be003405c4023800a008c0378178804700840118343000a015402884f703ae04ec03d402380120084002833100aa01442a684f70aaa0e84347869b0d221a6434b80290d42172c2dd881303fe00ec29285150062011c2718023005e1cec519841500d500be37a803110d601dc06b88dd005e011419f402389ee008a023c05500a213dc002855503ae00a402b8095008e017402f405780aa014427b80050aaa075c01480a7008e017c51981e50155011e02884f7074201542aa86970b7614bc120803b03fe1a4435088130d3219742e5868f113200a434d807701ae2fac03a403b81820142017c38f06aa16342e881bb142900a634b85bb0d221a84347886d00a213dc1154021802200140378b7e801b01542a68343010a28cc01d81150052029409a400580a2015419e800500aa153c0068181008d0016010800501fd008600880210ef201542a786910d42014427b8b548043014402a80090aa21a5c2dd868f0c7e001406f80110e7e1ec43d684f70042053401787b9039a036c09784590af60f4c15b852704ae12e2017c39700aa01442a886910d420a2427b83b501360f642e384930766020417b80570699003634886a112b20142002c06d000a015402884f7005e003439d405f919203943c2402f80aa014427b8b9d001b28cc0c08976800b004402a805100ee00bc00686ef0fce1d5c41680050aa602441ec809e800b01542a68587000a1eaa006c05500ee))) (q (ReplayFast.packedGroup 5 0x1c06a80451251002e00080fb01ba1ea2000c0030a2e00142a680010efe1dec3c8800b03a6155c0f3868f0d321a5c44c85cb0cba16ec007856d0686009c00d400b973a1cea000c0030132000401483430082007c2b680ab0016037402e4001800602642a680770056000400185170aae1a3c34b886b10da22642dd893705da004a014c00301320fa2000c0030a9a026400280290002079c00dc01b01b5000600180cd019600140b180008053000c00282070eae02d404e802900a900ae0018005040e1d143f88055025600a62068142804f000c28b83a1127a00c4296824509f2095c22e843d1426047c1f140138006145c1d0893d0a5a091427c825701f21172002c003003a001400985810ada15bc45c80ab0852100c08980d90152145c00788550d01001600e80ff000a007400ac0030f5209dc09b801500c215c446a820106a201fc1018068800b000c28b8005004a015c03280b105d202cc12885fd0aa61a3c34b81570b710016001801d009a001401385530d221a5c42e85bb005200ac079814b04b60264005873d007a01a2015c0030a2e15c402c8039001e002c00a873c80530074064801b0852254c021402780061d2c04c8784804b00d4519401d80ca0b62002c01d0052001402a85390095006e058802d0166039a00ac27706ce0052001c0250036000c1e48079009a02440328085016200a4022802a8037000c06083c900f2024409880650aca02c404182f10035008e02f8a328033016c2b74003804a000c3d4800300be24a200ac10d021e24a2001c003005e03fc01f804d011e00643c9804d01fe023c00c80150f621cfc2a886970b761a4442e869b0d1e03ac013802300a202dc2b8402384a209dc0ac886b009a023c00c86c70f5a0f5c03a8571133a1ee4007852f00460e7455983350572047407081230251009e0268091019a032c02180c900e2009c05283d70a550056026808f003201f4068809f01821e4c026808f012200ec00a805100a6016201dc00701aa00ec049804a807f000c01780ff009a023c00c87930052026c04b804d012200fc0364041807201ca01fc0910146027c04d80b700b215c400a8007021a07b406a82a5008e044436780410a661242017c003009a208c3f3802e806f191c113869c806b02c4035400380c6000c3c780350f5202bc01f803700c204340ad40378ff2260c38985710852052c01b882b112a190c084403784ee02441ec806f13ca0f0401b40358006018c024878f13061c4c03e807b105608343d482af150a04340858061006901d61ec83b10171018e001884080bf00ec53d405386be022a015c2f10479001602a806504f6) (q (ReplayFast.packedGroup 2 0xc2c0801c80070004011800104ea03140028025016228cc0328181008a00da000c00904b6000400581d3000e03fc0018005108200cc0434007800606dc28b8007001a005400b8251134e2e0c33f400d800606dc4208715002e013c12881e11396269a003c00505a21fec00680670156262c03283bf0f52) (ReplayFast.packedGroup 1 0x88001004215343d6804d011e153c348885d018e00640f8842c800300240008003000a29cc05f801c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2450344 : (runProg 6 (evenMask 217) (s2450344,get4 s2450344 0) p2450344).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  intro h14 h28 h44 h52 h56 h58 h59 h61 h63 h64 h74 h90 h92 h94 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2450344 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4116,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1064,Z2262,Z3615⟩,⟨(R u71 Z327 71),(R u121 Z1277 121),(R u121 Z2516 121),Z3827⟩,⟨(R u74 Z576 74),Z1728,Z2786,Z3947⟩,⟨Z864,(R u101 Z1938 101),Z3303,Z4039⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4137,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1127 u94 94),(R u101 Z2313 101),Z3660⟩,⟨(R u71 Z364 71),(R Z1494 u94 94),Z2580,Z3875⟩,⟨(R u7 Z714 7),Z1773,(R u56 Z2862 56),(R Z3966 u14 14)⟩,⟨(R u90 Z904 90),(R u56 Z2028 56),Z3337,(R Z4057 u29 29)⟩⟩,⟨⟨⟨Z141,(R Z4165 u62 62),Z141,Z141⟩,Z1182,Z2374,Z3718⟩,⟨(R u90 (R u74 Z478 74) 90),Z1582,Z2644,Z3906⟩,⟨Z768,(R (R Z1844 u44 44) u52 52),(R u121 Z3028 121),Z3985⟩,⟨Z945,(R u74 Z2152 74),Z3434,Z4076⟩⟩,⟨⟨Z190,Z1203,(R Z2432 u127 127),Z3764⟩,⟨Z512,(R (R Z1654 u92 92) u94 94),(R Z2698 u120 120),Z3924⟩,⟨Z800,(R u101 Z1896 101),(R (R Z3100 u92 92) u122 122),Z4004⟩,⟨(R (R Z995 u28 28) u52 52),Z2218,Z3524,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4120,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z2266,Z3619⟩,⟨(R u71 Z332 71),Z1341,(R u121 Z2529 121),Z3831⟩,⟨Z628,Z1735,Z2798,Z3951⟩,⟨Z876,Z1958,(R (R Z3315 u120 120) u127 127),Z4043⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4142,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u7 Z1139 7),Z2329,Z3666⟩,⟨(R u71 Z370 71),(R (R Z1498 u94 94) u125 125),(R Z2591 u122 122),Z3883⟩,⟨Z728,Z1799,(R u56 (R Z2882 u52 52) 56),(R Z3970 u14 14)⟩,⟨(R u90 Z908 90),Z2033,Z3372,(R Z4062 u29 29)⟩⟩,⟨⟨Z158,(R u56 Z1189 56),Z2378,Z3724⟩,⟨(R u90 (R u74 Z485 74) 90),Z1591,Z2676,Z3910⟩,⟨Z778,Z1866,(R u121 Z3041 121),Z3989⟩,⟨Z958,(R Z2164 u122 122),Z3446,Z4082⟩⟩,⟨⟨Z290,Z1219,Z2439,Z3780⟩,⟨Z529,Z1659,(R u101 Z2736 101),Z3930⟩,⟨Z804,(R u101 (R Z1904 u69 69) 101),Z3198,Z4008⟩,⟨(R Z1018 u92 92),Z2222,Z3551,(R Z4100 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4126,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1101,Z2270,Z3644⟩,⟨(R u7 Z336 7),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2560,Z3859⟩,⟨(R Z647 u69 69),Z1754,(R Z2802 u120 120),Z3955⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),Z3322,(R Z4048 u62 62)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4148,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1161 71),Z2358,Z3696⟩,⟨(R u74 (R u65 Z422 65) 74),(R u63 Z1560 63),Z2613,Z3895⟩,⟨(R u71 Z745 71),Z1818,(R u121 Z2936 121),(R Z3974 u14 14)⟩,⟨Z919,(R u121 Z2102 121),Z3386,Z4067⟩⟩,⟨⟨Z162,(R u56 Z1195 56),Z2382,Z3752⟩,⟨Z494,Z1606,Z2683,Z3915⟩,⟨Z787,Z1870,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3993⟩,⟨Z969,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3501,Z4086⟩⟩,⟨⟨(R u7 Z306 7),(R Z1231 u120 120),(R (R Z2460 u44 44) u64 64),Z3786⟩,⟨Z541,(R u101 (R u65 Z1698 65) 101),(R Z2748 u125 125),(R Z3936 u62 62)⟩,⟨(R u1 Z823 1),(R u37 Z1908 37),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4012⟩,⟨(R Z1022 u92 92),Z2253,Z3578,Z4106⟩⟩⟩,⟨⟨⟨⟨Z35,Z4132,Z35,Z35⟩,Z1121,Z2275,Z3653⟩,⟨(R u7 Z342 7),(R Z1390 u92 92),(R (R Z2566 u49 49) u58 58),Z3863⟩,⟨(R u74 Z696 74),Z1761,(R u56 Z2813 56),(R Z3961 u14 14)⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),Z3328,(R Z4053 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4155,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1171 71),Z2367,Z3712⟩,⟨(R u65 Z431 65),(R u63 Z1572 63),(R (R Z2619 u52 52) u59 59),Z3899⟩,⟨(R u71 Z751 71),Z1831,(R u121 Z2943 121),Z3980⟩,⟨Z935,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3401,Z4071⟩⟩,⟨⟨Z185,Z1199,(R u63 Z2401 63),Z3760⟩,⟨Z500,(R (R Z1629 u28 28) u64 64),Z2693,Z3920⟩,⟨Z796,(R u101 Z1890 101),Z3083,Z4000⟩,⟨(R Z991 u28 28),Z2203,Z3510,Z4090⟩⟩,⟨⟨(R u71 Z319 71),(R u121 (R u90 Z1270 90) 121),Z2483,Z3792⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z1723,(R u56 Z2769 56),Z3943⟩,⟨(R u65 Z847 65),(R u101 Z1932 101),(R u63 (R u61 Z3227 61) 63),Z4035⟩,⟨Z1054,Z2258,Z3604,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4117,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1067,Z2263,Z3616⟩,⟨(R u71 Z328 71),(R u121 Z1279 121),(R u121 Z2519 121),Z3828⟩,⟨(R Z597 u92 92),Z1729,Z2788,Z3948⟩,⟨Z865,(R u101 Z1939 101),Z3306,Z4040⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4138 u62 62),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1128 u94 94),(R u101 Z2317 101),Z3661⟩,⟨(R u71 Z366 71),(R (R Z1495 u94 94) u125 125),Z2586,Z3880⟩,⟨(R u7 Z716 7),Z1787,(R u56 Z2869 56),(R Z3967 u14 14)⟩,⟨(R u90 Z905 90),Z2029,Z3339,(R Z4058 u29 29)⟩⟩,⟨⟨Z155,Z1183,Z2375,Z3719⟩,⟨(R u90 (R u74 Z480 74) 90),Z1584,Z2645,(R Z3907 u29 29)⟩,⟨Z775,Z1852,(R u121 Z3029 121),Z3986⟩,⟨Z947,(R u74 Z2156 74),Z3436,(R Z4077 u62 62)⟩⟩,⟨⟨Z247,Z1209,(R Z2434 u127 127),Z3775⟩,⟨Z522,(R (R Z1655 u92 92) u94 94),(R Z2699 u120 120),Z3926⟩,⟨Z801,(R u101 Z1898 101),(R (R Z3101 u92 92) u122 122),Z4005⟩,⟨(R (R Z996 u28 28) u52 52),Z2219,Z3528,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4121,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1097,Z2267,Z3620⟩,⟨(R u71 (R Z333 u69 69) 71),Z1358,(R u121 Z2532 121),Z3832⟩,⟨Z631,Z1750,Z2799,Z3952⟩,⟨Z877,(R u37 (R u7 Z1962 7) 37),Z3318,Z4044⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4144,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u7 Z1146 7),Z2340,Z3670⟩,⟨(R (R (R Z410 u10 10) u25 25) u41 41),(R (R (R (R Z1523 u14 14) u26 26) u29 29) u62 62),(R Z2592 u122 122),Z3884⟩,⟨(R u71 Z733 71),Z1813,(R (R u56 Z2883 56) u64 64),(R Z3971 u14 14)⟩,⟨(R u90 Z910 90),Z2055,Z3382,(R (R Z4063 u29 29) u62 62)⟩⟩,⟨⟨Z159,(R u56 Z1191 56),Z2379,Z3742⟩,⟨(R u90 (R u74 Z486 74) 90),(R Z1603 u127 127),Z2677,Z3912⟩,⟨(R Z779 u14 14),Z1867,(R Z3050 u127 127),Z3990⟩,⟨Z961,Z2170,Z3465,Z4083⟩⟩,⟨⟨Z293,Z1220,Z2444,Z3782⟩,⟨Z535,(R u37 (R u1 Z1666 1) 37),(R u101 Z2738 101),Z3933⟩,⟨Z806,Z1905,(R (R Z3205 u122 122) u125 125),Z4009⟩,⟨Z1019,Z2250,Z3572,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4127,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1109,Z2271,Z3645⟩,⟨(R u7 Z339 7),(R (R Z1366 u28 28) u59 59),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3860⟩,⟨(R u74 Z679 74),Z1755,(R Z2805 u120 120),Z3957⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1988 71) 101),Z3323,(R Z4050 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4150,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1163 71),Z2359,Z3707⟩,⟨(R u65 Z424 65),(R u63 Z1562 63),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3896⟩,⟨(R u71 Z746 71),Z1819,(R u121 Z2937 121),(R Z3975 u14 14)⟩,⟨Z922,(R u121 Z2106 121),Z3388,Z4068⟩⟩,⟨⟨Z164,Z1196,(R u63 Z2388 63),Z3756⟩,⟨Z496,Z1608,Z2687,Z3916⟩,⟨Z788,(R u37 Z1873 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3994⟩,⟨Z970,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3505,Z4087⟩⟩,⟨⟨(R u7 Z315 7),(R Z1233 u120 120),(R (R Z2461 u44 44) u64 64),Z3787⟩,⟨Z546,(R u101 (R u65 Z1703 65) 101),Z2753,(R Z3939 u14 14)⟩,⟨(R u65 Z840 65),(R u37 Z1910 37),(R (R Z3210 u94 94) u122 122),Z4014⟩,⟨Z1023,Z2254,Z3579,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4133,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1123 u94 94),(R u101 Z2304 101),Z3654⟩,⟨(R u7 Z343 7),(R Z1391 u92 92),(R (R Z2567 u52 52) u58 58),Z3864⟩,⟨(R Z702 u94 94),Z1762,(R u63 (R u56 Z2815 56) 63),(R Z3963 u14 14)⟩,⟨(R u90 Z899 90),Z2011,Z3331,(R Z4054 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4156 u62 62),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1172 71),Z2369,Z3713⟩,⟨(R u90 (R u74 Z469 74) 90),(R Z1574 u29 29),Z2641,Z3900⟩,⟨Z758,(R (R Z1839 u44 44) u52 52),(R u121 Z2944 121),Z3982⟩,⟨Z940,(R (R (R (R Z2140 u10 10) u41 41) u44 44) u58 58),Z3410,Z4072⟩⟩,⟨⟨Z187,(R u56 Z1200 56),(R Z2404 u45 45),Z3761⟩,⟨Z503,(R (R Z1631 u28 28) u64 64),(R Z2694 u120 120),Z3921⟩,⟨Z797,(R u101 Z1891 101),Z3084,(R Z4001 u29 29)⟩,⟨(R (R Z992 u28 28) u52 52),Z2211,Z3512,Z4091⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u90 Z1271 90) 121),Z2485,Z3810⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1724,Z2772,(R Z3944 u29 29)⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R u63 Z3231 63),Z4036⟩,⟨Z1056,Z2259,Z3610,(R Z4112 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4118,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1072 u69 69),Z2264,Z3617⟩,⟨(R u71 Z330 71),(R u121 Z1280 121),(R u121 Z2523 121),Z3829⟩,⟨Z599,Z1732,Z2796,Z3949⟩,⟨Z868,(R u101 Z1940 101),Z3309,Z4041⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4140,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1129,(R u101 Z2320 101),Z3663⟩,⟨(R u71 Z367 71),(R (R Z1496 u94 94) u125 125),(R Z2588 u122 122),Z3881⟩,⟨(R u7 Z722 7),Z1788,(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3968 u14 14)⟩,⟨Z906,(R u56 Z2030 56),Z3351,(R Z4059 u29 29)⟩⟩,⟨⟨Z156,(R u56 Z1186 56),Z2376,Z3721⟩,⟨(R u90 (R u74 Z482 74) 90),Z1585,Z2646,(R Z3908 u29 29)⟩,⟨Z776,Z1863,(R u121 Z3039 121),Z3987⟩,⟨Z948,(R u74 Z2158 74),Z3437,Z4079⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z1210,Z2435,Z3776⟩,⟨Z523,(R Z1657 u92 92),(R u101 Z2729 101),Z3927⟩,⟨Z802,(R u101 Z1899 101),(R (R Z3102 u92 92) u122 122),Z4006⟩,⟨Z1000,Z2220,Z3534,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4122,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1098,Z2268,Z3632⟩,⟨Z334,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2537,Z3854⟩,⟨Z635,Z1751,(R Z2800 u120 120),Z3953⟩,⟨Z880,(R u37 (R u7 Z1971 7) 37),Z3319,Z4045⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4145 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),(R (R (R Z2353 u14 14) u45 45) u62 62),Z3689⟩,⟨(R u74 (R u65 Z415 65) 74),(R (R (R (R Z1525 u14 14) u26 26) u29 29) u62 62),(R Z2593 u122 122),Z3885⟩,⟨(R u71 Z739 71),Z1814,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3972 u14 14)⟩,⟨Z913,(R Z2061 u120 120),Z3384,Z4065⟩⟩,⟨⟨Z160,Z1193,Z2380,Z3743⟩,⟨(R u74 Z488 74),(R Z1604 u127 127),Z2681,Z3913⟩,⟨(R Z780 u14 14),Z1868,Z3052,Z3991⟩,⟨Z964,Z2188,Z3467,Z4084⟩⟩,⟨⟨(R Z295 u69 69),Z1222,(R (R Z2456 u44 44) u64 64),Z3783⟩,⟨Z538,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3934⟩,⟨Z811,(R u37 Z1906 37),(R (R (R Z3206 u94 94) u122 122) u125 125),Z4010⟩,⟨(R Z1020 u92 92),Z2251,Z3574,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4128 u62 62),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1112,Z2272,Z3651⟩,⟨(R u7 Z340 7),(R Z1388 u92 92),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3861⟩,⟨(R u74 Z685 74),Z1758,Z2806,(R Z3958 u62 62)⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),Z3324,(R Z4051 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4151 u62 62),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1167 71),Z2361,Z3708⟩,⟨(R u65 Z428 65),(R u63 Z1563 63),(R (R (R Z2616 u49 49) u52 52) u59 59),(R Z3897 u14 14)⟩,⟨(R u71 Z748 71),Z1822,(R u121 Z2938 121),(R Z3977 u14 14)⟩,⟨Z924,Z2112,Z3390,Z4069⟩⟩,⟨⟨Z180,(R u56 Z1197 56),Z2389,Z3758⟩,⟨Z497,Z1609,Z2688,Z3918⟩,⟨Z790,(R (R (R u37 (R Z1888 u5 5) 37) u45 45) u53 53),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3996⟩,⟨Z976,(R (R Z2195 u44 44) u59 59),Z3508,Z4088⟩⟩,⟨⟨(R u7 Z316 7),(R u121 (R u90 Z1265 90) 121),Z2478,Z3789⟩,⟨Z551,(R u101 (R u65 Z1704 65) 101),(R u56 Z2765 56),Z3940⟩,⟨(R u65 Z843 65),(R u37 Z1911 37),(R u63 (R u61 Z3225 61) 63),(R Z4015 u62 62)⟩,⟨(R (R (R Z1049 u5 5) u29 29) u53 53),Z2255,Z3599,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4134,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1124 u94 94),(R u101 Z2307 101),Z3656⟩,⟨(R u7 Z344 7),(R Z1392 u92 92),Z2573,Z3866⟩,⟨(R u7 Z710 7),Z1763,(R (R Z2856 u120 120) u127 127),(R (R Z3964 u14 14) u29 29)⟩,⟨(R u90 Z901 90),(R u56 Z2023 56),Z3333,(R Z4055 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4159,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1174 71),Z2371,Z3715⟩,⟨(R u90 (R u74 Z472 74) 90),Z1580,Z2642,Z3901⟩,⟨Z764,(R (R Z1842 u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u125 125),(R Z3983 u29 29)⟩,⟨Z943,(R (R (R (R Z2141 u10 10) u41 41) u44 44) u58 58),Z3432,Z4073⟩⟩,⟨⟨Z188,(R u56 Z1201 56),Z2409,Z3762⟩,⟨Z505,(R (R Z1632 u28 28) u64 64),(R Z2695 u120 120),Z3922⟩,⟨Z798,(R u101 Z1892 101),Z3095,Z4002⟩,⟨(R Z993 u52 52),Z2214,Z3514,Z4092⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1274 121),Z2486,Z3823⟩,⟨(R (R Z571 u28 28) u44 44),Z1726,(R (R Z2778 u53 53) u62 62),Z3945⟩,⟨(R u65 Z856 65),(R u101 Z1936 101),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4037⟩,⟨Z1058,Z2260,Z3613,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4119,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1075 u69 69),Z2265,Z3618⟩,⟨(R u71 Z331 71),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R u121 Z2525 121),Z3830⟩,⟨(R (R (R (R Z623 u5 5) u14 14) u29 29) u45 45),Z1734,Z2797,Z3950⟩,⟨Z871,(R u101 Z1941 101),(R (R Z3311 u120 120) u127 127),Z4042⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4141,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1137 7),(R Z2325 u125 125),Z3665⟩,⟨(R u71 Z368 71),(R (R Z1497 u94 94) u125 125),(R Z2589 u122 122),Z3882⟩,⟨(R u7 Z723 7),Z1791,(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3969 u14 14)⟩,⟨(R u90 Z907 90),(R u56 Z2031 56),Z3353,(R Z4060 u29 29)⟩⟩,⟨⟨Z157,Z1187,Z2377,Z3722⟩,⟨(R u90 (R u74 Z483 74) 90),Z1590,Z2675,Z3909⟩,⟨Z777,Z1865,(R u121 Z3040 121),Z3988⟩,⟨Z952,(R u74 Z2161 74),Z3439,Z4080⟩⟩,⟨⟨Z287,Z1213,Z2437,Z3778⟩,⟨Z525,(R (R Z1658 u92 92) u94 94),(R u101 Z2732 101),Z3928⟩,⟨Z803,(R u101 Z1901 101),(R (R Z3104 u92 92) u122 122),Z4007⟩,⟨(R Z1017 u92 92),Z2221,Z3546,(R Z4099 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1099,Z2269,Z3635⟩,⟨(R u7 Z335 7),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2541,Z3858⟩,⟨Z644,Z1752,(R Z2801 u120 120),Z3954⟩,⟨Z883,(R u37 (R u7 Z1973 7) 37),Z3321,Z4047⟩⟩,⟨⟨⟨Z88,Z4147,Z88,Z88⟩,(R u7 Z1149 7),(R (R (R Z2354 u14 14) u45 45) u62 62),Z3691⟩,⟨(R u74 (R u65 Z418 65) 74),Z1553,Z2594,Z3886⟩,⟨(R u71 Z742 71),Z1817,(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3973 u14 14)⟩,⟨Z917,(R u121 Z2093 121),Z3385,Z4066⟩⟩,⟨⟨Z161,Z1194,Z2381,Z3746⟩,⟨Z493,(R Z1605 u127 127),Z2682,Z3914⟩,⟨(R Z782 u14 14),Z1869,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3992⟩,⟨Z966,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3469,Z4085⟩⟩,⟨⟨(R u7 Z304 7),Z1225,(R (R Z2458 u44 44) u64 64),Z3784⟩,⟨Z540,(R u101 (R u65 Z1692 65) 101),(R u101 Z2745 101),(R Z3935 u62 62)⟩,⟨(R u1 Z814 1),(R u37 Z1907 37),(R (R (R Z3207 u94 94) u122 122) u125 125),Z4011⟩,⟨(R Z1021 u92 92),Z2252,Z3577,Z4105⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4129 u62 62),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1115,Z2273,Z3652⟩,⟨(R u7 Z341 7),(R Z1389 u92 92),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3862⟩,⟨(R u74 Z691 74),Z1760,(R u63 (R u56 Z2811 56) 63),(R Z3960 u14 14)⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z1999 71) 101),Z3327,(R Z4052 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4153,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1169 71),Z2365,Z3710⟩,⟨(R u65 Z430 65),(R u63 Z1571 63),(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z3898 u14 14)⟩,⟨(R u71 Z749 71),Z1825,(R u121 Z2942 121),(R (R Z3978 u14 14) u62 62)⟩,⟨Z926,Z2117,Z3397,Z4070⟩⟩,⟨⟨Z183,(R u56 Z1198 56),(R u63 Z2392 63),Z3759⟩,⟨Z499,(R (R Z1628 u28 28) u64 64),Z2689,Z3919⟩,⟨Z794,(R u101 Z1889 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z3997 u62 62)⟩,⟨Z982,Z2200,Z3509,Z4089⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u121 (R u90 Z1268 90) 121),Z2482,Z3791⟩,⟨(R (R Z567 u10 10) u28 28),Z1712,(R u56 Z2766 56),Z3941⟩,⟨(R u65 Z845 65),(R u37 Z1913 37),(R u63 (R u61 Z3226 61) 63),(R Z4034 u29 29)⟩,⟨Z1051,Z2257,Z3602,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4135,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1126 u94 94),(R u101 Z2311 101),Z3658⟩,⟨Z360,Z1393,Z2579,Z3868⟩,⟨(R u7 Z713 7),Z1765,(R (R Z2857 u120 120) u127 127),(R Z3965 u14 14)⟩,⟨Z903,(R u56 Z2025 56),Z3335,(R Z4056 u29 29)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4160 u62 62),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1175 71),Z2372,Z3716⟩,⟨(R u90 (R u74 Z476 74) 90),Z1581,Z2643,Z3902⟩,⟨Z765,(R (R Z1843 u44 44) u52 52),(R u121 Z3027 121),Z3984⟩,⟨Z944,(R (R (R Z2143 u10 10) u44 44) u58 58),Z3433,Z4074⟩⟩,⟨⟨Z189,(R u56 Z1202 56),Z2412,Z3763⟩,⟨Z509,(R (R Z1653 u92 92) u94 94),(R Z2696 u120 120),Z3923⟩,⟨Z799,(R u101 Z1895 101),(R Z3099 u122 122),Z4003⟩,⟨(R (R Z994 u28 28) u52 52),Z2217,Z3515,Z4093⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1276 121),Z2487,Z3826⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z1727,Z2784,Z3946⟩,⟨Z859,(R u101 Z1937 101),Z3302,Z4038⟩,⟨Z1060,Z2261,Z3614,Z4115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2450344 ok2450344)
