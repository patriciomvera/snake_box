import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2296198 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 16107700336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 90673421238059478307602444) (lf 14832853203) (lf 115457138711704186634747966)) (node (lf 11879587985) (lf 11363464594523139899412) (lf 1013431976714764496) (lf 3522857)) (node (lf 120409073885339) (lf 12953460897) (lf 16040943787) (lf 3514795)) (node (lf 1008911880453079184) (lf 6510223437) (lf 1085498367919390896) (lf 1106020))) (node (node (node (lf 10000343173) (lf 14227767375) (lf 10000343173) (lf 10000343173)) (lf 3154468903) (lf 6510321749) (lf 3227907)) (node (lf 1220629) (lf 2031796) (lf 59930162520133) (lf 3506487)) (node (lf 121506840682651) (lf 55531042021381) (lf 59930162339885) (lf 3244399)) (node (lf 3020201989) (lf 1728595) (lf 2023635) (lf 116558702215196))) (node (node (node (lf 1630343) (lf 139652204838996) (lf 1630343) (lf 1630343)) (lf 7583703085) (lf 1008927827197329612) (lf 3244301)) (node (lf 117108525670547) (lf 1126004372998013082) (lf 9076870068535266394310) (lf 3342663)) (node (lf 2080595991) (lf 1925325) (lf 110620845065368920025317422) (lf 3449251)) (node (lf 6912532515) (lf 12544182333624451366932) (lf 17114783975) (lf 139649520484396))) (node (node (lf 9961593105864873607174) (lf 483379) (lf 1843297) (lf 3522841)) (node (lf 1261056276323024916) (lf 69823216705583) (lf 925801) (lf 3375445)) (node (lf 1318945) (lf 14832738501) (lf 62129856946225) (lf 3211649)) (node (lf 10994520702001000833058) (lf 1108004269683425430) (lf 8255135803) (lf 12482895930)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 130303739125925) (lf 16846151899) (lf 140204578693311)) (node (lf 1204243) (lf 12148056213) (lf 1013431976446263456) (lf 3522861)) (node (lf 981871590655615122) (lf 680003) (lf 1941613) (lf 3424613)) (node (lf 11208532131) (lf 7584096337) (lf 974947) (lf 2031623))) (node (node (node (lf 11074117765) (lf 1695844) (lf 11074117765) (lf 11074117765)) (lf 12819243183) (lf 6510321693) (lf 3293443)) (node (lf 29139004465171) (lf 94905178124558541550665754) (lf 13134568226422340206628) (lf 3440955)) (node (lf 88521223348365) (lf 12027736546106338197510) (lf 131957302051020) (lf 3375473)) (node (lf 6778298373) (lf 1745107) (lf 2056371) (lf 131951865233436))) (node (node (node (lf 24740957888517) (lf 16644833376) (lf 24740957888517) (lf 24740957888517)) (lf 132503030849709) (lf 69825498701855) (lf 3244303)) (node (lf 117110136348821) (lf 33539064438813) (lf 9076870068535266164902) (lf 3457353)) (node (lf 6375858207) (lf 1053962173398220994) (lf 140203907735787) (lf 3391869)) (node (lf 126455515504774) (lf 121510330785941) (lf 16712130777) (lf 13087703092))) (node (node (lf 1302663) (lf 12550840499) (lf 70925010313249) (lf 3490077)) (node (lf 1269787) (lf 106115691405487) (lf 16644964585) (lf 3490133)) (node (lf 6509830173) (lf 14832738445) (lf 111225898279995991999184976) (lf 12080021511)) (node (lf 129204361732267) (lf 6510288981) (lf 16846250171) (lf 126456320278586)))) (node (node (node (node (lf 1597587) (lf 1597540) (lf 1597587) (lf 1597587)) (lf 792728653582860428) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (lf 5570224147) (lf 7986274327) (lf 7181475939) (lf 3424565)) (node (lf 51131384602653) (lf 1728707) (lf 59930565189677) (lf 3359079)) (node (lf 12013854883) (lf 101553901350691461298487312) (lf 1007699) (lf 94568469331996))) (node (node (node (lf 13221798021) (lf 2031823) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 105180088500219139439820828) (lf 3416479)) (node (lf 5704491029) (lf 105015911211163) (lf 1892455) (lf 3277117)) (node (lf 990879889489084564) (lf 1477229061658427460) (lf 131957301805228) (lf 3482023)) (node (lf 99517413499013) (lf 1728659) (lf 1126035161941164210) (lf 12886310956))) (node (node (node (lf 9887797121271134789636) (lf 2031716) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132503030833297) (lf 140202833862875) (lf 3490065)) (node (lf 954862087049461892) (lf 4094074925) (lf 7047274597) (lf 3244363)) (node (lf 12819112095) (lf 7315497029) (lf 140203907735727) (lf 3506557)) (node (lf 1333122667527847972) (lf 972894631594852500) (lf 1040507) (lf 123157382692916))) (node (node (lf 1187857) (lf 12550824083) (lf 106390194929471084095471648) (lf 3178785)) (node (lf 50029725442067) (lf 140200686117023) (lf 7449960491) (lf 3211615)) (node (lf 123705863954589) (lf 647239) (lf 111225898279994892218925104) (lf 1572999)) (node (lf 102816082649251) (lf 15101272277) (lf 1711438235333132380) (lf 1572931)))) (node (node (node (node (lf 2483134469) (lf 2031683) (lf 2483134469) (lf 2483134469)) (lf 1062946280693858444) (lf 53332555816989) (lf 70927023743073)) (node (lf 10403111059) (lf 1396180759026647062) (lf 15772475619) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 6778691653) (lf 7584194637) (lf 3539303)) (node (lf 3020202019) (lf 132506252353681) (lf 679987) (lf 10469531676))) (node (node (node (lf 581639) (lf 14227898452) (lf 581639) (lf 581639)) (lf 1450033) (lf 123709890928845) (lf 3514795)) (node (lf 29139004465157) (lf 138001260044443) (lf 108203214782563847118569510) (lf 3547567)) (node (lf 1302559) (lf 1477237858288402500) (lf 62129856897071) (lf 3424627)) (node (lf 319523) (lf 46734814781461) (lf 974951) (lf 11543543852))) (node (node (node (lf 112711552868493) (lf 139653412798566) (lf 112711552868493) (lf 112711552868493)) (lf 434227) (lf 17114587355) (lf 3408153)) (node (lf 253975) (lf 1564735) (lf 860263) (lf 3457357)) (node (lf 14966579355) (lf 14027432133) (lf 8855513644349823500462) (lf 3408255)) (node (lf 1400875) (lf 14564253847) (lf 8523833451) (lf 16644472884))) (node (node (lf 5436219409) (lf 11363464594523139899412) (lf 123710025212065) (lf 3408169)) (node (lf 102815008792731) (lf 1144019871287591070) (lf 16846266603) (lf 3408225)) (node (lf 123708011454621) (lf 1695943) (lf 132507057856689) (lf 14228185172)) (node (lf 1053944579064422562) (lf 136354476007636) (lf 1711438234393477180) (lf 14228652116))))) (node (node (node (node (node (lf 1106053) (lf 2031808) (lf 1106053) (lf 1106053)) (lf 97318390292645) (lf 16846135515) (lf 115457138711704186634616894)) (node (lf 14027071633) (lf 1387141674136010772) (lf 8302034753247350751392) (lf 3244331)) (node (lf 102815008776339) (lf 106115624206496) (lf 15772442795) (lf 3539297)) (node (lf 1335331) (lf 7583965261) (lf 1085498367650955440) (lf 15436144742))) (node (node (node (lf 11074084997) (lf 14228774996) (lf 11074084997) (lf 11074084997)) (lf 7449468971) (lf 53332555767837) (lf 3252619)) (node (lf 1946329107) (lf 2031808) (lf 55531981545509) (lf 3522871)) (node (lf 86322065875085) (lf 117111747289221) (lf 110016382146554406048989228) (lf 3285391)) (node (lf 6778363941) (lf 6107603027) (lf 2023603) (lf 123155772080156))) (node (node (node (lf 9195012228) (lf 15033204832) (lf 9195012228) (lf 9195012228)) (lf 7583703057) (lf 1008927827197264028) (lf 3326221)) (node (lf 117110136283283) (lf 1126002723126591642) (lf 9076870068535266394278) (lf 3375433)) (node (lf 6375596059) (lf 1794243) (lf 110621361578709332567638062) (lf 3187075)) (node (lf 6912598055) (lf 12544200348022960848916) (lf 2089207) (lf 102266661453876))) (node (node (lf 1187975) (lf 417827) (lf 53332689952801) (lf 3195163)) (node (lf 153937533648916) (lf 8523341871) (lf 136905372803303) (lf 3391829)) (node (lf 2214846493) (lf 15906480325) (lf 70926084202545) (lf 10469212167)) (node (lf 10994736874783114616866) (lf 1108007568620961942) (lf 17114816747) (lf 116560715481146)))) (node (node (node (node (lf 1204359) (lf 15033172035) (lf 1204359) (lf 1204359)) (lf 130303739125901) (lf 14967070875) (lf 1148555360443678942)) (node (lf 1543675923) (lf 99517749035156) (lf 1013430876934635680) (lf 3309873)) (node (lf 981886983952621714) (lf 811075) (lf 62129722712165) (lf 3457381)) (node (lf 11476967587) (lf 6510223377) (lf 974931) (lf 2031751))) (node (node (node (lf 13221601413) (lf 16107044943) (lf 13221601413) (lf 13221601413)) (lf 16040468655) (lf 6241820749) (lf 3326211)) (node (lf 46732801122323) (lf 94905178115550791936065562) (lf 13134550210374361710628) (lf 3473723)) (node (lf 121506840682637) (lf 1035941177349128326) (lf 131957302050988) (lf 3408241)) (node (lf 55528894341157) (lf 14698586323) (lf 1859795) (lf 16644276252))) (node (node (node (lf 42334217805837) (lf 139653010145376) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607919) (lf 12913153249393756454942) (lf 3260687)) (node (lf 117110136283269) (lf 4094124077) (lf 9076870067985174806694) (lf 3490121)) (node (lf 86441664369572614550798358) (lf 1679437) (lf 132507192090799) (lf 3416479)) (node (lf 3288653861) (lf 121510599237781) (lf 16712016089) (lf 12080242740))) (node (node (lf 1433735) (lf 12148170915) (lf 70925010214945) (lf 3522845)) (node (lf 17044376608787) (lf 106115691405471) (lf 7449976939) (lf 3539285)) (node (lf 6509830161) (lf 15906480269) (lf 111225898279995991999184944) (lf 12080701492)) (node (lf 102815948431523) (lf 6510288981) (lf 16846119099) (lf 131953878499386)))) (node (node (node (node (lf 1597603) (lf 15436636262) (lf 1597603) (lf 1597603)) (lf 1062946280693907620) (lf 1810525) (lf 1148553160883421374)) (node (lf 82814444134824463330082835) (lf 1396149972701069334) (lf 6778806307) (lf 3473717)) (node (lf 51131384569877) (lf 1859779) (lf 7584194661) (lf 3408231)) (node (lf 15235113123) (lf 132506252353741) (lf 1007667) (lf 98966515908636))) (node (node (node (lf 7231862348606289805445) (lf 17046683727) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040452263) (lf 123709890978005) (lf 3449251)) (node (lf 3556941829) (lf 138001528610987) (lf 65427854647335) (lf 3326269)) (node (lf 990879889489084556) (lf 1477237857751449668) (lf 1957999) (lf 3539313)) (node (lf 94569074278532) (lf 14698569875) (lf 2023543) (lf 11543273516))) (node (node (node (lf 86321394720901) (lf 17046683748) (lf 86321394720901) (lf 86321394720901)) (lf 132504104607889) (lf 17114603743) (lf 3490067)) (node (lf 954862087519248516) (lf 4094074909) (lf 7047274597) (lf 3260747)) (node (lf 14966595743) (lf 7315628109) (lf 140203773485287) (lf 3539325)) (node (lf 162734700544036) (lf 990909030104334484) (lf 1007723) (lf 12080414772))) (node (node (lf 3288473613) (lf 837768498751226002) (lf 106390194929471083827036192) (lf 3359011)) (node (lf 50031738724379) (lf 140200551866543) (lf 109412288176133265261609002) (lf 3277151)) (node (lf 123708011454623) (lf 778319) (lf 132507192107241) (lf 1597575)) (node (lf 129205167055019) (lf 16711885013) (lf 1711438235333132348) (lf 1597632)))) (node (node (node (node (lf 2483200005) (lf 2031811) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 6241869909) (lf 8657969249)) (node (lf 12013756563) (lf 1396180759831953430) (lf 15504007331) (lf 3408183)) (node (lf 85837127663781805736230924) (lf 5704818693) (lf 7584194605) (lf 3359083)) (node (lf 3557072931) (lf 1080987069898670284) (lf 13651140118577370775602) (lf 13087506460))) (node (node (node (lf 1122439) (lf 126458065109076) (lf 1122439) (lf 1122439)) (lf 3288719405) (lf 123709890928797) (lf 3547567)) (node (lf 46732801187861) (lf 855786745484361882) (lf 128108608643271) (lf 3162439)) (node (lf 2214846487) (lf 12175328519692063703106) (lf 69826572574767) (lf 3506547)) (node (lf 6912532515) (lf 51132995510293) (lf 17114800375) (lf 126455380754476))) (node (node (node (lf 95118293049477) (lf 16644964464) (lf 95118293049477) (lf 95118293049477)) (lf 3959857203) (lf 140202699612319) (lf 3424537)) (node (lf 2080563219) (lf 4228341807) (lf 7584161893) (lf 3178833)) (node (lf 12819095703) (lf 14832771277) (lf 9372026984762365821102) (lf 3441023)) (node (lf 25841543503907) (lf 1108007568621060294) (lf 8523833435) (lf 139650057355316))) (node (node (lf 10035389090458612408332) (lf 1387141674136125476) (lf 123709890961617) (lf 3424553)) (node (lf 120407194837147) (lf 1144019321196232862) (lf 15906726059) (lf 3440993)) (node (lf 123708011454609) (lf 1827023) (lf 132507057660081) (lf 15033171975)) (node (lf 1417261) (lf 6376104027) (lf 2089087) (lf 15033958496))))) (node (node (node (node (node (lf 1204357) (lf 17047224446) (lf 1204357) (lf 1204357)) (lf 97318390292621) (lf 14832853147) (lf 115457138711704186097745982)) (node (lf 14027202705) (lf 12148170917) (lf 1013431976714764448) (lf 3309867)) (node (lf 120409073868947) (lf 565315) (lf 16846250155) (lf 3375461)) (node (lf 2617548835) (lf 62128917192781) (lf 1085497268139327664) (lf 16107044871))) (node (node (node (lf 13221568645) (lf 15033172047) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 6510321741) (lf 3260675)) (node (lf 3556941843) (lf 1531963) (lf 59930162274341) (lf 3359035)) (node (lf 121506572230805) (lf 112163408068740) (lf 132507057873069) (lf 3309935)) (node (lf 3557072901) (lf 5704933395) (lf 2056419) (lf 10469802012))) (node (node (node (lf 15944059559941) (lf 126458870415456) (lf 15944059559941) (lf 15944059559941)) (lf 11216124826914795126800) (lf 1826911) (lf 3162383)) (node (lf 99516339626117) (lf 33539064504365) (lf 8781695141208057757862) (lf 3408201)) (node (lf 4228112407) (lf 1925315) (lf 110621361574202983892762670) (lf 3219847)) (node (lf 127005338427555) (lf 12544200349672429617172) (lf 2023655) (lf 12886376500))) (node (node (lf 1302673) (lf 417811) (lf 70925010313305) (lf 3326235)) (node (lf 153937533730838) (lf 8523341855) (lf 16108036326) (lf 3424597)) (node (lf 6509830175) (lf 13758931085) (lf 62129856716849) (lf 10470088732)) (node (lf 96218878664867) (lf 1108007568218308758) (lf 17114816731) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 15033983072) (lf 1335431) (lf 1335431)) (lf 130304007577741) (lf 14698569883) (lf 1148555360443678910)) (node (lf 5570207763) (lf 3422871575) (lf 1859683) (lf 3375413)) (node (lf 1286173) (lf 1614019) (lf 7584194667) (lf 3506533)) (node (lf 15235063971) (lf 7583965201) (lf 974899) (lf 17046683655))) (node (node (node (lf 11074183301) (lf 16107823216) (lf 11074183301) (lf 11074183301)) (lf 12819226795) (lf 6241820701) (lf 3350935)) (node (lf 1946329093) (lf 94905178124557991190806554) (lf 13134568224772871192612) (lf 3195197)) (node (lf 121506572181645) (lf 5973352517) (lf 1080994218401956012) (lf 3441009)) (node (lf 55528894275589) (lf 14295916691) (lf 1859763) (lf 139648446742556))) (node (node (node (lf 9887797121270329483268) (lf 15435874404) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766673) (lf 12913288357382577569822) (lf 3293455)) (node (lf 810733704834072708) (lf 4094124061) (lf 1908841) (lf 3539273)) (node (lf 10805829787) (lf 7315529805) (lf 140203907735783) (lf 3441021)) (node (lf 7046750245) (lf 990910679573217476) (lf 136905708339416) (lf 13893009460))) (node (node (lf 1433759) (lf 12148170899) (lf 106390194929471084095537232) (lf 3359007)) (node (lf 32437673631771) (lf 140200686117051) (lf 7315742763) (lf 3359067)) (node (lf 10625756950164884652048) (lf 8707854109071898083468) (lf 111225344864161882050265136) (lf 12483354682)) (node (lf 129204227498147) (lf 729173) (lf 1144052309766652090) (lf 16644522042)))) (node (node (node (node (lf 873787397950718084) (lf 16107044931) (lf 873787397950718084) (lf 873787397950718084)) (lf 1062946280693907596) (lf 53332555817045) (lf 8658083953)) (node (lf 10134659219) (lf 1396180759832051750) (lf 7181492323) (lf 3506485)) (node (lf 51131384569869) (lf 1613893) (lf 62129722662989) (lf 3424615)) (node (lf 8338730055520019054755) (lf 123709085556881) (lf 811091) (lf 102265050841116))) (node (node (node (lf 188423) (lf 17047347326) (lf 188423) (lf 188423)) (lf 16040583343) (lf 123709890977949) (lf 3457285)) (node (lf 5704425477) (lf 138001528610971) (lf 108203214782563847118798886) (lf 3277119)) (node (lf 990878240020267148) (lf 1477237858288320580) (lf 69826572574827) (lf 3359091)) (node (lf 98967120789636) (lf 1744981) (lf 8523800679) (lf 116559775957036))) (node (node (node (lf 95117487743109) (lf 131956831289446) (lf 95117487743109) (lf 95117487743109)) (lf 1080969475564880016) (lf 15101321375) (lf 3522835)) (node (lf 1237015) (lf 4094009373) (lf 7584161895) (lf 3293515)) (node (lf 10671579287) (lf 7315496973) (lf 140203773452463) (lf 3359103)) (node (lf 162734700625958) (lf 990910679573102740) (lf 1007707) (lf 126455917625396))) (node (node (lf 3288604689) (lf 1482805) (lf 106390194929469984315408416) (lf 3391779)) (node (lf 10404368998033204142098) (lf 140200551866527) (lf 16040960235) (lf 3318163)) (node (lf 106113677893777) (lf 909391) (lf 132507192107217) (lf 1695879)) (node (lf 129205167022243) (lf 16711950553) (lf 1711438235333001276) (lf 1572943)))) (node (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 3288719399) (lf 6241869853) (lf 1729453183866896480)) (node (lf 14161240211) (lf 16711688373) (lf 15772442787) (lf 3424567)) (node (lf 88521223397525) (lf 6778560517) (lf 7315693645) (lf 3309933)) (node (lf 6778298403) (lf 1008921229322190992) (lf 2056439) (lf 10469629980))) (node (node (node (lf 1237127) (lf 131955623329876) (lf 1237127) (lf 1237127)) (lf 7583703087) (lf 123709890863261) (lf 3383707)) (node (lf 46732801122309) (lf 1126004372998078634) (lf 131407277777095) (lf 3211591)) (node (lf 4228128799) (lf 1679555) (lf 69826438324327) (lf 3539315)) (node (lf 385063) (lf 12544200349672429731908) (lf 16712130791) (lf 131952938975276))) (node (node (node (lf 112711552966797) (lf 139654083887216) (lf 112711552966797) (lf 112711552966797)) (lf 3557187619) (lf 17114587295) (lf 3473689)) (node (lf 86871553228934) (lf 4228341791) (lf 7584161893) (lf 3227987)) (node (lf 14966579351) (lf 15906513101) (lf 9372022478413690945710) (lf 3473791)) (node (lf 32438747504683) (lf 999917878626533526) (lf 8523833403) (lf 12886425658))) (node (node (lf 10805715085) (lf 1387141674136125460) (lf 123709890896033) (lf 3457321)) (node (lf 102814874558611) (lf 12953575601) (lf 16040943843) (lf 3473761)) (node (lf 864779649745649808) (lf 1958095) (lf 1085498367919587536) (lf 15033491552)) (node (lf 90673421238059478307651620) (lf 104576584825608357357961242) (lf 69826438225983) (lf 1572964))))) (node (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (lf 130304007577771) (lf 14967070931) (lf 115457138711701987074490430)) (node (lf 7674638256168252833928) (lf 12148170901) (lf 1013431976714698912) (lf 3457325)) (node (lf 837756402579759250) (lf 581699) (lf 9224444023324234498218) (lf 3391845)) (node (lf 87650737709102135901454371) (lf 53331750395921) (lf 1007735) (lf 16107233392))) (node (node (node (lf 10000375941) (lf 819279) (lf 10000375941) (lf 10000375941)) (lf 11879702695) (lf 53332555702301) (lf 3285391)) (node (lf 5704425491) (lf 94905178124558541550665770) (lf 13134568226422340206660) (lf 3391803)) (node (lf 121506572230797) (lf 1630279) (lf 132507057627309) (lf 3342703)) (node (lf 6778429477) (lf 12470404363979179180050) (lf 2056403) (lf 126454307012636))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 106114751783085) (lf 69825498701915) (lf 3211535)) (node (lf 117108525670533) (lf 4094124085) (lf 9076843046387410583718) (lf 3424585)) (node (lf 6375596055) (lf 1925339) (lf 132507192090855) (lf 3375485)) (node (lf 95668720124038) (lf 119311307530389) (lf 16712130793) (lf 12080144436))) (node (node (lf 1433745) (lf 3959840803) (lf 53332555735073) (lf 3391773)) (node (lf 153937533730836) (lf 11732696719070832476190) (lf 16644907238) (lf 3473749)) (node (lf 2214830097) (lf 15906611405) (lf 70926084186161) (lf 11543085063)) (node (lf 102816082665643) (lf 1777753) (lf 17114816699) (lf 12483067962)))) (node (node (node (node (lf 1335443) (lf 819267) (lf 1335443) (lf 1335443)) (lf 130303739076749) (lf 16846119067) (lf 1148555360443547838)) (node (lf 1812127763) (lf 4228177943) (lf 6913040483) (lf 3391797)) (node (lf 15944730714125) (lf 1630403) (lf 7315742821) (lf 3539301)) (node (lf 11476983971) (lf 62128917192721) (lf 1007715) (lf 17046757502))) (node (node (node (lf 13221666949) (lf 2031695) (lf 13221666949) (lf 13221666949)) (lf 16040452267) (lf 6241755165) (lf 3391749)) (node (lf 3557007381) (lf 105015911276699) (lf 13134568226422339960868) (lf 3244349)) (node (lf 720662262378037388) (lf 12101532535098593296452) (lf 130307833036972) (lf 3457393)) (node (lf 99517413499043) (lf 1794259) (lf 1728691) (lf 98967589650476))) (node (node (node (lf 9887797121271134814221) (lf 16107044964) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 132504104607917) (lf 15101321435) (lf 3326223)) (node (lf 954862087519248530) (lf 33538661785629) (lf 62129454243941) (lf 3195211)) (node (lf 10805829783) (lf 6241755205) (lf 132507192058031) (lf 3473789)) (node (lf 7046832167) (lf 990910679573217428) (lf 2056315) (lf 116560312827956))) (node (node (lf 927837191354318982) (lf 12550824099) (lf 106390194929471084095537184) (lf 3522847)) (node (lf 32437539397651) (lf 140200686117039) (lf 7449960547) (lf 3277149)) (node (lf 106113677910173) (lf 663631) (lf 111225898279995991730552880) (lf 1572871)) (node (lf 129205167038635) (lf 794713) (lf 8657936477) (lf 139650460008506)))) (node (node (node (node (lf 1089541) (lf 16107724912) (lf 1089541) (lf 1089541)) (lf 1062944631225090188) (lf 6510321755) (lf 8658083937)) (node (lf 10403094675) (lf 1396180759832051734) (lf 6913024035) (lf 3522869)) (node (lf 85837127663781805736280084) (lf 6778626117) (lf 62129722662957) (lf 3457383)) (node (lf 1351717) (lf 132505178579089) (lf 811059) (lf 12886179868))) (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (lf 8781505959783715651750) (lf 121510733455517) (lf 3482023)) (node (lf 5704687637) (lf 102816351084699) (lf 108203214755541699262988326) (lf 3350935)) (node (lf 990879889489035404) (lf 1477237858288402502) (lf 69826572574823) (lf 3391859)) (node (lf 1368103) (lf 51132995625029) (lf 1040503) (lf 123156845821996))) (node (node (node (lf 95118293082253) (lf 16644882534) (lf 95118293082253) (lf 95118293082253)) (lf 1466419) (lf 140202833862815) (lf 3375385)) (node (lf 188435) (lf 11658617006051033448476) (lf 7584161895) (lf 3342667)) (node (lf 12819095707) (lf 100344827939109294114897932) (lf 9372026984762366017742) (lf 3383707)) (node (lf 162734700625956) (lf 14967054535) (lf 1007675) (lf 131953475846196))) (node (node (lf 5436088337) (lf 33538661720085) (lf 123710025212113) (lf 3375401)) (node (lf 87421711769747) (lf 864796144299262110) (lf 15906726115) (lf 3375457)) (node (lf 123705863938193) (lf 1712335) (lf 132507057856721) (lf 14227767303)) (node (lf 1053937981860438178) (lf 136904298930389) (lf 1711434935858593852) (lf 1695936)))) (node (node (node (node (lf 9592613182896179609605) (lf 17047249022) (lf 9592613182896179609605) (lf 9592613182896179609605)) (lf 7449485359) (lf 53332555767885) (lf 3195139)) (node (lf 7748434236364146507923) (lf 1573044) (lf 1053968771877191842) (lf 3473719)) (node (lf 88521223397517) (lf 55531042086981) (lf 7315693613) (lf 3211631)) (node (lf 3557138469) (lf 1080978823360118928) (lf 2023651) (lf 13892812828))) (node (node (node (lf 1368199) (lf 16644735060) (lf 1368199) (lf 1368199)) (lf 3288702993) (lf 121510330736797) (lf 3195149)) (node (lf 99516339626131) (lf 1126004372998078618) (lf 128108608413863) (lf 3227975)) (node (lf 6375612447) (lf 1794253) (lf 69826438291503) (lf 3252619)) (node (lf 843815) (lf 12544200349672429731860) (lf 2040055) (lf 16644407340))) (node (node (node (lf 918820095555379332) (lf 17047683198) (lf 918820095555379332) (lf 918820095555379332)) (lf 3557187603) (lf 9371954918371161129118) (lf 3490073)) (node (lf 153933775552532) (lf 8523341883) (lf 860261) (lf 3277139)) (node (lf 14966841503) (lf 14027432077) (lf 1974385) (lf 3539327)) (node (lf 32438613270563) (lf 1108007568621060246) (lf 8255266875) (lf 12482797626))) (node (node (lf 14026940557) (lf 1387137825643986964) (lf 123709622460577) (lf 3506473)) (node (lf 120407060603027) (lf 12953575585) (lf 16846282987) (lf 3490145)) (node (lf 1008894837821505680) (lf 1712209) (lf 1085498367919587504) (lf 819207)) (node (lf 90673421238057828838834188) (lf 14967087323) (lf 115457138711704186634747998) (lf 15436611686))))))
set_option maxRecDepth 524288 in
private def p2296198 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe7a1cdc377073907261bb839a81bb00f406e403f807e07222acc37d0ab1071e01f81c688bf0dec22f4325861a0c922abc37d0aad127e189849e86570df42ae4043861e0caa01dc03b008525de1178976920f04944834099807a02624dfc537137b123c25a49bb88a61212325c64b00c10f8e21683e28c3f187c00049b986320cd24dbc1bf03a526d62b485710a6a090c45949b383da084a352c7570d49232604088c893631d342fb49af8b2e12a239ac7570e6926b6128824900dd26ae0f582bc935317a415e49a783da0652367c33b0a821b3c3a2871e934b0ac410849a388060ffc307493f927e09f21b4c36706d208524d0c5e903de0af24cfc5490c1926760d3884e933317a427a84fb133218324cdc25307321602125c24b131d06460c885b08f2b0b4c16387949333168c15e497b93160ef2125c5e705da092c48080f905760afc2d1826f12ee1832481c54d0afd19c603086450e8619c22d0c5530c190f8e16980bb12f50f761ee85a107c51ad62e885f485cf08f412182e70d6a0182325c7230c950b062a6890312dd0aee16085a90575265e0d387b8932b096448a48db880a2654097805b11b526562018405057d264e293858093231744301498f85da0c0a4c6c90d0cfa09fa4c5c595077212aa4c4c5330b05156e2e8855a930f10041ff83da930b253c319827a930709644474613814209f2308c6130b3a18424c0c51f0a36213a4bfc3890ae125f62c6858b12cd25ee2ad827c8d2303541ef455b8d22156c2fa497981aa11141ef49778a0207da4bac25b058e0a024b9c5d10c2e180a4b8c0d701c525be2e0854d098125b62e0849b0b6125ae1fa83de92d30fcc1ef496784fa259644c83be92c70ea41e949618bae257e21485f48daf1b5c19d495d84d20a2a4adc1a709ba075a4acc48f09a6243449584a892af039c347827c92ab096414c495387160cda469c2c711a525461e885af0515253e2c985970bee253638584a8892b125424b886a929710841df49498b220efa4a3c0d901ae188a4a2c1a71287096413f4883858e220a494c3191251250613f893f8b320efa463c44507c919f6463867c927b22a42b8493b849a091c037493982d211d2468c5f10e172344385489d87de2272490c3ef1241198628985f28cb71d0432d463b8c761982323c64700c109e612d81a704f224de34780e6926b169c2458359079905660ac810a9267017410b46378c6e19f2498c29d10bd19ee3a0867a925f02c4490489d871211d2368c6d106751b8e44e86e2925b12bc495c7070cf124a624784a6924f0c6426d84ae924b12ac2ca83c092470fac18c83c4924305a4073491f87da039a377c0b707811b4e37786278676189c369491d80ba086248dc1bd05b60a5232fc7010cbd18ce34886930c6618dc3a6870b123317dc2c784a8922f13841c48336922b16e40df829491cb175c30a82df0b6e23942f94913834e12ba488c035006e0a62487c4a90b1e17ca486c4d3037e0742485c1bf09b2074a484c2d104f5241e04b840502111ad632587230d69226e44d86a4920b21e43a349038b4a1832480c253049601ba47fc081045601ba47ec48f095123ee2e885f28c0f22142f9455b8e821d32277c4f50ab608d411782bc89d713ac27784a68c0b181c2c3860491f3177415348f78b1a164c30148f58fb2069c42848f38e9a1b963a086e491e316dc16f829691df164c2fa48ed8a6e15a2334c6cf067518e631c86688c6318c437183c091d70bcc17a806e91d3114c2e1860e91cf0b7c402463d8c7a1a9415448d983d60b0a466c2e91199054615f82c302a22362472c60302aa1d1a471c2ef05e201ba470c61b084211d246fc899078123760f5821291b709c4137801491b308b403748d7835e0a2a333c74b0ccd23562e8851f0be5234e2eb85f491a31cc43a748cf84fe21d425548cd85d601ba465c70b0e621b9a464c22902a201ba463c6370d2519ae31d866a8d0f1cc434348c58e561c1e3a5870691870bb415f46638e8a198a45fc0c3117d2026404801491831de4411806e917f0eb404f47098e821c2245ec5ff02aa1bda45dc299117321e433b48b7893a16c245ac15902111a6634c87570cad22ce030833b0c8e1d1436748b1868e110a457c43b079d1bfe38086fe915b11bc3a4c7490e961be2455c3a907c122a643f872a8eab055439447158e821c52351c63b0d4505563ab87548133055404c80dc914f1d6c34ec7410d3922961d585b0914706fc25a46978c761a5a450c3a907b5227e071868f8d1e22763a5865891371d5c3a348998dd21a5239ac7350b35225e064828a912b16e425a85970531224e02b82188c9f1b04316c0610c5a193a448c42908dd223e0cf827a911b0b440d5827a911705cc0bd806e9113069c13d488784b617dc13e888590d21d32374c6390dd1220e12d827c9103086410a818b03f121fe3a5874890fb16e424781a3037e12a425a887b8e0a1c463ab871090f31d5c34c41b3800a003c0d940498236045c02480ef01da188e00080610c3e1d14323404d8236045c02680ef0c82188600086230c4121de25488758d2621ce398870a90e3096413e486f8e961b8a17bc06500ce0bda436c0a1051521ae000833b0c421cfc36848698c661a42433c5d70be521963a5868e90c70ac410a486182f20c0a1a2c345002914e60e185390969) (ReplayFast.packedGroup 6 0x224a52ac49113e1152e2a5858094a71c7c2a04a47843a291a528c13b01c5293e24884a69237098448d4a1184c203645084a4d8a92178c3054a498da2124c3104a3181aa0c9c1f24a138cd2288c50988b2924b1c1c437832103522492345c2611491091632380610c3e1a2c1228a3094970b7c3004a4985be0ab2523c0610e3b1a2c12245238a460cec38e4a4587460ef2521c78d103a22ca520c16501b20392369c5350c0110c63698430947f05041544a3d8f4602fc06286ec947710ac51cc5190be128de1848305077928861b783750ad127ee2498a208ce327ec33888b2946b0ebc2d84a33852a23c414b45e18352075a2efc5910bbe178450d86d69463075c0c281d494230b7414b45158a16284428a8668945f029c1e0471b90461c6a516c23f03ad28ae0b380e6905b20b4009800900220052514c2390605289e12d89c6944b0b643064a2385ca0b8c3234a21833a12a250fc1af123a004a50ec311062616c21a8c3510789286e1df834f078119c61848305078101ee0b5807a827f04f409f860282db19c40b64a1986ea0dcc2ff4a1786120c2c39a407b84860e3c03d4a15833a124c4c58734942714ec3004a118a1612bc18f8668941f14cc26149fd816e069c4fe4a0d8a6e16d42ff4a0b812e0342285c50b141312442544a07874610541df4a058a6a142c2b54a0380da019412a4a018eaa15aa38dc0090e3527fe255870f0e1a1a5c374827f0b321bba4e7c7f7139d27f61f689e0938300244e04997833e265a4fdc03501c527e633e81d693eb123c26984a8884702c421189f5125d27de38386c493eb1964437892293e721cc25449d18f9a27424f8c1a309512316462856a93df09043d849ed8bba27a24f5c315095527a62da85370c011a86350865f01c512de2dc81bf09a612da4f3c6c70e5912de24784b693c702dc13f86930c6e242c4f149e5843e24d24f1c0b704fe1a54349865f0d9218dc1f589db09c2247c0e9891702ca06f432749e189be0c6449249df8d2618dc4ec49478012251a4eec447089222ca4edc16b01cd125e0ef8497030d0806299887c808f08fc023820093b313840eb49d787ea26ea4eac24303ad274e1d283be93a3004c00880090db1273e009801100121b724e6c6810d99272e2db81bd0a760a5445386009393031405f86de938f02dc13e4385870a22ca4dcc4df13712716222832707b9000627880010d0a078a436c19710d9270e16f85b704c2151447882949383004c00886ca93430fbc48b471b80261c6a478c1bd11e125ae2dd860e928f004c00886de91e306e449a469981c61a642a248c386360f1240fc29d0f2d206e2b888178cf61cb2409c801053a1f5a408c1b90332074a406c29d0ff5193e1b8864f065120262de84e30b991fce0d181d68f9316dc14a479b80ae08423c3c5a7079d1e0e2a984990a0d1e06018852904311df60f589a900251de613889a100211dd612c873104fa1dce432869a8ed717ac208476587ba0f7c2e28042868709c4137834284bb097412f86208eaf1d2c1b4821506ca0f4a3a5c36706c60f4a3a2c5e705791d0e2f388c28e83091c126873c8e7f111c36b86270ca218ac24987348e7b233403780f905751c8e20285eb0e461cee13782c28e7316bc1e94737834e1e92398c259052d1cbe12c82948e4717ac1a1810504e20b0a262c4c50b3e1322082c10506851c6e00886f48e2f0c341e94701842a08442928013001206d200ac78700291bb63be86ec8dbf1e2c36f46dd8ee21b7236cc76b0db11bd63bc88088dab1e0c36a46cb8eca1b2a35fc7810d7d1ade3c786b686931dd41a4430f80820c3a021c37900850ca61b8830706510d263b983488027004c1a4400980120d22008c0110691005640b80148ddb203400a46df9036005236ec7f300291b663e480148dab204c00a46cb8f36005235fc81100291ade40f801486870d0c00a430f861e0052188c31100290cf619e8014861b0c3400a431386260052315c6b70c551ace35b86b28ccb1adc33246438d6e190a19dc6f50675018637a806080031bd400046258e4618921d3c73f074d1aee39f86be8cd31d14334461f8e8a187a356c7450d5918fe3a2863e8c6b1d0c31a46b98e861aea0a5c6b90295024e35c80928d031ae434046898d721a2232ac7410ca91b1e3a086c68ca71d2c329464d8e961932314c74b0c511a9e3a586a68c8b1c04322407b8e0201ea364c7010d950d5e3988356803f1cc400f46758e621cba339c7310e2d19be39886c889e71d5c27943fd8eae0ff20c3c757030d19263ab86488b371cec2cd466d8e7a166a32ac7390b35194e39b859a89e71c6c27943fd8dda0ff21d3c6dd074d194636f83a686af1b641ab433b8daa0cea0c3c673030d193633a8186829719bc0a546498cda052a049c65501251916329809280f7194403d40618c9a018231ac64500c118be3248060803f18d400f46298c5e007a000c6290001189631280008c5718ac00040498592012246dc34311b5092e478824a926b00d44a346cf86ea1b3a24ac30b092924be1f4892e89df0df4277487d89a621f247fc439126914e62dc853891e3093c4c748d78b7e25aa2aec26b11ad151613088f0874f0c241d3454386ea150a2a0c3750a8111361ba854488970dcc226439f86e6112a194c03906510e461b78390873b0df447f437786ee)) (q (ReplayFast.packedGroup 6 0x26d24f1c25913c51e06015878095930c145884aaf86ea2b221c2c36f0709188e01b8622953b0c245574a858b722a72521c615150927761b989dc91fb135c47e42c18b820b02419c83314851df6137877c92c30b344b049ff808227fa24bc267092d24a6268892894d309b4534464f8072193a3c1c5e30f05251e4188946808701040214b1f826e04c402d80fd0d6d20d641a8009163d2c96351866c8cfb19f413d4b2383de0b0a590c70b0bed2c7e41a801300221ada58ec3a9107d0db625684af091a1334261405580aa001401880230406082415f808706da048408444f389e61c1258dc0c70dbd2c6618c83c0962f21fc2f8432f89b60e241f786190ba2144c2f88ac50e9a1d3c3a884490d8e19d437f856908ea14d429d816b065d1d5630c85d10a26109420b8ac90ea9299e53383bc962b03f409a4b1387160ce2588c317063a21aa587c5d10c2e17fa586c61b0ff51d261f783890c361d22536c5f70e9a1b943848a6c96170f5c3054b0987a20f3c1b083248e9305a421484750e9217e2583c3cf079a030c1864b0585de15443064b038a26133a580c5b71446191c2248602899f123c26784a895fb144c2e88afc95ff16d44df4afd8be216d429b87470e22123c26784b495f702cc073445188a22be62f2860e95ef12642a384ca9383212c30a884692bf17444af479f8f3e270257ac3ef01cd2bce1168231032928d62f285c314692bc60088009019926ce29289b295df25242f84aed834e097c052827e95d7174c28785f295d30f042ca84a688331064223846e95cf0e242364a4989222922571c5c115c52b4e20e8ad295c71554177860c84fb087c10e84b4815302a413e4ad18432084429281f88fdb05d43f646b98d721b6a3f6c16f00dd1db63b687ec953b24540df8597096927de0b080e691bf0ea41f983ce915302cc052861e913f227c4a247e98cea1972311c1bd0372188a3efc15d01b91db63ee829d0f861db43f48a9d099a138c2e587eb0fce2a8c28981a70fc60ea44548795115e1f941f787df071202841e88315067227dc25748a9834e1f84349863310e6104c46f88a8915f10ec4578179079a122c063835906492a763b687e90b7a2ab454e4aa984fa2b442fa4a9d95521f72531c61b14c5237e18a83cc8edb06fc2dc84b10fba1db402185bf11be0a743e187e704b2069c48586770cf221e44378707053227f406a8ae291bf2a743e184d907e61f8c1f388df0fcd2aa655487e295cb02dc52f4a8185a22a02571c8ab0fc52b862dd84e3058125be22983db07ba169c1d880dd02b6183a264c3eb084211ba160c54d058225bc264849b0462071a56fc50f033a21aa56ec0a101cd2806500860095b7038c56cc0a7016a187a4f3c57113ce0ce256bca8905312b5620b8ad38baa17d2454c4af0956144c24787eb10121fa2069c5f11152034a568c0a108260f3a567c6470c5e187c12e80a504f926be28981a712b619e44328707135e09ea47ec513034e23f249ec93d0bf12596253893f8b1e17c2477c0b711de1d4c3a686970dca24fa477c0b711de17d44e3859112c9237e18c88de959b13740d381d0959714342e985f2959314ec29a88b2915b22b42fa4ac7842213ec0fc489182d22242533ca6706712b162f8874908d926fe26789be95530a7455487c295870e242394ac187c20f6c0ae8abf812a037213bc67b0cb6039c13b81d6957b0cfc1924ab98bb22ae255dc3a907992ae62ed88b2865f27743278317065d2ade24c85b0956b176c2ff4385871e0e12559c595095908ae2c2857d04560caa558c0af124127d60d389f4955f16642c58a3291db0e24270856e8fc3096444440d38c3223b2067c0cf000a034a3efc4cd0fbe1f8427187e70fd625140d3838907de1a54349865f0d9218dc07189db0672074c18e88f0955b0fcc2e646a18d420a62555c24113b12aa63f38aa389be0c645514aa7816e1dd2552c4a71197232c1de4aa387da237e05b88de8a7314e449a4aa1914e27a237ec66f0df92a7e06a84450ec92a7614e87dc953716bc1e74a9987d6096405b894b113209f254bc5bf07e622820d6c1ad04fd26ae13789aa952b09c407e82be93ff1734271804291bf069c4ff85970b2a237c13f49ff834e27fa549c14f01b92a461e683cf005e0c92547c0ad01cd2a362c9860094ab144452a4a8b8346090428b89589513098c132861e950f1544229888b0911264e12883971325298e1c483ed0a26298c18c858f094e27dc19c47558bfe1d542b44a258b7206fc25a8533144a0a52542c8fb115215aa541c65b0df52a06447819f0d2629fe31b890a94fb093c1814a578a26069c2f9888504f528561f484210bea1d3438486e50e8e0c6426f892314de295c1de851d0a1e16642c583a513161b5c50a81a90c5529ee1638a2714f322144694a778a3e27c253ac5bd098e1304119c233038d29ce2df83f50b9929c61e086e38dc6038a537c31909be29b62538595077929ae154808f0ccb0a9c15484ed01ea199436b4a578746106c52b85f4917b22f42364a69817e0a2a52cc3eb084229642f84a678cde1b9a532c26d04d61b7a470c3eb071e05ac4704a6387d6144c26e831908420e24530c5f106721b1c3a64a5f87d6252a4f6c26105be245445389ec94bb0b7416d862e94b709b42d84a598e9a1b941e24a578e9a1b941de4893849a) (q (ReplayFast.packedGroup 6 0x6a4190892c85270a6c2c68292876f08440ca822704a90e7e1f6831903aa19e4437870715d1063e06d818f034e1ff21b6c69310d221cc3a6890e83c30be40f58b6b042d063e06d81eb05f21ff40c7823903c208420c7c1eb01b61ff40c788010a2606343fc849b04de07840ca81b7165e2b320f0c0db16dd063e13a82f903d6003400388d911621c042f480130a4e2d9410b40db831e288413781eb05f2003400388d9031a1d0410881af0e021a0c5ba846103c2065c10a85090e8a0db43ec818312860964428885f107e20643c4882f0d1a1a54349886909ba18542db81550c6e21cc3a68a3b0a1624b42f883b70642104c20d81330a2a1b5c07486f10c56191406d89af073e090c4c8828f15990db60c78a2104de07ac17c800d000e23640c68741042206bc380868316ea07840cb82150a121d1424d800f0b7a218446680d1026e04bc20982b516aa00ec04385b106fe0e841b689430fa61f3c1f6831914cd0db6349886910e61d342f8861510a6249c420418f94421a0c0f0800d000e23640f5874105f208440d78701031a065c0c7821504de1d1442787d7128a1a34349887910e6216c43088cd00e20b643eb825910ba16dc41e8815105614241378007001e16f4068812f14660ad419084ef06d9288613781eb05f2003400388d9031a1d0410881af0e022dd40f08745014204dc1b4877d119a01c45b08a21107a02dc3eb4b61907202dc3e94a2185b2028409b84130422065c10a8509003a1f3c3ed86150be21d343848926803b007430a80b71081007612c84dd014204dc2098211032e085428485f116c21d3434d872b0e1228844968b67060a00742c48a3296eb1d142c785d110ba214c3ed884109ba2d9c3878697016e2512341c1e1001a0634003800f03d60be43a08211035e236434187e981a204da3abc1c9010d1a0e1b4844083c3003400388d903d61d0417c8211035e1c040c6818f04de1d14152818302c205e43f6821b05d208dc4d5877d0a66173c1a58b5916e6078442187570fa107861088197042a14240fd81e109e71f4c50c87ce83c325044208839128220843bb880709ba2dd420b87e90166029431586210dae1a0c285849103c213ca3f4c38915ea1fa42b44b7590421ddc40384b1065d250605b842107d617c43a9874d0d2e1b944a04b73909e2dc641e8aa30fad2d665ac885d0c3627025b7c18d035e1f145b6caa30ff12dae0f582f916ca08523c1c1eb05f20854006800711b2004c3be87830451234620988d096d318544024b6583d600343a081af053d231626e88c513e92d8e2cb8589052925e64bc86028eaf2a8c41b46f3921a22e44ca418d83d60be45b182150a12003400388d904de225c3808757031a0b644288819105e1e243ec885b09ba200c3a288cd10be01c40ba85d10c2a16dc12c89cb16c21a6c3ac872f0e62180c30081470a6a192c31686f316ca17c43a9874d0d2e1c244a28913003a022c3114b65828e20bc40c83fb0dae10941cf4b6190ca21fc4a285f10142104c09b4757801a07ac0c68b61031a26ac006800711b207ac2d382bb0efa2d943ab42f9801a001c46c805d05f21df25b3c215042214240cb84a896cb047440181eb057603e4006893b06052d8e00681eb031a2d863a08802933b26743eb4b5f90a2144c42d4b5d8ffe1f143fe8b2711f92bce42689450fa922c613781eb057a0b0c0ab82f9001a001c46c89ad0e0106361d483f303190be60f5800d000e2364137805d00ae004c46688eb093a1cec2f4815705f22bcc11a820f0a0d1c0610a85270e01225e0d78896845308a44584b5b96b6213426b884e96b7134c26e885496b3185c4e04b2784b22c9c48a4b5783d609bc0068af3042222c63a082f8824b0f3409283d0831b22c40f5800d000e2364584818d079a10fc092873b002506360f5826f001a001c192836306c20d944998215031a2324114874102660ad40ab85b10b760be2458c1eb001a001c46c877d057610fc02e80f9079a0c541b18933042a065c11c89ad127622c25aac4e109be213a496c513095d22c640087fd09be144c49689d8831f06240c781c50f361cf2454cb4501c622a432347c985be1f2212ec341116102e605c825c8d1f02bc490868f0505236608085eb068623625a9c0b7077d249605a892496a3029c4e94b4f848608f44ee474585da1d125a6c7ed023a2d2e17482ba918b14dc4624a7b884229ea5a4c5e716092d1e2c1835d0afd089630182250bfd2d160b580e48e4b018439241f38bd20ba40f982bc8c7b03a431e4a6d8a3e0c64536499f8bc6267a577c86f10fe2bba5a1c86f12811cee2f4873a92eb175c4ba88850bed2d060f38210967f17ac08082be935313ec4d44b3d82ea014c09b4b3b8a3a10942fc4b398a4e247259bc1a50336188259ac5c1098a13042d2849b15c6071a599c1a316631fcc28b8b2f9256249a596c5a90b5e182c25e83da8fe7137c3f94b2b87522284560815d1612001406e4b29834e09642dc81bf053229fe53f869e964f1a8c3874b118aa215fa436c6eb0e1e0f0443684aa941f06dc5074afd820204d2543c1ef0a4a151c2834a6382021daa509c5bf0b991cfe50b873e935f16dc509478189ba26ba1bec37d150d0c8e19187809433136c53149ff8c2a2bf2298c5bf13fd14ae29583410a611cfe1b9873e9427286450949b59442) (ReplayFast.packedGroup 6 0x169c13a8369057203f43a087010422085456686b686d307843c782bb03ce1fb453e812f164e217213bc1e104ea0a7c2db8a2104ee0bb417f82fd0f1e0b4c46685b90f5a015c42c80db067a2a1c1588133025e0d9c0168892867b0cf401d80fd010e0d6c0994277944209d414f85b313562bcc306860f088a0b4c1b488e908ba16e43d187a715c615343d4861b04ee002c00186ca84ef07841f784e1127601bc181807102c22b0c38186fb0c761b1c13b8a41122e08f432743698b6609d414f860f088a183429989ab0b16162454a8369007a000c02085b90daa153447480150dda138430d838909aa1d0c37a898f047215bc39586bf0e0e069c28984a88deb0fbc30d81610242047456188df0df21bd44378ae489ab16b42d78a750b960f821b4c1e1152a16cc307860d1356291c1b481e714750da60f0805d067e09d42c38741042208543808369150e2d3443081970a121fb42aa85b910aa211426a861b12812bce0f08a2104ea0a7c2db878f05a61eb402e8af303ce1fb41818a7d1276217407c812f164f214c05088f295e707844d58a950d6e01743c7878d067e09d415e87410422085438085af159b21840cb802d10ba212c4f1874b10812a1e02e821106d200b409b4a2183c209d414f85b70b66288417682eb05d20bfc17e878f05a601bc2dc87ad00ae216406d81c7150e20d40808133086e2104550caa310a52a1e13a849903de084410a84f50986214c0da85cb154600c40168841025e0ea40924a218b662884307845903c216cc30689ab0ef20b4c5508a8700060d242dc85530da92a863cf85b90aa61e9a543c1e10ef216cc30789ab148e002402d81ef13321d0410a4a4783c216e436a8ae3147711743f6893b131d28860f089ab0b6e162c3c782d30b721eb442c8a950d6e016c510883502020aec0f387ed026604bc21b8435014221044258a5f0dd61a5c4a28852944307842db89ab152a1adc02d878f09322a1c0f7885d057a0aec3a082110b5e00c442988f3016e21041f9812493d30b4c3cb49d795461e924dfc31507a926be1e6802f079d0dee1bd8a5e931b162c1f68b52848b2d140728165048904ee26f85890b1a09fc34a86930cbe18dc43989db01c6039c0eb81d314ee04ec5234409881216c22adc55b04f525be24c85e9150d233e1f983a90b12163446f83cd01420c54467492b858e295a468c5890b0e1ff40d384dd11e6144c05084a911a2237a483c58d05a605a44ab48f38b1216340d384dd0a2621dc13f48eb913209fa45cc8b9109d236626e84a8918b24ac25548b9954620f233ec58d0cfa075a458c58b016e0fb43718b5289ab237c41d40d38712135421085d10c36034a418c42111dd20a609182169047031402d81348fef028444147e98a3210bc2fc47cd8c460a623e4c1bf137d02e605c82828efb2a844ca473b966e1b42379c3190a260ef41bdc8f30be10de62b381d483c31fdc414883106f20dec14e87cd15460782341c19f050519161e9855780620c9229cc1bf0525145613087c889df03541f242f98b8625ba0c7c18f13e909960d381d283c32a5c411418f83461c3c340890a807f099406b8298803b00fc0c780db0f8a007401f84ef03c2149c0f582f9031a142413780db093606bc108819512ba08e40db80a10ff2200426e839e89df191401f44cf96d22002151c0b7107108a64d68527042900fe00e8341031a003400381eb05f209bc007803f0e821d1410a821106d2149c0d78557045223340ba87e8845307ac17c800d0e8208440d78189003a0da40c68007001e08dc3f687e8807f07ac006803f04520a8c15d80f9135a2002114c03f003a07ac17c822904290a8e01f801d03d60be41518229042d0a8e00688c904720b6401f82f9032e06bc37988b1056a04bc05087c50ffa1ffc12c898c8453149c400403f803a063400681eb05f209bc0c1855f16b6133c0d78211042e08e4501850906ce00fc0ca85a512ba0af416180a1023a0b6411488eb054601c424687fd0ff21fd43f887ff037e25640d489d7161a1fec21083eb15de1a6c3898539052500fe113803e899f00340f582f90a2a07ac17c84ef042a14242af8b5b0ffa1ffc5ae84cf091e06fc2dc82d90e0a26ac38885e7096a14dc40244ef84721a0c27789ab0bce2da43fe87ff100a144c46244ef85b22d7200ec00d000e23640f582f900261df439d82d901f2007410b8215032e06bc11c8741135a13bc5ae86f390aa213c37987d68f0722e448646838fa61f54289895889df00740f5800d000e2364009873b01f21e0a00ec2f903d6003400e81af04221d040f5800d000e2364009849d003a06bc3be82f90422232439d80f909de06343fe8b5710061fe40d7895d120e275c50c87fa803b0be40f5800d000e2364009852509de1a0c28a801c8d072d6c26e864581b61ff228ac19704221d043fe81a70f890076277800d000e23643be82d9003a1f140c78b5c803b13bc006800711b2142417c81eb0efa0b640c6826f0e821d1406d88cd003a1f4c4268853132a174430a8aa0803b05d4038801d099e12bc18c883a803b1c140aa801d0faa14543ed401d8e1e1a5c382864510b22bcc2e8801c8c8b21e44ca45158ba218544f444ef801a001c46c80130a4a142417c81eb0efa0b6442788010e82036c1088b5b10aa065c0d7848f0fae2c9c254429b89ba)))) (q (q (ReplayFast.packedGroup 6 0x7641564a3f89be253239dc3eb016e281c5a8873a913309d414f46ef87460e9407a4603863e0f122edc86516850d4e2ed84470c050c2618483050dde201a1a7c34f06a612ba3c1c78312291816446888511a906b63a687090dca2acc1de40bd817a0c840d68899078906b605e81ac86e70dd41b986048e17144c26e85f10e16244a4bcc87902aa25e43984a3b953e180a4e9c5d1142d042615e810905850e161c285410d9e1c9c1c3862c82af2abc55c8600815702ac4e9410982ae0422453c5dd0a2a229c3014a2184e203f45918010937b06fc4de4a1f837e145210fc21d043e27ce546829491bb06bc46e46918b461a424d6c1a913591a4612b85af0d220a5a4f5c1b1051527160cb890c937702ec43844c780560c92119c3190ff9062626384c1031208ca4bdc07512f526b619084aa93372c2401883d0931b1b1419a433d83560a0a12fc5930b1e0cf205cc5330c0902a605c825f015125f624784d314ed25ee03c84728c631c4c18c86308e2f0c4438b48cb891e0c6446584aa92db1b5410c40b9966e02e413d494d863224ee383886f12f6248a483c61915cd240651f8a6a91ff10dc21f89d091e7030c0658a1c91b7236c30748e98bc6179400948e388ba18422d0c5e30b41236e22e806e91af25342f948cf87a2009458448cd8f7e149c29289469193179422c860a9163002400880130d7d16ce46d8a628b1b15f4042857e8b0f16dc40244b381822c6a228c2c70fc50fe656083d086fb10fc21b8010830304c409a814f00fa060209dc3b10b61036e467813b11920fe420980db04ea161c2c6885111ea1e2c1be82ed0dea1db42dc82c710ae09ec434874d0bee14245af854d13350df606d878b082616cc228845311d218442f385e30eda251c163843906b620fc05b897d11e60f9c1be885a87f3233c09d88c907f20bbc06d88510f1613544dd83f105210fe609d88c9119e16cc22880db10a21e2c22988e90c22178c4a382910b4e114c1f883f90966155426a467d82f2122a259c04307b50fe61f888fe85232a8c41f42458022002400986ec831b065c0e9413b919e036c2db858b0b1a217c424813b076a02dc1f5818d07f2108452f890712ce22c437586e70dca1eac16382d101aa18ec33786fb0eda1efc48f82ed13562a540b086df0006092c42d83890c36245c4e2846c831b162c2c685e70eda108416389668277036c4248789105e16dc42f88cf04ea16242c6883f07de12cc42888f509be04ec05080b3015e02943d5818d0bce178c2f2876d128e0b1c21f827b12c62334349418d8b6e036c42f885b0f12206441785890b1a16cc582818d04f619f434a86930cbe18dc43981d314ee08741488244831b0b1c168876d0f7e0bb40c68a9514fa1b7c00187ba8967036c42482750c3613841c4855f07de162442888f516be13a4254870f0e1a1c2434086c90e5a074c48b8569036e0c9c2598533098a215a1b6c36d04f5234604a80cc919f036c40148c981b616dc42f437b8842186c1bd48a98e5a23b243bc14501c9078605083151191036e0f083e701b6162c2c68877016e271c34a86e9129621dc0f085cb14e6222a43bc1e10b960f9c43b80db10421ddc4038839034e1f8434a869314e6197c31b883709be29040e981bd052206e4454488b9546210a2b3c54d0985078643b81e1119e2a8c44541e19426133443b81e101b6162c2c684e31172159c05b89c7153223cc34a88430cbe1ba448f898d02c2104c4dd45678b0e163441c856714ad233e2dc883a90ef0fcc43b85b300862182466c87313d5222e2dc884c90ef284c26681e101b609d42c4858d0b66138c43b8801109e267413d88610d2a1a4c1d488cf097a197c31b887304ca12ac148831507a2028407183ef1116211a43bc87703c2284c30d88cd099a036c2b348cd8b661ff442183a905f2114c25d84bd11ae2cb4308860b02b628d417f85e31199159e2c4858d034e09ec33e86930ace27ca43bca1303c2036c2c3858d0b660ea452b887711a21b144308327097a268442184530c16235c30885e30bca056c17f88cd81ba23fc008488b88a622bc21c84331116182a464c41307a9222e2f187ec90ef161c2c6886510fe2aa2430c3a916560f8242cc2710dd9215620988de8fbf1f7c1ed484589c221720f0c5b70b72216406d858903c229cc26684e310a621740d387e10a2621da0f0c5b70b72216406d858b0b0e16344258a9910820fcc50984e310a621745ac8a56803b078400e422983c208a2380c1e10e0106360f0818c8fdb078457847bb83c21fb23d3c1e1143d00260f0800880230784008477983c21de23c7c1e112751d060f087408e7b078439e401383c2004a3c6c1e111911bd60f088e28497078412546d583c226b2365c1e1120113560f0888a82a307840a8436983c22332037c1e100dd0cf643b827a83ef16e43ff40db8b6e09d42d9829f01b60acc16382d305a21db43c885e705da16e454a860d0c1e1eec2a9854d0aaa11743de80dd067a0da40fb874509aa12f41eb85cc86d3179c137896c867b114c3db876707521ed44cb89e285670b443e040db81b60b1c3b64277825e04dc202810a81b7078413a829f0b6e09dc2f385e90bd61e3c16988350b721eb442c80db00ba0da417f82fd05662334543833c86d307842f385b70b7221642f585e9106a017406d878f0f1a) (q (ReplayFast.packedGroup 6 0x6042d1826904da1f7436e82cd0f2e016c5bc81f907fe0f920fcc027027612c4021882308160f9209dc55d0b5e0ecc5c8828a817322643e283c1100203dc013855d09621ff450983410a4e127c09d87dd059a1e5c02e846306b616142be822b0472092405c81f90e32085c34089c488c7009c2ae8801170a1b7409a826d013a06062e485b08277009c2ae8a1304d225740d885c902761b7207bc8990f8a009c1e0855d09621ff450988010b52169c14581b10dba03dc2f585e90bce273c293822b07260d641ad87fb07a6295c5cc40f7832e134c25887dd059a1e5c07b8463139e100c0c0446384c2178c27c84ff100a15fc16f82390f0506062d385a9139e179407f809f026a04c40c0820f08fe08aa07bc771067e0d04128852700ba17b4231813501ee1b540378551168d118e209843f06b610f43fc857d0ff602e44a68712878322dc3d887fd04fb134c0df897d0e1e1a040e940b98a6615341b987fe804f1ff44008b750ff218d4402880111321f142df827d0ff6009c05084230f2e02fc36e80b90842248a05cc1830632137c1f787f50fe21b8437586e70782055431d866f0ffe2bd44ed8a4106720cd4271849b08d6118c193864f09820b8c05c463591321f1440084df04fa1fec1f7802701421fd43f88b750ff20c642118797017e1b740c1842112461b9c1e0866f0ffe0cd4271832705810f060df848f0dc21bac37387110c761a04439837313b6038c0ea89ad13c90d364a286930c6e069c485427d900227a429889370ff20fb43fe831908c202843b787f50b7e0fd4539880903ee2b0426682870ffe0e840df848f078229c443686e10dce036431d86810e2219bc439891f03aa0ce4253807504fa0d3431a49e9926e1fe45cd87fc926f20042988af0804f1ff401387c501961fe440089370ff60fb418c80a1018a1e5c21683c50dd618ec37087110a62005c3fa87f10b7e0fd45ad8ac11456202440283a101c61ffc4658373033a14fc49a4027804e27a40638b6c804f200449b87fb004e00b40508aa30ff22bcc3ff84d1034e0a0c349863710e6075c4fa897d0472142410c87b097331fe42118796926f02845cc87f90196031c3e2879713d205a43fe81a707de24da4d8c8690b2226c25cec8990f892e663fe8b9917372a8c3e24b99818a1e5c21187fc8d5b1ab416b4b978fba2e560cb895c9727090c11e88b2972306c436e45d38ba6143c2f84b8f8bce0af42b6860c971b17a42d84779967e1de20d6c51f03592e2e12d81ab058a09ea5c4c36913512e1e0f7874104292d2e3dd81e716952e164b6805b1046053409b483187d620c20fac1f505790b8617082a7044618022b3c5c10acd15861b9856112192e0e2cb88d897030fcc55d404982d210a4164851f0bae17dc3a9866b0d12011c02481dd047607f25bfc5e90211225638888790a6e135c0df889487c709641f14b7d89be29da5bdc0c312b9243e28f890e916f1ff40d187b0877f22dc1df4ab78bc62ada398c3ad0756042a0a3c1470e612bf60d381d690ef04f443b472586ea1c942a14323886e2bf2019c05b00660c8c0f7821096f3026406e814f025d2dde28988388e93144c3a4488591a622144414b7587e620240218af096df0d9c2964b6b87e620da5b4c43710592d9621f84370489107e1fb83cc882b031405f86b68777107c20a83bb16852d8609a807d02612d7649f84a8965f17c42c788d8964f046c1aa85f68c07107c3014b0b875e116459749bd9012138c2a68b0b058115b6280822f0ab1125e396856c877f0d2424b43a387460efa24bc011137906ee0cc81bb092d09461cb8251164d2d6e1fa82f8916b102c45a49eb818a27aa5abc52712d92d0e52484aa964717a45a14adf838629242558adf094d2c562f48b22948b2c5402e8a2092db000c02d81b112d90a5e0b0891e8387106c52241c1852a0a5c0e181c1126916ae2d5849b0df9298e4af80af14c52d4e2e88660969b02844384b4389f60b0a49bc93705052cbe1f2809908211b6e06580c30dbd18d631a86db07212cb62df88aa941f16dc5074b2b818e04da593c5270b092c9606080c70dd928ee0aa88790bba28ec2a24b1f826e131c1ea46fd935e2c1a239c4730dfa0cda58dc0cb01860052579c3f710112bc61f985bf10c12b9e018830c95cb123c5928914955f10fc21b8a20943b1474253479b81fa0ac4068802d0f350ab607482ac93e7140c0c9849e937b00240098a1c91ef144c1f686f308562aba0a1c15510f214ec0de89f28283055443c8143028223dc14b4055867e01524a6c3e91299232e26888ca914f16dc45343738b7226f20abc37302ad25e606d897880ab019402a438586ea0e121cfc4df073d272e17189ca914f0b7c4534a4986162922566c01d163d1dd606d8774937b134c4de495f8c2e257a561c1a712b11f262da87c892eb0b1c4ba4aa781b62a9a398c0db0e611cbe06d872e9193170c46445a18b82168244bc26b112d14c61fa8530898f0d942634ab995120a5a559c1e7046d2abe1f6831909b62ba425380a7016a29224e3c259138d2aa60d8895c953f19640714a8d860a0c2c2534a6b8bd62a52531c8850505288651085e90021297e0d881af0dbd283e43c81550a2a283c3004a5781fa060458a809f00ba169c1d98a20939327243d54a478f7e1eac00e89c8835b0c640d685f0855b) (ReplayFast.packedGroup 6 0x1bf238bc0030e2d16ce00185b28f1b000c4794229800608a23c5c003160d1d9600187ba820b000c082434380060d0a3a1c0030f1d0c36001830c8627000c189434580060d12188c00306211c8e00187228e83000c3a0473d80061cf237ac0030ec91b66001878c8dab000c37a424b8006092a365c0030da90e76001839c8d07000c36544d5800613520a8c00302a10da6001836880df000c03740338e9614a2012c003018e00c4012852b0f1e00ca15cc227038d0ade3a5882c80d7200409f885b05da26642df806b056e16bc1378271002a0fcc4d742b785da26642df806b0bce25ac3a1840b116a20b209fc80110b60a745b9406b86ce268c4164069859e1a0a031cb7710790156001835b06ce016c07c81210f1e2a1c10c886303ce0ae415b805500dd0106224813f08dd00f605782d310e100363ef83e0801725242fb400380061e2c020803d07e62cb2001c00d0016000c031806b00d2230436e878b053a1b6455186be8beb242c2ed8678896312c44f9456d896215b225ac4b50be9240e2588b8e87830f042fa48db956e17d246bca0f0be916ae2d585f4831306242fa45a18b4217d20fbc4b103ed232e4b785f4918b2bdc2fa48c395c617d2160c2c10be922fe48185f4901320242fa41c5838a17d225fc4bf0be9153e2a785f48aab15542fa45538aa617d22a3c5470be9126e24d85f489cb12c427244bd897a17d22e0c5c10be917162e285f48b7b16f42fa44e78962139a2acc4b10ab1132e26585f48987130c2fa454d8a9a17d225dc4bb0be9127e258849e893312642fa432b89620caa021c4b10085138e27185f4916b0d8c5c045ad85da179c2d643a388360e8a44dc38d0add0d7e1af837690db1884436489982d611d2436c6af05ad215e2f3860d0c1e215c4bb82bd057609c445a4857801e09bc45a82be8493092458840cf826e033c291484d80ae0dda41dc38f048615c2411c7510e1a2cba3ffc6e912911f560b4889d15062ac2091c64f1341033e06787cd012e03e409180d10f1e00b44d283028f9b04745a5478384b60b1c13d45f5808617d43ea884d154620ec57888568ee30b4c53146eb8b861bd446d46cf955e04c2326c7bb1696079c08f82148c6b096c15545f58bea1ffa302c26d117d17d614e88568be7169c15e45c98baa105c2f8414385c6050a1c2c5410e4e111c22483850d9e109423a816b0c59038606c816301c116b62e1860c8093068c024459987d229b22c8c70909fd16363c7806f00ae2b1c449457d8552226c2f9456780b62caa298c2d30c2a144c12f4523969604ca280c87f0e0e068c48744ff8a26136c25344fd8e0e21fc48c44c582d611d403c81d6898306fc32744b58b822ada23fc027100505662058158830b06144be4463932a241446943c189c6153459a43bb96fa061628f8b2080370b8400d82df0a8a145447c8601011606140004095812a2a4a1b6c25904f50d26166879285f30d24009800900220c3418883cc84bf0db412f859711ad08ce12181d483f30b7c51d418b8bba292a07bc42d0be21d4405886e9078902e650c87fc804f20040138b750ff1009e3fe88990f8a200401387fb031603dc45b84e307661ffa013c7fd11321f141f68027100214c411987ff03ee02e40df85c70b960be440283b3032e2e5445b81f90fba1e5c13082df01621a842ee8ae501aa0e841f043b3891e0c6426f88c5121508ce40084e314e508ae16886048317062c07b8b9c831716fc01388010ede1fd427187fd0ffe010c55184230f8a1e5c0c581970b9607e20c5c3eb1216062c33c41f98aba29a414586dd0b5e016c5bc83e08333098450887cc81ef03dc05c87ff0b7a284c1f3802710021dbc3fa87fd0316065c5ca88b70fba157414585ad0b5229d44de8327100a26e42ee82df0c2e283c361418b89be2494383886f147e278405383ba81ef02e43ff85bd1426009c34d86590cf21b143ac80f7100a161c44c87c5125e062c2d285a907ce0a2c0cc818883171e5c05c87ff1426009c40081f90a66151c2e886170c020b6416f87dd04d22cfc14582bf152a0af44e780f9031625dc5ab86dc83f307e426287fd036e137c28a8b9703a507e61f38199864e26e43fe40f781721ffc33c85bd142620042a68ae107ae182c05c87ff100215342d285e30bca159c4e781b7168e08e43fe84df03a902e650983e7004e22643e283f30ff20fd43fd80b904ae16641458421032e03da05cc8990f8a02e42df84d9037e009c34d87130cf224540e9819712ba0a2c3fe87dd0b52123c16f8181944a201205cca1307ea0fcc05c83e710fe21bc3fd87f9096207dc2108b51030217d42fb861703f2066411981c283f314743fe419990de10840ed876f0fea1fc40cc850f0ff9066626c819910d6148c0ce8a3e83b702d44614199837e19a424a886b0e3e20440cc86770c9a1c440ed854309690606210859104660ef209dc4d903a903de46587fc817322643e280270782157405c813b04560a2c0d886dd076222643e280270782200407b80b9027608ac1458197142614943fe848f09a6060427e858d0afa15fc11c890d0cf21c1c255831503f20f4c18c87f88457200429280270aba284c134826d0fba1b7414282cd0f2e2e144b6805b00ca085c280857d03f311ec1cd413b817212c444c87c5078203dc013855d1426010c24f89cf0276))) (q (ReplayFast.packedGroup 6 0xb82244c5d71255121e169867c828716dc0a141418b6e0502242c2ed0e45120e270823289030fbc5a2418b8b6e062a230c61516a505fe230817e88871184221444188c211021cdc4610735072623081c888bf118422f40078912001a23ec483000d11ee243800688f3121400344778902001a23ac48b000d05ee0bd800682e305c4003417382e6001a227c44f000d10d621a8006886710cc00343f187e2001a22bc47d000d115623d8006872b0e5400343998732001a229c479000d10f623b800688771154003443988ae001a1fbc453000d0e4e1c9800687eb10e40034375887a001a1b8c43b000d05de0bb800686df0fd4003436187ee001a0bcc179000d092e12587650aa216b2140c82f0fea0a044108aa3104d0a0612c83610b7a0dc41b783f3075220242e6882b099a209c0d3837513420ccc0038315115e2e041e8879d0826028428982d305010dd61b083f3104e069c2de85cd099a202441583a90d9a1b1434b8707128a02841e8831512590d8623a800706ea0dc41b780db07de13641b04475905e0dd41b880db14e613340df84b90e321a0441381a7136d0d8619b86c30e2206fc25c427385a2181a122c4e310ba215c429413d8702109423a410585be235a04bc58106b21912003c097000e211c2b183b510922dac40440979086010c424880d0fa22ca406a8563076a2dac59640079086025c2b1884909c220343e88259000e028406d8615104a202c3bd8513034e251434686950d2621e432f863710e609944ec891313f606f41218315063a28cc49a889f01be0f9c09e8abb05ce104c4ba4007812e212440687d11086069c00388fd0e0a1c3c38886810209001e04b8b0d0abe27042b188490b7e20341f983a911be284c58483d106c221840028007097612f412285ad04e5025e04b875681a3032c55440978ff6157c2b1809704ea216416982c70f461f9400e8b251096107c25a802501a206d437687790f6e1b3a012c41f0ace05bc3b2864d004a079c39c85f307a5212e04b8859058e1f9416987a3003a1fec2b18b65155e07bc376874100b60854438884b05da2662438c09710b20b1c3f282d30f4600742b18aaf0dda005c209884309ba144c412880b0ef617442f887470ea61d3443c86970d021c244fd886384b2069c06d8aed13b2187c1218a231465216642188578a2613740d3825e906f1d0410847b782de1d943a18b408407080c3a04779812e017404b801d00b6015c37683690ef1158e2b187568f37253c14043c386320f0c2ca84fe8ed72c1437546cf81fa1b3a00dc25b058e175c06d88d3110a156c3a388790d4a055400d415196c205440984097812e1d5e3e8880d10911c8e5a488570eca092a33ec0bb085a259a2b1c88b106d14b612c819f12121a4c31b8aaa812f1edc42182590a5a1a4c439897d035618dc424856309c6025a2b1c88b16d6284a296c2d1111d14ae2e0854d0c1912d63d1836900ae00740ba81370a4628f4592879a883f1d043a1820501f2148a1e3c2d3085a17e219ec2c710cd0a063198280856f16f424d88a50211091651a84b5048909ee07380e302ce24d2105c2d91205082606e815b029e0c0a103c369057d0496167833c820b24342b1837281a309bc42c40cd871a193a04bcaab108d01a60cf824113be01a2035c2d312bd014e16381250fd500be003800f053a0342015c06b0fd62004015802f1026216a017c02f00a62174092885b019a0fcc04b40cd84ea003c28480a1019a21c400e886916de14b43a6835d06c623ec20f8b59078e19f204bc097075620b41b3836307a9025e3a583cf105a14b40f58722805f014c017885d002a0eb404b827b105a14b42f582c3057e081c104820b05b20da417f8b7b0fae041401d84330ead09ee1b3836311e5042600781eb003a0422092c2d305a21ea400e87bc820b036c3b58523088a1ea416980af10e21a340aa844f12e6211a04bc015020a025c15b40cf875217142d8409d853a216a029c02f164613ec27c84f7068e216c0298015021200742954053813a218a017c26f04e20052015c5091002033c029834709f2049416182bb0b4616bc13482eb0fae00bc002880110b6037413d884707ee0f4417e803100560844295427b88c2117c4b441259002033c0298509121e1f5c12c8125062a00c4015884f0a5608443a087a9133a0b4c5aa825d84f621d425741258a12243c3eb802f000a097446085af024a0fcc42d48c189ee13e41d4885b10c716fc2d843238e722cf4431425d868e2dfc2d7873907a209741fb885a805f0d1c002885d018e00bc3d48b7f05a616bc5a688690e9a107c42d4053819e200402982bb06462304479cb8110b50c8e1b384051059014e48787d706d223cc3d480c700a62cf419183671059243e003826916360a2c0d8852a91e7230442e850905a6216c057887110d21d341d4841e819f13ec06788f306ce2da2479c0c709f6258c460c3630a51033e3d480cf100113561f983d0883f174447d85f716b2104c20f40cf90b613ec42e8509109e14ac29481e706ce0d7414e87d705a61f84434874d11f62d641fb84d5091501ae03587ea8007000c06747cd80061f32375c0030dd51936001864c8b1b000c2c645238006148a45ac003170d218e0018b888fbf000c5a541f9800607e23ddc00315cd1e3e0018a3a8b57000c2d546fd8006) (q (ReplayFast.packedGroup 6 0x20d411481b110ba1f6c42980250c361f44420405580aa1f7c1018367106a10041ff80bd0b66031409740bd84060d9c41a843500aa1f7c3f188410826007405084150fb60fac12c80db103a214c19f80bd14fa0b641b481a700e2176c3eec69b08f9080e02a87df0fc6210400e820311260da43ee82bb049e081442e812f082a1f6c3fa88350fca10d23fac89306d21f74127885d06ea1f9630d87d110a5080e02a87df0fc6210400e819704061f941b48057025e028420a802d0fb6250c34a86e90fea20d41ad803b010d1fd620984351246214a02ac10100aa20d23f2c2030c9a0c0a02ac01d01fa015435b47e3887e10dc41a47dd803a247410c821300b607bc35b8a6b1069164e1f58421016e25042c988eb12911f461f58421016e069c28984b50ffe25023e5c2d110611e9e0d481d28f4706ac12f479d81b62552006c5af04da00323c7c5e5130e2c2a365c6cb10790f6e1fb836f07b51dee29b8a0d0ad211de222837f08ed1d161b482bc8e4305bc17583028e3705cc21d80068a530b2c43340ef81de03cc338433f867e0d1c29446cb907e000c3fc425384a61fe2228c6cb0b010e160b9817b00dd094e14e883e845706fc485813b1022068411d823f0329000e3a28003037e08ac349863709b2099441c422b8e8a08ac0d38838845708ac001874504b2094c420890b078219fc16c82df0cbe1f8c55887a112121ed412783848457000c3a288390fc2251405787a102f208ac16c8a7d05a21ed2115c1a70781000e404836f04a6210400182a50e8a096422886170e361ed411588388e37185c16f85dd04b21ddc40381fb003610a420b84250e361a3443488790d4a1d342a285df06791c6e3f08838800720e43bc82531082185c3f1874504b2069c11587710f6a1e841278003070b29f432687df02021c82001c7e30e8a09643bc82531082185c11587b51196069c3b887a10ba220241f384e301b609d42af8777100e0b641b482ff00ae0944001871b0826101409780a1128a1a3434a886910f2055437f874d0e5e25cc30085d3037a0e123bcc4e30b7a1d523abc2d908f914ae12c80db117609921e0ca7f1329094e3bd852b0daa094c3ab8b470b7617343bc83c111920f5c526871a8a571d5c29585e50bc61c6c3bd8611168e1174341477b8ef21532295c52b0ef30a743e7883909b206fc1a68265015e19e43d08865049611443f047578b76133427180431072123c14e85cb0f9e06fc12c8b2904ca035433b83e110f21c442d38a248eab0dbc2e64745853a1f3a39dc5d7110d1c8629385250e351506390854082a317ac0808150830b175c0c2457d82f605cc2be472381de028c08b4069815e01a2376c9d9139a268236cc17b04a60c0a36bc3610b991b4630c88ec85030a04431427b850209ea1c2c28107091aae1408b9283330a040cc40498502012233ec28115bd19c6140886a8cdb0a045a141c185020702334c28111ed1996140873a8c970a04524464785022b22197c281065d18be14087548c5b0a0458046238502188a313c281153917ce1408ace8bbf0a0448044cf85021992258c2811429127614085de892b0a0452e416d850205b223ec281146510c61408a22881f0a04459440d850210c2204c2810ce10cee140833a876f0a0431343af850219a21cfc2810dad0e76140862c86d70a0432542e78502191a030c28100c1095614088f0844f0a04368420d850218ba0fbc281138507b614082e6838b0a0424a4195850224d20bbc39308e905c633786aa825b0f9c23a4003800629f4062c05706d102063d88281017e031436e801d0fba060c3f8876f014209542eb8607100202041f584210c360dec57785f10b160e9434d86590e9a284448d89db0e12191c3fe829b0c3d020605f80c50dba06bc00e825502e2020430388030fba175c135812d081206542f9817703da089c1094177803a004c3d3805d02ed065600e820d032a004c1b5835d0266056423d419590021ff426e801d0fba0d040f6849d09f206542d883a106de084402b8181038a01bc1bb843b08f90606130848f03ee12e4336865305be1a8c3898180841b08340bbca03021604ca096c0a1025a0dd44e781ed093a08440ca87fd047206dc1cf417182e2181c05c880082e304a405f80c50dba00743ee826b035e05c40bb806f03ca084436586d9073a0edc2cf85a5093618344008805099e27b2040c0bf018a1b740d783af068e0cfc40180270abe14a404043af8502095405f80c50dba00743ee81830fe21dbc05083af07d6175c2108803004e0dec30d858b074a2964577869b0cb2284448d89db0c8e0c6c30f43af8c0e113c21a83af068e0cfc05f80c50dba06bc20685a5093612c420885291051103605f80c50dba09ac2278435067e1024401840d06de04cc426847c881316fc40143b7825205c40bb806f03ca0eda203c40708111036206840f0b61020609482190102085a303c55f08fd095612a847e8be7126c258849d1266004a12ac5130ff9089e4d381ed044e085c02b82548103280c04081e500dd041e2f283ab086611e437e83cf01061044007826b01920534083817d00de07c43a245ad87522a42041c479010611da140c7f505021f2c14e882e8afb01bc341854f0b050e1630b8384838316e40e045638b6e1e3a25cc5b915c912d628988228917175c2be42e18bba) (ReplayFast.packedGroup 6 0x11242b4823d08261e4c07881950395020e3e283f70b76082430786d5005e05ec003808501060d6c3058a1301be12f42a9878f13a108261fb802f0f8a16ec2d385e30bca284c1ed89d1008612f430886d505fe0e5400341cb81c603940508161163d00be017836e8227179c176860c805f1f4c017800f14321f5a088c513045100be1f987ce801f1f14089880900861f4c08885bb0406141c1278b750f1e1f3c21183b30f26065c00785e3005d044e3e2836f0fa6172c2dd81130a9a0b041eb88c9149a18444e882fd168d044e101850707e6093c3e783b30846065c3c9800f0bc61794017cb3913a1003e12585bb160a1d94375806500ae1634007802f04ed04461b788090f8a080c06f80f7849e141a06fc5bb00860f6c1fb83b104120f72049c7d309b616dc3e383a70a2616f404980df0222264422280f68223144c26d875f0eb21d7435187070cea13fc257859716c606a423e81cb0e9503de2e887c502221f3c1f680f70f2605e423c800708260dfc53041118ba216dc3e283a90d6e1bd420a841308660fd42f889d10e8e21e40fc86910dda1db206fc7d30a260e9c2e885b70f8a0c5418c87cf07521adc39983d1082610cc1fa85f10fda1d1c43c815503f226443b684450d221bb2049c1110a761f4c28983a70ba21f1416f82e50eda03c406f865910fe17c42098093062a0c6439987ce81271f4c1d3853b05ca024c078c4db03520c74496870f0e1a1a0436485e113aa1594327833281bf0b6429d87d30a26174426d87c50f8e03c418a83190f9e0ea435b873307a21e4c20980a10be21d4c3a6874f0d021c2433a89fb022a09ec06f832d02c228a42b840f18f8a024e16c853b0a661f4c28985d109b616dc3e380930d861b3436286c710f21a04383887f0e5a27ec27f84af0be204542cb81a308260a6428381b7039615c41bf871b08ea1d0c559838481270b9429a853b0fa6144c1d385d109b61f1c3b480cd0f9e218435b83270f260ccc1c683830aca10c42078a89083a17c43a9874d0d021c240ea84ff04aa188c2ca80a301e2024a066c4db07da26e4066833882231f4c28985d109b616dc3e287c70ed211dc372870902221f3c18c83ed03860a6c1d2866882231f1c3e984db0b6e144c23b867b0e1227ec08982e3022a0b64363865b0ed221841d486b7064e1e4c08880df0142028c05683d10c3e0a3e18a8431071a0cca088c5d102c228a42b58a430e56044458b4115851e08cc3d381948227144c26d85b708ee1c244fd865b0ba21f1c5008601048608f43ac875d10fe19d423085f10ad2104c1bf847502c205e43c98113022a037c0738195065a06a400f44778ba21d34396875b0be215a42ff841308ed1ede3ad874d0b6e0b7c30a89910be211143dac41308f1094612885068f672a2421847b1837e16e414c853904c62b6c21843498b4e173c2f385e3079a1f0c20988ff069217da011c42110de1c1c43f8b510b92008a0d6c6170ba20fa421081a303591e461d48790824b02bc09247af87e222823d1c44715691e461f881f88ef7206c4ec4767835612ba082c5dd02091d2e1c6857083eb17a413781f48d7705941728140889310a449c414b87520fc41e7414181b20504224814a8aaf0f4c3a5855705151ade1f886b683db1aec1944145828a07b21d2c595074a287433e474184c621b239ec43108f90d46215835081531fa41698ad301522b2c113473387e22aea376c499171914c64d086cd0d2e040c34084e10dda250c0e98243014a188a291c1bf11fa21ec57f45078a461ebc2838aa30f71148e29187b08a0f141c3da4523853a1efa283c7bf0a461ef41f985071011148e3d887bf053a1ebc29882430f5e1384291838907de1ecc3b387b9132e163c32c86790d8a074c19c831d14821c5631180a504aa227a2c7c51309c2186c432870710fe2bb44fd89130a161724323453189c2148c29882290a261ee21fcc3150b7e0fcc1d483f88a631384399868115fa1ee2291c7bf06de1efc2c785c7099a1ec414e85230f5e1ee44cb8aa30f6a1ee428987af07521adc3c880af05a614c44a286330f82104c1fb841507bd1ade0bc8371157616b42d9c35908e9163e50987be8a471efc3de85bf06de17343df84e30a0f010c3d887b90f7e0a7457887af15461ed224bc3a907b50e9e0df851309ba174430a87c913fe1c4438a84130e521d6c3bd409181220e9a20fc3f1115510564d788d1079d0d7624c850686870dfc24b4323897a182a188c3ad06210ba659b820c85671ea43de841f0fd50a56237807708d909f628f87a28453186c4bf4203834609f20e4c2c705a60acc3f780210f59040e0d280b3128503165448ab9052a035c0dc861e80ab09c4103810300dd008e2e989fb0be2163c25389ad063e19c2010c055017a00740108341068e288435b81ef00b620dc45a852500461d04062884106e2080c39e81c9010d080e1748302818b00740108341068e288435b81ef00b620dc0d88aa10fb502f609087de80ab00740108341068e288435b81ef00b620dc0d887db116a149442e88530f7600b41918acd108205e4012c61b0fa1008602a841f004a1f3401088350bd60404291805700b60d0c1034021803a017409980fd01f21adc0168a87004208640f3835d010e01ba012c055003a2b343ef8179029a1d9408f80fd0202079c17487b70d6e))))) (q (q (q (ReplayFast.packedGroup 6 0x18541b08513074e19842f882cd08261db42d582f904d203442d882b706210546209842d0f2e054424240cd863203321b2c36106ca0dc406485670b5e0eb41ea87bb05150d961b880c906c20f3a17cc5a7079e0f344d78289157a0be41a0832485f3169c1e686fd05f217b41b1836503d6085a283c36306ce0f321d9c3b30a0d02f605e850686b70d6c283427b84f6141a010c0210a0d11462288506890b291428341fb83f61212068c0d10a0d0ade15b85068213042428342498492141a2cfc64d0a0d16464658506836707ec0d9458d83f622da2b8cb150a0d15be4f585068ad3297c283401d803a141a2b3c8970a0d159638085068abb2d9c28345479356141a29dc9b30a0d14e656885068a6b29f4283452f9126141a293c1fb13dd14963a185068a0307ec4bb44f38aba141a02bc0570a0d07a60f4850683cb07942834205840a141a123c2470a0d07be0f78506841f083c28344eb83f614ba02dc05b0a0d07ae0f58506898322042834217842e141a10ac2150a0d017602e850680b3016428342138426141a10cc2190a0d12ce2928506895b149c28341af835e141a0d8c1b10a0d093612685068903216c115c29d004d0686210893a827706fc485822b027620440d08539047e08ec3108877041911de053897088e723742834471891a166a233c0af0ee9079e0f38506828f05240a342118422141a20ac38f0ade01d423844098bb21b4a0e4c1c91009014e029801487f31fe41d483f10b860fdc1ef43b38e860c0a18dc2530f9d0186030871c815321fc054430f84c21cd2127c9930a0d07362ce85a30b3e033a073c2d50a0102f600e80bd02ea1d943ef87cd03ce03f408f88370f761ce41e985a70e89007e1c1824f003e013e14e8078803f0ecc1278383003e02dc001830e803f0fe41d981cd037e06f44a186950cbe1b24374801f101e0c6c41c401f839a250c34988730d2a1ba432f83b3049e0e0c0de803709ba0cc41f58a0701ce038c30183091482276c0b480d708120b9c31184910c7e0c84256801f0a22013a1fcc383099a0d22198c00310790c6e1f58a4113b6039c071864f04aa076c18d846706610ece1c181bf0b7a1334556438d8ee20d2a127c24f0707137c428435b803a12cc2b386cf0dbd0d2e3c1801b082e0c4a199c547128d0c4e434874d0d1a1a9443c82590c2e174416f82c711a60cf42a284250bbd09ce28d827312110c3e270883c852b13843d4427b86020852008c5e705da25aa004c01300120044187427794f21e0a127c4e1004d092e24d8312845306740e94209837e13743d382330a2627ec0ca823d027507b640b86d081e302dc05580d70dc5031603c87d88127109451c408584c20b7c47c4083844a0a5417340798f8e1da400787db01261f5c3e9807910120f9c041836f010a03640628333063216dc26f869b0d8a145448d89b916261302062c00f0fb6024c3eb807901061f4c404836f08460f9c3e387690ba2185c21081ad096200bc16b86c50d5e07b44dc408581261f5c03c80830fa620241b787c70ed208a4199869a8107024c04187d680f3024c3eb807901072dd43e740798fa6020c0d1807881070ecc3e940798fa606740d4807901621f4c1f682770086003c3ed87c70b96171c04180e304f6035429f83e106e60e8431840838fa61344125865880f3024c3eb800f0fb61f14283824f0fa6020c13b84d10b6a1f1c3b4879302f20c0c2e582d9037e021407888790e2205ec0178209150a031433c80d90a7e075403c82e68107024c3eb82770fa6123c268800f0fb616d43e387690b962dd43e783b3033a06a4210808302f621e4388838b0412228c29f819484ef09dc1a4c5bf0ea909de04987d7001e1f6c3e287d3091e13442da87c70ed22dd43e783b30346141c1278421010605ec388837f1312228a049c277001e1f6c30a836f012509de279827707520fcc2df800f0fb60fbc30c83890f8e1da406a83df1156111419385cd099a1f4c2db80d9134211cc363816b0df618bc4834277801e1f6c1f787c70ed20d2407180a111be104c13b86c3112a0cbc3e9434987e616fc32e866f13420c9c430427793420c9c1c483ef09c20fe419c42298452003c3ed87c70ed209dc32c87d306671084017432d884217c2160c5b705ca10c43118ad684ef0fb42db848101c6290405a80a70c460a4c3d9829884971c1c43783ed0f8e1da418c8925074a2c62114c7c506de1f4c078820987da003c3ed87c70ed200bc0bd81cb0cb21f5c072880900ee1ec20e5c3190ba2185428986f30be216542c8874c805f137c1f6831910de1c1c492802e82f7137c1f6831914ce0ce4362811190de1c1c49283a481e3137c1f683190f8e1da4209842b085a1e4c0bc847506fe0ce406fc6c510de1c1c49283a5145e19f2042c4df07da0c643e387690d86020c19c8413085a0dfc3c9817908e9020e26f83ed06321b8438281db005f0e941de400f801e1f5c041802f15e213ca017c02f0f8a16ec0418a13099a003c3eb838907de1f1c3b483270086268425e86cd0d8a1b1c3e988c90c761c1c43f872d148202142f189d11432186c289811106961f3c2e48569048608f41a4840f062a13aa042c3ef064e2684366863b1482044c3e186c70e5a1bec36287070fa6010c1c487c70c1a182c36a844500e228643e785d70c36144c08889fb158a) (q (ReplayFast.packedGroup 6 0x96406d80030f521e9426e87990a260044346869310f218dc439895b1226090c18e81e108fa0fd421982d90b421e7a008c2590fc224243ca85e70022230c21c83850a4a263a128c7a50f2e0a740e2caa300f1003e0be81c5103e003a0bec797053a01e40be81c5808606663d28af115461e820bec797053a01e40be89d70f4105f63d68797053a01e400182950f4a1cdc12c80030f521e643b185d10c2a144c0be836103321a6c33c81d30372071420981e112261c3c34b81030501078618a8732838b144c30a85d10e1617c418e87530d2e0a020ccc8650e0e21fc13f891303c217c20bec2590c2a17444e5851307120fbc2c7832f0cb21cac20b8425148226d207ac1a70b1d03c6356843080ef068c28f82d509f90086227847a803b01dc1c840038abe009c5ba829d00f2157c19881c513ae0a7403c855f066206641f580b7000603d4078817d12861a5437483090cbe276c346887904b2036c00e802104a2147c42942518c2e1f2a00ec0f7003a1c842cf83b305b20da423e852f002e06d20bec197033e14bc07b83690b3e0c0a078c5090043157c198819907d60a7403c80b701ea000c12c80db0842094401085d10c2e2a8c4a0817d15de03c43bf819b034a1a6c32c861f13b61cf2128c2d1130626c44b340f58eda157c0cc829d00f20cc40e2825901b602dc1f58251138e1a3434a88790d4a197c3748911123628444ed8a0706120b9c1ce8663093a095c16f85450552035c07a425783320fac05b89c70d2a1ba450380db0d1a21e450888690e9a1a9400184211532002c37783510c6a13b4419425184921db2119c0f50cc60b9a115c61714f5071614e807904b2066414e80790abe0cc40b483eb015e0b4c4ab419986de16fc115800d00f2157c0cc8b75066202dc06d80030466214c3bf825907da202402181bf0d42035406b83e10742174424387a502f214d416c83c1132a069434d886f0ca60e8c50d81c4846708ac00680790abe06645ba8aa3066108ae3bc855f046608ac03c4249858e0b2c006807883f70b7c2ee84b88333157c01340038abe000c013405984461c92001c199000601642dd82fd0d0603dc0fd82490eda0b1411c819f09b227e41b642498a9a238a001cb751546000a02cc05903330a7400740598b7606644cf824916ea000c12b88b1052606fc12c82a301b6010c1f686a101aa0f741f083f70742169c21085cd15322c1430686eb0bea0b442b98059032e0862124c3f30b7606644cf825711620a4c021825105460f9c11985cb095a0a4c0df825901b616ec124806f0ed611742d384ef0d410a4e2a684e3168d09462dd8199133e172c12b88b104a22d1c119854c84af116457c423384b22a020ccc2ed0eda1b542dd82330a9a138c55688bf168e160c46480030a120e6445884b308420a740078199033e25d2119c2ed0eda098416c89150d36219414e800f0332220a105c62102ca08320cccb75054504fe0d3868e8227186c09f861b0c2e16fc23f885d102a0fcc14e8a131026133457883ef064e010c25e8113109e26743b687830d2a1a4c32f86c90c6e254c19b833504ca11ac18e825501c90236046865082fb285c3708a36817302840c0400d853a0034013817d01721fe20bec00d0332104c0be80a101920a74013879702d2186c0c0417d853a082c279819908260034013861b02fa08cc14581070ffa065c0d883d1096a1b741f386ff071211241be87968467082c2d784d482fb00341a08347088613542d7817c84170664209800d062a0a74013855f0ffa2d541f7838906721b14383887f0c36144c4b241998332237a0fcc739020e0f4a0ccc00d0142032414e80270f2e186c0b48429030322745418af482fb032408341518b4e03440848310820f13cc0c0828a81870fd44164081851206c40d78311133500360a8808104a60d845098365053a16ec06183f9092e0fdc1d484bd0976041c00688db0b6218444e785e705ee056c1fa817d08f106060d8831081870a743fe815101861c1438881f88187123c14e80270a2605441b08a13099a16ec58184a7032e0c544a882870196030c36e8181079a10cc1fa88e9077d06061d085a7075604243b685d70301020614e8081037e16e43f8802702a21ff40fc81990e321c4c12b86a30d021c1c104c2090531066626b81bf0b72157c2dd81f90e321c4c3518681007e1c1c11987a704120664149820b0ed907e61fb85bb06e612dc29983270c16169c1ed4081853a009c3b787f102a216ec3fe83ed0a260d241fb836f001a02043cb842d016205ec017837f0cb20a5c0034081853a009c0a885bb010213cc145856f032e1b7449383b10e1a0f6c3648327137100362d483230019070e18c83ed0cf219fc4378707005e249432f81c313f6293c21584770ce105462df836f053a0be41b187f9053a0fb42e684cd100a009c30a85870ffa05442d78269001a1db419381f90d8626e20a8c29d0632009c289842d0f2e020427988050c2a15bc14586dd032e05441d884af0eda1c14473856286c70a743fc829d100a1ff401383ed03950be614e83650f2e161c01388050c2a1ff41d6874705f21e443b642f9853a201401383650f2e0d843fe83ad0e9a1c241d385cd099a09a40688485062a0c94263892d06c60fd40cb8b95042e0be40f5878c890b0ea45c086ed08660fd44e743ad8ba2) (ReplayFast.packedGroup 6 0x33a01bc5c5065613dc27c822f06ce00dc26183a9032201b615c8230806f01b419584fb09ee12cc27c822f0a12104c00184cd0af215dc25f845d07e20ea4067871b01ba1bd4134826b0b6e114c1a2801701960f4446784c7010e01bc11b82d9103221441918077034600dc33c8a2c80db0cac27b84f9118a01b40e3826b019d01b603680dd083d0cae1b3843306ad08be1b3800309ea120c27a83670006251c12986070aea15cc209800307fe100421a88190f1202c4117857d000e17141f3830910a200bc18c86590d8a0cd451880e2845f181c21a840507fe15d4284841306560f9c00382ff070a0f0411785d105761db41668348865710d4129860701621004202840307fe13d4284841309120cac11a822f05761db41668a1f090e1a6a244c0b1037e16e402183a508b20f9417680d50eda0984350448790de21fc0054485874a0572241c433128d11b617882ef00dd002600484010de9115e1d683a711610196033806505f61b62118c46d038e019c118858306060e6c22b446d8b060dfc2098003093609ac0678253084f20643c4817b10a10d5e00189468323126c0c843178a42109c025831706ad110e1d483f103fa1bd219dc05702650b0e02b8136840b04cc10282ba804f009c401425d834e097214fc1a71309009e013829e84a307ac0848101058505f607c82ba804f000c19d800d00060944013851b08da110c3fc817d0c361ff42c687f30cf21c1c2578315157601de2098077052505f6006800304a2009c28d846d08861fe43fe80e78fe6068c33c870702fa039c2578413019226fa236c44307e61fe2235c04310c10fa61d481ed8a0e16b2055c421016e11b456286f90a32143443786650bb5024e37c886f10fe176c5778a0703b6252405580930336143433840d387120fa421081bf01a614dc2e889cb0a32143445e89dd169e07b4241444388860a7a233c3ed14a2247a22fc0fd0ae1117622081fd02b9056e0ad86f4888700340018251004e1ff42c68b3082ff0f04227410d821a05fa097c10d0885017e086805e801f04bc00741338266003a09ac135001d04c6098800e86eb0dd40074435886a003a0b7c16f001d015e02b800e825704ac007405b80b6003a063c0c7001d047608e800e825304a4007417582ea003a060c0c1001d02fe05f800e80bb0174007443f887e003a080c101001d0486090800e824f049c00740fb81f6003a07cc0f9001d047e08f800e81ff03fc00740fd81fa003a17dc5fb05f5116e2fd845e865717ec195415d8c16057222cc60f02b9113e306815c889318440ae443988720572220c55302b910de22d815c85e70bcc0ae42f585ea0572178c2f102b90bbe177815c87f311640ae43f788ba05721f0c55502b90bb6176815c87b718240ae43c18aa205721dfc54902b90ef62a6815c876317040ae43ad8bca05721d3c5e302b90e962e1815c8747179c0ae401187da0042091c12302d9020e020808282cb175c3db414182ca0502171c5b70f2107ee13081fa843f0b8c10f42b784de0ada1d0c2c70e750e4612d84888127186c049438385a6119a1bec5b911450ace07b82b284fb0b4413e42e18bd20b82084c26f0211076e1f681da86e30034523431186221e2a1b6c00311990546134815086bf00342b441138006044a198c3310ff1088e03f835e8003088c000436583de0aea1b1c42f164d0d763c480030f090d0640c8003102900de4a784fd0fb900d601a80370f390b860f7835c84cf065c56e828a846700dc0e941fd87ee05720efc341068e11020e7c2e104660aa20c3c1a30926077c13389fb030e073c0fe42cb8842175c16583090b31041e2d7810686b70f3c54d8106852b216c032815d07320a5422841d18c4607421a8c5a9051504de09b800e869709d415043498bee1d1c43c8a1e824b049406243378fc21dcc28a40bd801e185c3c48819018a23d41a58337017a1db219dc4e1100109ce0cf8272866f1dc400786170f1220641a5835b0ed90c8e165876c86132d540018382848b10dc00741e385a2260a079c2a70552078c079824485f309d417bc00305410a6616382990f050b9e00185850b02139c2a74095812a052a162c38508ae152a14cc68d0d4a021214bc4910a2212a214ac58509ce1532128c52710010326064800e844b08942a0424586761a120e4c3190e1505760ae885f000621120aec85f052a21041f9829510820a5c14c885f0b7e09443ed85cd0392091402183a907c22a5c56083cf02ba0ffc22f429990be000c30d885c852f0a5442082510fb6072442f8361000621744298513034e1f843198693082621cc496831515750a5642982510fb602dc14a86950d2621cc374825113fa1f6a14ac251128a1f6a149c371001d0a0612d85d704e5095e169842d01761e6a054c2d310ca02a20d0c70710de10840d083bd03520e920bcc179001d0946498880483c30b34433400f801e1eaa0ccc3850a6905461d5815082fb21fc3838a770a3e24fa09dc2d70d660e7a008c4770275003e40f800f04a21e8400187a90f4a13740be87990ec601e414f87370022078429580d903320c9c29841e183c22bb408183ef037218ac36082570cba2904194853084af07840818aed037218ac36083ef0cde0ca448b41e187de0e2426e86950d26197c364863714820ce4132895b063a090c38a40118e6e))) (q (ReplayFast.packedGroup 6 0x2afc2de83de81571ff418180ab0a4a07ac0be409b8ffa024c2008003109e00642e8800900a20dac3e982d902ca0da43be824500ae16f4458800f07520abc376407b8746151c0f382b9057609c4090811f023a1ce43dd82108033002400c80518226214200cc851003205841b587d301a61f9c004805111061a5432f8af480a31ff400c817502de0dac3e980d30fce00241848003109e024c037821b101e1dfc05088550166029416380db11a609dc3a387530ea2066c59b88790d2e190450885f3071e090c03d893d06aa014200cc85106d61f4c06987e7058e1ff400480db101e1dfc00181130b7e213c04d8303047214941848139024602844428883084a105c34686950d2621a443c86370e9a246c565840f073e01ec32181d700320142091c7fd06061494049840108ae0fdc22c409b8ffa0024089836b0fa6034c3f382c70bae096c16c82f108da015c04d80a1110a220c209868d0c7a0cea04dc7e701260dac3e98401026e003c20982450e62042c231809b077d034e04987fd07460bb42a380ab02ea05bc292806f03ce0ae415d82710242047c08e86bf0e7200c410840ab81261ff4181816d048a10fc29288b101f20d92049c8510012024c41c836b0fa602ac11587e681570024049861710721ff41b587d3015605d40b783690a4a01bc0f382bb023e09ec1088509032e164a055c00910721ff4001884f01260dac3e982a3101e1dfc11683031452149409c81950c2e174412c89cb07d6108406d80d307120604055816b024617f436388a8832b000c427836b0c2e17443e9825913961dfc1f58421101e06044f1816b034a066c25b819501c508b6001884f06d6185c2e887d304b2272c3bf83eb101e0b641b48071096e119c4f1847705d1024e3fe8851001220e41b587d30226024c53d87e68127000c42785bf0012044c41c842106d61f4c407877f07460bb422c844505460fac111816101261322111c5bf07460bb422c830307ee14920b6c16d0182031c35f416586d2059415a833a840b03e4102416d826204dc07e83ba82cb015c19d8137020203f406381090d7d0026428816d0ffa1f9c0bc800906c20a4c23c8165060610ec29241658fce00241b08179052611e4222847506d61f4c1638003109e057c29280d708da01bc472822d0a12088c10a40d785260cec1ca8731152100260bc849f001216742d3883906d61f4c16385d70006213c16c80d70c2a271c346836f12f1035e0bc845708da0f6c1ba839508f500260bc849f107205e41b587d3058e175c12d8003109e203c16c80090c2a0a8c4e38aa7110a1a3443480d701b2106c215836f0d4a133c0b2400985b205e41b587d3058e289c553868d01aa21e4117836f03fa265423c83dd08820dd4004416d90a21ff41d98003109e05e424e861502da0a4c1b084750ba20dac3e984b304460b6409b877d0182031c15b86be876705e42f585e9116201741ba8133056a03e41d9416d86d61f4c3fe817904b2000c427849d0ba2272c1b587d30ffa0a8c41c880f0efe12cc16c836900e212dc233816d123d12de12c80db0cae196443c8865020611f2259c179093f0c0c126852502f2000c1b7843b0e3611e41ba8376893b16fc1768459060609be21c852484a309bc128449787c20e12244c2ed089d121e236830286d70dac428448588f600dc2c044838c46087c0ea40f193b6252c0fb80f10c4d087e10f806088bb16042c2853309ce2c3c2e284bd118d114e1d18449057a11642b683b0889709a415c442781920a4c136c26d03f1107e13482b9057e149403781750605100e1d183a5089d100621f805d026d0efe1d88457116212642d843bb80b61afa103c20701f201ba1c0c17500dd0dae14e87fc86cf0e243bd43578b62113c1df849e857f0e8c17a82be85730e8c17982b8857f03e415f4029842a084c014805e86930e8c2a3422986d62d1406b8625037208a218bc381062d0d1642d84db10a10cae5758b3b075e103c378844b12f50c6e22083a7045d0c1e1de844e8573079c15e42918b52169c2ab426d898e04da118c5890b16036c18d8319154908be0fe848480db07f41d287ae806f000c401822f018a08c4001806d10a20d9c4a3836d082600dc247826d0eda0c8c2eb83ba84db09a417689a8845f000c036885106da1424209822e8463000c036885106da1424209880300720314117c2d10356137c4c2406d800608bc401803910a201b4062422f800610cc41f84350802100c1ff850908260e940ae8459045e0b6406282d3017626ec3ba869510d20354374874d07be0f9c005406d800610cc1484039806e09d42098039063610cc14980030ba221441b6848f05aa0eea01cc3ed006e1424209800310a224a418c870d0dd20f14058843504060db201bc5090826000c01b825300da133401c84b30b8a0fb440c878910a2068c0e1802f03a61b140db89b9064e231201cc3670006251c01b825300da0fb42098003099a0ffc20084350b8a07d401c8307064e21441f280b1005e035454f41f5800620643c48851005e0c644c6406d806e094c117841300da160c0e3c37f0323000c213406d845e0d9c07b82fd09d613e403680dd8762113a036c003006e094c07b836709d613dc27c82fd0af61a0c11784130b8a1c6c26183e700da07d42e8885106460c245364037865613e401b826d09ee) (q (ReplayFast.packedGroup 6 0x1a9433586890e121c8c023818713e201242ca80ad015218840ee820d01da0aa408c814900960ff432540438682009c00583b1077a02dc3b680030012001c01d80bf107e0c24191851f0192098402181a3076219ec34e8709145a074c25789f1036e0c5418e848d09960ea41e883d7089216243ab40438076032401385d700160ec41de80b70012147c354874d0bee104c02183070892169c1a883d30366131c0ac813480870b6417f8043055102fe1d883bd016e0b2c3b640b78746122201dc0270012001c00580c50076002418480d680770ec405b876d07460bb4183803b10b502de3c4851f171621a43a6852905a2175c2fb846508d2109420b869310e61a5432f8af516fa2bec052864a8017002405f800b15161202005c027000e002428f897d0e0a1c3c340800b016e1db417682010805002e43c84d30346157c1ae83410b7206fc4ac8a2d007e1e9c11c800b0eda06ec31080dc821f0d1c09740dd84c212540e0400b85da0e8c00583030b4605d415e8403040e07c428040bf801202fc06240d7822609f205fc51f031d002e1d182ed00160c0c22c8153070102de1648429030902a60ff810f055502561d8849b0b61024e02d86de80bf017c108407b87620c1a036c3e101b901a619d8a0b026d010e0748130803705e4181401787620e9c220844e800f001c00d8017008601b200bc3f100d20fd4219831b128d001e00d8017000d01a60fe8443012a11e200bc027053a031405782d3001216fc36b84cd034e0a0c3498873002e147c03480a8802f002401385bf0dae133414e80c5015e0b4c0d382830d2621cc00b80a90a3a143c1a082590c6e1a34352800309ca024c132876d03fa01b40dc81bd0bae12f403d80f281530d040d382d304be0a7c254861d083a10bc24883af0ec1006e0038027001202a441f80b7017e147c06b876d05da09a408e86d9003504760fe8452817f001c054883f016e10b40138009017e1db406b85090a262d7c01380f703220a541bf846d05ce0e1418140d78bae0b3441f842d0bee1d343728709107e034e1f68a6e817f0bb4134844b070a0664181826f08a502de0048aa3018902a6013829d0152031400380b700d20cc205bc003001202ae05588b8815302a400340ab834e13742898256815303140018027001222e400bc2d30fc21a3443c80350d2621cc0d380db09ba144c5818985151a142c1a78093083a1db450886ab0f01001e0038293002e021e064814a802f005c150403b85a209043c04017804e001c0bc829306c207f423c4007800e009c0bc801704a60a74004851f03461e2440c83090632080c1f681c3095e075c386823904821b2442d8339077a0dfc0fe8484802f001c00480c504b2005c41f82d10a3e002418480a8802f03140018259000e00240d5888d0d2618dc55588b8800f001c0138179084e0a840138179084e0a4c1b080ab08f211d421c852501ae121a003c02702f202dc00681fd000e216c07b830308da0e6414a803708f5001e05b800d00121374289855f004e094c05d876d04c207f41d28789103205e40e18007002e0c0c22c84490472149412383ad074e14cc2ac81d50272251c0de8375019a11ec3638342802f157c01380bb04a605e400482d905e211b42928057002e04dc19d80bf0512042c19f8218802f01c41f684dd0a26104c22a8231005e021c34d803b002e11f2003c00708f20dfc209817a81770bb420f40b785ee031445c802702f202ac3b680c50012144c0fe82c700120c2405b883f06de1ed414f40b7858e02dc51383a10d2a1a4c20986e910e611e41f3831915d102ae1d1849d054102a618c825c81370afc15c806e803707f41d283a3045e006c22c407b85b21122028c07b00dd00f643f85f910fe1c1c4b285f10ba60c7c2ea85d70275006e11a82f500dd002e1d182f302fd00264288003109e0024005842900a20dac3ea87d280172144184836b001617443e9800905a6203c3bf8003109e18541f180a910721b141b0803d0d1a21a43a686b50fd22b2c56985bf07522bc420983af12f20c9c1478b808017214400d800b1071006e2df80030dae0dac3e9800909ca01b422181fd097a035422482d90705002e1b587d300120b4c4dd88690e9a1a4c31b86950dd2197c05d842d0036000c427880f06120fb423381db08ee28ac005862306f1006e001884f0b7e0dac3e982590ffa0024407877f01521cac00d819f03c626041208273050221a42e787e70e9a12241e38533107215ac26686d68037000c427836b0fa6002416987fd007a21a43a68acb15a6203c3f483af0e3e0e7c3bf80a90e561a6c2df80db0612006c41c86d709ca024c3f3891b14221134355889b0739024e2df83a30912125c24e401b85a610b41f688ee80130024428836b0fa6078c3498637033e000c555884e8033017410a400990a2026c05587e70032024c004805106d61f4c407877f0036105c18987f711bd026e05587e70ffa026c0ba816f00de1494049800900a20dac3e98413048a10fc09582771162065c0f4821081571ff404d817502de01bc049836b06d2079c15d8121023a237c150409b90a2026c3f3836b0fa60b1c12d801901260024028880f0efe006c20984170626184c46f409b90a21ff405582eb003200240498165048a116c16c85d100a20dac3e98003109e026c3be83c90796) (ReplayFast.packedGroup 6 0x2c741e94031800e16dc0aa8003107e0324134828b000e2c741e98557098e00c41928135026e0d6404c830108b9010e41f83e7163a0f3a00fc83f019200240d180070a3e1d34384801f04d20c2453b84af091a0c5458e81cd019e1bb41e985eb0085007e3a386170ea61aec34081550d4a21e42db85d10eda0c8c13082df091614542a28353011e007c51681ce807b00240d180070c2e174428f897d10fa2564382870f0e1214fc29e823f0d761d341ce85f10b9210941cf4017800e06b4004400b800e1744004851f018a002c16781ab06ba0d04092868d0d2621a443c86370d0e21cc3a680470bee1074217830913f629543b387f30c8e08ec207816305ca051c06c80eb0c91003e0aa800700121244249864b0e7e188411287a28017002406281ab01b60d0423f851f001609640f1868d0d2621e431b8873061228b4489831d0fe611f411c82d90035002e00480070c2e137c13e4007800e002c0b48429009a186c004804b001e005c3b6895d032e12d437f889c802f0b343a4400f82d210a430d80b880170134005804b001a1e2440c8027000e002405d876d001e00f441f80c9020e012400b806706061004292894701f60eb412284370821019e00480070016012c013804d001a02ec3b688190f12003c01e8049076220fc064855f02de05d403783e100da11242d2835109d202041eb81888093003441f80c904c2175c26e861b0a261e2440c85b900b20b6c02485f10b92104c0fc835b062a0f9c08c4049837e16e43a387530e9a21e43408709041100f613085d709ba186c289827508420fac196803d0e9a1a6c37c872b0dca1c244708b51053627ec31080dd092a0ec4313847d06f6162405088d9032e0d4422784590a6611142b5823d0091003e00680bb0eda09842eb84dd0c36144c40c827505b20bc423682fd05fe01c402b80590762019c41f80c9020e044c200800f048a251c08583a70932296a033c2610bae137430d851308420cb401e87470e9a1a6c35287090536189c23e837b0b1202842ae82ad001d0166006848f122a1a6c383887f094e0cb42f88315107e104c06481f8809b009c005804b001a001c004885b01ee0c2404b80f9107e01341818059077a01ec00b8449075a054c1b68947021a0e5c2284059804e002c025800d10b603dc00480070612025c07c883f009a0c0c3c4807f020e13cc04a810d00e2019c03e80590eda0e8c13483a506ad016615282cd0bae016429c82dd05b6065c030839d121a256439386770a1e1c442a18372812b053c0a6809f0c0a168c1af828a80ff003436d828900fe0d243b6407f801a1b6c29d8183014206fc0b484290f12206403f83730a6611240a9810d049e02dc009407f8bae0b3438c87130cd61a0443f811706c61e9c2fb850f01dd01360b48429001a216c07b878905b20bb4178846d05de1db403882cd0bae0134083805907620ef403f836d075a0fe40ae407f849e114403f82190982043c322405984c2245434d869f0d4e19cc15382a906e613c40768058809b01c400687891032028436d818304d606bc29d804d077a093c4a383ad07560252026c2610bae0b340df89150d361a7c333887f0c6e0d8c3d3804c81f3025c00380bf8846002204fc14f02a6053422c85a90b4e0d4404f835e816f0e941d683f908b1025e013804b0016003442d80f7016e20fc06480bf060605bc0ba806f0782047c2c0857f09ce025a05fc04b0192009c005811d022609141b640b78016012c006885b016e009c18480f7000e002421080bf060605bc0ba806f078203e408f81c70b01047e224836d075a0ffc205844f026a168c107828a81f3003414489c90252079410840bf876a02ec07b846d05fe015c05f80f90226003c202836c817f11b402b82d901761db413080f7001a1e2440c82870512272405f821106da064c1d6811f07620ef4203815c823f245404d869a812f001c04b843f0735047602580270016032408384f3017603dc23682ef00ae130429c8215074e140c14283a50b61025e013800b009603dc0648113060605bc0ba806f078207e4083807b06a20a4404b411984c2123c0df84a70e0a1c3c43c87350c761a04508803f0f4e08a4328411388da0bfc16140f988da0bbc17f80570982077c09b40bf81ee0a2410c80570252121a05bc3ef000d026e18c81a0807b1c1c546803c8097031402582d3000e04fc0044051823e0aea025c0090016009c00380bf004a1374289861b072202dc3b683a301ae026c0b78175060201bc028806d0eee012a06bc7290e5621e401a80f4817f002c0138009017e1db4150800304460c040288b70817f0d741a08009034e036c00382c70f061a3434a869310d221e437f86370e9a0a840898ad51422246c18483ef06562bf205bc2d905da11b417f876d04b2015c163833d09161d4c07486970c26003a054c2451059024e43f870716b9012e0d381bf1586012c39781450f3901561268525048e03e402a8093001d0146176816f02ea014204dc2ed060608e4126856b013614cc2d180b68097123c34d869f0e0e18dc339856111b101265a88415041611ba005c00b000e186c004824109ba145c0d18366808710fc4a3403b84822ccc004400b80761204004851f06ba0d040d1800b0762009c00383bd016e1db419185d70612010c21481690bee253c3a387530e9a)))) (q (q (ReplayFast.packedGroup 6 0x128425283b9098a19540fb87408043029c05a80070b6e00441f584210c2e174400480410042124c0ce8263003e194c383898a8043029c05a80090a3a143c00883eb0842001c30b85d115b219c42238082803f19e434d80070b6e004400584c5043e074200dc0070b6e00441f584210c2e1744004800b00460cb434d86590cf21be43ac874d00821b945a8801d016a006c24183871131007600880070c2e1744196874d0dca0fac005800914b20c84078401b8012004400386170ba20cb43a6870913f60fac21086e516a2008c3ac85b70df201043a386790d36002c05a867d090618941dc84c50d62128c00f82d68023004400e883f0662001c30a800300c61744005800d00f2036c01388070eee00240d384dd0722215c3b682d30036104c12c80370be2024c05280b30e9a1a6c395870913f6187c027873c803b004401080270016007400680390036104c03c80031172002c00680790012001c2e886150391006e0bc801b05fa0da402b833b00d204dc158802d0421006e0bc8031003500e60058007002200840068079000600243b6825904922224434874d08c222e201bc0070ba2002430a85130be21d4c3a686970e122e0c13f4031840a1492010c027003a05e40058021054209a41b8802f06ea10d44a385e903de019c22f857100aa0d7c0938210805f04dc098805d00b603f4080894700ce1b7a010c76d005e002c018836d006e009c00e817907da00841bf8038805f001c004885b005e18541c880c48063009c00e8179001603dc18183ed00720dfc2c085850062139c1ba8435066500e6004831906121e2440c8191067210ac06f4031800e009c00580f708f60b9c21d82fa805f120413080070ba218544e589ed001213742db8789103213a418c83ed0b8a072c20d802f019a284434d886f0e0e0444334402f800e18544f6800909ba09842db85d10d861b143648105022211c200ec0110016002400e8003001a02ac03c401d854200e4005801d00620db401b80b10f122064216800903220fb41bf802f004219644fb4039803a00c4013800b01ee02c43c48819085a00240c883ed061207d41bf8319005e161417383c50d36196427381990dce28ac07082d910e6193c25381bd16c500c60588007085a174400484810c2a17c43a686e50e120f0a00ec0b1085a009c0058b5f01ee0024289851d0a121e2440c83ed02f600bc1bf86590d8a161448f89b909ce007435c83288053001c00486710c3e10245028243086100460088026802f0b4c3f040138b4e0eac0844011800e0ed40058017018a003401d801310b603dc0188065163a0fc4025843307ea00e44a38029058a07a418182fb0022056a018c00b002e0314006803b0026216c07b8007006210cc1fa8039128e07bc2c8806d005100c60058017018a003401d80130096216a009c0070c2a002428980130eda078417187468027002c006815101a20fc4584804d0db610cc1fa80670025005e039835d002e05e400582930012069c06d82750612001c2e8825900621db4163878305be0a6419b868d0d26088443c86a50c6e28441548afd00c203a40388075026604c402e80a105ee0ddc0968278806301cc00b817900160a4c13a8009054200c400183610142031c060803d069a00542d382b680e701dc163876d002e09d40058031014201ca018c179052600c41b082a080e7002400386150ba209644e585130526069c06d8309076a251434686950d2621a40aa89d30cbe18dc439874d0a1624b44fd85f1062a0d3c20683fb1322045407183e71575005e004830905a601dc05781a705061a4c31b8afd03a608740db823910d21d3443986950c721a34352887906ba0d0406d8275000e17440058259069a06e400b876d05be2844171806102ce01cc1b1811b01e617bc5044017839a002c15282a100060d8436b802b07522bc425e801705c200f421980c280ef0024003861510ad005e1c282ff002d01b61cc84e70b09019e2f48108809b002c1ad80cb062206bc0a881eb0099013e121874a809b002c1e681ed008f131c10b403d879a16cc548403b801605e421340318f0e094409b83d50262016c07e830c802f079c11b40118016001c0af843d05f608d4228400b8016001c30a800909ba0044013827d009d0046003800b0012145c2af83450c2a068c1208017018a00441b383f101cd005e296800a802320fc01d800b8022120400540118016005c3038003002220fc01e83090012068c01882d50682001c2e8851f07e20ea42e2804b082610cc1fa80770bee251c34d87530e9a1a243848047095e0c5418e83d10db609ac37681f70ed9012e1f883e90b5a05dc1c98173070a1a0c173403d84060022018c00b0006004441f80170526021a008c00907da004418c835d0682147c0d18309095e070c3f988110e1e1c34516823b0c761b244dc83290c9e1af456c846680230d741a0851f09a224a4382870f10f218ec3408010803f17741874017801611fc04e8017003e10a400480070ba20b540d1861711aa1d3438487530c761d3c3a381690a3e0d742db8309129e0a5c25783ef12420c5c18e80e5115a022c39f401f8852002400382d50c2e23543a687090dca147c0694017800e185c2e880090a3e000c1ae834108fe002c0d18017107e032401e801f11f617c41918413061200c438284af062a) (q (ReplayFast.packedGroup 5 0x1bc2a780250eda073418483ef003a07e418a84c7026a02640028a65064a155c1ac8450800b03a40058007000a06c40ac821107ca0764193868b02e20cd200ec43f003900960ba816f00de032417f84f3001a034401281e70dbe0db407f82ba8047002c064840100261db40e6826d003b0c2400580c909e6041c0068007048a251c1b6801d00b6049c36f8a651612181414580d507b21514462869f036e18dc0c6401d8932085410c8505050a033a00ac0070b6e002c064800d0f12004430b801b0012157c28984dd002a05bc0ba806f043600643b682df003a07e40218315065e0e2419c89e7082e109436186cd048605540a08156803b1e2400880070012104c197401982de05d4037800b0192041c134802503e600ca00ac00b019200343c48011000e0024197841304d9004e064840109e600340688269005e1b7c122845f128d000e00880070c2e00b40058009034e0d2c001801d04b20d741c6876d0056009400980c70182014c00a855b056e07ac20985eb0bd20acc00c882c8027008c009402582de05d4292836900de079c02882148027000c0058013080202a2011c00b03de0fcc1d483d11336011a00ec011000e185c004851309ba035c41d81a70ba209644e58023082e1094012894501420072012c011000e185c2e8868d004a21e401a4013801604c409b80fd00b6131c38b801307a5008e00484dd0a26069c00880070c2e008c0498679046500b600d80298022002c00380090eee20fc36585b70ba2185c00680790a26069c26e825901ae272c41d8023082e109401280f502062bb433c8759005206e413240258022001c004868d0d260554439862d0a160eba011c011000e185c2e882591396002426e81a70a2616dc01b85f101260294059874d0d3619e4384847d058227ec08a4021928e0db40f780670426159402d81b4803b0fcc1d488df07a2104c18a870a8037002c004801b001a071200dc011017e004400385d10012185c00d88190f1212c200dc789103200742af82f90612001c2db801107d6108430b800b0012006c010809b02f60e2c34d86590cf200b200ec0070b6e00441f587891032108430b85d10012216c5af802509ba008c196869b0cb21be43ac87470e9a007402088e102861c2405a80a7041a27ec310402d948211dc10f85e10905008600883eb000e002c004875f0eb218ec351886f124a03c200dc01b000e16dc00883eb0c2e1744004800b016a029c01086f70e061be437f887902aa18ec34086bb0342120c25084a507722d142cd828d03a5008605380b50036001c2db801107d6108430b85d10012002c010875f0eb21d6c35186810342) (ReplayFast.packedGroup 4 0x2b4000400f801600343c480070022000c214861702d20024068830907de0cbc42d801516f6065c00786570cee1bdc54780e503a6131412a4015804e002c07b826901a2003436f824b08e6033c2f5836c801f05540038027001600340018011085200243c4832f10b603dc1f786170ba216dc0b4801b00261d4433f870d0ba617c40e981d70a1214740de81b908e61b7c0448019095600542cb8659151e003a00cc011000e002418e86470c3e294c3d1401582aa21e400180110852001c30b85d1001216dc0b4801b001612ac2cb800f015a2a3c314865b008a1bec020821e8027055400883ef000610a400386170ba200242db81690036197c37f8921151e290409e84191122028c00f870710fe19b42e9864704c61cfa001c0270006001640c83410016003403c82590012036c003830b060a274c38284fe800700b4005801b0022001c00485d10c2e000c2698005018a00340df801510b6004c3b682df04c207ec4538059088e143c28e83b7044e023404883ef0d31004e0128012802b002c00d80110012157c024876d0032004a002c009034e09d400880070c2e002c291835d071a1db400283f30b7e11aa002c00b0022001c05e885b087e091407b80208007004400385d1005a002c00180c5001a0324083801510b603dc011816f02ea))) (q (ReplayFast.packedGroup 2 0xc0088429001206fc4ff885b01ee185c2e884d3091e16dc3c488790e22055401f837d0a7e003c0cb81a9033a2dec30f86df0c5a11cc0f58071095a017a007c0130cfe074a000c00700160034008800302d21e2430b8429001e1db416689610e8e1d4c43c86a502aa18ec3358515010a062c49087230372) (q (ReplayFast.packedGroup 1 0x1ac3a98697002d000600080070006004430b800b0eda287c482896080170044001816904d20fbc00586570cee099c485400b801600340688007004e) (ReplayFast.packedGroup 0 0xa006c0148001018a002400380030022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296198 : (runProg 6 (evenMask 217) (s2296198,get4 s2296198 0) p2296198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h12 h20 h27 h32 h36 h58 h60 h62 h92 h94 h100 h107 h114 h122 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u84 := (R u20 Z970 20)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296198 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4075 u32 32),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1102,(R u101 Z2307 101),Z3233⟩,⟨(R u71 Z368 71),(R Z1313 u58 58),(R Z2482 u128 128),Z3515⟩,⟨Z635,(R u92 Z1649 92),(R u101 Z2742 101),Z3763⟩,⟨(R Z809 u76 76),(R u36 Z2022 36),(R Z2909 u128 128),(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u7 Z1141 7),(R u62 Z2341 62),Z3321⟩,⟨Z440,(R u92 (R (R (R Z1444 u76 76) u84 84) u91 91) 92),Z2547,Z3578⟩,⟨Z682,Z1732,Z2772,Z3821⟩,⟨(R u20 Z876 20),Z2064,(R u121 Z2937 121),Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4139,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u20 Z1195 20),(R Z2376 u126 126),Z3375⟩,⟨Z473,(R Z1497 u94 94),Z2641,Z3651⟩,⟨(R u7 Z716 7),(R u101 Z1892 101),Z2829,Z3861⟩,⟨(R u27 Z932 27),(R Z2141 u58 58),(R u121 Z3036 121),Z4016⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 (R u27 Z1248 27) 57),Z2435,Z3439⟩,⟨(R (R u12 Z569 12) u28 28),Z1568,(R u36 (R u20 Z2666 20) 36),Z3707⟩,⟨Z758,(R u101 Z1936 101),Z2863,Z3888⟩,⟨(R Z1044 u5 5),(R u107 Z2220 107),(R u57 Z3124 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4086,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1109,(R u101 Z2316 101),Z3253⟩,⟨Z387,(R u92 Z1328 92),(R Z2486 u128 128),Z3534⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1677 1) 37),Z2753,Z3778⟩,⟨(R u65 Z840 65),(R u36 Z2028 36),(R u57 Z2920 57),(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4121 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1163 71),(R u62 Z2345 62),Z3325⟩,⟨Z446,Z1470,(R Z2563 u58 58),Z3593⟩,⟨Z689,(R Z1791 u43 43),(R (R Z2800 u114 114) u126 126),Z3826⟩,⟨(R u20 Z880 20),(R u121 (R u107 Z2093 107) 121),(R u121 Z2941 121),Z3976⟩⟩,⟨⟨⟨Z264,(R Z4150 u60 60),Z264,Z264⟩,Z1212,Z2392,Z3385⟩,⟨Z485,Z1508,Z2645,Z3656⟩,⟨(R u7 Z725 7),(R u101 (R Z1904 u69 69) 101),Z2834,Z3874⟩,⟨(R (R Z968 u84 84) u91 91),Z2150,(R u92 Z3088 92),Z4021⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1268 121),Z2451,Z3456⟩,⟨Z599,Z1581,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3713⟩,⟨(R u12 Z771 12),(R u101 Z1940 101),Z2880,Z3903⟩,⟨Z1053,(R u36 Z2234 36),(R u121 Z3149 121),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4092 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1123 u94 94),Z2325,(R Z3261 u128 128)⟩,⟨(R u1 Z402 1),(R u27 Z1361 27),(R u57 Z2493 57),Z3566⟩,⟨Z668,(R u101 (R u65 Z1703 65) 101),Z2760,Z3784⟩,⟨(R u65 Z851 65),Z2035,(R u57 Z2924 57),Z3961⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4127 u60 60),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u71 Z1172 71),Z2351,Z3331⟩,⟨(R u12 Z453 12),Z1487,Z2594,Z3602⟩,⟨(R Z701 u94 94),(R u36 (R Z1840 u4 4) 36),(R (R Z2805 u114 114) u126 126),Z3830⟩,⟨Z907,(R u121 (R u107 Z2106 107) 121),(R (R u121 Z2945 121) u122 122),(R Z4002 u32 32)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z4155 u60 60) u114 114),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1224,Z2411,Z3397⟩,⟨(R Z490 u76 76),(R u62 Z1518 62),(R u36 Z2650 36),Z3665⟩,⟨(R u71 Z739 71),(R u37 Z1911 37),Z2841,Z3878⟩,⟨(R (R u20 Z992 20) u28 28),(R Z2167 u122 122),(R u62 (R u57 Z3106 57) 62),Z4027⟩⟩,⟨⟨Z334,(R u121 Z1280 121),Z2459,Z3469⟩,⟨Z606,Z1589,(R u37 Z2716 37),Z3752⟩,⟨Z788,(R u37 (R u7 Z1971 7) 37),Z2885,(R Z3910 u32 32)⟩,⟨Z1060,(R u107 Z2250 107),(R u62 (R Z3179 u58 58) 62),(R Z4065 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4097 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1128 u94 94),Z2333,Z3272⟩,⟨(R u65 Z424 65),(R (R u27 Z1365 27) u28 28),(R u121 Z2525 121),Z3572⟩,⟨Z676,(R u36 Z1726 36),(R u62 Z2767 62),Z3792⟩,⟨(R u20 Z865 20),Z2057,(R u57 Z2928 57),Z3966⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4134 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1182,Z2366,Z3337⟩,⟨Z457,Z1493,Z2619,Z3620⟩,⟨Z705,(R u36 (R Z1844 u4 4) 36),Z2813,Z3837⟩,⟨(R u27 (R u20 Z919 20) 27),Z2126,(R u57 (R u27 Z3014 27) 57),(R Z4011 u114 114)⟩⟩,⟨⟨⟨Z289,Z4161,Z289,Z289⟩,(R u57 (R u27 Z1239 27) 57),(R u107 Z2420 107),Z3433⟩,⟨(R u27 (R u12 Z499 12) 27),Z1553,(R u36 (R u20 Z2657 20) 36),Z3675⟩,⟨(R u71 Z746 71),(R u101 Z1932 101),Z2855,Z3882⟩,⟨Z1023,(R u107 Z2205 107),(R u57 Z3116 57),(R Z4031 u60 60)⟩⟩,⟨⟨(R u7 Z344 7),(R Z1309 u28 28),Z2465,Z3509⟩,⟨Z628,(R Z1604 u91 91),(R u101 Z2734 101),Z3759⟩,⟨Z800,(R u101 (R u71 Z1997 71) 101),Z2898,Z3922⟩,⟨(R Z1075 u69 69),(R (R Z2275 u76 76) u100 100),(R u62 (R Z3184 u58 58) 62),(R Z4070 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4076 u32 32) u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1103,(R u101 Z2310 101),Z3234⟩,⟨(R u71 Z369 71),(R (R Z1314 u28 28) u58 58),Z2483,Z3521⟩,⟨Z637,(R (R Z1656 u94 94) u128 128),(R u101 Z2745 101),Z3764⟩,⟨Z811,(R u36 Z2023 36),(R Z2910 u128 128),Z3930⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1145 7),Z2342,Z3322⟩,⟨(R u12 Z441 12),(R u92 (R (R (R Z1445 u76 76) u84 84) u91 91) 92),Z2551,Z3579⟩,⟨Z683,Z1756,Z2776,Z3823⟩,⟨(R u20 Z877 20),(R u57 Z2070 57),(R u121 Z2938 121),Z3973⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4147 u114 114),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,(R u20 Z1201 20),(R Z2379 u126 126),Z3380⟩,⟨Z476,(R Z1498 u94 94),Z2642,Z3652⟩,⟨(R u7 Z720 7),(R u101 Z1898 101),Z2830,Z3866⟩,⟨(R u27 Z935 27),(R Z2142 u58 58),(R u121 (R u107 Z3037 107) 121),Z4018⟩⟩,⟨⟨(R u71 Z319 71),(R u57 (R u27 Z1250 27) 57),Z2444,Z3443⟩,⟨(R (R u12 (R Z570 u4 4) 12) u28 28),(R u27 Z1571 27),Z2678,Z3708⟩,⟨(R u12 Z759 12),(R u101 Z1937 101),Z2868,Z3897⟩,⟨(R Z1046 u5 5),(R u107 Z2221 107),(R u121 Z3142 121),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4089,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1112,(R u101 Z2317 101),(R Z3258 u128 128)⟩,⟨(R u1 Z389 1),(R (R Z1339 u94 94) u122 122),(R Z2487 u128 128),Z3550⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1678 1) 37),Z2754,Z3780⟩,⟨(R u65 Z843 65),(R u36 Z2029 36),(R u57 Z2921 57),(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u71 Z1165 71),(R u62 Z2346 62),Z3327⟩,⟨Z450,Z1472,(R Z2565 u58 58),Z3594⟩,⟨Z693,(R Z1814 u100 100),(R (R Z2801 u114 114) u126 126),Z3827⟩,⟨Z882,(R u121 Z2096 121),(R u121 Z2942 121),(R Z3977 u60 60)⟩⟩,⟨⟨⟨Z267,Z4152,Z267,Z267⟩,Z1217,(R Z2404 u43 43),Z3386⟩,⟨Z486,(R u62 Z1509 62),Z2646,Z3658⟩,⟨Z728,Z1905,Z2836,Z3875⟩,⟨(R u20 Z971 20),Z2156,(R u92 Z3098 92),Z4023⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1270 121),Z2455,Z3458⟩,⟨Z600,Z1582,(R u37 Z2703 37),Z3715⟩,⟨(R u12 Z776 12),(R u101 Z1941 101),Z2881,Z3904⟩,⟨Z1054,(R u12 Z2236 12),(R u121 Z3150 121),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4094,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1124 u94 94),Z2329,(R Z3262 u128 128)⟩,⟨Z410,(R (R u27 Z1362 27) u28 28),(R u57 Z2497 57),Z3568⟩,⟨Z671,(R u101 (R u65 Z1704 65) 101),(R u62 Z2764 62),Z3786⟩,⟨(R u65 Z856 65),Z2051,(R u57 Z2925 57),Z3962⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,(R u71 Z1174 71),Z2356,Z3333⟩,⟨(R u12 Z454 12),Z1488,Z2614,Z3604⟩,⟨(R Z702 u94 94),(R u36 (R Z1841 u4 4) 36),Z2806,Z3832⟩,⟨(R (R Z913 u84 84) u114 114),(R u121 Z2109 121),Z2999,Z4003⟩⟩,⟨⟨⟨Z284,(R Z4157 u114 114),Z284,Z284⟩,Z1228,(R u107 Z2414 107),Z3408⟩,⟨(R Z492 u76 76),(R u62 Z1519 62),(R u20 Z2651 20),Z3666⟩,⟨(R u71 Z740 71),(R u37 Z1913 37),Z2843,Z3879⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z2168 u122 122),(R u62 (R u57 Z3110 57) 62),(R Z4028 u114 114)⟩⟩,⟨⟨(R u7 Z337 7),(R Z1282 u91 91),Z2460,Z3477⟩,⟨Z609,Z1594,Z2722,Z3754⟩,⟨Z794,(R u37 (R u7 Z1973 7) 37),Z2886,Z3914⟩,⟨Z1064,(R u107 Z2252 107),(R u62 (R Z3180 u58 58) 62),(R Z4066 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4098 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R u62 Z2335 62),(R u62 Z3278 62)⟩,⟨(R u65 Z430 65),(R (R u27 Z1366 27) u28 28),(R u121 Z2529 121),Z3574⟩,⟨Z678,(R u36 Z1727 36),(R u62 Z2768 62),Z3801⟩,⟨(R u20 Z866 20),(R Z2058 u100 100),(R (R u57 Z2929 57) u58 58),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4135,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u20 Z1183 20),Z2368,Z3339⟩,⟨Z459,(R Z1494 u94 94),Z2623,Z3642⟩,⟨(R u7 Z710 7),(R u37 (R Z1888 u5 5) 37),Z2815,Z3840⟩,⟨(R u20 Z921 20),Z2135,(R u121 Z3026 121),Z4012⟩⟩,⟨⟨⟨Z290,(R Z4162 u60 60),Z290,Z290⟩,(R u57 Z1242 57),Z2424,Z3434⟩,⟨(R u27 Z505 27),(R u27 Z1564 27),(R u36 Z2659 36),Z3689⟩,⟨(R u71 Z748 71),(R u101 Z1933 101),Z2856,Z3883⟩,⟨Z1024,(R u107 Z2217 107),(R u57 Z3117 57),Z4033⟩⟩,⟨⟨(R Z360 u4 4),(R (R Z1310 u28 28) u58 58),Z2472,Z3510⟩,⟨Z629,(R Z1605 u91 91),(R u101 Z2736 101),Z3760⟩,⟨Z804,(R u101 (R u71 Z1999 71) 101),Z2901,Z3925⟩,⟨Z1076,(R u37 Z2278 37),Z3211,(R Z4072 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4078 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1105,(R u101 Z2311 101),Z3235⟩,⟨(R u71 Z370 71),(R u92 Z1316 92),(R Z2484 u128 128),Z3524⟩,⟨Z644,(R u37 (R u1 Z1666 1) 37),(R u101 Z2746 101),Z3775⟩,⟨(R u1 Z814 1),Z2025,(R Z2911 u128 128),Z3931⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1149 7),(R u62 Z2343 62),Z3323⟩,⟨(R u12 Z443 12),Z1447,Z2560,Z3589⟩,⟨Z685,(R (R Z1761 u100 100) u114 114),Z2783,Z3824⟩,⟨(R u20 Z878 20),(R u57 Z2074 57),(R u121 Z2939 121),(R Z3974 u114 114)⟩⟩,⟨⟨⟨Z258,Z4148,Z258,Z258⟩,(R Z1206 u32 32),Z2382,Z3382⟩,⟨Z483,Z1505,Z2643,Z3653⟩,⟨(R u7 Z722 7),(R u101 Z1899 101),Z2832,Z3868⟩,⟨Z956,(R Z2143 u58 58),(R u121 (R u107 Z3039 107) 121),(R Z4019 u32 32)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 (R u27 Z1251 27) 57),Z2447,Z3449⟩,⟨(R (R u12 (R Z571 u4 4) 12) u28 28),(R u27 Z1572 27),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3710⟩,⟨(R u12 Z765 12),(R u101 Z1938 101),Z2869,Z3898⟩,⟨Z1050,(R u107 Z2222 107),(R u121 Z3143 121),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4090,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1118,(R u101 Z2320 101),(R Z3259 u128 128)⟩,⟨(R u1 Z396 1),(R u27 Z1355 27),Z2488,Z3563⟩,⟨Z652,(R u101 (R u65 Z1692 65) 101),(R u62 Z2755 62),Z3782⟩,⟨(R u65 Z847 65),(R u36 Z2030 36),(R u57 Z2922 57),Z3937⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1169 71),(R u62 Z2348 62),Z3328⟩,⟨(R u12 Z451 12),Z1473,(R Z2566 u58 58),Z3599⟩,⟨Z696,(R u36 Z1829 36),(R Z2803 u126 126),Z3828⟩,⟨Z884,(R u121 Z2100 121),(R u121 Z2943 121),Z3979⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4153 u114 114),(R Z270 u5 5),(R Z270 u5 5)⟩,Z1222,(R Z2408 u43 43),Z3388⟩,⟨(R Z487 u76 76),(R u62 Z1510 62),Z2647,Z3660⟩,⟨(R u71 Z733 71),(R u37 Z1908 37),Z2837,Z3876⟩,⟨(R u20 Z974 20),(R Z2164 u122 122),(R (R Z3099 u122 122) u128 128),Z4024⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1271 121),Z2456,Z3460⟩,⟨Z602,Z1583,(R u37 Z2710 37),Z3733⟩,⟨(R Z782 u32 32),Z1957,Z2882,Z3908⟩,⟨Z1056,(R u36 (R u12 Z2238 12) 36),(R Z3155 u126 126),(R Z4062 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4095,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1126 u94 94),Z2330,(R u62 Z3266 62)⟩,⟨(R u65 Z415 65),(R (R u27 Z1363 27) u28 28),(R u57 Z2499 57),Z3569⟩,⟨Z672,Z1712,Z2765,Z3787⟩,⟨Z859,Z2052,(R u57 Z2926 57),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4131,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1175 71),Z2359,Z3334⟩,⟨(R u12 Z455 12),Z1489,Z2616,Z3610⟩,⟨(R Z703 u94 94),(R u36 (R Z1842 u4 4) 36),Z2808,Z3833⟩,⟨(R (R Z914 u84 84) u114 114),Z2117,(R u57 Z3010 57),Z4008⟩⟩,⟨⟨⟨Z285,Z4158,Z285,Z285⟩,(R Z1233 u84 84),(R u107 Z2415 107),Z3410⟩,⟨Z493,(R u62 Z1520 62),(R u36 Z2653 36),Z3668⟩,⟨(R u71 Z742 71),(R u37 Z1915 37),Z2850,Z3880⟩,⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R Z2169 u122 122),(R u62 (R u57 Z3111 57) 62),Z4029⟩⟩,⟨⟨(R u7 Z342 7),Z1288,Z2461,Z3479⟩,⟨(R Z621 u5 5),Z1595,(R u101 Z2729 101),Z3756⟩,⟨Z798,(R u37 (R u7 Z1974 7) 37),Z2888,Z3920⟩,⟨Z1067,(R u107 Z2255 107),(R u62 (R Z3181 u58 58) 62),(R Z4068 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1135 7),(R u62 Z2339 62),(R (R Z3289 u32 32) u60 60)⟩,⟨(R u65 Z431 65),(R u92 Z1433 92),(R u121 Z2532 121),Z3575⟩,⟨Z679,(R u36 Z1728 36),(R u62 Z2770 62),Z3816⟩,⟨(R u20 Z868 20),(R Z2059 u100 100),(R u121 Z2935 121),Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4136,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u20 Z1189 20),Z2370,Z3341⟩,⟨Z460,(R Z1495 u94 94),Z2626,Z3644⟩,⟨(R u7 Z713 7),(R u101 Z1890 101),Z2817,Z3841⟩,⟨(R u27 (R u20 Z922 20) 27),(R Z2138 u58 58),(R u121 Z3027 121),Z4013⟩⟩,⟨⟨⟨Z293,Z4164,Z293,Z293⟩,(R u57 Z1244 57),(R u107 Z2427 107),Z3436⟩,⟨(R (R Z540 u76 76) u91 91),(R u27 Z1565 27),(R u20 Z2660 20),Z3701⟩,⟨(R u71 Z749 71),(R u101 Z1934 101),Z2858,Z3884⟩,⟨Z1025,(R u107 Z2218 107),(R u57 Z3118 57),(R Z4050 u32 32)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1311 u28 28) u58 58),Z2476,Z3512⟩,⟨Z631,(R u92 Z1637 92),(R u101 Z2738 101),Z3761⟩,⟨(R Z805 u76 76),(R u101 (R u71 Z2000 71) 101),(R Z2906 u128 128),Z3926⟩,⟨Z1098,Z2299,Z3231,(R (R Z4073 u32 32) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4085,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1106,(R u101 Z2313 101),Z3236⟩,⟨Z386,(R u92 Z1317 92),(R Z2485 u128 128),Z3531⟩,⟨(R Z646 u69 69),(R u37 (R u1 Z1672 1) 37),Z2748,Z3776⟩,⟨Z833,Z2026,(R u57 Z2919 57),Z3932⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4120 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1161 71),Z2344,Z3324⟩,⟨(R u12 Z444 12),Z1469,(R Z2562 u58 58),Z3591⟩,⟨Z687,Z1765,Z2795,Z3825⟩,⟨(R u20 Z879 20),(R Z2086 u43 43),(R u121 Z2940 121),Z3975⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,Z1210,Z2385,Z3384⟩,⟨Z484,(R u62 Z1507 62),Z2644,Z3654⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z2833,Z3873⟩,⟨(R (R Z964 u84 84) u91 91),Z2147,(R u92 Z3087 92),Z4020⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1253 57),Z2450,Z3452⟩,⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z1577 u32 32),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3712⟩,⟨(R u12 Z769 12),(R u101 Z1939 101),Z2874,Z3901⟩,⟨Z1051,Z2223,(R u121 Z3144 121),(R Z4059 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4091 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1121,(R u101 Z2322 101),(R Z3260 u128 128)⟩,⟨(R u1 Z398 1),(R u27 Z1358 27),(R u57 Z2490 57),Z3564⟩,⟨Z657,(R u101 (R u65 Z1698 65) 101),(R u62 Z2758 62),Z3783⟩,⟨(R u65 Z849 65),Z2031,(R u57 Z2923 57),Z3938⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4126 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u71 Z1171 71),(R u62 Z2349 62),Z3330⟩,⟨(R u12 Z452 12),Z1485,(R Z2567 u58 58),Z3601⟩,⟨(R Z699 u94 94),(R u36 Z1839 36),(R (R Z2804 u114 114) u126 126),Z3829⟩,⟨Z895,(R u121 (R u107 Z2102 107) 121),(R u121 Z2944 121),Z3999⟩⟩,⟨⟨⟨(R Z271 u5 5),(R Z4154 u114 114),(R Z271 u5 5),(R Z271 u5 5)⟩,Z1223,(R u107 Z2409 107),Z3390⟩,⟨(R Z489 u76 76),Z1517,Z2648,Z3663⟩,⟨(R u71 Z736 71),(R u37 Z1910 37),Z2839,Z3877⟩,⟨(R u20 Z977 20),(R Z2166 u122 122),Z3105,Z4025⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1279 121),Z2458,Z3467⟩,⟨Z605,Z1588,(R u37 Z2712 37),Z3746⟩,⟨Z787,(R u37 (R u7 Z1962 7) 37),Z2884,(R Z3909 u32 32)⟩,⟨Z1058,(R u36 (R u12 Z2241 12) 36),(R u62 Z3172 62),Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,Z4096,Z35,Z35⟩,(R Z1127 u94 94),(R u62 Z2332 62),(R u62 Z3267 62)⟩,⟨(R u65 Z418 65),(R (R u27 Z1364 27) u28 28),(R u57 Z2503 57),Z3570⟩,⟨Z675,(R u36 Z1724 36),Z2766,Z3789⟩,⟨Z864,Z2053,(R u57 Z2927 57),(R Z3965 u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4133,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1177,Z2362,Z3335⟩,⟨(R u12 Z456 12),Z1490,Z2618,Z3613⟩,⟨(R Z704 u94 94),(R u36 (R Z1843 u4 4) 36),Z2811,Z3835⟩,⟨Z917,Z2122,(R u57 (R u27 Z3012 27) 57),Z4010⟩⟩,⟨⟨⟨Z287,(R Z4159 u60 60),Z287,Z287⟩,Z1235,Z2418,Z3432⟩,⟨(R u27 (R u12 Z496 12) 27),(R Z1521 u32 32),(R u20 Z2654 20),Z3670⟩,⟨(R u71 Z745 71),Z1931,Z2853,Z3881⟩,⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R u107 Z2201 107),(R u62 (R u57 Z3112 57) 62),Z4030⟩⟩,⟨⟨(R u7 Z343 7),Z1305,Z2463,Z3508⟩,⟨Z626,(R Z1600 u91 91),(R u101 Z2732 101),Z3758⟩,⟨Z799,(R u101 (R u71 Z1988 71) 101),Z2897,Z3921⟩,⟨(R Z1072 u69 69),Z2261,(R u62 (R Z3183 u58 58) 62),(R Z4069 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R Z61 u4 4),Z4102,(R Z61 u4 4),(R Z61 u4 4)⟩,(R u7 Z1139 7),Z2340,Z3319⟩,⟨Z436,(R u92 (R (R (R Z1441 u76 76) u84 84) u91 91) 92),(R Z2537 u114 114),Z3577⟩,⟨Z680,Z1729,(R u62 Z2771 62),Z3820⟩,⟨(R u20 Z875 20),(R Z2060 u100 100),(R u121 Z2936 121),Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4137 u60 60),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u20 Z1194 20),Z2373,Z3373⟩,⟨Z472,(R Z1496 u94 94),Z2630,Z3645⟩,⟨(R u7 Z714 7),(R u101 Z1891 101),Z2824,Z3854⟩,⟨(R u27 (R u20 Z926 20) 27),(R Z2140 u58 58),(R u121 (R u107 Z3028 107) 121),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4166 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1245 57),Z2432,Z3437⟩,⟨(R (R u12 (R Z567 u4 4) 12) u28 28),(R u27 Z1566 27),(R u36 (R u20 Z2663 20) 36),Z3703⟩,⟨(R u71 Z751 71),(R u101 Z1935 101),Z2859,Z3886⟩,⟨Z1028,(R u107 Z2219 107),(R u57 Z3123 57),Z4051⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1312 u28 28) u58 58),Z2479,Z3514⟩,⟨Z632,(R u92 Z1638 92),(R u101 Z2740 101),Z3762⟩,⟨(R Z806 u76 76),Z2011,(R Z2907 u128 128),(R Z3927 u114 114)⟩,⟨Z1101,(R u101 Z2304 101),Z3232,(R Z4074 u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296198 ok2296198)
