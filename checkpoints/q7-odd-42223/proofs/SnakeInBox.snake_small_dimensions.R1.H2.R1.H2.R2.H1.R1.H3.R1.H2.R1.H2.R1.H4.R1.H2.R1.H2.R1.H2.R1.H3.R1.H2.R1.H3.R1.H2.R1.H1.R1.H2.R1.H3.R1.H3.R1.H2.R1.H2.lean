import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033958464) (lf 155653) (lf 155653)) (lf 56627600613411) (lf 1695949) (lf 17248919785)) (node (lf 1695919) (lf 11879702695) (lf 134704738771093) (lf 17114816747)) (node (lf 118208171548823) (lf 101717107957927) (lf 12913148743045081579550) (lf 3309867)) (node (lf 12819095707) (lf 140200686117039) (lf 131407143526599) (lf 12080873524))) (node (node (node (lf 2483134469) (lf 1835215) (lf 2483134469) (lf 2483134469)) (lf 8486285992611741450374) (lf 14832771277) (lf 811059)) (node (lf 1543675923) (lf 35737416572945) (lf 9076770979996205891734) (lf 572024230804963390)) (node (lf 396334361072533512) (lf 106115288719529) (lf 123710025212065) (lf 3293515)) (node (lf 88521223381137) (lf 12953575601) (lf 128108608659625) (lf 105564391079976))) (node (node (node (lf 1368199) (lf 15302656100) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 1958095) (lf 1859763)) (node (lf 46732801122309) (lf 3691405331) (lf 15101272217) (lf 17249067201)) (node (lf 120407194837147) (lf 12953542813) (lf 6913024035) (lf 10201653272)) (node (lf 3615787041520735256611) (lf 15369674949) (lf 16040943787) (lf 116560312827956))) (node (node (lf 112709673787525) (lf 7315218469) (lf 14295916691) (lf 7986667575)) (node (lf 117110136348821) (lf 3557064724) (lf 6241869909) (lf 3211535)) (node (lf 8117288054694580748428) (lf 69823350956079) (lf 125909316706469) (lf 10470227992)) (node (lf 29139809902597) (lf 14564253833) (lf 13503584176538449985582) (lf 139650191573046)))) (node (node (node (node (lf 1204357) (lf 1597519) (lf 1204357) (lf 1204357)) (lf 10846928735012546469922) (lf 1794255) (lf 1153052362330144944)) (node (lf 2214731785) (lf 12819226795) (lf 9003002018649834406036) (lf 16846119099)) (node (lf 118209782145171) (lf 100617327796375) (lf 123710025195679) (lf 3309887)) (node (lf 8191210140627843104918) (lf 140200551866551) (lf 9076870068535266394278) (lf 1597596))) (node (node (node (lf 10000343173) (lf 15436734566) (lf 10000343173) (lf 10000343173)) (lf 57727112241189) (lf 13758931085) (lf 2056437)) (node (lf 10134659219) (lf 106114751733905) (lf 5973401685) (lf 141304358756543)) (node (lf 119307817394327) (lf 106115288703129) (lf 123709890896033) (lf 3211615)) (node (lf 123705863938193) (lf 9445602264933327044768) (lf 1908965) (lf 116559507521576))) (node (node (node (lf 22541666230281) (lf 139653278580836) (lf 22541666230281) (lf 22541666230281)) (lf 8560118005452542083208) (lf 123709085556881) (lf 16443547829)) (node (lf 117108257235091) (lf 12550840499) (lf 8255152219) (lf 3162371)) (node (lf 102815008776339) (lf 12886425780) (lf 15369789603) (lf 12214919222)) (node (lf 15235063971) (lf 125908377182341) (lf 7315742821) (lf 126455917625396))) (node (node (lf 385041) (lf 59376849469452) (lf 8043744303020015894674) (lf 16577781975)) (node (lf 1237015) (lf 12416622741) (lf 123709890977949) (lf 3326223)) (node (lf 6375612447) (lf 69823216705591) (lf 8707908163813707907236) (lf 102264782405656)) (node (lf 6778298373) (lf 14564237449) (lf 16040911023) (lf 13893058618)))) (node (node (node (node (lf 1335431) (lf 15302418532) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 1925339) (lf 1153051262549885104)) (node (lf 10805715081) (lf 16040583343) (lf 1761367) (lf 999516)) (node (lf 1253401) (lf 9076653869361651925158) (lf 140202699612375) (lf 3342661)) (node (lf 1297054836638023696) (lf 140200551833759) (lf 9076870067985174806694) (lf 14362574934))) (node (node (node (lf 11074117765) (lf 15034122324) (lf 11074117765) (lf 11074117765)) (lf 468400752277372964) (lf 8707854109071898083468) (lf 2056439)) (node (lf 7748434236364146507923) (lf 864788446912512144) (lf 123709622509781) (lf 140203773386943)) (node (lf 7969714099905612644488) (lf 1531963) (lf 9445746397716005191840) (lf 3342687)) (node (lf 123708011454617) (lf 1859779) (lf 7449976939) (lf 126455112319016))) (node (node (lf 10268778629) (lf 7181131819) (lf 15101206673) (lf 1040503)) (node (lf 86321931657349) (lf 12282388643) (lf 14832853147) (lf 3252619)) (node (lf 981886983952621714) (lf 1564735) (lf 8634112179769926238370) (lf 1105999)) (node (lf 1351717) (lf 179227241070663) (lf 893005) (lf 13087719478))) (node (node (lf 1216014783430770704) (lf 4228259887) (lf 51133264076821) (lf 1040507)) (node (lf 47832447000599) (lf 34638307680295) (lf 123709890863261) (lf 3195163)) (node (lf 4228112407) (lf 69823216672799) (lf 1892455) (lf 13892780056)) (node (lf 99517145063557) (lf 1044953874094915720) (lf 9372022478413690945710) (lf 125356808634426)))) (node (node (node (node (lf 873787397950718084) (lf 14228774996) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427555) (lf 7315497029) (lf 974899)) (node (lf 14027071633) (lf 35737416622121) (lf 4353854988144777674774) (lf 69827243532351)) (node (lf 18143619751945) (lf 9076653868811560468630) (lf 9371954918371161129118) (lf 3162443)) (node (lf 123705863954589) (lf 35738356162593) (lf 7047274537) (lf 17046929534))) (node (node (node (lf 13221798021) (lf 15034138710) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 909391) (lf 2056419)) (node (lf 46732801122323) (lf 3557187619) (lf 14564384921) (lf 9445881521099197104318)) (node (lf 7969822190145161560200) (lf 549471593488007194) (lf 1859683) (lf 3309935)) (node (lf 2617548835) (lf 1459221259950268420) (lf 7181459499) (lf 105565196386356))) (node (node (lf 11342585993) (lf 128654538793122) (lf 5704933395) (lf 8523800679)) (node (lf 117108257235077) (lf 1482805) (lf 14698569883) (lf 3178761)) (node (lf 14832378013) (lf 69823350956091) (lf 486445941139456068) (lf 1835143)) (node (lf 6778298403) (lf 14564253893) (lf 1957999) (lf 117659958689846))) (node (node (lf 1695889) (lf 4228243495) (lf 396363501956268052) (lf 8523833451)) (node (lf 87421443301523) (lf 531458844581576742) (lf 1008927826794610844) (lf 3178785)) (node (lf 10805829783) (lf 140200686117051) (lf 4353927054535982596166) (lf 125354526933016)) (node (lf 810740302977712260) (lf 745549) (lf 17248936169) (lf 12885549120))))) (node (node (node (node (node (lf 286725) (lf 125357211287616) (lf 286725) (lf 286725)) (lf 30239724216359) (lf 1679555) (lf 17248919729)) (node (lf 927837191354318982) (lf 12819243183) (lf 121510330671253) (lf 17114816731)) (node (lf 118209782161559) (lf 105015777091735) (lf 12913288357382577569822) (lf 3326251)) (node (lf 14966579355) (lf 140200686117023) (lf 135805726941383) (lf 12215091254))) (node (node (node (lf 2483200005) (lf 15301640271) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 15906513101) (lf 679987)) (node (lf 1812111379) (lf 106114751783081) (lf 9076798002144061472918) (lf 572024230268092478)) (node (lf 88520954929301) (lf 106115288719513) (lf 123710025179297) (lf 3342667)) (node (lf 106113677893785) (lf 12953575585) (lf 1908967) (lf 13087604776))) (node (node (node (lf 1630343) (lf 15436873830) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 15101206733) (lf 1728691)) (node (lf 10182981044251920580612) (lf 3959840803) (lf 1794139) (lf 141304358772929)) (node (lf 102814874558611) (lf 12550840477) (lf 13060772241828668530722) (lf 1278087)) (node (lf 11208532131) (lf 14295801989) (lf 9224444023324234498218) (lf 117659824472116))) (node (node (lf 112710479126669) (lf 7315267621) (lf 14698602707) (lf 17114783975)) (node (lf 117110136283269) (lf 101716973740181) (lf 6241820749) (lf 3244303)) (node (lf 2214846491) (lf 69823350956063) (lf 130307497435301) (lf 92369177608216)) (node (lf 55528894308389) (lf 14564335813) (lf 16040943847) (lf 105565599039546)))) (node (node (node (node (lf 1335429) (lf 14228676692) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 1925327) (lf 1071986469257216176)) (node (lf 3288473609) (lf 16040452267) (lf 9002984002601856041108) (lf 8255283293)) (node (lf 118209782210711) (lf 105015642742935) (lf 140202833862871) (lf 3350935)) (node (lf 1318945) (lf 140200551866543) (lf 8781695141208057757862) (lf 1278031))) (node (node (node (lf 11074084997) (lf 17046683727) (lf 11074084997) (lf 11074084997)) (lf 57727649128487) (lf 15906611405) (lf 2007267)) (node (lf 10403094675) (lf 12953460905) (lf 48934106603545) (lf 140204578824415)) (node (lf 119307280507017) (lf 101716973658265) (lf 123709622460577) (lf 3244383)) (node (lf 123708011454621) (lf 1614019) (lf 15638241449) (lf 117659019165736))) (node (node (node (lf 1188972292932182020) (lf 139653412798566) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 8560118009301034123400) (lf 1843409) (lf 16443416757)) (node (lf 99516339626131) (lf 12148170915) (lf 6241869851) (lf 3187075)) (node (lf 120409073901723) (lf 12886425756) (lf 15772475619) (lf 12483354682)) (node (lf 11476983971) (lf 8412670172895966150788) (lf 893035) (lf 139650057355316))) (node (node (lf 647185) (lf 59376849420300) (lf 1744981) (lf 16577781943)) (node (lf 30238247673875) (lf 12148056213) (lf 121510733455517) (lf 3178773)) (node (lf 2080595991) (lf 69823216705583) (lf 9003056068993060733092) (lf 105563317338136)) (node (lf 99517145063587) (lf 15638143113) (lf 17114718383) (lf 116560715481146)))) (node (node (node (node (lf 1335443) (lf 15436636262) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 1053962173398220994) (lf 1007735)) (node (lf 11879456905) (lf 1450033) (lf 4353854988144777773126) (lf 8188166236)) (node (lf 18143619768341) (lf 9076653869361651925142) (lf 140202699612319) (lf 3211591)) (node (lf 1297071879269629968) (lf 7084410014100092207262) (lf 1908841) (lf 1835164))) (node (node (node (lf 13221601413) (lf 125358553464916) (lf 13221601413) (lf 13221601413)) (lf 468396903785332744) (lf 1695823) (lf 2023651)) (node (lf 1220629) (lf 1466419) (lf 14564384981) (lf 9445881521099734106334)) (node (lf 7969822190145161576596) (lf 549473243359494186) (lf 9445746397716005126304) (lf 3195235)) (node (lf 123708011454609) (lf 1613893) (lf 7315742819) (lf 139649252048936))) (node (node (lf 11342520453) (lf 10994736881380318601250) (lf 1728595) (lf 974951)) (node (lf 99516339658901) (lf 12282388627) (lf 14967070931) (lf 3285391)) (node (lf 10805813403) (lf 35738356244535) (lf 1876069) (lf 1695879)) (node (lf 2751766563) (lf 15503909063) (lf 15906726117) (lf 12214460470))) (node (node (lf 1187975) (lf 7449485359) (lf 51132995510293) (lf 1007723)) (node (lf 47832446984211) (lf 30239992635415) (lf 121510330736797) (lf 3244315)) (node (lf 6375596055) (lf 96114251527134608856825886) (lf 61029808365639) (lf 116558433779736)) (node (lf 125906229469349) (lf 1044953874766020744) (lf 17248936173) (lf 126456320278586)))) (node (node (node (node (lf 1089541) (lf 14362001487) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 7315628109) (lf 1007715)) (node (lf 14027202705) (lf 4362477609) (lf 9076798002144061571270) (lf 69826438225983)) (node (lf 396334361072549908) (lf 106115288719541) (lf 9371950412022486253726) (lf 3195211)) (node (lf 106113677910169) (lf 4362584112) (lf 7047258153) (lf 98967321215016))) (node (node (node (lf 7231862348606289805445) (lf 125358687682646) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 1712335) (lf 2056403)) (node (lf 29138736029701) (lf 3557187603) (lf 15101272277) (lf 9445881518900173848766)) (node (lf 1270064574955216914) (lf 16845889723) (lf 6913040483) (lf 3252619)) (node (lf 2885984291) (lf 14295867589) (lf 4501501009324950700074) (lf 13087703092))) (node (node (lf 11342651529) (lf 128655344124075) (lf 6107619411) (lf 8523800663)) (node (lf 117110136316053) (lf 3557179428) (lf 16846119067) (lf 3178765)) (node (lf 10537312397) (lf 35738356211759) (lf 486445941139456036) (lf 15301927012)) (node (lf 3557105701) (lf 13356277897) (lf 69826438324327) (lf 15033876534))) (node (node (lf 1302663) (lf 7449468967) (lf 119311307530437) (lf 8523833403)) (node (lf 100615582834835) (lf 531458844581576726) (lf 1826911) (lf 3211553)) (node (lf 12819112095) (lf 106115691372719) (lf 4353927054535982596134) (lf 126454038577176)) (node (lf 1026913085091496068) (lf 745551) (lf 16040927441) (lf 13893107776))))) (node (node (node (node (node (lf 141839281831940) (lf 126456722931776) (lf 141839281831940) (lf 141839281831940)) (lf 56628003282983) (lf 1794253) (lf 17248886961)) (node (lf 1187857) (lf 16040468655) (lf 9003002018649834406084) (lf 17114816699)) (node (lf 100615985488019) (lf 101717107859607) (lf 123710025195735) (lf 3211583)) (node (lf 12819095703) (lf 105015911309487) (lf 131407143297191) (lf 12483526714))) (node (node (node (lf 4630683653) (lf 15302516836) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 14832738501) (lf 549504032302579762)) (node (lf 1812127763) (lf 11879702697) (lf 9076798001593970114710) (lf 572022031244836926)) (node (lf 88520954929289) (lf 101717107875993) (lf 123710025113761) (lf 3195229)) (node (lf 123705863938201) (lf 12953460897) (lf 15638257833) (lf 11274936360))) (node (node (node (lf 1122313) (lf 17047486590) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 1712333) (lf 9224480056518695862450)) (node (lf 86321931657363) (lf 3959840787) (lf 6376104027) (lf 17248821441)) (node (lf 120407060603027) (lf 12953493661) (lf 15504023779) (lf 11275395112)) (node (lf 11476967587) (lf 15369543813) (lf 1941613) (lf 15033860148))) (node (node (lf 112159850864772) (lf 26391097933836) (lf 14430134419) (lf 17114783959)) (node (lf 6641530511650192507012) (lf 12148170917) (lf 1567303803656110156) (lf 3260687)) (node (lf 2214846487) (lf 34638576148527) (lf 9003074085041039229124) (lf 98966247473176)) (node (lf 3557072901) (lf 14027366537) (lf 17114718443) (lf 13087752250)))) (node (node (node (node (lf 1597573) (lf 14362894422) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 1794243) (lf 1153052362329948336)) (node (lf 3288604689) (lf 12819226791) (lf 9003002017000365523092) (lf 8188166236)) (node (lf 6715326495144419672198) (lf 135802505322663) (lf 123710025162911) (lf 3178821)) (node (lf 35736342749209) (lf 140200551866527) (lf 9076843046387410583718) (lf 1695900))) (node (node (node (lf 13221568645) (lf 17047347326) (lf 13221568645) (lf 13221568645)) (lf 57727112241161) (lf 14832738445) (lf 2007251)) (node (lf 10403111059) (lf 11879653521) (lf 5973401625) (lf 140204578824383)) (node (lf 119309428072601) (lf 106115288604825) (lf 9445746397716005191888) (lf 3277151)) (node (lf 106113677861009) (lf 1630403) (lf 15638241449) (lf 15033761832))) (node (node (lf 92918464454789) (lf 8560118009301034107016) (lf 15101206673) (lf 134705476960436)) (node (lf 117108525670547) (lf 12148170899) (lf 14967087323) (lf 3195139)) (node (lf 981871590655615122) (lf 12483723420) (lf 15504007331) (lf 12886007872)) (node (lf 15235080355) (lf 1630279) (lf 7315693645) (lf 102266795671606))) (node (node (lf 647199) (lf 1433647) (lf 51132995625029) (lf 16577650871)) (node (lf 47830433718291) (lf 9002839869819446395028) (lf 123709890928845) (lf 3277079)) (node (lf 4228112411) (lf 69823216705567) (lf 9003074083391570215076) (lf 13087473688)) (node (lf 125905424130211) (lf 1044953874766020804) (lf 140203773485287) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 1679437) (lf 974947)) (node (lf 14026940553) (lf 3288719401) (lf 4353854988144777773078) (lf 884828)) (node (lf 48929945346069) (lf 9076626847213796245654) (lf 140202699579551) (lf 3227975)) (node (lf 88521357631641) (lf 9371810785588751483038) (lf 7047274597) (lf 15302099044))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 468400752277372936) (lf 647239) (lf 2023635)) (node (lf 29138736029715) (lf 3691421747) (lf 15101272279) (lf 9445881521099734106302)) (node (lf 7969822186296669536392) (lf 549473243359494170) (lf 9445746397715736690848) (lf 3211631)) (node (lf 7084274890716363292816) (lf 55531042086981) (lf 7315742763) (lf 100067638165556))) (node (node (lf 92919001391241) (lf 102816082649251) (lf 5839167571) (lf 974935)) (node (lf 117108525703317) (lf 12550824099) (lf 16846151899) (lf 3326211)) (node (lf 10537361557) (lf 35738356244527) (lf 59930162520101) (lf 14228185172)) (node (lf 29139809902627) (lf 8486466157489704943750) (lf 15906676941) (lf 13893025846))) (node (node (lf 1302673) (lf 4228243499) (lf 414379549934633028) (lf 1007707)) (node (lf 47832447049751) (lf 34638307581975) (lf 1008927827197329564) (lf 3277083)) (node (lf 6375858207) (lf 96114251522628260181950494) (lf 56631493189671) (lf 117657945423896)) (node (lf 125905424130181) (lf 1044953874766004360) (lf 16040960209) (lf 139650460008506)))) (node (node (node (node (lf 1409359877) (lf 14362992726) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 7315496973) (lf 1007699)) (node (lf 7674638256168252833928) (lf 3288670225) (lf 8191327264458147414166) (lf 572024230805094494)) (node (lf 396330512580509704) (lf 101717107974313) (lf 123710025212121) (lf 3244363)) (node (lf 123705863954585) (lf 4362584096) (lf 15638257893) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 1695943) (lf 2056371)) (node (lf 46730922074117) (lf 3959873587) (lf 123709622493337) (lf 9408965512754617893054)) (node (lf 87421711769747) (lf 9224227823600260169882) (lf 6778806307) (lf 3187075)) (node (lf 6644080675) (lf 15369609413) (lf 16040960235) (lf 12080242740))) (node (node (lf 6198790635083801870468) (lf 3288686629) (lf 14430150867) (lf 8523800631)) (node (lf 99516339626117) (lf 3557179412) (lf 9224371956933029675162) (lf 3326221)) (node (lf 14832345237) (lf 35738356211743) (lf 468429893160960036) (lf 15436144742)) (node (lf 2751766533) (lf 14564335815) (lf 69826438291503) (lf 125356540198966))) (node (node (lf 1433735) (lf 7449600047) (lf 121510330785989) (lf 8255266875)) (node (lf 118207768879251) (lf 531454995955236886) (lf 69825364451415) (lf 3326241)) (node (lf 14966595743) (lf 106115691372703) (lf 4353900032388126785574) (lf 139648178307096)) (node (lf 1368103) (lf 876623) (lf 16040927409) (lf 116561118134336))))) (node (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (lf 56628540153895) (lf 1925325) (lf 1153052362330144976)) (node (lf 2214731789) (lf 11745452199) (lf 8117540287063797563540) (lf 16846250171)) (node (lf 118208171532435) (lf 105015642841255) (lf 140202833862875) (lf 3277119)) (node (lf 14966841503) (lf 105015911309471) (lf 9076870068535266394310) (lf 12886179904))) (node (node (node (lf 4630814725) (lf 15435874383) (lf 4630814725) (lf 4630814725)) (lf 22542605918217) (lf 15906480325) (lf 2023669)) (node (lf 3025491222364862709779) (lf 12953460911) (lf 1777753) (lf 141304358887615)) (node (lf 101715631349911) (lf 106115288703145) (lf 123709890961617) (lf 3277149)) (node (lf 106113677893777) (lf 17248559281) (lf 15638257833) (lf 13892911144))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 15101206733) (lf 16443547861)) (node (lf 99516071190675) (lf 12282405043) (lf 6241869907) (lf 141304291655872)) (node (lf 120409073885339) (lf 105565599989916) (lf 15772459235) (lf 12080701492)) (node (lf 12013838499) (lf 125908377247941) (lf 7315742821) (lf 125356405981236))) (node (node (lf 112160656171140) (lf 59376849469476) (lf 14698569875) (lf 17114783927)) (node (lf 7822230220957683957892) (lf 12416622757) (lf 123709890978005) (lf 3293455)) (node (lf 4228128799) (lf 34638576148511) (lf 9003074085041039229092) (lf 100065759117336)) (node (lf 6778429477) (lf 15638143173) (lf 17114718439) (lf 12482895930)))) (node (node (node (node (lf 1204359) (lf 1835203) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 1925315) (lf 1153052362061512880)) (node (lf 11879456909) (lf 16040452263) (lf 9003002018649834291348) (lf 999532)) (node (lf 7895918115861830975622) (lf 7010591510958326464662) (lf 140202833862815) (lf 3227973)) (node (lf 35736342700049) (lf 140200551833775) (lf 9076870068535266164902) (lf 14228357204))) (node (node (node (lf 10000375941) (lf 117661971955796) (lf 10000375941) (lf 10000375941)) (lf 216195324652584968) (lf 15906480269) (lf 2007219)) (node (lf 14161207443) (lf 12953460881) (lf 5973385241) (lf 140204578693311)) (node (lf 6789122479188201341064) (lf 864792845361676440) (lf 8302034753247350751392) (lf 3318163)) (node (lf 123705863905425) (lf 1728707) (lf 1908905) (lf 125355600674856))) (node (node (lf 92919001325701) (lf 3959775267) (lf 1712273) (lf 2023543)) (node (lf 117110136283283) (lf 12550856883) (lf 14832853203) (lf 3227907)) (node (lf 981886983952629915) (lf 12886376604) (lf 15772442787) (lf 1597575)) (node (lf 8338730055520019054755) (lf 179226167328839) (lf 893029) (lf 105565330604086))) (node (node (lf 647215) (lf 3288719399) (lf 51132995624981) (lf 2056315)) (node (lf 30238650343447) (lf 1499191) (lf 123709890928797) (lf 3326231)) (node (lf 6375596059) (lf 69823216672815) (lf 9003074085041038983332) (lf 10201194520)) (node (lf 125906229436579) (lf 1044949476048404616) (lf 140203773452463) (lf 15033909306)))) (node (node (node (node (lf 1597603) (lf 14227767375) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 6241755205) (lf 974931)) (node (lf 11879587985) (lf 4362477615) (lf 4353827965996922093590) (lf 2089087)) (node (lf 18143619768329) (lf 9076653869361651826838) (lf 8265145767599913156766) (lf 3342663)) (node (lf 106113677910173) (lf 1581121) (lf 57731273498665) (lf 15436316774))) (node (node (node (lf 13221666949) (lf 139652204838996) (lf 13221666949) (lf 13221666949)) (lf 468400752277356552) (lf 778319) (lf 2023603)) (node (lf 46730922074131) (lf 3959857203) (lf 123709622509721) (lf 9445881521099733975230)) (node (lf 7969822190145161576584) (lf 549473243359428634) (lf 9445746396616225063072) (lf 3285391)) (node (lf 8265006124671624741008) (lf 1459212463857246212) (lf 7449960547) (lf 102266661453876))) (node (node (lf 10268844169) (lf 129205167022243) (lf 6107603027) (lf 974903)) (node (lf 99516071190661) (lf 12550824083) (lf 14967070875) (lf 3350935)) (node (lf 10537361549) (lf 35738356244511) (lf 59930162274341) (lf 14362402902)) (node (lf 3557072931) (lf 14027382981) (lf 130307833233612) (lf 116560447045686))) (node (node (lf 1433745) (lf 7449468971) (lf 414379549934632980) (lf 1007675)) (node (lf 10256777044239291965458) (lf 279253416822489110) (lf 995415378645057692) (lf 3326235)) (node (lf 10805829787) (lf 106115691405495) (lf 61029808136231) (lf 15033630744)) (node (lf 125906229436549) (lf 647245) (lf 16040960177) (lf 13087801408)))) (node (node (node (node (lf 2483101701) (lf 1835087) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 14027432133) (lf 1007667)) (node (lf 1204243) (lf 4362477585) (lf 9076798002144061571222) (lf 572024230805094462)) (node (lf 396334361072549896) (lf 101717107974297) (lf 123710025212113) (lf 3260747)) (node (lf 123708011454623) (lf 4362469408) (lf 15638257893) (lf 102265856147496))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 1827023) (lf 1859795)) (node (lf 46732801155093) (lf 3691405347) (lf 14564368537) (lf 17249067233)) (node (lf 102815008792731) (lf 12953542837) (lf 7181492323) (lf 3219847)) (node (lf 6644129827) (lf 13758931077) (lf 16040943843) (lf 13893009460))) (node (node (lf 1207006482650996740) (lf 7315267627) (lf 14698586323) (lf 7986798647)) (node (lf 117108525670533) (lf 29140413874196) (lf 1810525) (lf 3162383)) (node (lf 14832345229) (lf 69823350956087) (lf 486445941139210276) (lf 17046757502)) (node (lf 6778331173) (lf 14027382921) (lf 13503516619794991923246) (lf 126456051843126))) (node (node (lf 1433759) (lf 11879702699) (lf 117112149942421) (lf 8255135803)) (node (lf 100615985504407) (lf 531458844581478422) (lf 69825364418591) (lf 3211559)) (node (lf 10671579287) (lf 140200686117047) (lf 4353927054535982366758) (lf 11275567144)) (node (lf 30239321546787) (lf 1486246157188972620) (lf 17248936113) (lf 117660629778496))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbea426c3c10909 0xbe2427c4950c46 0x2146103857b0c42 0x964207c40f0031) (w 0x8541254853838a 0x66404148558b4a 0x1a0c20948578352 0x19dc34748598d02)) (q (w 0x1436b86d490b7 0x1144156860e90bb 0x9340e1822290bf 0x171434748618496) (w 0x219620884f690c7 0xffc367873b0e39 0x1dc1c94867800a 0x3a417d486980ea))) (q (q (w 0x21b615a82dc90d7 0x1b3a437c2b705b5 0x21c600286d18da2 0x1c4366873f0dc1) (w 0x7242a84873800a 0x93404a861090eb 0x156a43bc5ab055a 0x21ee29d887983be)) (q (w 0x21da43ec4510a65 0xadc16e487783e6 0x22060f182da90ff 0x220e15680550495) (w 0x2182428c65f10a1 0xe0c155808300aa 0x1a3c12f839a90c3 0xcb4430425f8666)))) (q (q (q (w 0x22160e882da90c3 0x1a4a443c20705f1 0x6cc04148898b8a 0x79c16d488b833e) (w 0x223e0ed82da911b 0x1b5e03886d70dd1 0x137c34a46e98e2e 0xbf2449c5c51123)) (q (w 0x225632f857b0c42 0x12c36f873d0db1 0x7442b3404b80e2 0x17f42fb86d98462) (w 0x6bc04148978526 0x32423084889133 0x227622e849a9137 0x227e27884e90825))) (q (q (w 0x62450c2070af5 0x13ec34e48a385a6 0x15142d08588914b 0x22a622e84a0914f) (w 0x1222455c35f0735 0x11ec2b548ad89de 0x61408748af8c7e 0x1c6a458c311062a)) (q (w 0xffc37088b38e7e 0xda435048b580e2 0x22e6155860e916f 0x16b419581f30491) (w 0x1e840d887ac9177 0x22fe2d487c6917b 0x230626081b1026d 0x230e3f2874b0031))))) (q (q (q (q (w 0x62462c4610161 0x112c29b48c78192 0x1d5440c80829193 0x233631f84849197) (w 0x233e32383c10aca 0x62468c44b07e5 0x32409a480b9016 0x1cfc37848d3897e)) (q (w 0x23561e9858c8de3 0x184246bc665093d 0x11e246cc44b0d8a 0x122a46dc4a908aa) (w 0x191c31f8549118e 0xfc420f83ca918f 0x117c24448dd87e6 0x2386151808291bf))) (q (q (w 0x20a471c37b061d 0x239e14188e582f6 0x23a610682d1061d 0xdec475c637062d) (w 0xb7a471c21111c6 0xeb41f848ed856a 0x23c600c88ef8756 0x23ce1bf86670d69)) (q (w 0x23d610682d10629 0x23de32383c10ad5 0x6247cc6770d21 0x173c34748fb841a) (w 0x128247fc67111fb 0xcf2480c3d30cd2 0x17ac04149038d0a 0x241e10a8248920b)))) (q (q (q (w 0x19543bd83d30ee9 0xe4418949098ca6 0x15142b2490b8cce 0x243e0f68248921b) (w 0x20a488c2a50495 0x70c12649138422 0xe0c04149158496 0x130429b49178702)) (q (w 0x110c29b49198896 0x9ac2da82529237 0x173c34a426b84ca 0x8441c2830e923b) (w 0x24861c48312923f 0x127a491c1a50261 0xb4445149258c76 0x249e1b488069147))) (q (q (w 0x24a628586650d6d 0x20a495c44b0a5d 0xbb2496c38b071a 0x1c6c1ff492f83e6) (w 0x24ce2a485669263 0xb7a49ac1431189 0xf042b242df856e 0x24e626f848c926f)) (q (w 0x1a4249dc3450ec1 0xda417d493d8c3e 0x694400493f8cba 0xa9430749418346) (w 0x19ec19949438bd6 0x1a9430986a2928b 0xb7431184788d47 0x251e22a84948d4b)))))) (q (q (q (q (q (w 0xf4c480863f0b19 0x252e338868e9293 0x156a4a6c5a707a9 0xf4c250494f8a76) (w 0x1c641ff49518206 0x1cf438646cb8d96 0x20a38cc3b90e32 0x20a4a9c097050a)) (q (w 0xa9c0414955889e 0xecc46d4957855e 0x161c31c86b492b3 0x179c10a858892b7) (w 0x1441e183f092bb 0x258606c848a92bf 0x258e2e985470ac9 0xe724b2c2a50105))) (q (q (w 0x3fc04149678316 0x25ae231849a92d3 0x152c2c3496d8a0a 0x143c35d496f8bc6) (w 0x198c30789570706 0x40424f49718bce 0x7d41e4856a92e7 0x167c2b549758c8e)) (q (w 0x12124bbc5450782 0x1cf43754979878e 0x30e00280c30d92 0x1bae0be80970105) (w 0x1c1a4bdc1f50491 0x1c41ba86e50e6e 0xaa419683a88e0f 0x13440a6497d835a)))) (q (q (q (w 0x2fc17040ab8156 0x156c30d868e829b 0x25fe2d0824489a3 0x1632443c65f110d) (w 0x151433483d30b3e 0x260e08183149303 0x223a44cc19d1131 0xf142b54985856e)) (q (w 0x80c1b282f8930f 0xffc369871e9313 0x8da38fc7270da7 0x834188498b83ba) (w 0x263e2d78610931b 0xe7a092c1250485 0x74443749918316 0x265605f84789327))) (q (q (w 0xc4a4cbc5a10acd 0x212a4ccc103064a 0xd44188499b8ca6 0x267e0818312933b) (w 0xffa4d0c1030941 0x195c3f0471d8e3a 0x269608483149347 0x221a4d3c0d30f31)) (q (w 0x159a4d4c2bd06a6 0x10a42b649ab8b3a 0xef42d48564935b 0x26c622a8476935f) (w 0x96a4d9c2150621 0x60c0a849b584fe 0x26e60708798936f 0xe7a4ddc1e710dd))))) (q (q (q (q (w 0x1b8403849bd8536 0x3c433082fa8dc3 0x22c610688b0937f 0x11da4e0c1e31091) (w 0x78c47649c38c46 0x3bc0758872938b 0x272615a82da938f 0x219a4e5c61d08ed)) (q (w 0xfc229fc53f0a82 0x18b424749cd80b6 0xa344724487890e 0x121a247c3150626) (w 0xbf2472c4ef0976 0x7f418c49cf856a 0x274e39183fe93a3 0x128425184630a31))) (q (q (w 0x238e19088e28a33 0x275633185e70b0d 0x1c3a4ebc35105f1 0x1b24002470f8e76) (w 0x19c435046c98e7a 0x179c2d1858893b3 0xb724edc6270c56 0x16412549dd927a)) (q (w 0x170412c49df855a 0x15142a385f093c3 0x2fc4e182dc93c7 0x279626f89c3895e) (w 0x279e34287e510b1 0xea24f4c74b0105 0x27b619089eb8556 0x1a424f7c54513a9)))) (q (q (q (w 0x186416e49f18ce2 0x25ee029897a93e7 0x3fc35b84cd0a2d 0xc4418b863d0206) (w 0x57409749f58cce 0xea4167823f069a 0x20c07f819b0626 0x199c4be89f50422)) (q (w 0x13d24fac32d06fe 0x27aa27ac4f9080a 0xcb423584f50346 0x574435812e89f3) (w 0xe041c1808300aa 0x195c15a84f906a2 0xb6419689f50fb6 0x68c36088210eb2))) (q (q (w 0x1fba0d1c46b09ea 0x13d41a084f9930a 0x1ddc0d187ad08d6 0x223a0d1c9e51002) (w 0x115424b44f5927a 0x15bc315856890d7 0x15be30e84748ad3 0x10ec30749f58d22)) (q (w 0xf7404e49f78882 0x1542a289d50272 0xdfc1c0808310c2 0x27dc19683a90706) (w 0xf7636082ab0b56 0x218601f803d025d 0xcb40ae815f07ba 0x147c31386b287bb))))))) (q (q (q (q (q (q (w 0x174c2a386070ace 0x22340e888030b56 0x216415a86bf1392 0x13c427484130bca) (w 0x27e60d187fb0fee 0x1e1a432c40710c9 0x21824fcc7cf13f2 0xe0c1a6808302ba)) (q (w 0xcb41d483790702 0x104c274876090c3 0x245c35c89fb8bca 0x21843b6874110b2) (w 0x114429484470a3e 0xaac35f82d90876 0x2164278834c8a53 0x18c435c49fd8d0a))) (q (q (w 0x79c3bc46b98d76 0x104a35dc5ab05b6 0x27ea4ffc42b0bca 0x1aec308860f0856) (w 0x1db43b88767056a 0x1aee29482ab0d7e 0x175a4fdc0550139 0x1104205860d07ba)) (q (w 0x13c40af89fb10c2 0xcb41d48379069a 0xaac29486bb0362 0x279416c86bf13f2) (w 0xf409b415f8346 0x10fc2878083007e 0x190c24743dd8a6a 0x40c09b849f035e)))) (q (q (q (w 0x12a43ff805b0a16 0x1fec1928667094e 0x26c43ff45298e9a 0x4e409b80b30206) (w 0xe3c1c880828d77 0xc4407d88fa90c3 0x13c45188610626 0x228e192866700aa)) (q (w 0x18f404180ff0625 0x218435c86b70bd6 0xc2c12148fb8cce 0x19c0178031025e) (w 0x1acc2f2841309d2 0x27ec21688590d6e 0x149c28e88fb055a 0xc9433384df0d76))) (q (q (w 0x1fdc3fd874d1146 0x14840d788fa8063 0x1d343fd83250062 0xdfc4f540318a52) (w 0xc619280310362 0xea4293c2a911c1 0x1ada294c5210a1e 0xdfc190852913fa)) (q (w 0x1db43b587410ee2 0x57c33386bf0062 0xc60d189e505b2 0x179420984f10ec1) (w 0xb6426689fd0d6a 0x57e36187710eda 0x1adc34289850ed1 0x1d8c361837f02be))))) (q (q (q (q (w 0xc40d189e50ed6 0x2c12c415f8cce 0x2ac07382cf067a 0x574054834d10ca) (w 0xf740498139026e 0x147c28e850f050a 0xea433386b70d6a 0xdfc19186c30362)) (q (w 0x27f43a789568157 0x10fc35c415d85b2 0xc4c07f815d0882 0xdfc1d480ab0c7a) (w 0xb6436181b10646 0x1f8a055c66708d6 0x1e84342815d930a 0x13c43c3434d8062))) (q (q (w 0x1fec3fb85e50826 0x199c35b86b5099a 0x68c0af80ab069a 0x181c2f38804869b) (w 0x5721eec5930b32 0x2ac3d0834d0712 0x1afc01881a302be 0x76c4e440ab8346)) (q (w 0xc43d087cf02bb 0x10c1f9415f8156 0x14d42878957007a 0xd360d886c30982) (w 0x14761d583ad07d9 0x16643bd844b12e1 0x1b0c3b187410ee2 0xd043c1451f8b26)))) (q (q (q (w 0x18ec35945298f9a 0x79c0ed87ae8d77 0x1ae41a8888690b3 0x10fc3ea87a71052) (w 0x13344ff48658882 0xd3429a860f0c22 0x1e8c45e85a90982 0x76c42c87a70ec6)) (q (w 0x14a21a6c44b0d86 0xd3416d82b5056e 0x57c055803113ca 0xdec04140318346) (w 0x176445240ab86fa 0x68e328899a82bf 0xd3626784cd0935 0xd44267c5d90d3d))) (q (q (w 0x10ac2de84128a53 0x4ba451c60f0c22 0x2cc17048bd81f6 0x23ee1a0879891c3) (w 0x16ac2b4499b8fea 0xc4407f891293cb 0x23e44cd49138626 0x137c4f8499b89be)) (q (w 0x137c4f8899a93f3 0x266c4f888069337 0x275a018c4df0062 0x12a423a499b83fa) (w 0x112c1ee49d788aa 0x12d449286b687bb 0x2202492c6650a16 0x17ac35c49fd856a)))))) (q (q (q (q (q (w 0x14840d9888b122e 0x168c2f3860e8a43 0x1f9444f87849117 0xf2e1d583ca8fcb) (w 0xbe228ec51d1145 0x195c3ec489f856a 0x12a441c48a38caa 0x2806257877693ff)) (q (w 0x256a4d1c6511345 0x1cdc372495b8bce 0x1cde02281308dcb 0x128a38cc71907fd) (w 0x128a501c66907a6 0x275a24ec49d0c6a 0xf446044a38766 0x10ec29a48c1807e))) (q (q (w 0x17b435a4a05887e 0x1b7c39e86f8940f 0x13f445a4a0980e2 0xde435c4a0b89fe) (w 0x283e05f886c941b 0x1ad2444c8890c19 0x18ec2e14a118bca 0x16c09c4a138c7e)) (q (w 0x285e26f88f8942b 0x12724f4c7e913d1 0x27c43fa4a198206 0x287605f887e9437) (w 0xc6250fc63d0625 0xfc020875f0cce 0x288e31e86b69443 0x2896336810b0625)))) (q (q (q (w 0x289e25484af0ee9 0x4e4216802f00cd 0x24aa017c05513f6 0x1cfc39a492b8982) (w 0x1c6e1ff85df0e36 0x4ec00286d10de5 0x2940b580c10da3 0xcd443f82db0376)) (q (w 0x19dc15a82fb0666 0x21fc23888f89453 0x28b609d83389457 0x28a41ff83670b72) (w 0x1c8c33b84e109c6 0x1cec37986d50e16 0xb6c0de80050d9e 0x21fc05c80c1056a))) (q (q (w 0xb7447c846f0c4a 0x16e633b82b50cae 0x142c22584b50a59 0x6f42d988668d9f) (w 0xadc312868f05b6 0x30405c846f0cee 0x138c27082b705ba 0x1b56338868c837b)) (q (w 0x1622379c6210ab5 0x6f44f847238c72 0x15240e74a298ca2 0x28c605f82dc945f) (w 0x12473c09711cd 0x22cc39440058d9a 0x189c2b646cd87fe 0x78443848b38c66))))) (q (q (q (q (w 0x1af2519c2bb0572 0x246251ac6670d0a 0x1b940384a378d8a 0x28e636287928dcb) (w 0x12524e6c3d31399 0x161a51dc45501e2 0x14c251ec66907a6 0x272c3484a3f8a16)) (q (w 0x290629d857a9397 0xdfc521c6c10751 0x291e2268082948b 0x17c2145c28b13c1) (w 0xeb41ea45f18882 0x145e21f851687ab 0x154228dc43f0a35 0xec443a45518762))) (q (q (w 0x11a61d7846890eb 0x88a4f0c9ff1061 0x10410f42238082 0x8860208220843f) (w 0x43a086c03f0219 0xf402e410f807e 0x1bae21f86ea80bb 0x254a4bbc64712ed)) (q (w 0xe2451a49538882 0x278e22089e293ff 0x1402281c4370a05 0x10e42ef4501886e) (w 0x178621c85e08bbf 0x24fa45dc05b1175 0xb3c48f493f857a 0x25361d6894c923f)))) (q (q (q (w 0x257a4a7c595129d 0x1fa43f2495f897e 0x28d60d88a368fcb 0x25224efc5af13bd) (w 0x12ac51d49498cd2 0x21ee2cb887a946f 0x231a46ec8ef11b9 0x12a44d848c78762)) (q (w 0x1c6e21c871a91df 0x25c2290c6c50a41 0x27dc28e49718d86 0x244e19289128a3b) (w 0x1c2371c6e300e1 0x1b9c03846df8dbe 0xffe39083fe80e3 0x1b7a2a1c7330a85))) (q (q (w 0x1cfc39246df8e7a 0x1639f80048dcf 0x150a390c73f1261 0x1cec38a45438e7e) (w 0x1c639780708e2b 0x1b721ffc72f07fd 0x1c2c37746dd8e16 0x1bde38586f68ddf)) (q (w 0x1c0a37ec70b0df9 0xec400c47038e16 0xeae1d580188763 0x62201c4030031) (w 0xeb400c43af875e 0x10362068018875b 0x62385c8090031 0x205400c47258f46)))))))) (q (q (q (q (q (q (q (w 0x1cce40880188e5f 0x6239dc7890031 0x203400c473d9026 0x1e263dd80188e7f) (w 0x623d1c7f70031 0x1db400c47bb8fa2 0x6640780188edb 0x104a00ac0150825)) (q (w 0x5c209400d801a 0x104e3a78412802f 0xf421e7c435079d 0x10f41ea43d1886a) (w 0xeb602183ac87ab 0x104a385c7510e15 0x10f44a644138ea6 0x1c963a287248e9f))) (q (q (w 0x1cca397c75f0e5d 0x1d0c39d47338eb6 0x1cf63ae873c8e77 0x202a39fc7570e7d) (w 0x1d1c3c447538eaa 0x1e263a687a28eab 0x1db23d1c7490f75 0x1d6400c476d8e82)) (q (w 0x1eee3308a368033 0x1d4a3e8c3ab0919 0x18cc2c747f7802a 0xad417d458b8b16) (w 0x1dfc0f187949013 0x2036323856c9017 0x27229ec53d0c49 0x109c246404d809a)))) (q (q (q (w 0xaec438480f8856 0x191c42648118572 0xb3c1c489029027 0x191c2a38644902b) (w 0x240e34484dc909b 0x24c641c84ad0eed 0x25363b684ad0e7d 0x234398c6d70e61)) (q (w 0x1a440b484c50a02 0x19c44ec839d0736 0x114435f86109363 0x114435f8536946f) (w 0x18a431d84889477 0x21042cd87ac9493 0x198c2f685869497 0x293632e82f88bdb))) (q (q (w 0x293e10181ff138d 0x1cea3fbc0170fed 0x230a528c017002a 0xe6a529c017002a) (w 0x5c1d74a558536 0x127c021846308ca 0x3a449f4a57893a 0x54006878894b3)) (q (w 0x343aa4a5b802e 0x70252ec017002a 0x294a0e0c24f0a82 0x7243224a53801a) (w 0x1b8c38a83d08393 0x2986060886694bf 0x1e8a531c28d0441 0x1f5400b800d002a))))) (q (q (q (q (w 0x614054810e94cb 0x2972533c311062a 0xd8c3714a5d8f7e 0x345284a6986c2) (w 0x296e3fd8a5a94a3 0x16223fbc00d0fed 0x156c118853903fa 0xef42cf856494d7)) (q (w 0x29be1b686a094db 0x3400b80150e49 0x29ce1ac86a094e3 0x29c253ac5d90b11) (w 0x10dc34e4a718f4e 0x28240c94a778872 0x59c0b486a094f3 0x19ec0b98a6e94f7))) (q (q (w 0x5ce33d8a7b0236 0xe6a537c7290a01 0x47253ec29906aa 0xee4000804701ee) (w 0x1b7c372870d0dda 0x6341ab839c8003 0x11dc20b84788ddb 0x11c013823694ff)) (q (w 0xb0c29e83b89503 0x274c365885d0e1a 0xebc1d886448a7b 0x2a1602381209507) (w 0x2952543c5410af9 0x3743b64a8986b2 0x7c11a4a8b8196 0x744118401f8462)))) (q (q (q (w 0x1240c78120951b 0x2a46408871c951f 0x251a549c44b0a65 0x111c2994a958caa) (w 0x2a6614e8236952f 0x129c5008a3f144d 0x1fde40c87f6947f 0xc424e8c9d10469)) (q (w 0x199c163831b06fe 0x2a7605283389537 0x15e254fc36705f5 0x19440b94aa18ca6) (w 0x8dc0dc82349547 0x274a553c871154b 0x187433e867f14fe 0x21f443086b88cff))) (q (q (w 0x107402f4aa98a16 0x74c127826704ca 0x10760c786e284cb 0x293e17c8a4f05f5) (w 0x2aae0e981ff0461 0x21c44c5c0471315 0x118c3224aad9556 0x2ac61ac839c955f)) (q (w 0x22d2559c4b50a61 0x15144d54ab59046 0x2ade54083b89357 0x2a9255cc2cd0f45) (w 0x37400c4abb8232 0x22d255ec7930196 0x11c527836706ca 0x5ac19a43658092)))))) (q (q (q (q (q (w 0xd9407b817102d7 0x236c311861708b2 0x1bbc38683b908f2 0x11c25789d30d96) (w 0xd9638f84e481ef 0x1bbe32883590d3d 0x1c7e42086bf1091 0xccc23c83570001)) (q (w 0x186430b86550cae 0x20aa000c4af151e 0x10e440f86ef0d7e 0x293e0c7839e8c2f) (w 0x185c45a8a8f8542 0x106c27085cb0dda 0x19dc53e868f0d22 0x236c076853c8c2f))) (q (q (w 0x1a84023850108aa 0x64c1b5811b0242 0x12bc5518651116a 0x1c8439489d30dfa) (w 0x140622b847481db 0x217429ec2c51539 0x2a9411b826103ba 0x124090811d011a)) (q (w 0x3b64e984af01da 0xce4199816d0275 0x21741618625037e 0x3b405b80bd08de) (w 0x19442e589d30dee 0x138440086bf100e 0x1fe434786910836 0x1a7a076c6770c2e)))) (q (q (q (w 0xd1451c41bf86d2 0x172c34740ed81da 0x276251cc67711b7 0x20dc3288a9d86b2) (w 0x274c26288310d7e 0x1a4436b841b1472 0x29f43768a8f0d1e 0x28e640b86770ffa)) (q (w 0x28e4551c3450f1d 0x16c445a40ed81da 0x1bb454786ef1473 0x1afc3dc87cb14fa) (w 0x106c27087c50d8a 0x287434786910f7a 0x7540024abf8cee 0xb6c37080b50176))) (q (q (w 0x29f43768a8f10fe 0x26143e04ac1856e 0x3b60768abf1587 0x16c453d82a11169) (w 0xd64377839d0736 0x1ddc35f877d0ca2 0x1a3c348841b09c2 0x1dac3b7867714fa)) (q (w 0x2afc3628776957f 0x1622076c0ed0ee6 0x2b16335854d0436 0x1afc3f74ac78b46) (w 0x3b44a58ac98fea 0xa641b0839a9597 0x6341b1839c959b 0x1fd4567cacd116a))))) (q (q (q (q (w 0x1f9c27087ef0d7e 0x27c45644ad1951e 0x106c2e58ad09593 0x1fac3f18acb1592) (w 0x1fba564c0ed0ed2 0x3b60768ac90d8a 0x1b244ca870d0771 0x78c31182bb09c6)) (q (w 0x28c44ee81e103aa 0x1edc05f84af05c2 0x2ace2858ab29593 0x28b631184591459) (w 0x2a0419b83990241 0xb14438813b008e 0x28b423c86250586 0x437186e50dea))) (q (q (w 0xb0c19c4001895e 0x2a062f38aa8945b 0x2f4438813b1459 0x171c37a8001016e) (w 0x1b8c37285b30b6a 0x1bbc4154001916a 0x16a42b346ef8872 0x151455088268deb)) (q (w 0x28b621c84350a72 0xb9c11881fd0621 0x199c51686f503a2 0x22d441587d3058e) (w 0x2ad41a883530c92 0x1bb414d8a8914aa 0x46a37aca8f14fa 0x3de257812101ee)))) (q (q (q (w 0x2dc05e826510e1 0x1b5c0c9829501ee 0x274c37e86dd0e3a 0x93c162885c8243) (w 0x47419b8335008e 0x3dc0b2816702c6 0xcca14ac9d3095e 0xb0c127833902da)) (q (w 0xa5405b80bd10e2 0x29408e416d8e3a 0x217416280b70672 0x2a9411b826103ba) (w 0x5b40908049053a 0x172c37a87f913a6 0x19dc27084e30b9e 0x93e42d85c5095e))) (q (q (w 0xa562f286810d65 0x93e33b824f0d21 0xcde15e80ef153d 0x1c6a37ac2bd1311) (w 0x59408e46fd84e6 0x3dc38c80470326 0x1c6625787210df6 0x59c0b1c1630669)) (q (w 0x1bec23c81930c46 0x12bc39080f70e32 0x9ec13982308327 0x1c662e7885a84f7) (w 0x9840ee853d10e1 0x1245528237023a 0x1c7407b8193011a 0xd143c540f7895e))))))) (q (q (q (q (q (q (w 0x138c2e580f70327 0x216c1cb867709c2 0x1c441dc453d8e32 0x19dc29e86909313) (w 0x4860b681208a7b 0x484024829d154d 0x172c0c9816d8e3a 0xe5c33b84e109c6)) (q (w 0x14f434880bd016e 0x19dc127885b0e32 0x3740658752849f 0x28b613082368a7b) (w 0xb140538339022e 0x45e1328004814f 0x29c19c81191459 0x132c4c58117058a))) (q (q (w 0xa6c45a839f098e 0x1a4420d86e10b96 0x1b7c36d86770d1e 0x1bb440b8a8f14fa) (w 0x93c551824f0ffa 0xd5c0b1839c814f 0x2aa40858904822f 0xc640748a950eea)) (q (w 0x1dc43a082c70cce 0x58c1a9876682c7 0x8d43be850303fa 0xe6c044835106b2) (w 0x22d404282a1073e 0x1c84394877714fa 0xd5c52a41638ede 0x138434785cb02c6)))) (q (q (q (w 0x1dac33b869109c6 0x194453941638ee6 0x28fc298877d09f6 0x1dac3bb8163094e) (w 0x29c49d87730cee 0x1bb400040a781da 0x13842718a8f14fa 0x1a4434787bd0f72)) (q (w 0x1ff2000c677143a 0x440b87c11582 0x2dc05e816c8003 0x1a3c2e785cb01ee) (w 0x19dc34884e309c2 0x41cb8a1d0f7a 0x60538ac3014e 0x1d9c3ba8a810ef5))) (q (q (w 0x16e432a86530efa 0x23e40de87771452 0x1dcc3b787710eca 0x3b405380010e82) (w 0x29e27d89d88003 0x11e2076ca8f159d 0x74c55b885d08b2 0x9e411a82310232)) (q (w 0x274c0c6870d116a 0xe7c1cd898b0d96 0x138c14d85cb0b9e 0x1f9c348868f09c2) (w 0x1fac25787e3151e 0x9a207bc0010ed2 0x63402f88b504ea 0xa6c1cf839b1316))))) (q (q (q (q (w 0xa6c55d839e82c7 0x1b2c36d816282db 0x2a3c3f3869509c6 0x274c0b6885c82c7) (w 0x11dc20c8025016e 0x19d40b1868b13ea 0x1f8c07b861d0ce6 0x1da43f584af0fce)) (q (w 0xd143c240f78002 0x2b2400080f702c7 0x600087eb0ed2 0x292c22585e70c0d) (w 0x27ba07bc593108e 0x5b641c884307a6 0x6f635f86171001 0x22d2127c6171005))) (q (q (w 0xa041584265903e 0x1624303860908a2 0x2002162c5450bce 0x172c13243dd87ba) (w 0xb1633182c484cb 0x209c2dcc5cb1169 0x29f43768265058a 0x164c07b83dd151e)) (q (w 0x9962e285990b36 0x29f437686ef0b71 0x1a721eec677151e 0x57c30345b98bb2) (w 0x20042258a930ca2 0x164c13283dd100e 0x1df20afc5c50cee 0xd4435c468b9512)))) (q (q (q (w 0x11542498a5509f6 0xf3448483d30eea 0x1a2c51f85e713aa 0xf5c303468b957e) (w 0x174c28387f68db7 0x1afc1628a930baa 0xb145448836858b 0x3dc1ee42c58ffa)) (q (w 0x1a442e2841b09c2 0x19dc401824f0d1e 0x99207bc59b0b32 0x1a3c348841b09c2) (w 0x520dec677037a 0x178c01683ab077a 0x161c1f9896d07da 0x12d44c083d30436))) (q (q (w 0x20b441f85450896 0x19540d189a30ebe 0x1f3a127c64f0ca2 0xd441b480ad061e) (w 0x8bc34f816103fa 0x12414e871b00ca 0x7bc1d58069010a 0xb9c17282eb03ee)) (q (w 0x15944d7812103a2 0x106c2e584e11356 0x1a3c34885450b8a 0x1fe43a68805100e) (w 0x19dc363824f0c2e 0x13840af41218c92 0x48434786910836 0x19dc07b81bd0696)))))) (q (q (q (q (q (w 0x42c9859b0b32 0x1a742ec860681ef 0x13ec12787990b8a 0x112c54989710d1e) (w 0x1d0c3c687970d8a 0x3dc1a287930f2a 0x42cc859b0b26 0x1a2c3b540f78cee)) (q (w 0x1dec2a2893b0243 0x166c2c980f70ef2 0x20c207bc0010b32 0x20cc41a8aa3058a) (w 0x16642cd859301ee 0x18b42b240f78002 0x6f650e87c682bf 0x1f2a127c24f1089))) (q (q (w 0x25c42ec84fb0d3a 0x112c36286070a66 0x1efc3e487c50b8a 0x99650e868f0e8e) (w 0x10fc41e875712e1 0x1b042258a931566 0x1954127859302da 0xd2413285930ca2)) (q (w 0x16642cd8593037a 0x28a43be416d8cee 0x1de42a28120837b 0x164c2cc877b0b36) (w 0x48428f81bc8243 0x5b43b787650eee 0x3de00080f71586 0x48623382cd0c89)))) (q (q (q (w 0x7bc52989e7075a 0x15ac2ea85d303ee 0x1fb44eb83b30aca 0x1fa433189d507a6) (w 0x5b650d86490a8a 0x141c2ea85d314a5 0x1afc2f38a930c0e 0x3b20dec44b0fd2)) (q (w 0x3b6338868f0b96 0x1fd407683450fc5 0x138c3c287ef037a 0x2b243f3816d09c2) (w 0x1fac3b487f10fe6 0x164c2cd859901ee 0x16dc31240018002 0x424232890081db))) (q (q (w 0x5b6270869081ef 0x16d409d86f713a5 0x2940dec333066a 0xa3c10f4265866a) (w 0xb962e78878858b 0x19c41af865d0d41 0x18ac31f848a87bb 0xe243338a108a3f)) (q (w 0x15aa2dac6870d7e 0x16de32383c10a3e 0x1230bc0f105fd 0xeaa15fc2bf0582) (w 0xc52345c2d105a6 0x25a2363c2c7063e 0x2ac1888313043a 0x187c34f46df8646))))) (q (q (q (q (w 0x139c28385308ddf 0x1d0e2878a468def 0x122243cc5310a6e 0x18bc482c4ef01aa) (w 0xfd2484c4bd0c86 0x5e408649698896 0x81437483ce92e3 0x2672102c57b0af2)) (q (w 0xd7c17d46e983fa 0xab44b2498b856a 0xa1c0e5825892cb 0x1438983ce93cf) (w 0xa3414786b49437 0x28b633b87cc9453 0x163251fc6430911 0x10942b44a478a8a))) (q (q (w 0xb2c18e88b094e7 0xee442e87109163 0x181c14285f08e23 0xf0c4b042858c22) (w 0x2a06074849c92c3 0x124a54fc45d0909 0x61c5124aa188aa 0x127425085190c86)) (q (w 0x2a961ed81308a33 0x2682511ca230625 0x30a553c63f0c66 0x137c3484aa9804a) (w 0xb401c8248956f 0xa401a82489577 0xb8451982dc957f 0x2b061d9848c9467)))) (q (q (q (w 0x2b0e1b083631169 0x121c470c1d111c1 0x157a564c3c112ee 0x5f45114acb83c6) (w 0x1bcc16d4a2382f2 0x204405a82dc8de7 0x2b3e37086e3000a 0xb8416d80bb1021)) (q (w 0x2cc26f848895a3 0x2b5630d855895a7 0x227a56bc6350915 0x1256cc35f0cba) (w 0x47456dc0b7017a 0x2b7e07088ac95bb 0x230a570c623092d 0x1a42571c2cb059a))) (q (q (w 0x472569c2dd15a6 0x1ca42814227844e 0x236e33988da95cb 0x1ae20b1c1630fc5) (w 0x13723a1c60d0e86 0x81c2bf41418282 0x130425d800095cf 0x1acc0c386b495d3)) (q (w 0x24da575c5e70cc6 0x1afc35949378c8e 0x2b543474aed8a16 0x27be2ce89ee95ab) (w 0x2552577c18b0235 0x28f24aac88b15d6 0x2bc62a28981058a 0x1fb20cbc1970105))))))))) (q (q (q (q (q (q (q (q (w 0x152c2c44af39302 0xc9c1224af58bc6 0x152c51e4af78556 0x69c0cb4af98bc6) (w 0xb6c310855c832f 0x2bee3108880834f 0x2bf6139826f0af5 0x4e409a817912c9)) (q (w 0x2bfe19282150496 0x2c0609c81790269 0x2c0e19280ff026d 0x241a582c35f13b1) (w 0xe0435a4907864a 0x1c341db4b078bde 0x179447946c98d92 0x1b7e33586de8e1b))) (q (q (w 0xb6c584c61f0d1d 0x2c1a585c1e70b9e 0x3ec4694b078cc6 0x20c07f831691a7) (w 0xcb415482a30156 0x173c0f386f2862f 0x19cc2e3868e961b 0x89e11382fc8b8f)) (q (w 0x392464c4bb1191 0x432587c015001a 0x1994252849b096e 0xebc1d6873f0a16) (w 0x2c462098015002e 0x1292217c42f1359 0x10fc22086650d76 0x199455746bb887a)))) (q (q (q (w 0xf4c2c749ad8d06 0x8822c7c6690b4e 0xc3a557c21f0cd6 0x1e34528430f91d6) (w 0x7b41d6858c8f1b 0x2692475c54503ea 0x24c12449a585a6 0xb441d64a51848a)) (q (w 0x2c5601683ca9627 0x2c5e0998029026d 0x2c66168821b0629 0x2c6e28386830d6d) (w 0x43a58ec4bf090d 0x164126417f82fe 0x2c8602d824c963f 0x1aca591c5bd0be1))) (q (q (w 0x1ad2592c441087e 0x2ca61c08b278bd6 0xc441d48211032d 0x104125419786fe) (w 0x33c1d54b2b807a 0xfc2596c489090a 0x109c1e54b2f87a6 0x7ac0f8872e9663)) (q (w 0x2cd621386109667 0x14c59bc1f50499 0xd842ee869e9673 0x16405546598cb2) (w 0x2cae59583110496 0x1232056c0ad02fd 0x5fe4ba80df0c7e 0x92a4c6c2d11319))))) (q (q (q (q (w 0xbb259dc2450056 0xe3c1884b3d83a2 0x2b440a4b3f8422 0xb3406582ec9683) (w 0xfc02083149687 0x13cc275800c968b 0x25d41e4817f0a8e 0x7ac0f883ae82ff)) (q (w 0x2d1c32182ec968f 0x13a426e4b4988c2 0x1a141c486b49697 0xc540c28310969b) (w 0x94612885ba830b 0xec22ddc6430935 0x121424480370152 0x8441c28310969f))) (q (q (w 0x28940414b51859e 0x291a5a9c6410156 0x3343aa4a478b42 0x169c5954b5581be) (w 0x2cae3208633042a 0x23524bdc5ad12f5 0x235610a85a71656 0x163415482a316a5)) (q (w 0x19ac10a83d311aa 0x189c2b348d58b4e 0x189c4824b2b8c66 0x5439749058c6a) (w 0x5a5a9c82d002e 0x1a3a5abc4e709da 0x25402e4b598c3a 0x35c0f882ec96b7)))) (q (q (q (w 0x934140822296bb 0x72e0e5822096bf 0x2d4a5b0c4c112d1 0xf525a9c82d001a) (w 0x10c3a743d58086 0x2b8e1648ae28e9f 0x17b2529c7e914a5 0x34c54545ed8a96)) (q (w 0x14f6070853c9517 0x269257cc5a315f1 0x12f448249a58cda 0x2a562548a94920b) (w 0x29b24d7c5d5135d 0x19b44d04a6d8a8a 0x2bb63328aec9343 0x2ca259fc667167d))) (q (q (w 0x16b459c4b298d82 0x70616181c09673 0x2bc20b6c67502d9 0x198c4ad42c38b3e) (w 0x288e1c88a2292b7 0x23aa0bfc64702fd 0x12e44a848eb8b42 0x123e5a2848e92a3)) (q (w 0x22c2578c78b1169 0x192c59648b18026 0x2d3e31f8b4e965b 0x1a7246ac32111a9) (w 0x281443c465b8cb6 0x281621b8a0a90f3 0x213a30bc6610c2d 0x1afc3a1484f8cc2)))))) (q (q (q (q (q (w 0x282e2d28afe8e87 0x162a0cbc667032d 0x294a57fc0410086 0x2d8e34286810d06) (w 0x2542511c6671445 0x4445849518cda 0x18ae3158b4e9163 0x4ba0cbc321032d)) (q (w 0x2d961968b4f80aa 0x24dc1e084bf0a3d 0x57e31f815e8a3f 0x29d20a3c1471205) (w 0x19744c54a7583fa 0x197c10382fc9317 0x13ec4ff4b67856a 0x2826504819096d3))) (q (q (w 0x15344798b07043d 0x198c2c585870c72 0x7840ea8870843f 0x73c144839496d7) (w 0xb92144c1850622 0xd7c3ee4b6d8b2e 0x137c36a4b6f9092 0x2dce2e9856696e3)) (q (w 0x28425bac5d31019 0x18e435b4a118d02 0x2de6038873896ef 0x2dee350827d0d39) (w 0x1c7255cc2cb1571 0x252a5bec8710ba2 0x9843474b7f8b8a 0xadc19c82db1703)))) (q (q (q (w 0x12342d4815e8673 0x108c3044b838c8e 0x1a1459444238c1e 0x2e1e31e8b28970b) (w 0x29325c4c41f090d 0xad44df4a4d86d2 0x188430a82f89717 0x2e36049805c8c2b)) (q (w 0x2e3e3d4859b1065 0xbda5c8c0310ff9 0x1f2217bc2ff0c32 0x1e6a17fc84703c6) (w 0x20a5c9c7c70b36 0x29325cac18516a2 0x3ac17e4a4d857a 0x11045064b978582))) (q (q (w 0xaac4fb4a0d887e 0x1afc4104b998b56 0x2e761a8839a9737 0x2e6e4a58b9b1059) (w 0x2c925cfc1e7129d 0x1ae44164b258cce 0x11041cd894b06a2 0x1fec1498ba1887e)) (q (w 0x16ac2e28b9913ee 0x2e642e28b9a9733 0x16ac0f98af69733 0x10045cc85d69747) (w 0xa7c45a4b998816 0x2e665cc87a6974b 0x20b25d3c0a105f9 0x19dc3388a5313fe))))) (q (q (q (q (w 0x102c21f84010882 0xa6c45549ff8812 0x1f5415e88649753 0x283435c87e906fe) (w 0x252c41689ef0d82 0x89421e843f0882 0xac45cd89f69757 0x171404080791756)) (q (w 0x293203ccb99044a 0x1e42eb4081840e 0x1fa203cc40b0802 0x1f545068865057a) (w 0x102c20085d690cb 0x18e4185859093ef 0x207435c8b250d76 0x195441688290faa))) (q (q (w 0x193c32886530cae 0x10f621e843f0882 0x219235dc29b1741 0x252c347882d13fe) (w 0x27dc2ce86bb0ff6 0x2e6411280790c02 0xd143c640798b8a 0x1806204840b0802)) (q (w 0x1efc1a089850fd1 0x102c20086010f1a 0x76c17046018812 0x180630087fa8d77) (w 0xbe23f4c5cf129d 0x16bc3d3481d857a 0x81c17b46018c02 0x12341f384889053)))) (q (q (q (w 0x294c1a1878c90cb 0x28361a88a5493ef 0x1ae4592c2931739 0x10fc22086bf0c1a) (w 0x27da5ccc0790876 0x102c200839b06b2 0x16a441244018812 0x20b414d84008813)) (q (w 0x20b2200c8211732 0x102e328843d0d7e 0x1e9c2d588fd1049 0x100630089ff0802) (w 0x131453d808d1169 0xe742d882730836 0x1a8434f894b13e2 0x20b4338835f1156))) (q (q (w 0x10043ea84331732 0x100630088210816 0x10043df8b0b0811 0x1026336899e8803) (w 0xc52205c61b0af5 0xc7c176443d81f6 0x62c2974601858e 0x10fc4f8839f09be)) (q (w 0x1fec149843f8876 0x1b1435f84c1105a 0x1004303860b1042 0x1e9e220843b00f2) (w 0x22d427084bb1031 0x252c46d83610ba2 0xe7c0c7818d0736 0x1fec416843f13e2))))))) (q (q (q (q (q (q (w 0xa4c21986c50d7e 0x1e420086070c16 0x1e9c3b884410876 0x131434840799042) (w 0x7dc23083ae8803 0x3cc002443383de 0x10fe1d9855e8877 0x1c5a0dcc1b910e5)) (q (w 0x1c541e7444190ba 0x19b416789988e2f 0x1e9e1a9839a8ee3 0x121a3dfc2cf0629) (w 0x112c1f647d58782 0x118c0a347fb8b46 0x12cc409481989d2 0x209626a86449043))) (q (q (w 0x20b624280370911 0x2cba439c8eb12fd 0x215a029c053077e 0x1e4041485780f2) (w 0x226603c88988107 0x123a4abc07912ad 0x1e4489448f80f2 0x148603c85209227)) (q (w 0x24b248bc079122d 0x1e4430492d80f2 0x239e03c88e690c3 0x5a055c0790155) (w 0x1e452b401780f2 0x5603c801492ff 0x2592006c0790019 0x1e436f496580f2)))) (q (q (q (w 0x1d0e03c87428dbf 0x14624ccc0791415 0x1e44aa451980f2 0x65e03c819692ab) (w 0x2c420bfc07902fd 0x1e4587499f80f2 0xc5e03c831693ef 0x149a4ffc07916ad)) (q (w 0x1e446a452780f2 0x1e603c8b9491ab 0x13bc505c45d1041 0x184c30c8ad294af) (w 0x2c3e2f3858895a7 0x27ca588c041061d 0xfc58849f3817e 0x21e642b88789623))) (q (q (w 0x1454597c5eb0105 0x145643086b70d6a 0x128601f80430941 0x20da5abc6511089) (w 0x191c4e04b959462 0x11742588ad305b6 0x2d5c32a883f0c32 0x18643d98b950ca2)) (q (w 0x220441d49c18ca2 0x151443189369733 0x121a2cfc6130b3e 0x277206fc3c301be) (w 0x208424584df0166 0x167c41e845d0966 0x191c32a86530782 0x1a1416786448b3f))))) (q (q (q (q (w 0x2e6e2e289aa9043 0x21024eac5a313a9 0x1eb42cf86191102 0x167c51888308b3f) (w 0x168c303459f8c32 0xac5c64b9d8bce 0x3925c6c9771116 0x122c46b80290152)) (q (w 0xf5422e850b14ae 0x16a41fa83ed171a 0x12ec32383c10896 0xb6430c8b99105e) (w 0x14b2072c6550d7e 0x39428584b5156e 0x39630986bf0896 0x2b4e576862915a5))) (q (q (w 0x167c4e0811101c9 0x13b429640e593e6 0xb3c49044498892 0x21842248a709243) (w 0x2bb435c86810d06 0x12c425086bf0bce 0x194c3d8864f08ba 0x1eac28586570f3a)) (q (w 0x167c4e0865501ca 0x167e2f38aec8893 0x3942248a310f51 0x168c10f40e58c32) (w 0x87e36083d30bce 0x1cf2224c5490c89 0x270600a8017001a 0x23ce36085e711e5)))) (q (q (q (w 0x27ce00a80170755 0x2e361e483c70826 0x22025ccc00d03f1 0x5c00c48818c32) (w 0x1cfa5d0c015001a 0x2eae0068015002e 0x13725d6c4b50a69 0x27dc2454baf88c6)) (q (w 0x2e265c4853693ef 0x3400a83ad1139 0x27fe27684b113fe 0x15aa589c2d31625) (w 0x8440414bb1971a 0x1a042f286bc9767 0x8545898a46976b 0xe241678318976f))) (q (q (w 0x25d45db86449773 0x12324bac5a10a8a 0x21325ddc48907b2 0x2cec5894bbd8d02) (w 0x2cee32082150b1a 0x2efe32986551079 0x8542c7c5e70b1d 0x39442188390fb6)) (q (w 0x195c32a865316ae 0x2f061c4892896af 0x15345a984ed0c55 0x25242c6896d0a96) (w 0x12c43af85a707a6 0x39410a8b570c9e 0x2e543288655107e 0x20a315c6510c32)))))) (q (q (q (q (q (w 0x112c575885f1286 0x1c8e3918aec9293 0x162431c86bf1291 0x179c2d3864f15fe) (w 0x25b62f3858a9293 0x2d5a4ffc4e713fd 0x18ac07282151292 0x16443a785888c57)) (q (w 0x1c8e2d287228b23 0x227422e858515a5 0x228c285864f0962 0x1c8e2f387228b0b) (w 0x39432788a30b0a 0x161631589a316ae 0x161432b8a310fad 0x20d22c2c6190c56))) (q (q (w 0x139c28e462b9462 0x16bc22589650a5a 0x128424f810b0d7e 0x39432784b108ba) (w 0x2d5c0d18bbf0a16 0x161432986570fbe 0x18642c286530c56 0x16162d886fc81cb)) (q (w 0x2cec55f88e7025d 0xc9410a830f062a 0x145c35e462b809e 0x1d3e0d081388dfb) (w 0x1d3a44ec0570105 0x3fc041474f80ae 0x21841888313043a 0x8344874949968a)))) (q (q (q (w 0x2d144308912921f 0x20c4308a24957f 0x2b4e10d858c944b 0x182257fc6831719) (w 0x14d204dc6070136 0x18ec28a844b035e 0x40c25b850b093e 0x17be2f785908a2b)) (q (w 0xc9455f80830c82 0x259442a4b57842a 0x267e006899e90ab 0x1cca5cac1010725) (w 0x2f0e0068015002e 0x20a5e2c0a30185 0x14443594bc78342 0x23c0b04bc98d06))) (q (q (w 0x6b40cd80829797 0x85418b824a8337 0x281e3408a06862f 0xc3a5e6c0ff1215) (w 0xc525e7c325042a 0x2f4e28c8bd19626 0x1cba523cbd1148d 0x26964d2831505a2)) (q (w 0xc9410a862b148d 0x19442ce824e948f 0x22064408848849f 0x2f462d2862b17a5) (w 0x93e328824f1101 0x8542d2862b1349 0x18ae081875f064a 0x193c315824f0f65))))) (q (q (q (q (w 0x20fc072877d1346 0x223a127c6510caa 0x18ec2cf46198c32 0x1a0c00b462b91ae) (w 0x264c48348818d02 0x2eda46bc05b0b4e 0x25aa4bdc21512f6 0xfcc20f8a650a22)) (q (w 0x16c2d389cd0bda 0x2152288c4b907a6 0x2c4407f8b5700aa 0xc94127864f179e) (w 0x19543ba86190f56 0x235c3f6496b81ca 0x1dd4127896b0712 0x195430c87ab01ca))) (q (q (w 0x25ae30c87ac91af 0x85446b858f049d 0x50c058458f92d6 0x1d9c288879c8287) (w 0x394327858f1146 0x144630c824f0cae 0x40c28584b70c55 0x195407287630f56)) (q (w 0x163e2888619049e 0x163c46b82150e45 0x163e327824f0a22 0x18ec14689730105) (w 0x167c391885f0d72 0x142c2f385a50d7e 0x1d9c3ce8749096e 0x1864288858f1146)))) (q (q (q (w 0x195c072864f049e 0x10c35f8514849f 0x1f7c081850b093a 0x1dec5df84b70cae) (w 0x210c0d1864f01ca 0x2b4a072c24f0ca6 0x7ac14441a38a9a 0xc7410a82c70a9a)) (q (w 0x5ae0b58264849f 0x9960e8829b046d 0x4b609681a1091d 0xa2616780fb1269) (w 0x144606280d10ea5 0x14565bd871b0d39 0x163e0c2812b10a9 0x14422cfc66b1631))) (q (q (w 0x2bec2ad451181aa 0x18ae21a8a5e8c33 0xb8415c82bb14c1 0x13840ed888f11b6) (w 0x1c8e4f884e30e37 0x1f143d688d7903e 0x12fc4184935908a 0xacc4ce4935926a)) (q (w 0x74414982db0736 0x16c2d389070496 0x25ae19282150cd6 0x24d24b9c0231789) (w 0x6144b2493592d6 0x3443aa496b968a 0x200449a87c49327 0xd0c54487ee926b)))))))) (q (q (q (q (q (q (q (w 0x24d442287ad133b 0x12324d2c7931002 0xa442c849cd8072 0x8542c786c68b23) (w 0xb1c18f8b45134a 0x22722c7c66b126a 0xa7c1cf489d807a 0x26960448a08926b)) (q (w 0x2b341b18a5f846e 0xa6c52a81db137a 0x166440f811114c3 0x1f143d6884315a7) (w 0xa845044b19908a 0x2c62150c39b073a 0x72a58cc8010b1e 0xd0c3bf41cb850e))) (q (q (w 0x1e4a5abc79f050f 0x1eb458c8bb7933a 0x298e53186c69633 0x1e1a58ccb191001) (w 0x2c644224bc58686 0xe54141824a9633 0x2c445d9830e979f 0xe1c4ef80829767)) (q (w 0x2f1a5e9c20d11d2 0x6840974bc7832a 0xebc3e84bd580aa 0x13c20789e68fa3) (w 0x4fc318812f067a 0xc3c5d98313032a 0xc945ea88e91622 0xe1c0414bd7859e)))) (q (q (q (w 0x2f5448f828917ae 0x20a5ebc32501aa 0x2f540978bd9832a 0xc3a5edc04f01a2) (w 0x23fc4234bdd83fa 0x2ecc1868bce97bf 0x2f540978195025a 0x4b6163832501a6)) (q (w 0x1cfa186c3430f21 0xbb25e7c1eb03e2 0x4b25f0c1f30c92 0x4b602d83430b5e) (w 0x25ca5f1c0c50031 0xcd443f83330376 0x19ec1ac82b710de 0x1d640888bd70fde))) (q (q (w 0x1bfc104497388d6 0xe1c4744209800a 0x1e4c5ea8bd88dff 0x62c55887ef123e) (w 0x1d64192805b025e 0x247c3ac8bd29563 0x3445f14bd3864a 0x2f4c5ecc79317af)) (q (w 0x2ac4059887f0fde 0x210429d8afc9563 0xa4c0468b391412 0x2f8e40f839d0736) (w 0x8225f2c9651671 0x18942bd82b90576 0x1a645f288410a76 0x6c5f183610d36))))) (q (q (q (q (w 0x210200dc759044a 0x90a104c1ed161a 0x834104857b92ca 0xbbc088801b0032) (w 0x6e4008759064a 0x21044878be50031 0x6c3ac85930b2a 0x115454a84ff064a)) (q (w 0x4ac41c84bf1062 0x3a408180fb01fe 0x210c58c87c51562 0x2102104c8010b1e) (w 0x1a660f9858f91fe 0x2ac60f581f10031 0x2c64104812d0f25 0x16bc4b2824c825b))) (q (q (w 0x3ec07f812b1562 0xc943ac8209025a 0x259448a412b9632 0x1cd42f0412d8b5e) (w 0x4ae09588448413 0x2c663218b131341 0x26f411b818b0e6d 0x1b2239bc29b03b6)) (q (w 0x16a428f46c98832 0x4cc048848e8a3f 0x19b40818be3826a 0x4d40288b1297cf) (w 0x19b4081851917ce 0xf042d483ec9627 0x2db629d8b6c97d3 0x2c4c18f87370f89)))) (q (q (q (w 0x1cde3d685990206 0x1f145f5c3430f25 0xa825f6c7ad15a6 0x19ec32c86a109fe) (w 0x1fbc088881f06b2 0x1eb439b883917da 0x2fb606987928e6f 0x1cdc3d68ad30f8a)) (q (w 0x157239bc12b1002 0xd0c3c7455d95f6 0x2bee06b83ac95a7 0x2b245254bef818e) (w 0x4444f884df14c2 0x235c41887ad103e 0x1cdc421812b0f8a 0x1fba39bc8010f5a))) (q (q (w 0x2edc39b48d78686 0x146239bc7ad1002 0x113c1f945198206 0x2b2629d82e494c3) (w 0x4d25dbc77f0f2e 0xe525f8c0fb018a 0x1ec03e8b110f7e 0x2f925f9c03f0082)) (q (w 0x243c47880d11602 0xc9402d8bf10b5a 0x23d406883ac97cb 0xc940818b130a32) (w 0x4dc04c848e97eb 0xf14478868b01f6 0x16b448783f307e2 0x23c25fbc05b064a)))))) (q (q (q (q (q (w 0x16bc5304915922a 0xf042d683f097f3 0x257c48a4bfb80b6 0x245602d85af12ca) (w 0xc9458980c517e9 0xc940818bd092bf 0x16425e8c2150cd6 0x23ac48345918a9a)) (q (w 0x2fd610a866b0b42 0x257a5fec0ff10a9 0x2f4c3f7495f8cda 0x4d40598bd710fe) (w 0xc944a380e900b6 0x20c1c287ee928f 0x6840ca887f11d2 0x4d409b80b317ae))) (q (q (w 0x6a0cac759064a 0x65407f832517e2 0x210200dc59500b6 0x251c27f801b17ca) (w 0x1e4c4af883908aa 0x210c3ac87370256 0x3ec07f89148037 0xc944af897307aa)) (q (w 0x6c41887930eb2 0x6e40087370256 0x6864f0895f0f25 0x16c5f88b011229) (w 0xc944af80d507aa 0x6c0d087930eb2 0x6e3e287370256 0x167c18a82d30031)))) (q (q (q (w 0x16444c641a18cd6 0x3ec07f80190106 0xc9402780550342 0x68610a866b0eb2) (w 0x1d641928bfd0329 0x1d645e881a10f26 0x1cdc09587c50036 0x3fc2478b028037)) (q (w 0x6561928965055a 0x68606380fb0269 0x2c4c28c88f515f5 0x9321c2c3250206) (w 0x16bc0ca88dd03e2 0xf545fb82c7064a 0x6c0d08bf3070a 0x6560958737064a))) (q (q (w 0x243c1e280410755 0xfc446e83251176 0x2d742d783250342 0x654313866d07aa) (w 0x1cdc192801b058e 0xeac24541958256 0x2d7401f81eb168e 0x36c325813505da)) (q (w 0x2fcc0c28854870b 0xe140ca866b042a 0x1cdc192812b0342 0x1cdc02d801b058e) (w 0x16c0d083848037 0xb72095c2c7064a 0x211205cc2bb0172 0xa4c1cf401b8036))))) (q (q (q (q (w 0xae415d8aa8832b 0x50a1c2c2db05c2 0xd643e6414388ca 0x7bc392451986be) (w 0x70c162459183ee 0x157a162c58d0b0e 0x11041e8459f8836 0x50e07e81428883)) (q (w 0x50a39bc3430f69 0x2e34246414385ae 0x50e062814285af 0x1cf22ddc6370b75) (w 0x290246ec1ef03ee 0xf345404915840e 0x81c2cc857f112a 0x20440eb82da928f))) (q (q (w 0x10e421b86a292bf 0x1d3c58080828d47 0x79c4e4497381a6 0x29063258b4893c3) (w 0x2a0616680c705d9 0x29ec5044aa98032 0x22ac1ce808d04e6 0xd7c40f81110d3e)) (q (w 0x200400d87db0ce2 0x23413781b88037 0x6e61cd839d113e 0x1cba463c0d9118d) (w 0x122a57dc0c701ae 0x10ce1e089770866 0x1fd4581c3430f31 0x202405081b89627)))) (q (q (q (w 0x1a1c16b40a18046 0x21120dcc63b0d12 0x105c2cf401b8036 0x204446d871c85af) (w 0x138c1708995004e 0xb744e1862309c2 0x207c05f8a010b3f 0x270e418801b0eee)) (q (w 0x115e22b84590275 0x277416e84e11521 0x236c5d24a0191b6 0x15ee0c2857a9523) (w 0x127a346c5cd0d19 0x2a125a4c4650212 0x7bc49940bd817a 0x293453a869e9267))) (q (q (w 0x2a160c786e094eb 0xe7414b818d1521 0x2fac3f74ba58736 0x2a425e9c35917a3) (w 0xe6c3768be5852e 0x1fbc4f884e309c2 0x2f4c40f87930686 0x1ddc23589c30f8a)) (q (w 0x270e1cb86970036 0x16424d9c66b1365 0x7c439d459183e6 0x174c4da4bd38efe) (w 0x15244998245039e 0x1d841a18a8b041a 0x23fc3bc81f305da 0x23425f5c2c70b5e))))))) (q (q (q (q (q (q (w 0x2fc61ea88d18b5e 0x23d406b80c7075d 0x40c5f389a117e6 0x2ff616384b70cda) (w 0x2f9c5fe88f517dd 0xb1c25b866d0206 0x130402d88d097df 0x270c5f7cbef07aa)) (q (w 0x264a5fec3970d2e 0x15409c4993818a 0x2aee5af8aba97ff 0x20a5afc20d0489) (w 0x2c7e2d78965163e 0x4f6082813d0161 0x259458f82110489 0x5a41504c018b5e))) (q (q (w 0x282150cacd073a 0x7f41174c0382ca 0x10760c6841c980b 0x196a603c1691411) (w 0x196e40d8439086e 0x51a542c18d1509 0x19b44c14c0989d2 0x1a36271868c9307)) (q (w 0x1e0a150c2a10d41 0x9cc54847378e6e 0x276434f839b09fe 0x27c427084e30ce2) (w 0xe6c13989b09523 0x19c434f8a911363 0x21b460189c89523 0x20a601c98b073a)))) (q (q (q (w 0xb72605c03f0216 0x1541214c0d8576 0x2ae61638ab8981f 0x281a0d1c66b0345) (w 0x199c4904a078cc6 0x2ee63338bb89243 0x24ca5e4c6651791 0x19b45a449338c92)) (q (w 0x264e06989929693 0x202244fc0e5113d 0x6b45b2480981ca 0x20863338820835b) (w 0x22ba4bdc63712f5 0xcac5ae48af8c8e 0x68618f81a096bb 0x25825b2c05917f1))) (q (q (w 0x3341444961897e 0x4f6169813c819b 0x14a144c0e5139d 0x13b45c440538b4e) (w 0x2cee31b8b3a939f 0x2afa4a4c66b1291 0x165c48a4abf864a 0x24560038bda8b2f)) (q (w 0x1e2000c2250001 0x16845234079968a 0x25d63358974948f 0x10ca127c66b049d) (w 0x89457444338c8e 0xc5e190831695d3 0x2afa2bdcb450af5 0x197c2cb4abf8cce))))) (q (q (q (q (w 0x1e616780788b2f 0x25d2523c66b148d 0x19dc19c49758c8e 0xc5e33583168673) (w 0x301a32fc65f128d 0x251e1ce839b011a 0x1a8c3f9867b0d42 0x29ec30f82fa9713)) (q (w 0x2bcc3f84bdb82ca 0x5c5414af38fe6 0x1bbc4df4bf9801a 0xc744d946ef8cba) (w 0x2c431a848e980f 0xd641a187689823 0x19c43b0876f0542 0xd0c3b04c138ca2))) (q (q (w 0x19245f54c158ed2 0x1de25f5cc130ec6 0x2eda5f5cbeb11fe 0x166411285710686) (w 0x305e1a18794976f 0xd641504bb7976e 0x2b2460dc7f11833 0x19442cc8a77176e)) (q (w 0x25644594ac98ce2 0x7f417683110166 0x8dc11a879103a2 0xd8c4d285c50812) (w 0x29544de868f06a2 0x2b3416383430536 0x297c4de48b38c92 0x34c17681d10536)))) (q (q (q (w 0xb1c1b183590f0a 0x29dc45982a1159a 0x2b2433886490ca2 0x2fbc14348b38b32) (w 0xe5c34b89c30ae2 0xa1e5f588b30ca2 0x1e943cf83591521 0x15c434b8bef0ca2)) (q (w 0x22cc1cb86511386 0x2a42143cbeb050e 0x304c3b189b306a2 0x1944163876f0ef6) (w 0x269460283109167 0x26f4566835106c6 0x305a4acc29b14aa 0x29f45c44a5f91fe))) (q (q (w 0x1e1253ec7f306b2 0x2b263388a771832 0x297c47f88231835 0x252a52fc6510ce2) (w 0x19ac4ac81d11736 0xb1c1a1878b0f2e 0x7444ac4acd8c92 0x19ac0698a7705da)) (q (w 0x19245668a7d1592 0x1944163867114be 0x1ba411848b39166 0x35c0fb82ec8dd3) (w 0x19445fe87b092b3 0x34c5f08bde94bf 0x29f616387970f62 0x93c0f58a5100f1)))))) (q (q (q (q (q (w 0x1dfc39d85a5042a 0x19ac06980c701ae 0x266402a8078849f 0x2d5c33584c1042a) (w 0x93c3358bf30662 0x6f2127c3970d2e 0x33c3b641bd8836 0x131445a4ac981c6)) (q (w 0x121c22f8b8c959b 0x2e342424b898912 0x2e6e31d86870d12 0x16a402883c516c1) (w 0x1dc44d98bf096c3 0x2ede260832500b6 0x121a5f5c0390755 0x16da5f7c3c901b2))) (q (q (w 0x16b4463c8f7118e 0x151c5b94bf18782 0x131422d849296e7 0x20b64168b2c97e7) (w 0x28ca570cae1137d 0x28ce5688b6b016a 0x2b8253ac65d14e9 0x217c0414ae181e2)) (q (w 0x2cb63448b8c90bf 0x2dae07180cf0031 0x21325fec5d50ac9 0x172c4e9484d8d0e) (w 0x106c1b24c058ba2 0x252c4f888db1827 0x15a42618b8c982f 0x106c26285849833)))) (q (q (q (w 0x15a22c2c94b13e2 0x1d428d4c1b8baa 0xac01485b6983b 0xfc41f6809500ba) (w 0x14144bf40298782 0xb1c18f84088057 0x25618687ec80bb 0x1572186cc070f3d)) (q (w 0x29bc28a455d83c6 0x2eda537ca770e42 0xa1c4594c1f859e 0x208c39148b3863e) (w 0x1ebc45987c70f5e 0x1f743f882cf176e 0xd4447f87791066 0x1dca391c35f06b2))) (q (q (w 0x1a5c1cb801b1386 0x1c8e39189c38ca2 0x22cc143830d14f9 0xd641a882c7063e) (w 0x3c003876c861b 0x2a463288a9094fb 0x68c54183bf0019 0x190c31d84630ff6)) (q (w 0x2be44a880f707a6 0x16bc30740f78cda 0x254431680f68347 0x51e26f814681ef) (w 0x14021dfc6a31521 0x1c8c1df450189c2 0x1a8e47f8832877f 0xef460d43bf877e))))) (q (q (q (q (w 0xb840f28a008e47 0x252c4f885d108e2 0x1fee4af887088e3 0x1fec00181e504d5) (w 0x22d438e8703010e 0x252c46d839f180a 0x13842718be50172 0xd0c3b2800393e2)) (q (w 0xd8c1b087610ed2 0xb82135c76f06b2 0x1c0e3fd80c103ca 0x9ae3b7826b1521) (w 0xd841b183590005 0x1f4c3b8865a8ed3 0x28061a88c1e92bf 0x1cda548c3430f05))) (q (q (w 0x270c4af87691402 0x19c41af835104d6 0x1f9c3b487b692bf 0x9ac4af87cd061a) (w 0x1bea4afc35f06b2 0xa7c53d81910e42 0x138c1cd839d11b6 0x19c432889f109c2)) (q (w 0x1bee338865114ee 0x29dc3b4495f92be 0x8d23b4c6510ce2 0x1a7428a85770b32) (w 0x269449584fb1542 0x1e0414d89bd034a 0x29dc1b083630f36 0xa1c52f492b8ca2)))) (q (q (q (w 0x93e459831f049e 0x1664081866d13a1 0x26f453787c3134a 0x93c3cd892b0536) (w 0xd841b18351059e 0x27c427184e109be 0x194446d867114ee 0x270c4af87690e6e)) (q (w 0x2a92127c35f04d6 0x18b419e89a102aa 0x72c2b385690c52 0xb3c33681030632) (w 0x174c0158a7082ab 0x15240e181550baa 0x3dc0a183190e4a 0x1eac0d281030cda))) (q (q (w 0x16a426087450efe 0x93a015c2cf16c2 0x194453b428788e2 0x552143c671050e) (w 0x1a3c2a481c30b8a 0x40c33687550632 0x1f0c07b81a50286 0xac45987470f02)) (q (w 0x1304338895f059e 0x270c1df8b610b52 0xd7c39b835104d6 0xae12784a9050e) (w 0xc343f380030f6d 0xd8c1b0802b0a32 0xe37d826b06b2 0x272015c20b039d)))))))))) (q (q (q (q (w 0x107449a40f780b2 0x19c453b414394d2 0x5545f2839e82ab 0x27c427184e10ca2) (w 0x82c0c788b48417 0x27c427084e311b6 0xd841b1865102aa 0x138c1398a388417)) (q (w 0x27c44a5869f09c2 0xe6c04681550ce2 0x1944105839d031a 0x93e35f89288417) (w 0x106436942738d0a 0x1a4434a89f50ce6 0x13ec3dd428782da 0x138c2e68694861b))) (q (q (w 0x11c60b685c7116a 0x2f9228cc271073d 0x10645f245cd89c6 0x5b42e689f50d2a) (w 0x1c122e6c4af06ba 0x1e4a37dc3750e42 0xd0c04a8799049e 0x199c3ec47378662)) (q (w 0x1da635f8aed0d6a 0x1cda459c6851605 0x1bec0b88175152a 0x5b4198835109c6) (w 0xee2495c8b311b6 0x46c38e801d0e1e 0x1bec4fa8171023e 0x24ac34a85d10b9e)))) (q (q (q (w 0x12bc198816d11b6 0x14641cf820b0b9a 0x17362e886948a33 0xd743dd86cd0a05) (w 0x17044f346cd8416 0xa2e14586b48b83 0x9a4133802100bd 0x17e27185cc8043)) (q (w 0x99e1a8820b0e6d 0xecc11081cd0ad9 0x27bc32482e7063a 0x1e544908bb908f2) (w 0x173c0748113079a 0x8454a8aa10b8a 0x274c39486dd0a06 0xd0c3cc87830e42))) (q (w 0x1b34383826d04ea 0x19540b688db00be 0xcc4105826708aa 0x14641cc818f031a) (w 0x8610588b3095e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8117522257818525302825),(1,954832945695694872),(2,216056316706820),(6,128657491853445),(10,128657491853459),(11,128657491853475),(12,123156175143044),(13,1144037463540572278),(15,468400752277372933),(16,56523960171187450417766425),(20,70126147119328881896915096),(21,68310876637340193592213667),(23,36724304899071363174214820200782700689),(24,121501739647029),(37,23575750763100529028571140),(38,62870636635070970534658181),(41,8523368657784583561349),(46,968378385771700377),(47,696397),(56,1824000733125787664),(60,74355837817346209709605008),(64,572013781484757033),(65,95668115996806),(74,117659891580986),(77,1153052362330144913),(80,2393517471524357842078643035291669),(83,122604070289470),(85,869299743725060230),(86,117658147291287),(92,5704687635),(94,3247009785483343634437),(97,3099206139966084235268),(102,7859155249146438557843),(111,990910679572783237),(114,974901),(118,4501537039771236974642),(123,7674638261117061832844),(134,819742003801809042),(135,963857191877664914),(139,549474892626935839),(144,75566940623001157109194899),(146,455615133428830169469295992983),(149,7969952807180618244249),(150,6789163017082942587014),(158,7748456757111532191891),(160,75566055071195379098968221),(161,119688341966159519813058585),(163,8191340772506706616413),(166,46732801245209),(170,8523792463),(174,3691421737),(175,1062977070777917636),(177,102266728611898),(181,2474723869777776980333808287367191),(182,745557),(185,38387748600715076633305108),(191,8560320691625230835845),(194,9076626847213796245663),(201,12953493583),(202,11878801440),(203,5192928266292286278945032295915654),(205,869290396399902854),(208,7969817698090406273160),(209,1153052360450637993),(211,468429891147571236),(214,7121204404911619604625),(220,75869098223371226216620180),(222,20272937948650816109852659321869156370),(223,4686022498755333808183),(224,463903199762612259),(228,75566940622992358264578211),(229,126455314186407),(258,19608344260406572436241153115774238736),(260,1765480330611736622),(261,69824693149721),(271,1148544913002471592),(272,1035923583082487970),(273,1035927981531652258),(275,2393542227302386215730607370190868),(295,1148555359034204350),(296,4501501009324950700091),(303,549474892828336178),(306,743151117483188232),(309,684616968053465112),(313,1148541614467563707),(317,499956736397221924),(322,77380624464303882124443856),(323,1805994034016723022),(324,30240126844950),(325,77380661420849018577445026),(330,1153061708850094302),(336,314473646569767753918884159512),(351,216057726263300),(353,8523427204578195865762),(354,609136625549358428175966994597),(363,468429892825489444),(367,32439150084116),(370,57181383442473),(379,34088551759894),(383,8486529193584326156325),(390,1004350551364132889),(391,855785096552431766),(395,574474000815766656490729963654),(411,531457195313979417),(412,3959857178),(422,9076793500193768792262),(434,3911128627875431432268),(450,378340305407344664),(469,887298196832829572),(470,109412279795844),(471,950348591616016516),(472,1022406185653944452),(479,1026937271796375576),(485,1026937276964839556),(487,21878194247),(488,21878325319),(490,15436792007),(494,69825297129527),(511,1824016129241759820),(512,8188059739),(513,923326993851793540),(516,7932955736791659724953),(517,4538430527368699109414),(518,986377388634980484),(519,1058434982672908420),(521,128657491853447),(526,14610172622886114959385),(529,1153052362061488304),(535,9003042556543501631629),(537,69823915664425223462224006),(541,14499532685342140456964),(542,74355727132375418844422291),(543,887268507200036900),(544,459406196936425476),(548,75566940623002805772632227),(555,1270061829732941851),(564,981902380739747986),(568,3726625151741696655376),(579,990910679573102740),(583,74355727132375418508853392),(590,999917878962077846),(592,1108004270019068039),(593,108308070064213),(615,1076430138118160446),(616,59380608049188),(634,6174449705),(636,123157784993833),(640,50033685340228),(641,1576329145188302878),(648,729669461565677652),(650,314473646569893875051563532364),(651,1008928926708973726),(653,1144036915530088606),(654,77379812740001847326671024),(655,1062975420436258964),(656,9408852909017017884806),(659,869292046204256390),(660,1076465322825826422),(670,815240603533221972),(671,31133492715770148257153028),(673,14499618279578013556770),(680,1053968771944571042),(686,468429891147571241),(692,1062977070777794724),(695,553993337607725124),(701,609122116668419432823647404168),(706,572018182417276977),(709,1071984270166769830),(711,15302656127),(712,1031423831544315944),(715,495452590638030889),(719,3247009805825718034452),(730,1148547112696766647),(731,8560320693277451124884),(732,1076430138118160478),(733,999917878962077875),(736,16040419495),(739,876645),(751,1648378493627318318),(752,1648386740300103726),(758,1148547113166889158),(759,631423777496863933121885970598),(760,1144045712696983726),(768,9002835366218879410324),(778,54429986775078),(779,391847256132993049),(780,3984965149811403989028),(789,459406197741830160),(812,572024229798092847),(813,117656267997263),(815,67103352950386161659338793),(831,123314971896097810057486356),(837,887309743919513732),(838,67076987985997),(844,1008905833676054655),(849,125358553686100),(850,396363501016621076),(860,1153061708313116862),(861,3557105684),(867,9076622342513851834518),(868,4021768548372814381060),(869,1751958535203831884),(871,1153061707440685271),(872,3320567072149536391172),(873,1806001730732277836),(874,8523710556),(875,1842015131635269648),(876,4949492321115697447237826419957798),(877,9445804952208547569861),(879,69822587350213885338714246),(880,1765453937969971216),(881,1783468336479453200),(882,1805986334616305680),(883,3219805),(884,4989928379747691700900711121625124),(885,1004400035360940166),(886,35738087579673),(887,4685968438514153873433),(888,3219739),(889,486445941139087396),(890,531457195314110505),(891,77380661308244186231382176),(894,5172633493308538213648956292317342),(895,56524071293054690513903766),(897,218258762801170),(899,311984466277949306299178270736),(901,89070240825423),(902,9445881521098995540151),(903,3252549),(904,3689691126249023488004),(906,3252551),(907,26642923591),(908,827451),(909,3431477246564357283881),(910,1783483732595425356),(911,141302546022500),(912,1769972933713313868),(913,127558718431396),(914,756693807639068712),(919,1144003375592931454),(920,1580806353247780880),(921,1026909785281298532),(925,89070912028804),(926,1035916984536039526),(927,963859390498111574),(929,631421359829687627806932320390),(935,7969822188495894118545),(937,954852191243370580),(938,810737003167514676),(948,77078245444449883787018294),(950,729666712316706840),(952,7932955738440927092889),(964,864780198695960640),(966,128657491853468),(977,819744202422255670),(979,35738087776304),(989,423386199433338905),(991,9076640358562769715350),(1000,604181237950387018668943917188),(1002,1031445275444158612),(1010,1053966022695403578),(1012,6913040420),(1019,1053962173800874068),(1021,218256615030788),(1028,34088551882774),(1029,1026913084486623269),(1030,8707894651364685938852),(1031,9003078578194030895252),(1032,218256615301124),(1033,1031445275444158674),(1034,1148520721598988442),(1036,8302034752697527656605),(1038,531458844850053158),(1040,9408938480159858057399),(1042,74357940935343790536409266),(1044,463904850170945558),(1046,604181238061297200779406622854),(1062,74357608907455764484284594),(1063,3468384250457521315862),(1064,4058752127206357917737),(1065,6420237143906712600708),(1066,69822255308815611099938950),(1067,1013405584475791494),(1068,125355600289829),(1069,884795),(1070,224852409729028),(1071,633897239760684426970491240582),(1072,1148522920622030982),(1073,1941626),(1074,9003060567644013478036),(1075,32039854985043495507607556),(1076,864796144299327633),(1077,4353827965997123420182),(1078,3691421716),(1079,3959857188),(1080,218255339962372),(1081,609136323243927384943985213586),(1082,1053968771944571045),(1083,77379960349964539975245969),(1084,633902377437140877204492886150),(1085,59380540940329),(1086,9445746397716004733073),(1087,3959857172),(1088,140204578537635),(1089,8560118005452541993105),(1090,11073396786),(1091,463904850171019305),(1092,9445804936811626053724),(1093,1153061707843240112),(1094,6778429490),(1095,3557179433),(1096,1810540),(1097,1941725),(1098,4058752127205888016406),(1099,604186980938614244832480403494),(1100,1013405584475758726),(1101,9003002018649833939091),(1102,95668116070537),(1103,34088551882790),(1104,35667370430758769427669033),(1105,14362787959),(1106,1004372544080232558),(1107,9076870067985375895718),(1108,9076770979996407218326),(1109,69823350890544),(1110,73752777004220180549836948),(1111,8560320693827207323812),(1112,74356833937021490886369432),(1114,32039854985043496313012240),(1115,4686022498754260066359),(1116,9445804950007913652393),(1117,1031423831812915353),(1118,55617339931263982684496008),(1119,128105185050676),(1120,1013416031379726471),(1121,837758600931737658),(1122,7859114700806403817619),(1123,574473397201542199399748411526),(1124,1153045214430666912),(1125,954858789118541908),(1126,9003033546046450606276),(1127,8707908163813305417941),(1128,1013428676703101064),(1129,7859141738347287961736),(1130,8523364142088851890310),(1131,123157450301498),(1132,1062977070509334704),(1133,107),(1134,8486533697737938059366),(1135,9003002020299303198868),(1136,11074183221),(1137,869295345141883030),(1138,1013427027301343380),(1139,105015240040582),(1140,7010591510957722460310),(1141,74357461333478982599090322),(1142,30240126828564),(1143,50583374045204),(1144,70125667260751747770007684),(1145,1148555359436677303),(1146,9076626847213192241302),(1147,1044961022799683748),(1148,753723),(1149,139650930270334),(1150,999525),(1151,1040485),(1152,1040450275608510614),(1153,8191345281055680061594),(1154,1112512817314111641),(1155,70126220757662197494259848),(1156,1013427026160492697),(1157,9408668240540568117398),(1158,9003074085041173471428),(1159,70126146975197199200444552),(1160,8560118008751278309512),(1161,609123930057148854766536884358),(1162,55617007930405251917725829),(1163,1148524020670529670),(1164,1153045214430232729),(1165,9445746396616225038496),(1166,827484),(1167,6899911046515867852950),(1168,1148520721666203798),(1169,68010047053911997807755400),(1170,9445881507353757991062),(1171,9371810715761507786807),(1172,9445881521098324631742),(1174,1148522920890466438),(1175,73752924434039987816964244),(1176,123159664853081),(1177,1062977070777671843),(1178,4362338321),(1179,1062977070778040533),(1180,9002970490152766570589),(1181,106115020029976),(1182,753715),(1183,69822948237334),(1184,88521223381056),(1185,9445881511201578803369),(1186,571991241496346666),(1187,3505232690514038734872),(1188,77077544224957612397109392),(1189,1040492),(1190,7895936130260004798553),(1191,59380540940324),(1192,1040449725516931225),(1193,1076457628526428294),(1194,77380661420840771300737158),(1195,106114751643782),(1196,73752924434039987816833157),(1197,9445881511203122495678),(1198,77078097843478997297979561),(1200,1098995421160874117),(1201,1099007517265797316),(1202,97318121750662),(1203,10805059646),(1204,1044958823105200264),(1205,74355727132375419582750886),(1206,1148545463832068262),(1207,1108014716520554694),(1208,819743653069250706),(1209,534845714237491619038409851014),(1210,75566387153117803982545065),(1211,127008962683044),(1212,73752924596188818204934349),(1213,8523427187535832834217),(1214,9445602264932320223377),(1215,609137229680181815514833797252),(1216,127008962699430),(1217,7932928714643804045465),(1218,3959857193),(1219,9003056068993060470917),(1220,1837523628649390084),(1221,571992890495377430),(1222,9076653869361651851427),(1223,1153051260939010217),(1224,10805059632),(1225,729669461565677620),(1226,3247009808025748152345),(1227,73753182900152593737392292),(1228,571993586896374400416123781254),(1229,860279345967980594),(1230,8264956582874619322409),(1231,631420150498008126055739801686),(1233,17047142519),(1234,2877899259225504415753),(1235,1144013821423296638),(1236,463906499706937385),(1237,1099008066954502308),(1238,9408938480160462266546),(1239,134155788370125),(1240,38387748704312714624245822),(1241,8523251547150365376681),(1242,128655344148651),(1243,1004422576154566802),(1244,1144031415488389246),(1245,6778478645),(1246,4362412064),(1247,391847256133091353),(1248,1053968771273293926),(1250,454893802491289620),(1251,193135270555792614949463916548),(1252,3691421732),(1253,50583441154068),(1254,73752592523266992284795013),(1255,77379554463064067738435732),(1258,140203236540614),(1259,50583374045252),(1260,69826907979838),(1261,140204176105638),(1262,6174449684),(1263,101166412513425),(1264,6778445877),(1265,1144045712361414830),(1266,1062975419295539364),(1267,15704875175),(1268,837765198806908986),(1269,9445602264933326987424),(1270,9445602264933259878560),(1271,140203236565190),(1272,1040476),(1273,8634058123378244501636),(1274,50583441154116),(1275,332154474455812797205619935741225945235608),(1276,1810559),(1277,62870636635070971071570060),(1278,55529028624425),(1279,74357571995958167096451285),(1281,1040453574210543766),(1282,38387305910397901178519568),(1283,1153061708111863998),(1284,2877899259225504415760),(1285,125908847091925),(1286,12818325545),(1287,46732935602201),(1288,1153061708850094270),(1289,1071986469458567338),(1290,7969822195093433688212),(1291,1810491),(1292,8191327264457341984921),(1293,387348602898497540),(1294,46733204037657),(1295,9261373514976482222230),(1296,855784546460819582),(1297,9445881484811621900447),(1298,631414406587574302241830600838),(1299,117657945448533),(1300,9445881521099733590183),(1301,48933972172853),(1302,102266796204086),(1303,8449410519962276364451),(1304,46732801359897),(1305,218256615219225),(1306,123709823656089),(1307,9408902454662380519569),(1309,9408852908468805566609),(1310,1071984270166999255),(1311,9003002018649834152084),(1312,64383085249239957564981382),(1313,9408708776785907941536),(1314,9408708773487305949344),(1315,69823915515782244624154758),(1316,1130524467246309524),(1317,125359359328361),(1318,69822948237350),(1319,35737349333009),(1320,8560118005452542083217),(1321,1053962173263855674),(1322,4362584105),(1323,1031448024156119197),(1324,83021651206199),(1325,1053962173263904832),(1326,1053962173263806516),(1328,1044953874094497928),(1329,4990042272649342409390900605296790),(1330,1053962173263822902),(1331,609131183648982553635815882901),(1332,14610393306415957008400),(1333,40878588658345829868817308748528033828),(1334,1099008066954502349),(1336,1053962173263708200),(1337,8707908163813372436644),(1338,4990047236500343923828955613192247),(1340,2877980331165824040976),(1341,572024230804463647),(1342,89070643503128),(1343,396363501956341780),(1344,9002839869818506780819),(1345,619044377583409274917980520580),(1346,14462598670296438546457),(1347,4353900032386247475235),(1348,69823350923305),(1349,815240603533221912),(1350,743151116342337574),(1351,35736879570961),(1352,102816552493110),(1353,1153045214564941984),(1354,51682885672982),(1355,9445746397716005101728),(1356,468396903650959368),(1357,1148524020133961894),(1358,572022030170857531),(1359,9003002018649968648388),(1360,4353854988144777797702),(1361,116561186037844),(1363,8375794705194437501081),(1364,604182445806381054213051588740),(1365,468404601037856803),(1366,119989724767243647712436242),(1367,1112484776747786402),(1368,1008905833676054674),(1369,9445881507354093740192),(1370,564532698138107373520033136656),(1371,1810554),(1372,99517815881782),(1373,38552277319775392979926055206345834629),(1374,123157450342549),(1375,9408663734191557648528),(1376,9003002017000365129797),(1377,314468809833471633321965903888),(1378,1071984270166646947),(1379,130857387352227),(1380,7859128216003466666008),(1381,3984965149812410720297),(1382,262472003748162185986954215440),(1383,193134666092882810383789850628),(1384,218256615178265),(1385,116560783384660),(1386,59380608049220),(1387,9113790569483148492948),(1388,571992890495377446),(1389,1769961385082691605),(1390,118780208786918950998032392),(1391,73752777004220180550033565),(1392,35666558697440188184322073),(1393,99517815881786),(1394,1765480329537863710),(1395,35667370430758767548620841),(1396,8302025744396814909481),(1397,1153061709118496927),(1398,1148555359906701527),(1399,725127920196173844),(1400,47152018080079915230937104),(1401,6862936449039901311034),(1402,1108014716520554662),(1403,8560158544446459527332),(1404,15772475607),(1405,9371761230047717007486),(1406,4353900032388126613551),(1407,9408970009756571443397),(1408,7969822189595405746312),(1410,572022030170857527),(1411,9445881521098727104687),(1412,884787),(1413,827445),(1414,6980149301),(1415,9408947490659057287334),(1416,104465954168967),(1417,139650124464186),(1418,1026937276964839561),(1419,7969822190145161576581),(1420,7969961814379738636420),(1421,9445881518899301408958),(1422,990909029164458132),(1423,6789185538380017156230),(1424,8560118009301034107033),(1425,1144045712898310318),(1426,12819243073),(1427,9445881521099733713071),(1428,1148555360443310255),(1429,1112518865903722660),(1430,9261319493223376789691),(1431,1148549307223376006),(1432,1067478470241067140),(1433,9371761233896812986494),(1434,9445777915215808602288),(1435,70126146975193350909526149),(1436,1031425481550143621),(1437,70126220762173494709846185),(1438,9002839869819446263845),(1439,9408668240540568248489),(1440,77076917049169904617586839),(1441,9002839869818506813587),(1442,1107986675685277831),(1443,7785341243557791547526),(1444,999917878961954963),(1445,75566165760667020611002522),(1446,9445881518900173562039),(1447,55616823422429918951276689),(1448,9076640358562769789097),(1449,1144042962843959422),(1450,7859123712404174839860),(1451,99517077078056),(1452,884819),(1453,941344691298836612),(1454,9002826357370692771973),(1455,70124486763723117422739619),(1457,140204578537530),(1458,118760544739473),(1459,463901001746030614),(1460,1148548759414038623),(1461,1008923426667380885),(1462,6913040425),(1463,9371972910221762240575),(1464,14832099436),(1465,1099007517265797284),(1466,8671001163217266835620),(1467,9445881518899435651262),(1468,1652863947285708816),(1469,572024230804963375),(1470,32947139699609121134362628),(1471,1941631),(1472,8187633701),(1473,8707894648066151055508),(1474,1148553157863235759),(1475,1148553157863170223),(1476,73753109104164151171391636),(1477,391847256133115929),(1478,1053968221517553861),(1479,1026937274548166740),(1480,995412078766850101),(1481,1026919682362122292),(1482,532372252379549026161985265815),(1483,531454995149824019),(1484,70730204146705235390537890),(1485,75869098223371226418159803),(1486,1153061708178972880),(1487,59380540940341),(1488,128657894621388),(1489,1031430429688012966),(1490,3320765255824458629145),(1491,4353679326865300561939),(1492,69823350890537),(1493,1053962173935091798),(1494,9445746397715669581984),(1495,9224371956933029716122),(1496,604185469892033728732838142116),(1497,57430765657765662059315344),(1498,1148553160682094782),(1500,1148520721598955670),(1501,9003002017000365547668),(1502,77078097856988695796269234),(1503,15436791927),(1504,77380661420837475383206071),(1505,1053967671761666148),(1506,105565667106880),(1507,783714856385847430),(1508,1153061708313092311),(1509,66497450946868960168149137),(1510,9408668240540568117401),(1511,7896021708000048857174),(1512,15033868346),(1513,6678464537692285845544),(1514,55616823408919120069165201),(1515,1008895387510186133),(1516,123156175200405),(1517,4686004453566807547935),(1518,855785096552300583),(1519,126459139055718),(1520,8449437547608159887508),(1521,609131788111892360949530804372),(1522,3320765255824458522654),(1523,65289927187904619238072468),(1524,1031443076219535558),(1525,887299847174111366),(1526,123157450268821),(1527,8449599696438547390597),(1528,69218973125737003147796614),(1529,4353850486194484994118),(1530,69823915515782244624121992),(1531,609135718301465285956023296134),(1532,5071211541165355067697819817230470),(1533,8449581680389763965081),(1534,9003056068993060806852),(1535,65288783422205408773832849),(1536,6789226070776663490694),(1537,38387748555682380975104053),(1538,224307687669838),(1539,8523251546600475345065),(1540,8302034752697192112285),(1541,968374536876777616),(1542,3556933651),(1543,55617081717386495296479377),(1544,3732416506929425325266455986593936),(1545,4021867640762514702414),(1546,99516003336216),(1547,69825028849742),(1548,71335257478450639304687707),(1550,1144036915530088593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x206a133c6551541 0x10dc257826704e6 0x207c105882b086a 0x3da010c02106a2) (w 0xd4412740f792ca 0x6640d489e884e7 0x17ac2f287e51526 0x1eec27d86bf0d72)) (q (w 0xd443e687ed0f0a 0x22d2139c2730042 0x9d646d8be5149e 0x1a443e9839989c6) (w 0xd541ab835302da 0x1fba139c2730cee 0x173613985198042 0x1734366c3530fb5))) (q (q (w 0x143c597427384e6 0x173635f86b70d6a 0x28841778707010a 0x199c16383510416) (w 0x1b7601087e704e6 0x5d454a824f0fd9 0x93e010835102e2 0x62c00080f70f3d)) (q (w 0x294c1cf878500c6 0x1d422885e50fca 0x1afc2e686b51636 0x82c510846b0222) (w 0x1b741388667058e 0x9cc1a88021049e 0x2f92127c0210fde 0x2a8440d46dd82da)))) (q (q (q (w 0x5b413a46fb886a 0x1a4427186fb0e0f 0x1ad427d85e7177e 0x12bc35f89290d6e) (w 0x9d2394c6770cce 0x5b434884e3103e 0xd5c39482758cee 0xd44139824f06aa)) (q (w 0x5b41cc8690849f 0x82c3fa86771056 0x9ce3fa835506ae 0x93e010820b049e) (w 0xe6642b84f110f9 0x1ae429985eb10ad 0x1cde22384f10e53 0x142c39b803f1249))) (q (q (w 0x1d2c39b48b38d7e 0x22cc3f687bb09f6 0x1afc3e68b630f0a 0x299445987828e97) (w 0x1c1a495c6810d06 0xd4c53287d3082a 0xd443a5835506ae 0x93c34086830042)) (q (w 0x2d8c45987848e0f 0x40c589bc8e97 0x3a4189831d0f3e 0x1f9439b84fb152a) (w 0x2d8c3a587ed0f0a 0x1a04318846b0222 0x1afc31e820b1442 0x1340598aee92bf))))) (q (q (q (q (w 0x100c5e9806105da 0x3a4314863d1166 0x89422886bf124a 0x1e3455b8728809b) (w 0x26344b2804d00c3 0x1a0c3378631063a 0x1144084810b0d02 0x1ae42f589251816)) (q (w 0x812026c6bf0a16 0x1a3c0b68af10b66 0x1dfc3cb86530b32 0x19bc20a88b30f16) (w 0x1ae42f385d90922 0x13403086bf0a16 0x2494605808508a2 0x19bc28586b90bd6))) (q (q (w 0x288425786810d06 0x18635f863d0416 0x143c35589650e85 0x254c2d78a368217) (w 0x1ca42998a23036a 0x42c22586bf0d72 0x1a4434784df0b8a 0xe5c088831d167e)) (q (w 0x18f41058a210cde 0x6d647e87ae8217 0xa04102c8630c19 0x26bc0da800110ae) (w 0x1832394c4f1088e 0x62c34785c5032a 0x3a454a87ab0002 0x13ec35587290632)))) (q (q (q (w 0x11ac08884f10e6e 0x19bc31886290c72 0x1afc31e820b1442 0x1e520cac4470216) (w 0x5b457885c7135e 0x10540ca877f151e 0x18408586290c72 0x1a3c36b8c0480c3)) (q (w 0x543858a8f02da 0x1840068a711102 0x257c1aa83570216 0x1a04341866f0042) (w 0x186383824f06a2 0x14620cac6cd0fdd 0xd5c13a424f80c2 0x9cc030824f06aa))) (q (q (w 0x22d2010c20b0042 0x51c52e40619036 0x1cdc31a85e5050e 0x1e0435b86b90e5a) (w 0x3c454a84fb0a06 0x1a1435f89290f86 0x5b43a387bd0f6e 0x82c1a9835d141e)) (q (w 0x51e257802106a2 0x1ed43e980bf0b3d 0x51e2578021028e 0x93e3ed8a0f0f89) (w 0x219a0a3c021028e 0x1ef45f2427382da 0x2484574427582da 0x246c07b879b065e)))))) (q (q (q (q (q (w 0x62c3c084f100c6 0x5c420a8275073e 0x179454a8a5d01d2 0x1d422887c309f6) (w 0x2c6c49486b70d6a 0xe5c08886bf0b9a 0x1d1c0a3866706a2 0x259421140638042)) (q (w 0xc64189832f0482 0x143c3558a9501d2 0x22cc39b87c309f6 0x18f43a386670d7e) (w 0x1e04341868114ba 0xd441cb811100c6 0x1bea031c021028e 0x155c38840f7886e))) (q (q (w 0x534352868f004e 0x187c15c82bb09c6 0x12bc0a3c2dd13ba 0x1f14031c063017e) (w 0x12bc2cf42418042 0xa1e40f80bf04eb 0x145a031c0630482 0x9d20c1c18309ae)) (q (w 0x1f2c10580bf1056 0x8610580630042 0x18e0e982010381 0x11a20e0c01517f1) (w 0x4c0e6864509a6 0x90651482210403 0xc620e0c4130381 0x90633386b70482)))) (q (q (q (w 0x12a13ac5510c89 0x1b721abc08b0536 0x11a61cd841580be 0x267a26bc6bf0fb5) (w 0x13a41cc85198bca 0x2a5a2a8c85710fa 0x17940e0855789e2 0x2ebc529459f8d66)) (q (w 0x1e142f285570fca 0x18c6332850b0d66 0xa440c0886913d1 0x1afc57686311252) (w 0x1fb43f7839d0316 0xe72318c021072e 0x118c5a546cd8042 0x111c473860c8e0f))) (q (q (w 0x299434785c50aae 0x115c2658476888f 0x1bc433f83350276 0x9bc0c78a850dae) (w 0xe741cd80eb0226 0x8417d82f9066e 0x3ae15e8657095e 0x19dc01082bd04bd)) (q (w 0x140c13787308277 0x2b843dd82f7086a 0x217cc4ab01e2 0x19bc3484337956e) (w 0x137c274859f08af 0x199c430885710fa 0xc743a24477871e 0x199c23b859f968a))))) (q (q (q (q (w 0xb1c2cf4477858e 0x24ac09d874a8b3f 0x3ac04a467f9252 0x2992075c81b0fb2) (w 0x215c0c085570e0e 0x17942f587490726 0xe5c3188aed0276 0x155a318c67f0a16)) (q (w 0x8409d8b6312ce 0x155c3a484468aaf 0x19bc34186810d5a 0x1afc285867f0c62) (w 0x1f6c09d87ee888f 0x155c22380ea8aaf 0x1f4c20a40eb8686 0x6340c782f9088f))) (q (q (w 0x19541ce839b02da 0x3ae010820b01d6 0x11a61ce818d08d1 0x8407585578f16) (w 0x17542d4860681d7 0x11dc3a586b68c63 0x1fbc04a86bf0a16 0x29c204ac3430cce)) (q (w 0x24a439b8681009a 0x199c58d859f0a16 0x7cc43a404d8d7e 0x43c0578b430c8a) (w 0x1adc18985e50a1e 0x42c18e8c070ed2 0xbbc088804d0f56 0x1afc25782c70cce)))) (q (q (q (w 0x1eac4b28204809b 0x218428586b108a2 0x1afc026839108ee 0x2af2026c6670b3e) (w 0x7cc2d582ed1266 0x1a3c2e285cf1082 0x1343d6831d0cee 0x13616380950cee)) (q (w 0x1b7204ac7e70829 0x138c24880f7031a 0x63404a86770d22 0x13432a839d0736) (w 0x1361a184af0042 0x136026802114a9 0x155a04ac18d0829 0x1360758021009a))) (q (q (w 0xc42057c02108d1 0xe3428c40eb8712 0x1a1440c892915da 0x42e28584910d7e) (w 0x8163c08a0f0f05 0x1f0c08584f11565 0x4ec50782f90f6e 0xe6c35f820b0cae)) (q (w 0x63c0c6818b02da 0x6342238021073a 0x814010839d0736 0x1cb4281410b849e) (w 0x112c2858bac8277 0x1ef423442058d7e 0x138c5d2424f8042 0x2fc40d89dd09c2))))))) (q (q (q (q (q (q (w 0x12ac0a344158042 0x62c10280bf082a 0x1b3a0a3c021073a 0x51c12744158d7e) (w 0xa1c3e2424f809a 0x136026824f050f 0xe4a127c05907dd 0x1984570444782f6)) (q (w 0x17d442b853288d3 0x2e2c41c44778bd6 0x199c43085cc8a33 0x17d6227898e8aaf) (w 0x14663ed85190f89 0x2ba330c9670409 0x84330467f903e 0x2bf4238467f8cfe))) (q (q (w 0x1b340c6818f0736 0x84329853b0b2a 0x20c4968b268d5b 0x9b435f89548d9f) (w 0x20ec3568471107a 0x19fc02686290eae 0x1b76010839b0526 0x179c57585a510bd)) (q (w 0xa643ef879d0d7e 0x1d2423886ad04da 0x5b436e82f90fba 0x63c32480f70736) (w 0x82c366810b031a 0x12bc02686290042 0xe6a085c67f1146 0x63c23882f704de)))) (q (q (q (w 0x3c442086cd031a 0x20e440f87db0c92 0x19fc08580210a32 0x216c3f6410b809a) (w 0x1da45ce83890b8a 0x1afc2ab85e708a2 0x1d5c08582ef0c52 0x206c356883d1072)) (q (w 0x192441d867f009a 0x13633f804d0f86 0x19fc07b80950d99 0x12bc02686550736) (w 0x19243e440218042 0x28ec2ab404d908e 0xb640a38286812b 0x134c28d40218042))) (q (q (w 0x51e26a851a8217 0x82c010882b015d 0x2be52a87b28043 0x3022105c1ef1505) (w 0x144c0a0426f8a0e 0xa1e4a188788283 0xa664e481e5159d 0x1fdc15685d5146d)) (q (w 0xbe62f585e51196 0xa664e481d70531 0x204416e80b50ff5 0x144e2e7883288a3) (w 0x2ff228cc1ed0489 0x13bc143467f971a 0xa1e2d7844b0976 0x1b42356c0b31581))))) (q (q (q (q (w 0x1fda0ddc1bb0996 0x26dc29846cd89d2 0x15443c7416182c2 0xe2c1c688cb00e6) (w 0x84285892915da 0xd5a1c5c4910d0a 0x47c14b835d003a 0x205c1cf839d0236)) (q (w 0x8441784ad01e2 0x15460108ad286af 0xd4c4df8661105d 0x1f5c2a887eb057a) (w 0x2f022a8c0211062 0x1b3443e46618d0a 0x19841a581a90732 0x199c2858a25052a))) (q (q (w 0xe66163831d167e 0x2b42da82591029 0x2f8428945b59242 0x16d43f586770d1e) (w 0xe64458878f0a7a 0x199c01083970222 0xe66163831d167e 0xbec1ce811305b9)) (q (w 0x195c1c587eb06a6 0x44e01087d7056a 0x2e2c1ad841d06ad 0x20bc16e80bb08a2) (w 0x1f0441882b50226 0x8440b87d70aa2 0xd5e2ea86108227 0x199c342828b1029)))) (q (q (q (w 0x167c1cc88308517 0xe2e01081130cce 0x1ad458d850f05f1 0x199c34283890d6e) (w 0x132c60942f98b56 0x19dc19c88f90d1e 0xbe43f5439991b6 0x2c2c41988170732)) (q (w 0xe2c3e088310042 0x20c2089c0210226 0x44e01081130d7e 0x199414a89ff0829) (w 0x4ec24a42f98a16 0x1e2c07884ad0dca 0x19d4451813b8f22 0x12521c5c68f0c3a))) (q (q (w 0x12b433a845b0802 0x10063c88af101e2 0x228c34b838b0ba2 0xe741ad835d11b6) (w 0x12a1c5c343126a 0x46c08f835d003a 0xe7c14f8297073a 0x1fb43f380f1095a)) (q (w 0x2a443e6411f8716 0x4ea08fc11f0717 0x10041fc85d116b2 0xa5c1cd413b91b6) (w 0x4ec200c35b07f3 0x19d428184948277 0x131424a45138c3a 0x1a443478c0508b6)))))) (q (q (q (q (q (w 0x1b9436b872d0a26 0x4ec27788c888b7 0x6340c7838b0d2e 0x47e451811f0316) (w 0x19dc15e835304bd 0x1d2414387828277 0x47e08f813b04bf 0xa1e15e8353137d)) (q (w 0x47e08982f9023d 0xa5c1ce835d0531 0x1f0c1c5c39f053e 0x10dc24c45139036) (w 0xd7422dc45b086a 0xe7c14f8297073a 0x1a5c28980f1095a 0x100414c45139146))) (q (q (w 0x116a2a8c81b0f86 0x154407884ad0802 0x1a5c289818d031e 0x794568445b9146) (w 0x116c12f445188a2 0x47e08982f9023e 0x97e3c9813b11ad 0x207c1c5445b823e)) (q (w 0x207c14c438b8f8a 0xd741c5818f0f8a 0x114420e42998802 0x10041ce87c5103e) (w 0x47c22d82998532 0x116e0c789348717 0x47e08f838b0fb5 0xe2e21c8b790bc1)))) (q (q (q (w 0x1e4c0cac3430329 0xa6435f825e8a27 0x47c26b811f0d7e 0xb1c18d8310823f) (w 0x6bc0cd801a84bf 0x70c0e383108533 0x135e2d5824c838f 0x19c407289b10d3d)) (q (w 0x135420882748aa3 0x1a0c26e42758a2e 0x18765da80148b6b 0xc2c10a82750b6a) (w 0x2441f383bb0496 0x4f408481b7012e 0x122424687d1118a 0x215c52081f103d6))) (q (q (w 0xbb40a98159178e 0x89418e8b3f0b3e 0xd1433382c70c96 0x27340fd409181c2) (w 0x38432582ed02b2 0x19142df86bc812f 0x231400a83030d02 0x42633382c70c96)) (q (w 0x1cf43998b6d0e49 0x9d42da81088607 0x199c1638303027a 0x192c24683bb0786) (w 0x104c1d5430381c2 0x192c24685b50212 0x2314182896c8213 0x6dc03983ab060b))))) (q (q (q (q (w 0xc0c2f6810902fa 0x2eec1e183e70776 0x54c0ac8489091a 0xc7c07083450c96) (w 0x25e1638091012e 0x42603d813d0755 0x54e3f187191005 0x25dc0f781f70759)) (q (w 0x6de44081c882b3 0x1a4433b891d0fe1 0x198626f83430393 0x19845de84570381) (w 0x137c33382c70c96 0x82a22bc4f309d6 0xbb45a281c903ee 0x11841a184df01c2))) (q (q (w 0x192c16384570c76 0x2dd40e4420b8cce 0x11f40e0820b05ce 0xd0c22b863f0c76) (w 0x192c26f84eb09e6 0x20ea105c667058e 0x115e309865511fa 0x125c24a84351599)) (q (w 0x7f413c831901d2 0xb5c118835102ce 0x77c11b839b0112 0x21042cd829b137a) (w 0x19dc0da42d79072 0x236c16b447d8f3e 0x54c22b847d0392 0xd1416383430393)))) (q (q (q (w 0x114c18f8931063a 0x218435e42d78cce 0x5440e0800f0b7e 0x54222bc6670a2e) (w 0x5463418681002a 0x16fc04e8b250d79 0x191428b81c108ae 0x199c0ab8151028a)) (q (w 0x5141828302828b 0xb1c04b81530032 0xfa41f18bbb063a 0x12241e183bb07ce) (w 0x82c070864b091a 0x11f204bc34505ae 0xc640a9835114aa 0x22040878645039a))) (q (q (w 0xc7416380970026 0x384325848d0776 0x199c18f82d70416 0x153c0e04097868a) (w 0x42444086450282 0xd0c04b41098cce 0x12341e183bb0212 0xb1c070864b05ae)) (q (w 0x1c643cf40978416 0x117425984888213 0x38432580970283 0x10fc47240978416) (w 0x1e842e7859b03be 0x1afc46441459006 0x82c0da89bd0316 0x13420a8c677063a)))))))) (q (q (q (q (q (q (q (w 0x166c0a9c1df0b9e 0x5443f8879f036b 0xc740708145063a 0x25e1a18345012e) (w 0xea0a2c1ef075d 0x2dd41f581c1085e 0x121c1e4856b0cce 0x117c54183c903ee)) (q (w 0x192c31f863b08c2 0x82c33382c701c2 0x5461e0848c8077 0x82c070864b0076) (w 0x2884506874c8077 0xb1c34b803b0b3e 0xee1a280970cce 0x12345de8aff0c89))) (q (q (w 0x7042ea880c839b 0x73422f863b171a 0x38416386670416 0xf045ba41c18c96) (w 0xec2a481ef0382 0x1d3c087403b812e 0x218418a845d08f6 0x71c0e181b70722)) (q (w 0x38432582ed0026 0x199c163803b168a 0x2b45e540978776 0x1872087c3150496) (w 0x55c46285b50616 0x85411c8275013a 0xfa425d83e3021e 0x219404184b3097e)))) (q (q (q (w 0x244520813d0912 0x25c0fd8beb167e 0x199c5a2820b0776 0x192c01d82ed0072) (w 0x732048c0e1058e 0x7bc2b08beb08c2 0x192c176820b0122 0xb1c01d8b4501c2)) (q (w 0x7dc0a240918cce 0xd1447281c8812f 0x290422e84530686 0x118404b8487094e) (w 0x2d141058091091a 0x192c01d82ed0cce 0x17ba048c0e1058e 0xb455d410f8426))) (q (q (w 0x516112811e805b 0x55e33385a512b9 0x2a5424980f30881 0x125a0dbc4a908aa) (w 0x219c38a80f307a2 0x11540db84fd0e3a 0x3843c340f38952 0x7063318b0e836f)) (q (w 0x1ee20e3c1d105c1 0x1a7a0dbc1b711c2 0x7261b5833304ee 0x199c18889df10c1) (w 0xb1c18e892e839b 0xcd40b786a08417 0x199c075416f86da 0x9d61af8c0281d7))))) (q (q (q (q (w 0xe6a135c26b0ee5 0x19444ec869f0b0a 0x1a1c32242778ce2 0xc0e1ac827685af) (w 0xfba182c6871659 0x2b7438940938126 0x5d431583d10092 0x26fc0ff82070406)) (q (w 0x115424b87bb05fa 0x2dc4246436b81e2 0x21bc3f1436d8b8a 0xf9e2f38b4c8793) (w 0x6fa1f7c6770c49 0x8c56741bf8cf6 0xeac1d78484885f 0x104c00b800d002a))) (q (q (w 0xf040e3856c8827 0xf0c1dd89f2838f 0x48c05489708787 0x169459d89b28153) (w 0xcc21483ca887f 0x74c0ee88668067 0x17c0b6871c8853 0x114e3fd844191b6)) (q (w 0x265a22bc0b90182 0x131c312447b8a8a 0x1a3c20d83650aaa 0xadc07288f90b8e) (w 0x11f615b8a310cee 0x125602d85a70491 0x99a28bc5cf0de5 0x2e4139454f8952)))) (q (q (q (w 0x155605a8c0c84e7 0x22b20dcc6470371 0x23922b0c45d0962 0xae416d456d8782) (w 0x16cc312458583aa 0x16962d489368b3f 0x114420e8263073d 0x2b440a14263904e)) (q (w 0x252c1318361104e 0x27da131c27706c2 0x9e44d245b389ce 0xe6c118823702ce) (w 0x137c2468834846f 0x1a441d980b308e6 0x18ec314855d05c2 0x166c16c82ff0cde))) (q (q (w 0x11bc2cf42ff908e 0x1a4420d80e504e6 0x9ca237c87f056e 0x6e441a80c10b96) (w 0xadc15c80b30fe6 0x106c0ed82db05c2 0x209c347869109be 0x27020dcc2ff0cde)) (q (w 0xa17fc6890d0e 0x167e235855d8042 0x159a2dac66f10c5 0x18a431c85b5110a) (w 0xadc0dc87b10b56 0x18a431c867e8b6b 0x1a2434382ff0b56 0x6e43d885b50fe6)))))) (q (q (q (q (q (w 0x29426581bc8373 0xcd408b868f0d22 0xd4c15e865705f6 0x2afa052c8270cee) (w 0xc9407d82d317aa 0x8346078abe822f 0x1cf20dec32505a2 0x34c08b81eb03e2)) (q (w 0x3ec531831285ff 0x16d618f82c70026 0x16fe0da88dd108d 0x13616c81b50099) (w 0x17be41a80910f2d 0x2afc17f80751801 0xbfe18f82c70eba 0x16fc163804d05d9))) (q (q (w 0x34c17f87b10b6a 0x136333831f0f2e 0x1343bd80210bdd 0x1fca026c84b100a) (w 0x13418187970686 0xd0c3cb404d900a 0x16fe001883485ff 0x2b522f7c0c71179)) (q (w 0xd143cb461d8b9e 0x1fca026c04d0cc3 0x19dc34946cd8682 0xde442546d18b9e) (w 0x1b7633b86710fe6 0x105610285210829 0x2fa2290c63316ed 0x22da319c44b0976)))) (q (q (q (w 0x2943f946e58cf6 0x1984402804d0fbe 0xd4417d404d85fe 0x19864dd884685ff) (w 0x1bc61e084bf118d 0x2cda28cc20d0a31 0x2e1c55f4707809e 0x2914333897d0336)) (q (w 0x1c4619082ab0d82 0x16bc3078b230be9 0x93238cc44f00ee 0xb82394c05b065a) (w 0x1a9606086a5004e 0xc42396c4bf17f5 0x6a404a4731842e 0x1b343cb45578aae))) (q (q (w 0x1f2405f82dd056e 0x1dec0108805009a 0xe643f946cd906a 0x1f2441387970682) (w 0xe66366846b009a 0x1cde0268b0b0f91 0x1afc17c83d50c65 0x1cdc42382631096)) (q (w 0x210c1cc88050ef6 0x98e02687c90d9a 0x1cf217cc2910be1 0x12f43238bef1136) (w 0xe7a1ccc2631086 0x128c1f646cd846e 0xf5441e88350947 0x246410284df09de))))) (q (q (q (q (w 0x1b342c984c10896 0x1e5c0d28111104e 0xa6c42186bf04c6 0x1ec402687c903b6) (w 0x28dc59786088e7b 0x1aca3a1c6bf12ca 0x13a4283863508ee 0x174c2ea89c104de)) (q (w 0x210c35f86850eba 0xcf40fa885284df 0x62431b8b2b01f2 0xe34287813f0b9a) (w 0x9bc3a1807f00ea 0x1cf439b88470b56 0x1e5c0d2875d0d0a 0x305a07cc84304c6))) (q (q (w 0x176434e813f89fa 0x2fe42e982571426 0x122444d883d08be 0x191c1cc83c70ac2) (w 0x19c407288270eba 0x121c484890508d6 0x35427784bd1492 0x44407c884b0b7e)) (q (w 0x210c131804d0f92 0x3e44258bdf0f2e 0x3e418187f281f3 0x6e427780948313) (w 0x1343e4875d097a 0x1f7c4218263034a 0x25607c87f3014a 0x20d4052c45705b9)))) (q (q (q (w 0x1fcc15b8827012a 0x212c02687c901f2 0x1f2433087970312 0x25607c87f3009a) (w 0x21bc34781d508dd 0x2e422940f98cee 0xea436e86908313 0x1f220dcc32d0556)) (q (w 0x13626f804d09ea 0x137c02681b90f61 0x210c36282630362 0x1b1448c8095100a) (w 0x98c04a88050362 0x166c30c404d9086 0xc427788ca812b 0x3c1a0873a8373))) (q (q (w 0x6212bc011000e 0x98e0088007001e 0x1cec48280030ea5 0x3c3a083230f12) (w 0x2ee43af8011000e 0xe588803f0082 0x10c01e84bb11a1 0x1f403d80211196)) (q (w 0x3c003878900e6 0x9be088832f0022 0x44003800f0e75 0xe3425d8ade871b) (w 0x1e2401088cb04de 0x1cc0088007001e 0x18d4313807d00f6 0x1d241a080031622))))))) (q (q (q (q (q (q (w 0x1cc03e89e904c6 0x1c007873b00f6 0x176c60940038022 0x1a8434f894b09fa) (w 0x193c3a8859f13e2 0x1e2402686710eae 0x19b4001835106ee 0x44003800f0cd6)) (q (w 0x1f44f48bb90ebe 0xfc020807b00e6 0x304c4a540038e92 0x13f4010875113e2) (w 0x194434f85db0d42 0x3c00383770f12 0xc641a886710022 0x1045dc875f059e))) (q (q (w 0xd4453e8277007e 0xc641bb87890eae 0x440078007059e 0xfc0208bb90ebe) (w 0xc94150874484df 0x1d44338826f0222 0x1e2432883510f7e 0x1c167831906ee)) (q (w 0x2ee43af8011001e 0x1542137c03f0082 0x1e243a384910ea2 0xa86008800f000e) (w 0x232c22e80a70949 0xa843638a7d0042 0xddc3c4865104de 0x1d7c001831906a2)))) (q (q (q (w 0x3c4f482cf1772 0x1040088007007e 0x1f403d80730086 0xc943a240038e92) (w 0x3040d280f9025e 0x3c16e873b0166 0x1d440088007007e 0xc15b8749007a)) (q (w 0x4c40d2873a814f 0x9be16e80b30183 0x44003803f001e 0x232c25e82b7007a) (w 0xfc3638747014e 0x1ec00180410e92 0x3c00c807300fa 0x1d6a053c011000e))) (q (q (w 0x232c3a8847d0ada 0x1cec039807d00f6 0x1c00780110006 0xb7443780b30032) (w 0x3c0038021056e 0xa86001801114fa 0x2d141ca803b0e75 0xa843a38ab90632)) (q (w 0x29c53e80211196 0x1c01f800f072e 0x1ec03980410022 0xc198874900fa) (w 0x2ae418d8b448077 0x1d12053c749000e 0xc3a48321130a 0x5bc0dd886e8543))))) (q (q (q (q (w 0x2ec05a8333066a 0x4453e82dd13e2 0x2d615b80e50cee 0x4dc05dc1b10eb1) (w 0x5be01e803f094e 0x19dc1998b8105bd 0x2ec09780b3056e 0x1d7c01e803f016a)) (q (w 0xa84187835106fe 0x1d1c3a48041007e 0xc01d874d014e 0x29e5188a7c8077) (w 0x25141cd825d10dd 0xc8c05340b586b2 0x5bc4a640a78022 0x19b40088007001e))) (q (q (w 0x253419187490076 0x19b40088007001e 0x1d6a05dc7490076 0x78c26f848d0782) (w 0xb6c4f888cb0166 0x1d1415b80a705ba 0x1cc18d83210e8e 0x18d4313807d00f6)) (q (w 0xec333875f0006 0x15cc43540a78e92 0xadc22a816b0c4a 0x27c43a3841b182e) (w 0x1a7c27e83450d1e 0x29c187835113b2 0x1d4401f838d0176 0x19ac026864f0082)))) (q (q (q (w 0x1d7c33d866d0eae 0xc3a4803b0cce 0x1e2415b80b48083 0x4400780070082) (w 0xec333875f0006 0x29543a240a78e92 0x29c3a3831d016b 0x3c003878906b2)) (q (w 0xe54588875f0022 0xec333807b0082 0x1d2403e80030662 0x39c0dc8a348007) (w 0x6c419481310e8e 0x27641af874d1182 0x127427d850b0ebe 0x12bc3ab87590e82))) (q (q (w 0xfc00787530952 0x10c01e8011000e 0x195c03e807b00e6 0x9ba01dc4a70006) (w 0xfc0078747056a 0xc01e8011000e 0x36c0604041894e 0x129c01d8041014f)) (q (w 0x3c008803d007e 0x45417e4041800e 0x1d6c15a8207138a 0x234431987470e8a) (w 0xd7c4f4874d067e 0x1343af89d90dca 0x1274480866509f6 0x29f44a6845d1152)))))) (q (q (q (q (q (w 0x1c01f800f0082 0x1cc021803d0022 0xc32b807d00f6 0x3c00c803b094e) (w 0x21b201dc011000e 0x2ee3a380418166 0x117445486270911 0x1ada060c043007e)) (q (w 0xd1439d40e78d82 0x44003800f022b 0x14f439d416f8e9a 0x27a41a1873a8373) (w 0x8c404582328377 0x97635281888117 0x230c19583530169 0x2a2c0d28343025e))) (q (q (w 0x3c01087410e76 0xf40088007007e 0x1d3205ac2630006 0x1c00780b5022a) (w 0xf7400140b58022 0x10c01f849d09f6 0x117425086650ebe 0x1ec05a88cb0962)) (q (w 0x456131807300fa 0x1d34372833f13d1 0x199427d875f022a 0x117425884a1093a) (w 0xc32b8043007e 0x1ec05a88cb04c6 0x6ea021c07300fa 0x44003800f050e)))) (q (q (q (w 0x1d5c039807d00f6 0x10e001816f0086 0x10c3a084bd014d 0xfc00780b51196) (w 0x1cc01e8011000e 0x10e131807d00f6 0x29e01e803f1245 0x273c37b806502c1)) (q (w 0x1d3439781ab0d86 0x29f40788287127e 0x1cc0608757014e 0x230c39d84ef0006) (w 0x98c003800f0022 0x2d625d826280cb 0x1d1c05a804100c9 0x2ea020c0030086))) (q (q (w 0x1d12032c0030086 0x1d04097832d01f2 0x1d4401f8a0f0d4a 0xec0218747007a) (w 0x1043a988c30006 0x6ac008800f000e 0xe7201dc06504c6 0x284404803d82ca)) (q (w 0x1d441a9886f10fe 0xc32b80430e8e 0x44003800f1186 0x1d3401d873a807f) (w 0x44003800f007e 0xfe25e80a68077 0xee3a682570075 0x6243a0803f1195))))) (q (q (q (q (w 0x1ec0398751023e 0x223c3a282ef00fa 0x8c3978003056a 0xb7416d82750166) (w 0x1d1c15a803b071a 0x1c00782630086 0xc32b87510022 0x1e2e986068007)) (q (w 0x17c2007c59d0099 0x15c41ea40118ae2 0xfe2a2804c8077 0x132020c54b0099) (w 0x179c02640438b06 0x1ce2c3804c80cb 0x13203dc58d0099 0x162c026407d8b12))) (q (q (w 0x2d62b88222814f 0x13205dc5710441 0x19ac02640c18b46 0x4562d3804c81f3) (w 0x1320b0c5a10099 0x198c026416f8cd2 0x6ee10a804c8313 0x13210ac54d0099)) (q (w 0x178c02642218b02 0x95e2f4804c8447 0x132131c3d30099 0x83c026421b8436) (w 0x84e109804c841f 0x13210ec21d0099 0x260402642198432 0x9d64bb804c84df)))) (q (q (q (w 0x132143c9db0099 0x17b402642a19116 0xc66535804c85bf 0x132199cac50099) (w 0x26ac0264335958e 0xe56536804c871b 0x1321ccc6df0099 0x2bac02643c793de)) (q (w 0xf56483804c87a7 0x1321eecaf50099 0x2664026445395f2 0xb0e161804c88af) (w 0x132237c95b0099 0x25540264477947a 0xa162b8828488fb 0x132250cb070099))) (q (q (w 0x254402644a591d6 0x151646a804c89eb 0x1322a5c8730099 0x15c40e5454d9406) (w 0x14e029804c8397 0x1322a8ca470099 0x23cc0264317862e 0x87e10f804c8ac3)) (q (w 0x1322b6c9d50099 0x2e74026457392ea 0x160e486804c8b03 0x1322c3ca070099) (w 0x25ec026458990aa 0x1636453804c8b17 0x1322cec9490099 0x2fd402642c5858a))))))))) (q (q (q (q (q (q (q (q (w 0x10ce219804c8b43 0x1322d1c9b30099 0x29d402645a792de 0x9062b882408b7f) (w 0x132016c5710059 0x55c02641c18382 0x5660ac804c82af 0x13221fc43f0099)) (q (w 0x11ec0264495892a 0x43e087804c88f7 0x16d2026c3e70099 0x15c438c43e78ae2) (w 0xbe62b882f88b6b 0x15c62f583810d71 0x93e2d7844f049d 0x1e8c41084810aad))) (q (q (w 0xebc1d882dd056a 0x294c2778b630166 0x1d542078403081a 0x843a9800301c2) (w 0x1206397873b0eda 0x104c2abc4bb0031 0x103420789f109be 0xc01087530806)) (q (w 0x191c47f87328827 0x104e01087530826 0xbf4103811f0e49 0x62439f80f1127a) (w 0x2d8c5718bf90cca 0x843a987d109be 0x294c1d788210f46 0xec42078403081a)))) (q (q (q (w 0x173c39945cd8006 0x1a540e885c5101a 0x195c2e687551392 0x1f4441084df0f46) (w 0x1d4c1d783b10756 0x1034529872f0042 0x1036001840f0806 0x2cc43f84810031)) (q (w 0x155c243440f8222 0x137c209840f0756 0x103e00180210ea6 0x23e439986470819) (w 0x104c4ee80b31616 0x103e20780210ea6 0x1032240c4b30051 0x1d5432587d1142e))) (q (q (w 0x104c0108753081e 0x1d5401081b90006 0x12cc24d41b9881e 0x10bc1aa83f8881b) (w 0xb6c0eb82dd0dda 0x2a1a1aac45b056e 0xc04143f9879e 0x103e00188988107)) (q (w 0x255a209c0030dd5 0xc4a9442f8006 0x155e00189128967 0x24b22e6c003122d) (w 0xc43045db8006 0x179e00188e68bc7 0x100a055c0030155 0xc1d744038006))))) (q (q (q (q (w 0x17a600188f0875f 0xeaa1d8c0030761 0xc4b243ab8006 0xe6600183988bdb) (w 0x115a2f8c0030d15 0xc23e44578006 0x65e001819688fb 0x149a30cc003168d)) (q (w 0xc2a245278006 0x154600185508a8b 0x162218bc003062d 0xc0cd45898006) (w 0x18de0018a248337 0x2902327c00317ed 0xc4b946618006 0x10ce00184328cc7))) (q (q (w 0x20b2334c0031801 0xc58f466b8006 0x4b6001812c8d17 0x1b3a352c00317e1) (w 0xc5f546c78006 0x73600181cc8d9f 0xf0a36ec003178d 0xc04b43c38006)) (q (w 0xa660018298812f 0x1bc220ac0030829 0xc38846df8006 0xb5412a802a8007) (w 0x95629483108057 0x28216ac21b0666 0x3fc041403d807a 0x8da294c9150143)))) (q (q (q (w 0xc3a375c39f03b6 0xdfc00146ed81fe 0x1bc605583a88007 0x176c14185e30725) (w 0x1acc304809b030e 0x11842a5409b8d6a 0xa0e07c81bb0ae6 0x8c40cd82930751)) (q (w 0x85e19181fd042e 0x29521c9c0650d65 0x25622a5c29b0dd2 0xf9a2b9c31f058e) (w 0x3843c946e98cce 0x56406784328def 0xb2c16680188e23 0x118404b88ae8e33))) (q (q (w 0x1c961a08792812f 0x1cde0c480650d69 0xf042db88af0919 0x13cc5c1473d8c8e) (w 0x13ce5d08b8d0baa 0x1d06007803f0381 0xec23a1c88d1081 0xad43a147458a92)) (q (w 0x1174064848a8e87 0x7b40fa803b0bd2 0x191c02d86a50e5a 0xad405245e98782) (w 0x9f42f046a5903e 0x1e4c27584f28e5b 0x7440598b730e7a 0x191c15a89c905ba)))))) (q (q (q (q (q (w 0x1eb435288310b56 0x1fba352c15d0e86 0x65c3c947258e4a 0x146459c801905a6) (w 0xc8436082ab0b56 0x30120cbc6a50fb6 0x21745b985c51832 0xae40e881e50d1e)) (q (w 0x155416e82e10c3e 0x7b436747438c8e 0x21345b9856508c2 0x191c2d585d30a8e) (w 0x117c27581508a8f 0x1d0c059854709e6 0x191c3f782cf0f26 0x65c400811306aa))) (q (q (w 0x1a943ed881f0cce 0x5462d582250eee 0x1fbc0a183411001 0x1e4c4ec8b7b0672) (w 0x174438e84c50996 0x19c44f8894b11b6 0x207c2288151108a 0x10fa0a1c77701ca)) (q (w 0xc8415589df0156 0x2c2c42041518376 0x9e411741438286 0x1144170841d0232) (w 0x207c14d839f14aa 0x2614392411983b6 0x1ddc08c8801032f 0x3aa08cc1430f5a)))) (q (q (q (w 0xa6c3754143859e 0xc8c19288010f5a 0x2ea13cc111103e 0x1fbc1888b85042e) (w 0x166444789850566 0x1b0400187ad03b6 0xdfc08c83230cce 0x1b32001c6a50fb6)) (q (w 0x1eb40ed85990536 0x464088881f0c9e 0xec35287db0cce 0x20c2001c0031002) (w 0x207c25384bf04ba 0x9762e78b9e842f 0x85c12e80031081 0x75c5be40038232))) (q (q (w 0x216c05184cb03ca 0x23e443f886f11b6 0x9e449087ef0672 0x2f6409a40a3903e) (w 0x1eb4192805b11ea 0x40c33380a30b32 0x1a943ed80030972 0x2a9c2b640038232)) (q (w 0x15820f2c2630972 0x199c191837f143e 0x10fe49084f884f3 0x15c1ef82b10c15) (w 0x1b745eb85d30262 0x60c19e834f04b2 0xccc33382d90d7a 0x1fbc10b821d001e))))) (q (q (q (q (w 0x10fc1808279130a 0x1d040f28065078e 0x1f6c08c85510f5a 0x1a141c480030d4a) (w 0x15443d689850fde 0xc08c86a50fb6 0x28e52580a283cb 0x6ec18a864102ad)) (q (w 0x4640f280a3064a 0xc35287db0cce 0xc9402d85888147 0x113c10b83f483cb) (w 0x1d041e2821d0106 0xcd400c80510182 0x85e07d80ff00ca 0x85c4208a4b0a2d))) (q (q (w 0x3fc0f287ad03b6 0x1a943ed80030146 0x16c18b40038232 0x2ce400c40a3822a) (w 0x1eb20edc5270a32 0x16a419181db032e 0x3fc47f884103b7 0x1c6c4f8421781f6)) (q (w 0x1a3c36f85d11062 0xb6440f822503f2 0xc2d488450ce2 0x96600980090232) (w 0x238c0418bd90359 0x85c00982590f5a 0x1f6c42280e50036 0x6b635281190006)))) (q (q (q (w 0x9664a08bd7025d 0x39400d81ad03b5 0x1a9408c80030fb6 0xc0cb801a835b) (w 0x1e4a0cbc11901ca 0x1eb4474805b04b2 0xe5c0d6837d032e 0x39400d82170646)) (q (w 0x1f6c08c8003108a 0xc422858f0d4a 0x4661a287928007 0x1bf20cbc0030f8a) (w 0x6b64f385c10822 0x2ec5b689331081 0x76e00187c5044a 0x1eb455880550499))) (q (q (w 0x17ac032808303b6 0x1af42f985f90bfe 0x6b440a81830d6e 0x60e02e80fb01fe) (w 0x199c1c4892101d6 0x19bc33b801b0fde 0x1f14163831f0c26 0x60a0d6c1970006)) (q (w 0xc7c34289210712 0x60e33380030f8a 0x1b620edc1ad0d1d 0x2104324803f001e) (w 0x1f140ed85c50b9e 0x65c400829b0006 0x85e36e812e83b7 0x6407d80c70696))))))) (q (q (q (q (q (q (w 0x292c324857300ae 0x167410e821b03b6 0xc3e282c7063e 0x1eb40c181fd032e) (w 0xbb4069834a8033 0x152c42081d10c92 0x1eb400c8b6d0b32 0x65c40082c7063e)) (q (w 0x60c33380030f8a 0x15cc0f98aa88033 0x21020c1c31f0c92 0x64106818311fa) (w 0x660d680030f8a 0x3ec02a8ab10af5 0x6418a83110bc6 0x1f14333831f058e))) (q (q (w 0x29543d641838006 0x6418883510306 0x2004163831f0cce 0x6600187c5032e) (w 0x6442286510035 0x46400d4019832e 0x1f1400c87db0cae 0x17c0b5401b8006)) (q (w 0xda449f894b02da 0x1f1208cc671057a 0x1f120c1c0030d32 0x1fba0d6c003068a) (w 0xa6c00c87db0f4e 0x1eb40d688010686 0x11f20d6c0030f8a 0x2ca41e981db885e)))) (q (q (q (w 0x6b60d6879284b3 0x1f14347867717a1 0xaf41f742798006 0xc562d689868603) (w 0xb42f6860307a5 0x16ac2b58567049a 0x18f41658719009e 0x19240f982ed0c82)) (q (w 0x6b4195801b0032 0x9e200cc0030f8a 0x2fb400c88410b9e 0x2bda00cc0030f8a) (w 0x6e0f5820f022a 0xb6163831b05d9 0x2ab411a80490dc5 0x9e61af8276835b))) (q (q (w 0xc5e0cb8ba91001 0xf0404b893913e1 0x1f6c10d8b6b0866 0x84418864b062e) (w 0x643bb81971002 0xc5e00780030f8a 0x2e84191c6830c89 0x5644b18097059a)) (q (w 0x192c1e089af0e22 0x65c40080211062 0xc3e280190eee 0xf1c0c4800f007e) (w 0x211204bc317108a 0x6ec3ed811f04f2 0x65c40080970f5a 0x47a04bc0190eee))))) (q (q (q (q (w 0x65c40087ad0376 0x23fc42280190eee 0x21040da80971082 0x1bdc4184097812e) (w 0x1f1400c87770042 0xc5e0cb88010006 0x192c3d6820b023d 0x65c40080211062)) (q (w 0xc3e280190eee 0x295404881948667 0x1ddc01088310f26 0x200400187c50032) (w 0x2cf44a74195832e 0x2104163831d0b9e 0x6543d68333023e 0x84418864b062e))) (q (q (w 0x643bb81971002 0x65604b80030f8a 0xc5e163831d05d9 0xc3e28a4d17a1) (w 0x1f6c0ca884503fa 0x20c43258183062e 0x1ddc0ca88450042 0x1f140cb88010032)) (q (w 0x2a342b441838006 0x1a3c1e085a90b8a 0x84418829b0b32 0x23fc420867103fa) (w 0x1ddc04b8195108a 0x25e0cb88010032 0x16ac5b58b7f1265 0x210404b87ad0306)))) (q (q (q (w 0x1f140ca884511fe 0x200401088310006 0x25e00c8777032e 0x47c163831d0399) (w 0x643bb81971002 0xc3e28225012e 0x17141e085688307 0x16ac0c188451296)) (q (w 0x2004010883103e6 0x1f1400c8777032e 0xc7407541838006 0x19dc08f87ef058e) (w 0x173c47f868f108a 0x1ddc11281831082 0x1f140cb88010032 0x295204bc0970006))) (q (q (w 0x200404b87ad0a26 0x47e00187c5032e 0x47c048899d1089 0x1f1404b87ad0f26) (w 0x200401088310006 0xe00c8777032e 0x10f200cc03f0b49 0x16bc590409785a6)) (q (w 0xb7401e82fa823f 0xf615a80e51392 0x66c108812511c5 0x60e3138ad6824b) (w 0x16fa0cac4450b01 0x10e42bc419786d2 0x188444742fb886a 0xcce2cc80e505f6)))))) (q (q (q (q (q (w 0xf7e072859905f5 0x11745058a570b65 0x18cc25d89630076 0xea1f7c6470782) (w 0x18cc25d84ed153e 0xfbe32383ef0782 0x1afc4a1840f0409 0x157440b42058896)) (q (w 0x23642b18728881f 0x20ac20787f90556 0x25a41f9803b040a 0x13042f4805b0896) (w 0x10543fc42058b56 0x205c01084af01ee 0xc102876f07de 0x16ac07282d91056))) (q (q (w 0xf7c3d280e502aa 0x208c2ca82fa81ef 0x1e9207bc0e501ee 0x28c43b78205111e) (w 0x3dc29d88230c42 0x17a419987a4840b 0x81440b83ef097e 0x14ec41182d90b52)) (q (w 0x20aa07bc00301ee 0x98c03d420582aa 0x34385433382de 0x29ca1efc017002a) (w 0x12ec00143ef8856 0x6ae0d58002882b 0xa21ec6c30005 0x1b14001443f897a)))) (q (q (q (w 0x6a60d48002889f 0xa0d2c1a50005 0x1afc001447d89de 0x110e22180028977) (w 0xa25ec4f10005 0x142c00144eb89da 0x13be283800289db 0xa278c5090005)) (q (w 0x143400144f38a1e 0x112e225800289f3 0xa226c44d0005 0x14ac00145078a4a) (w 0x130626080028a13 0xa25ac4b50005 0x12c400144b7896e 0x142e29180028963))) (q (q (w 0xa0d8c1b10005 0x13a400144e789ce 0x1416282800289d3 0xa0cfc19f0005) (w 0x664001419d833a 0x6ce0d980028333 0xa0d7c1af0005 0x14b4001450d8a6e)) (q (w 0x144e29880028a1f 0xa28bc5330005 0x14d400145238a5e 0x1de03b82988007) (w 0x18c214cc6c10ae1 0x19743724525888a 0x6fe32e81be8a57 0x492145c3890515))))) (q (q (q (q (w 0x101433f4125865a 0x14be0b38bda8a5b 0x14320e4c67b0391 0x206a298c4c10362) (w 0x14d625a853384ce 0x20c21782570c1d 0x10dc21a854e8a6f 0x152e27680608a8f)) (q (w 0x205a2b0c44b0c21 0x12a424945478a8e 0x13b414a456d88aa 0x26428745718cca) (w 0x36c5ad40998a26 0xfc41f681f303ee 0x1c441e082750866 0x143a1f8c00f082a))) (q (q (w 0x812219c44309d6 0x179c40d86b90caa 0xf7c28e84530446 0x112c287800309ce) (w 0x15e620a84330182 0x165429d865305f5 0x15e641185790b13 0xf7a2c7c65102a9)) (q (w 0x16a4287896309ce 0x1054219844b0782 0x1c2a219c5790c8e 0x163c415457983de) (w 0x19542a5882a8b3b 0x1bc036806b0ca2 0x152e1fe83fb07ee 0x16ce26684d30909)))) (q (q (q (w 0xf7c27588cd135d 0xf042d489630b66 0x16fe2198647082a 0xbea2e0c42f0a39) (w 0x77c18c42fb8a76 0xa4c2f685c50f4a 0xa842c0818900ca 0x20ac27982fb0182)) (q (w 0x16fc411844b02aa 0x4ca18cc4330a96 0x13b410245e98362 0x114c1e183ec8bf3) (w 0x112c20a850504c6 0x183c11f80a68a0b 0x20c27883de847f 0xeec11f82570446))) (q (q (w 0x10cc5b283ed07e6 0x143211fc44b082a 0x16cc0be83df09d6 0x10cc02c83db0106) (w 0xb8c096417d882a 0x13c446f86450cd6 0xf0c26a84cd09a6 0x95c110817d07ea)) (q (w 0x105432584330086 0xfd2021c23f0896 0xa94278817d0786 0x10cc021860f0bda) (w 0x8fc22584150c96 0x17b427982048087 0x112c02182230c1e 0x164c2cd85950f4a)))))))) (q (q (q (q (q (q (w 0x152c2df88230632 0x23fc41540438866 0x1342096c5ed09e6 0x55441585810b8a) (w 0x3dc2a5859b03c6 0xa84102417d8896 0x112c0be87a5025a 0x152c02187bd01ee)) (q (w 0x10e2df88230866 0x4b62c784bb1055 0x165417d40438086 0x20c44e8a6082fb) (w 0x98c2a681010443 0x13e4110423f8972 0xa3c11f82218972 0x98c137803f08ee))) (q (q (w 0x7cc540423f801e 0xc66279842e85c7 0x153c40d43bb8006 0x205c21b8435047e) (w 0x10c2a3423f8086 0x8410f87f88867 0x1841128043102e 0xfec11f876f0866)) (q (w 0x1ac037806d07ee 0x55210fc59d07fa 0x14c1ef44d18cae 0x126c2318465075e) (w 0x134441582df09da 0x151410787d3096a 0x1840b7826304de 0x1bc036806b0866)))) (q (q (q (w 0x3c1fe83fb07ee 0x8fc3b780210ff2 0x87c3d28043102e 0x87e0fb857880a7) (w 0x98c25a844b07d9 0x98c25a83ec847f 0x10ce27986b885bf 0x205c21b82df0df5)) (q (w 0x118e22580c10086 0x1ac254823f00c1 0xfec1fb806f00da 0x304021881707fa) (w 0x11140498422847f 0x2f2423783df0bc6 0x1f4c032826308a6 0x195432b882b00c2))) (q (q (w 0x1bc036806b0ca2 0x4b41fe83fb07ee 0x104c28740938182 0x19c432d84b50a1a) (w 0x184403282571056 0x4b421284270c0e 0xfcc13185328827 0x10c40b8437086a)) (q (w 0x10d42098b150a6a 0x14c0218817086e 0x118c04984138182 0x12ca049c44b0826) (w 0x1434303861109f2 0x2c5421284270a1e 0x304225823f07e6 0x129c254806104c6))))) (q (q (q (q (w 0x1bc036806b0126 0x205c1fe83fb07ee 0x14e029812d0086 0x18609380a905d9) (w 0x843fc834515e1 0x1b40358a190ede 0xff41fd83f700de 0x3dc3de8043102e)) (q (w 0x432049c4b500a6 0xa030c17900c2 0x119403080a98896 0x3dc3de812d0c5a) (w 0x12d42dd849d00a6 0x199410240618126 0x14c32980610936 0x166c17d4061896a))) (q (q (w 0x186410f87a51046 0x20ac332849b08ca 0x3dc3de865302aa 0x5f4411409380a6) (w 0x24c0304127843e 0x194c0934061896a 0x24e02980f70f7a 0x1ef2093c58900a5)) (q (w 0x55602980f70326 0x16a428783ef12fd 0x15cc081844b052a 0x84207876f1056) (w 0x2ad432481550ff2 0x1b40358093024e 0xff41fd83f700de 0x1ef40968043102e)))) (q (q (q (w 0x2d24336805301ee 0x6cc0014093896a 0x67c0014155889a 0x127c1ef810d0886) (w 0x1adc31d86810d06 0x12d409684d11056 0x149a086c0930fa6 0x6c409b83a90202)) (q (w 0x20a080c4b500b6 0x127c08381798bd6 0x1adc35c810d0c76 0x404268882b0cca) (w 0x14c07b87bd064e 0x12d40aa80930fa6 0x16645734101825a 0x194c21c8435020f))) (q (q (w 0x1734102410d80a6 0x55408687a50202 0x12d40298653025a 0x103a080c0930fa6) (w 0x13dc287410d8086 0x26b42b583bd07ae 0x2d433182cb0a92 0x16b445d824d0502)) (q (w 0x12d4096864903e6 0xcac02d809300c2 0x205c010876f0f4a 0x14c07b87bd0086) (w 0x4043fc810d1056 0x1f4c0938ab5020e 0x1ac21c84350126 0xfec1fb806f00da)))))) (q (q (q (q (q (w 0x17e4029865307fa 0x206a030c0530ca6 0x10dc21a80610ada 0x14c3298043102e) (w 0x14e1a287828087 0x189424b857505f9 0x195c257845501e2 0x136426d864480c3)) (q (w 0x1b6269882480d7 0x10ca037c4f10a45 0x5c5cc40938bee 0x4065aa878081ef) (w 0x41e0f780cf0805 0x7e2086c1bb0b19 0x1432093c0090026 0x70c05d412d8886))) (q (q (w 0x12e021804a82ab 0x14fa0bec043138d 0x10c37141938086 0x7e6021871c8387) (w 0x1b82038c04300e1 0x10c36b42058086 0x8fe0218720843f 0x1b2a14ac0430da5)) (q (w 0x10c1ff42fb8086 0xf7e02188b487af 0x29a21b2c04306c9 0x10c53c43ef8086) (w 0x5ae021816a87ef 0x2f921fdc0431411 0x10c4d243fd8086 0x100e021894687ff)))) (q (q (q (w 0x2a12207c0430839 0x10c56144138086 0x10d60218c16883b 0x301221bc04308e1) (w 0x10c21444398086 0x110602184408853 0x3ca139c04304e5 0x10c36640f38086)) (q (w 0xd560218354888b 0x1baa11bc043046d 0x10c05244638086 0x4fe021813e814b) (w 0x6b208cc0430231 0x10c01e41ad8086 0x10e2ae87c0807b 0x1ea2232c55d0f1d))) (q (q (w 0x11be02181f30aba 0x7e21fbc08907ed 0xede1db81f98e1e 0x2d4a1c9c1890725) (w 0x13ac49b84e70ba6 0x1e111800688e3 0x126e16380f90c89 0x1412259c00f0b05)) (q (w 0x5bc131840d0182 0x139c5a9440d88ba 0xf04505896309d6 0x117c273881289a3) (w 0x26bc4b180f709a7 0x191c1e083f104ea 0x2dcc5d840f7807e 0x67c29b44d58c8e))))) (q (q (q (q (w 0x26ba26cc44f0366 0xc45a987cb0c92 0x112c001850d099a 0x1e6226dc807089e) (w 0x67403744f1868a 0x86400b889d069a 0x9bc16183f3077a 0x114c0b7826305be)) (q (w 0x86606084c10896 0x1c23884db106d 0x112c28680c1007e 0x36c19481328587) (w 0x6c422782c285bf 0x8821a6c4c1100e 0x9bc131849d043a 0x86610c84c10206))) (q (q (w 0x8742618c1d0561 0x1f5c03e860b0a2a 0x1a741af85d90b62 0x13ec31387fd0d42) (w 0x71436742218b8a 0x1a1c2e18127038b 0x88c5b989630ba6 0x8842914127807e)) (q (w 0x1a5c2608219034a 0x8862258671007e 0x11c65478a3307dd 0x106c26f822104d6) (w 0x9dc3c7894b13e2 0x16642c987fd0ca2 0x8945c786490f82 0x106c5f984e48443)))) (w 0x63c4a586e70c56 0xe7c1b083630826 0x127632884ad04ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117522257818525302825),(1,1153043564894748832),(2,216056316706820),(3,9445791439210440949862),(6,128657491853445),(7,15638241382),(8,1144045712696524903),(10,128657491853459),(11,128657491853475),(12,129757741752422),(13,869294245227552870),(15,468400752277372933),(16,5704785945),(20,70126147119328881896915096),(21,8338770590665645785251),(22,9002880403315805683860),(23,36724304899071363174214820200782700689),(24,121501739647029),(25,125358554259597),(29,14362927207),(30,35738289102901),(31,15369789542),(32,15772442726),(33,954862085572403252),(37,1697280615260121800708),(38,9445881518896750977126),(41,106115087376438),(46,968378385771700377),(47,696397),(48,36876037919385274512982041),(49,56628808589347),(50,17114718310),(53,9076897086833690034331),(54,9076897086833958805682),(55,8117553799511812604063),(56,222654191878160),(57,9076870068534930620518),(59,1144002826306986102),(60,74355837817346209709605008),(61,9076843043636752203878),(62,9076870068534930358374),(64,572013781484757033),(65,11678236816),(69,468396903785332753),(72,1148535015250239645),(73,9445881513949149929631),(74,486444288650321956),(75,9076626847212990832787),(76,1153043565163249809),(77,633902378359595186579071369408),(80,824254399589310608),(81,869295344739098726),(82,5704687666),(83,1071984267951915110),(84,140752388292768),(85,106115691372688),(86,117658147291287),(87,1144006672785088574),(90,819750800901554279),(92,5704687635),(93,783718705347706983),(94,3247009785483343634437),(96,1908838),(97,3099206139966084235268),(102,7859155249146438557843),(111,990910679572783237),(114,974901),(115,9408965512753543913662),(117,9408681751889541742758),(118,4501537039771236974642),(121,21103888019892889526475070759093157892),(123,8560320693277451157606),(124,16577388646),(128,959365687549272116),(131,69218862409250361008365700),(132,102265856499752),(133,1144036915261628574),(134,9076870066882777260134),(135,77078097816448050262253670),(137,9408794333625968820249),(138,15637749862),(139,77075773269958246540673171),(140,69824693100599),(143,828759099802157209),(144,75566940623001157109194899),(146,58337423097463289532391577),(147,604185772123488610947104571494),(149,7969952807180618244249),(150,1153042465383096480),(157,4362559543),(158,7748456757111532191891),(159,69825364418644),(160,1098999269787607188),(161,1148520721666203814),(162,1148517971879534617),(163,1144052309028421790),(166,46732801245209),(168,106115154387046),(169,6980149289),(170,783718705347731559),(171,1148542162075721830),(172,8449568161893159420006),(174,3691421737),(175,1062977070777917636),(176,128108473950310),(177,102266728611898),(181,302090316134973526648616796183),(182,745557),(183,16577650790),(185,38387748600715076633305108),(188,140203772854416),(190,16624427273292065200537604),(191,8560320691625230835845),(193,1112507869512106132),(194,9076626847213796245663),(196,17114783846),(201,3800475185030400983044),(202,1153061708178759782),(203,609136625364445089288950341687),(204,10805829789),(205,106114550341785),(206,10805829785),(207,12953329823),(208,7969817698090406273160),(209,1153052360450637993),(210,10805813401),(211,468429891147571236),(212,10805813393),(213,12953329821),(214,2109506786692902236419561869221906),(215,10805780625),(216,12953329817),(217,12953329809),(218,827433),(219,959372284820365376),(220,729663412841750553),(221,100616656707686),(222,77075773301490041740353689),(223,69826370822199),(224,1148545463496261734),(225,217706389553168),(226,108313372303506),(227,73753182891143744341843988),(228,572022027821924399),(229,94019519832167),(230,9408668240540568199334),(237,77380661420819880445460582),(242,824251651145801830),(252,178677753790540),(256,5071211541164949221318197744296099),(258,215507366297616),(260,1765480330611736622),(261,9003042532902391062676),(263,92919941062758),(265,96218610196582),(266,15235047526),(267,55617007876359857164681352),(268,8560320692724675321958),(269,100616522457190),(270,100617059360870),(271,224853215133712),(272,74054528735644244291256361),(273,16040943718),(275,2393542227302386215730607370190868),(283,31434469602905265302413336),(287,216061149134924),(288,2854842514969503425473633509995322051749134439),(295,108864805871761),(296,4501501009324950700091),(298,4990064553454429348398346990993526),(299,16040452198),(300,9445881521099733737574),(302,6913040437),(303,9076667383459068944550),(305,14430036070),(306,743151117483188232),(307,423386749323616326),(309,954846692409614360),(311,125908511146086),(313,3911092591379750338564),(314,125908376911974),(315,69825834000446),(316,69825834000439),(317,499956736397221924),(321,619039238505004813318645686374),(322,77380624464303882124263527),(323,140204175573094),(324,30240126844950),(325,9445881486460889350298),(330,220459195646028),(332,140202632290479),(336,1153061706299474022),(351,216057726263300),(353,633902075353241880948818886720),(354,609136625364764877852272533606),(362,40878466845031459660372780120577851494),(363,74357940975877835846017202),(367,65289853441459620326613142),(369,73752924434039987212853395),(370,57181383442473),(379,34088551759894),(380,1144045712696664167),(381,213862125879372),(383,860252403705200662),(384,531478637602889783),(385,69825834000443),(386,1130529414847176891),(390,1004350551364132889),(391,855785096552431766),(394,9003042556541085712517),(395,9002835366219215044756),(396,140202699399345),(401,77078097897519443577815218),(409,1044959372793659494),(410,130854165962854),(411,7822257244754672566313),(412,3959857178),(422,9371977397880216141888),(426,35738087759897),(427,9445777926760882086064),(434,477432693832450124),(437,292180448849497571751750869017),(438,73753219712565500489924735),(450,378340305407344664),(453,4649079464410648657936),(454,1099008066819752038),(457,1153061709118423142),(458,1099008066820087910),(460,7121267469050499432550),(469,108312768168068),(470,109412279795844),(471,116009349562500),(472,124805442584708),(475,3911115113777477492740),(477,77380661267705740727296160),(479,1026937271796375576),(481,128657491927237),(483,140203102093414),(484,864793387331919908),(485,1026937276964839556),(487,21878194247),(488,21878325319),(489,1153061709117907046),(490,70124449807177977076711526),(491,222658218901580),(494,1108014716520022118),(495,3911115109377417396240),(499,74355690229874573739974759),(503,1783495275789672464),(504,125908377051238),(507,288255667133988873),(508,98531808198624665059770403),(509,207183726814363664),(510,405365752267677726),(511,207183726814363657),(512,4362526767),(513,427877702889226264),(516,7932955736791659724953),(517,4538430527368699109414),(518,14430150758),(519,1783461189653897241),(521,1765446791144415257),(522,1777877),(526,38387305887873854989656080),(529,1153052362061488304),(532,3911115109377081909266),(535,12953460894),(537,1153061708312854687),(538,8523563092),(539,454910294695854096),(540,27381309530),(541,14499532685342140456964),(542,17249067201),(543,14564368537),(544,3244117),(545,1712333),(546,3837215527698396643352),(547,7084410014100092207265),(548,75566940623002805772632227),(549,209),(550,1712273),(551,2105537),(552,26642653209),(553,15772344422),(555,65288746528713412728389734),(557,4362280977),(561,3837215530447645515800),(562,116558702567489),(564,3247018808627530489881),(567,69218825335588534968811560),(568,4685765763336178573337),(571,1071984269831364710),(573,9003074083387744747622),(574,14832803997),(576,70126147114825282269544600),(579,990910679573102740),(583,74355727132375418508853392),(586,6789163018732612821094),(589,75566866754951270469378150),(590,314467601018373019929741230105),(592,9445881521096176820326),(593,70125667467945914978197589),(594,74357387276285060783947878),(600,14564384981),(601,1099008066820014182),(602,1777879),(603,14564384921),(605,2105599),(606,14832738461),(608,1777817),(615,1076430138118160446),(616,76775792601597944916516990),(617,125908779991253),(618,8560320698775345209508),(619,8449437544858776797320),(620,1044949475712573542),(627,14832853205),(628,14832853149),(629,14832804045),(630,17114587351),(631,17114587355),(632,139650930221182),(633,17114587295),(634,968389380887748710),(636,14967038111),(640,50033685340228),(641,1576329145188302878),(643,14966988961),(644,14564335777),(645,14967054497),(646,1153042465383121056),(647,1153043565163249872),(648,729669461565677652),(649,1153043565163249824),(651,1153043565163184288),(652,70126146975197199670255779),(653,1144036915530088606),(654,77379812740001847326671024),(655,1062975420436258964),(656,1153061707574919358),(657,999920078052524192),(658,140753462141133),(659,106114751733918),(660,455617249233495442757501714565),(661,69825297080375),(662,73753109117679898526916813),(663,572022027553349663),(664,1153042464846127257),(670,815240603533221972),(673,14499618279578013556770),(679,51682885673030),(680,8449433037409784873062),(682,3556974611),(683,74355948493304303560368272),(686,116556756066369),(688,140753327947952),(692,1062977070777794724),(695,553993337607725124),(696,140754603040983),(697,9003042532902390931589),(701,609122116668419432823647404168),(705,9003074085041038983270),(706,3557105699),(707,1153061708111528038),(709,8449437548707738624102),(712,1031423831544315944),(715,495452590638030889),(719,8523522113),(720,69217755442460957411967078),(721,7010591510958326489190),(722,129757741859029),(723,1108014716520284262),(730,9445876976813008363623),(731,8560320693277451124884),(732,1076430138118160478),(736,633895425966095133300089168030),(739,876645),(742,140200686117008),(749,140200551866512),(751,1648378493627318318),(752,1648386740300103726),(753,140200551833744),(755,12819243169),(756,7969862735735947444372),(758,11879653534),(759,55617340025843423485517960),(760,108314177724548),(762,1153051258791469201),(768,9002835366218879410324),(778,54429986775078),(779,391847256132993049),(782,6980149316),(789,459406197741830160),(795,77076953929147253691629712),(807,74357387487971836664553625),(812,572024229798092847),(815,67103352950386161659338793),(816,7859263336088862007444),(820,828762948092854430),(821,73752592536779443454517410),(837,828758000290529438),(838,67076987985997),(849,125358553686100),(854,9003002017000364482581),(860,1153061708313116862),(861,3557105684),(867,77380661420849018376011920),(868,4021768548372814381060),(871,108312969625746),(872,6778748987),(874,8523710556),(877,9445804952208547569861),(884,77075773324007489383063655),(886,7010591510957521100953),(887,4685968438514153873433),(888,77378373727311667630702736),(889,486445941139087396),(890,531457195314110505),(895,56524071293054690513903766),(897,218258762801170),(899,70126146975193350909665413),(902,9445881521098995540151),(903,3252549),(906,3252551),(907,26642923591),(911,141302546022500),(913,127558718431396),(918,1648386740300103743),(919,1144003375592931454),(920,74355948497810652570968227),(921,1026909785281298532),(923,1153061709118160998),(925,89070912028804),(926,8560320695476474380436),(927,963859390498111574),(928,140203101831270),(930,125909316288644),(937,954852191243370580),(938,810737003167514676),(950,729666712316706840),(952,7932955738440927092889),(964,864780198695960640),(966,128657491853468),(979,35738087776304),(989,423386199433338905),(1002,1031445275444158612),(1012,6913040420),(1019,1053962173800874068),(1028,34088551882774),(1029,1026913084486623269),(1030,8707894651364685938852),(1031,9003078578194030895252),(1033,1031445275444158674),(1038,531458844850053158),(1044,463904850170945558),(1063,3468384250457521315862),(1064,4058752127206357917737),(1068,125355600289829),(1069,884795),(1070,224852409729028),(1073,1941626),(1077,4353827965997123420182),(1078,3691421716),(1079,3959857188),(1080,218255339962372),(1083,77379960349964539975245969),(1085,59380540940329),(1087,3959857172),(1089,8560118005452541993105),(1091,463904850171019305),(1092,9445804936811626053724),(1094,6778429490),(1095,3557179433),(1096,1810540),(1097,1941725),(1098,4058752127205888016406),(1099,604186980938614244832480403494),(1102,95668116070537),(1103,34088551882790),(1104,35667370430758769427669033),(1106,1004372544080232558),(1109,69823350890544),(1116,9445804950007913652393),(1117,1031423831812915353),(1119,128105185050676),(1122,7859114700806403817619),(1127,8707908163813305417941),(1129,7859141738347287961736),(1133,107),(1137,869295345141883030),(1142,30240126828564),(1143,50583374045204),(1146,9076626847213192241302),(1147,1044961022799683748),(1149,139650930270334),(1151,1040485),(1153,8191345281055680061594),(1157,9408668240540568117398),(1159,70126146975197199200444552),(1160,8560118008751278309512),(1162,55617007930405251917725829),(1166,827484),(1167,6899911046515867852950),(1168,1148520721666203798),(1171,9371810715761507786807),(1177,1062977070777671843),(1179,1062977070778040533),(1181,106115020029976),(1182,753715),(1183,69822948237334),(1185,9445881511201578803369),(1189,1040492),(1191,59380540940324),(1200,1098995421160874117),(1201,1099007517265797316),(1205,74355727132375419582750886),(1212,73752924596188818204934349),(1214,9445602264932320223377),(1217,7932928714643804045465),(1218,3959857193),(1219,9003056068993060470917),(1220,1837523628649390084),(1221,571992890495377430),(1222,9076653869361651851427),(1224,10805059632),(1225,729669461565677620),(1226,3247009808025748152345),(1229,860279345967980594),(1233,17047142519),(1235,1144013821423296638),(1236,463906499706937385),(1239,134155788370125),(1242,128655344148651),(1244,1144031415488389246),(1245,6778478645),(1246,4362412064),(1247,391847256133091353),(1250,454893802491289620),(1252,3691421732),(1253,50583441154068),(1259,50583374045252),(1260,69826907979838),(1264,6778445877),(1265,1144045712361414830),(1266,1062975419295539364),(1269,9445602264933326987424),(1270,9445602264933259878560),(1272,1040476),(1274,50583441154116),(1276,1810559),(1277,62870636635070971071570060),(1278,55529028624425),(1282,38387305910397901178519568),(1285,125908847091925),(1286,12818325545),(1287,46732935602201),(1288,1153061708850094270),(1290,7969822195093433688212),(1293,387348602898497540),(1294,46733204037657),(1299,117657945448533),(1301,48933972172853),(1302,102266796204086),(1303,8449410519962276364451),(1304,46732801359897),(1305,218256615219225),(1311,9003002018649834152084),(1313,9408708776785907941536),(1316,1130524467246309524),(1318,69822948237350),(1320,8560118005452542083217),(1321,1053962173263855674),(1322,4362584105),(1324,83021651206199),(1325,1053962173263904832),(1326,1053962173263806516),(1330,1053962173263822902),(1331,609131183648982553635815882901),(1341,572024230804463647),(1343,396363501956341780),(1344,9002839869818506780819),(1348,69823350923305),(1351,35736879570961),(1354,51682885672982),(1356,468396903650959368),(1357,1148524020133961894),(1358,572022030170857531),(1361,116561186037844),(1365,468404601037856803),(1367,1112484776747786402),(1371,1810554),(1375,9408663734191557648528),(1380,7859128216003466666008),(1381,3984965149812410720297),(1385,116560783384660),(1388,571992890495377446),(1389,1769961385082691605),(1394,1765480329537863710),(1401,6862936449039901311034),(1405,9371761230047717007486),(1408,7969822189595405746312),(1410,572022030170857527),(1412,884787),(1413,827445),(1414,6980149301),(1417,139650124464186),(1419,7969822190145161576581),(1420,7969961814379738636420),(1422,990909029164458132),(1428,1148555360443310255),(1432,1067478470241067140),(1433,9371761233896812986494),(1434,9445777915215808602288),(1439,9408668240540568248489),(1440,77076917049169904617586839),(1447,55616823422429918951276689),(1448,9076640358562769789097),(1449,1144042962843959422),(1451,99517077078056),(1454,9002826357370692771973),(1455,70124486763723117422739619),(1459,463901001746030614),(1460,1148548759414038623),(1462,6913040425),(1463,9371972910221762240575),(1465,1099007517265797284),(1471,1941631),(1475,1148553157863170223),(1476,73753109104164151171391636),(1478,1053968221517553861),(1479,1026937274548166740),(1480,995412078766850101),(1481,1026919682362122292),(1482,532372252379549026161985265815),(1483,531454995149824019),(1485,75869098223371226418159803),(1489,1031430429688012966),(1491,4353679326865300561939),(1492,69823350890537),(1493,1053962173935091798),(1497,57430765657765662059315344),(1505,1053967671761666148),(1506,105565667106880),(1510,9408668240540568117401),(1511,7896021708000048857174),(1514,55616823408919120069165201),(1518,855785096552300583),(1521,609131788111892360949530804372),(1523,65289927187904619238072468),(1524,1031443076219535558),(1535,65288783422205408773832849),(1544,3732416506929425325266455986593936),(1546,99516003336216)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x169c36783db0341 0x1fac07c8335024e 0x88c1af83590fae 0x13041cd896316e6) (w 0xa4c4f8849d0ee6 0x88c2e9882f0c16 0x164c110844b08a6 0x1ff42cc8225171e)) (q (w 0xf6e52a87fc8343 0x191419e84670389 0x3e4167868900d6 0xd7c1ac87d70fd6) (w 0x159c2b283db06a2 0x1ff42c9894b0b8a 0x8844d781a10fee 0x16641128b8f007e))) (q (q (w 0x252c10f84388343 0xd8c1b084c3151e 0x114c24e882e838b 0x19244d787f70536) (w 0x27c41f78a330f82 0x9dc0e2803f151e 0x87e23887fc838b 0x1ff413581c50d45)) (q (w 0x1f04324838c838b 0x26f411b846303a2 0x19c434785c50536 0x1ff40e28111077e) (w 0x3e408641c58342 0x174c2ea87f6821b 0x1ac42f6860e8443 0x1a9c305423789e6)))) (q (q (q (w 0xb4c2ab42cf8c22 0x13c02a87530bc6 0x199c0de8325049a 0x199427686b6837b) (w 0xf6e2d78560867b 0x10e622685090de1 0xa238c3410fd5 0x112c1f9449d889a)) (q (w 0x136e1a187c087e7 0x136a282c29b08c6 0x68452a8505043e 0x13bc1c9421f872e) (w 0x20a282c68309b7 0x27620cfc19f0366 0x2a8c3fe45098ca2 0x14ce55f87728a2b))) (q (q (w 0x14d61c884f30d6d 0x1fda212c42509ed 0x65404d86830d02 0x1faa0cac0650182) (w 0x13de347867715a6 0x147229bc8330b9e 0x250a29fc5af0556 0xb1c5e645458b5e)) (q (w 0x10bc1d084328a8f 0x152e11281128867 0x26bc2e985050fed 0x14dc01f8649032a) (w 0x20da282c189072e 0xe5c282854d838a 0x160a282c7a90a2a 0x1941e3800f0db6))))) (q (q (q (q (w 0xf4c25081da8a2b 0x14542e987f70d06 0x14dc01f8649135e 0x7cc5bf847a83b7) (w 0x11ee29b85050c92 0x20dc2a581db0ff9 0x4e20edc50508f6 0x83c3a9447b834a)) (q (w 0xcac18a84951502 0x128601f864903e6 0x20dc3418a0d0e6d 0x19241c68221038a) (w 0x12843d48aa30ffa 0x71629b81db0ee6 0x65411084670645 0x2a8c01f86490312))) (q (q (w 0x7dc0f78753059a 0x1ea42a68537038a 0x76c3b98aa30942 0x87c3c741958a6e) (w 0xa120e2ca890fd6 0xb642378b730896 0x16a40ca86970c92 0x29543fe8b7f0a6e)) (q (w 0x1ff456987eb06b2 0x182414789e283b7 0x2a8c0ed421f8ace 0x2ac082830e83b7) (w 0xa9c157842f02aa 0xe041c1868a820b 0x8860f982ab0752 0xa1635c8521112d)))) (q (q (q (w 0xe2c102843b1129 0x2aac46d835d0112 0x29542008235003e 0xa6c2cc8207073e) (w 0x2b4c09d87ea840b 0x145a147caa30ffa 0x1adc2fd866f156e 0x62c52a83510d72)) (q (w 0x2a8c3fe829b073e 0x20dc14787d70cce 0x14dc2d587a903b6 0xa9e0ed883709da) (w 0x1743378685066d 0x62c52a83510d6e 0xc8e333829b073e 0x6f421dc54b0ee5))) (q (q (w 0xc7459f8637055a 0x14dc19187a903e6 0x2a8c3fe81db106e 0xa3c3eb82a7058e) (w 0xc8e18e8876854f 0x76c41b84ed054d 0x159420f8606854f 0x1a0c4d787f688cf)) (q (w 0x76c41b846f8d02 0x128629b86490c72 0x4282c4bd0fed 0x2b414584ef0f1e) (w 0x1adc1208311063e 0xe7c0c58a5506a2 0x1924112829b0176 0x1f5c33382c70a6e)))))) (q (q (q (q (q (w 0xa9c0ed8837051e 0x2a8c3fe84a1032a 0x44c1918532815b 0x24cc16380ad0f52) (w 0x199c04d85eb0bca 0x1f5c0ed88370942 0x14dc55187fd051e 0x13da04dc5370b52)) (q (w 0x20a04dc09b0b8a 0x3fc09740ad8352 0x16c3d387d7064a 0xe7c3b980b30316) (w 0x1f0415b835505ba 0x2ee2f682930136 0x6f40fe889f0fad 0x26c3e081d1048e))) (q (q (w 0x21bc3b9805b0b56 0x45a089c09b0f82 0x243c0fa87530a22 0xd4c3eb81bd064a) (w 0x16c2d5878f0226 0x3ec10b41138ee6 0x92c3a985110422 0x45e192890f0e0e)) (q (w 0xd6408b803d0fad 0x1dcc02d8113106e 0x2ec2d5809b0f82 0xd543e040bb8f1e) (w 0x20ca05dc0bb0136 0x26c3e087eb1376 0x223c3f587a90176 0x26c3e087eb056e)))) (q (q (q (w 0x44e4f088328177 0x45e2a880fb0b41 0x2e3c0d08741106d 0x2e43814195844a) (w 0x192419582e28173 0x9c01282e0837b 0x2f5409e808283b7 0x1cba09ec0fb018a)) (q (w 0x22ec01f820f062a 0x85e0f98649037a 0x15cc12482a50169 0xcac005804f0e0e) (w 0xbb205ac1f30c92 0x1cbc1658241934e 0x6f40f98649016a 0x85e19585ab042e))) (q (q (w 0x260a104c23f0411 0x268c0dd883f058e 0x91e19586530caa 0xa2e10b85cf1091) (w 0xa4c3f087a70fe9 0x9341ea88070686 0x14ec0e88115068a 0x212419585590abe)) (q (w 0xa2c3cc805b042e 0x84e10989108517 0x2ccc2f680c71601 0x16c19584950496) (w 0x85c42485950b26 0x4e403b8082854f 0xa9c1078afb1602 0x21242ca8213048e))))) (q (q (q (q (w 0xcac02d8593042e 0xfd203bc28b0982 0x11ea107c5af0896 0x1304107421381a6) (w 0x1de02d80770766 0x201a107c2130f31 0x13c44034213868a 0x91e09d8b12842f)) (q (w 0xa2e27887e1100e 0x10e2153c1f316e5 0x26e418b42e3889e 0x85c01088370c96) (w 0x1de14580770efa 0x21242e7885b1625 0x19aa03bc07703e6 0x85e3258013082a))) (q (q (w 0x6ec141858b12d5 0x16b447b428381f2 0xc8e02d84568517 0x112c0d284c10a19) (w 0x5f438a83f887ab 0xfe607880ef0386 0x472161c4a70585 0xf21fbc11b07ee)) (q (w 0x6c41d4443986be 0x5743c04457889e 0x12fc09c447b867e 0x7d418a449580b6) (w 0xa8e151819a862b 0x58e0b1833f1789 0x1286112800f01ed 0x292278c44b0c0d)))) (q (q (q (w 0x27f43ca40a5856a 0x3b633c80ec89ef 0x1e1456c847b0f0d 0x13dc2508081040e) (w 0x1286052878f087e 0xaac1228647043d 0x9cc2d5878f089e 0x27840eb88db0f2a)) (q (w 0xb7416d802303a2 0x252c20d85c5056a 0x75e196869713e2 0x1dfc0eb84390f0d) (w 0x2341fd41d78942 0xe7434f85dd0a5e 0x195c1af82771156 0x13f40b5408d8ce2))) (q (q (w 0xda415e893f0a56 0x252c20d808d02c6 0x75c3c0811113e2 0x130450a408d8ce2) (w 0x3c449f816282d7 0x9da0ebc08d0ec2 0x11a437782f70aee 0x3c425681d706be)) (q (w 0x12a0ebc08d0ec2 0x46c01382270112 0x265405f88ed023a 0x12b4078865708aa) (w 0x16b42db4027856a 0x12c44687948097 0x7443c782b5082a 0x262c1fb80b30efe))))))) (q (q (q (q (q (q (w 0x20241b8836f004e 0x3c425681d70f02 0x1e52025c08d0ec2 0x12c4fe820704ea) (w 0x9c3c7828903a2 0x3c4404837106de 0x75c3c0808d0ec2 0x75c3c082b505b6)) (q (w 0x145c0c3851a804f 0x1432025c4050886 0x61e20a811b8896 0xcf20ebc44b0a2d) (w 0x6bc24e42278bb6 0x176c1488446848b 0x113404142738bc6 0x26413985128513))) (q (q (w 0x199425b833d0d66 0x2e605c844084e7 0xeba148c4df0a45 0x674041436988c2) (w 0x16b439e436f835e 0xebe192845686e3 0x16c1558243060e 0xe9c08f4307864a)) (q (w 0x16c09b411f864a 0xdfc4be43a7864a 0xc1e08f8307157e 0x16d2092c2a30249) (w 0xc944f580ab0742 0x28c08f8125060e 0x16c2608136823f 0xa8e2d587c6824b)))) (q (q (q (w 0x12e033842d0095 0x8ec02a80ab061d 0x12a183c11f064a 0x113c17189fb02b6) (w 0xc94183812f006a 0xaa408f88e30336 0x23fc41d40358156 0x56e017850c8097)) (q (w 0x93a154c37d0dd9 0xd2171c0830076 0x8e41d74035896e 0xdfc01a4307823e) (w 0xc94108819b026e 0x1b3c1714035860e 0xd407d80ff0206 0x47c0518211041a))) (q (q (w 0x149c2d7824a806b 0x16c01a83250552 0xe1c5b9825a806b 0x3fc0c2830f0c4e) (w 0x28bc28c827f0bda 0xc94168820d03da 0x47e1688abe8147 0x5260a4891f0105)) (q (w 0x2c41c386350625 0xb4c48f81490106 0x15408f873e8293 0x1574417411f809e) (w 0x20c37f873e8337 0x33406a8bd5122a 0x92e3c88325123e 0x192410580db0335))))) (q (q (q (q (w 0x20fc02580350ffe 0x154c25f83be8097 0xd43ff883f0222 0x1a840e4840284b7) (w 0xadc1ac867b0ca2 0x12c58687c28393 0x9fc2ca832284ff 0x154c1df80d504b6)) (q (w 0xd43ff883f0222 0x16ac0bf425b8f22 0x20c2d58a5082ff 0x8340f685490056) (w 0x92c07f817f0e7e 0x66c0e487ed019a 0x12c3e1825b1076 0xc94088883f0f22))) (q (q (w 0x14a2015c0350ffe 0x21bc3e1404b864a 0x1a2c2b182ce82ff 0x3ec03a82ad0626) (w 0xf8c39f8abf167e 0x16b448783c50be2 0x45c01d864f064a 0x726015866700b6)) (q (w 0x18bc16983150e7d 0x7241278abf0c82 0x16b408b890f0076 0x726015832500b6) (w 0x93412482810095 0x93c16d81d10f22 0x55c3e1873f0076 0xacc16382d305a2)))) (q (q (q (w 0x16c01583250c82 0x93c01d81ba8097 0xc940258abf039a 0x192c18b404b8056) (w 0x12e2d7804a8497 0x93600488d30795 0xc4c11e8239059d 0x107c213866701f6)) (q (w 0xb4c55f8055049a 0x12c19281c90056 0xb4c07d890b0cd2 0x19a20e4c02b064a) (w 0x12c0e486cf064a 0x8e60158abf00ea 0x8e418489150f21 0xc9410881c90756))) (q (q (w 0x18f435a41c98096 0x15ec2fe86050bc6 0x9241218667055a 0x72404b811f0d9e) (w 0x12c0158667064a 0x7445e7817e8097 0x47c07587ed0af6 0x12c00982d1041a)) (q (w 0xae0158667064a 0x12e3c0899317a9 0x4d208fc4b917cd 0x40c192804f0972) (w 0x1e24169811e82ff 0x40c47a803502fe 0x1e1a08fc3250cda 0xac08f8035018a)))))) (q (q (q (q (q (w 0x1e240688786818b 0x23d401a811f018a 0xac192866d0206 0x13e40d78bb2818b) (w 0x12dc58c849f162e 0x40c19284090c86 0x4da08fc02b0cda 0x72602a817f835e)) (q (w 0x40e0158103074d 0x62c1a8839d0189 0x1f2a062c11f0206 0x312081c7c10aba) (w 0x1a2a015c02b0972 0x1d5201cc24f0072 0x17b4062c0a30e0e 0xc94062411f864a))) (q (q (w 0x7b45288abe818b 0x1d54151832505a2 0x1f2c3338553012e 0x12c55f4239864a) (w 0x8343aa82d301f6 0x8e619287cb0472 0xc9415180a30095 0x13041f9404b8aa6)) (q (w 0x139c0a7423d80b6 0x12240a481a5033a 0x32423088c50266 0xb4c021843f0c8e) (w 0xc9415180a30eaa 0x10e11c804b0aa6 0x3ec07f82a3023d 0x24a021c5530086)))) (q (q (q (w 0x40c2b484bb0722 0x2c5c097843f006e 0x31408f80ff033a 0x242a983250546) (w 0x2602181f5009e 0x155a021c23f15c9 0x90a025c6430c6a 0x6bc04182110bda)) (q (w 0xc9421f8b010272 0x137c36887b68127 0x1b3c0c1848716a2 0x243e3800b0126) (w 0x6bc041813501f6 0xc9421f8b010272 0x24e47f87ca8017 0x3163aa82d1157e))) (q (q (w 0x4e407d81af0016 0x243e38325026a 0xd1a005c05b087e 0x4dc0ce8083123e) (w 0x10fc01a83250392 0xd602d800b01aa 0x2c06c80c90189 0x146a062c0090f8e)) (q (w 0x19c29184050d52 0xab404e802f02b6 0x24a017c44d087e 0x314017898d0cce) (w 0x16c01a80ff0246 0x36406480d50eaa 0xac24883250016 0x1f2a005c0090f8e))))) (q (q (q (q (w 0x44400583bf0976 0x13cc0bc402f8012 0x178c31e86b50d6e 0xefc3e58667157e) (w 0xbc00481110016 0x274019824e805f 0x7942f6844d0076 0x24005802b0922)) (q (w 0xbc0d7805500ea 0xc3c08780a08013 0xc9455f85e30c82 0x6ec07c802b0922) (w 0x1d40bb8c108017 0x2c40c0830e805f 0x4c03f8635155e 0x15742f9809a8027))) (q (q (w 0x1cc05783bf0aca 0x604058863f0c5a 0x4c18983e706a2 0xfa41f083eb097e) (w 0x31c017812f0266 0x151c07f82c70222 0x269c0994013863e 0x5ec07f84c1005f)) (q (w 0x902019c31f0a8e 0xc4c31380f902aa 0x1fc1638033061e 0xce18f854701fe) (w 0xc3c189815501f1 0xefc0f78752806b 0x4cc02884bf0aba 0xb1c08882ed025e)))) (q (q (q (w 0xcc00980ff063e 0x36c232401382f6 0xcc009806781a6 0x192c32483be8027) (w 0xd403382ec8127 0x44401980930026 0x3fc03f831f058e 0xc7c1638be28027)) (q (w 0x994022820e8067 0x13043d9859b063e 0x19e3138240806b 0xa34041889d02fd) (w 0x77c11840938616 0x19c188409d8b36 0xb1c14d809d03fa 0x1ecc01a8a0d063e))) (q (q (w 0xc7c1638240806b 0xd445ee822e80cf 0x62c097839b008a 0x1cbc14d80fb073e) (w 0x19c0e881ef15f6 0x19242b987b3063e 0x70201ac0351092 0x16bc11e40458182)) (q (w 0x1ae03584dc80cf 0x183c30885bd05f1 0x2be0cf83a8813b 0x10f405740b1889e) (w 0x3165a08920815f 0x2c42e686b10939 0x32622785eb033e 0xb5a06cc43f0bd1)))))))) (q (q (q (q (q (q (q (w 0x12ec39b40418082 0x24e2608092821f 0x10541f8803b17d1 0x12ec19e411f8896) (w 0x4be2a4828a8247 0xae415d81db0d91 0x4d616d81a70de6 0x25c03c84a514a1)) (q (w 0xc9407c81610376 0x4de25d82a080f3 0x1c320a4c685021d 0x18320a7c6c10d02) (w 0x1b0435584f3085e 0xa640cf851682ab 0xb44224415b8d82 0x6ac23e818682c3))) (q (q (w 0x113c1ed4177889e 0xb1c59f80b082f3 0x115c2a3842e82f7 0x1664450417f86fe) (w 0x13ec29141818cae 0x6761a080008307 0x8ca0e4c2c1174d 0xee200ec01d0046)) (q (w 0x19435e402383f2 0x7963178a3e83b7 0x135a0fcc021077d 0xa107c32b00b6) (w 0x1ab4565422f8bce 0x9142ed4239938a 0x90620a84d2847b 0x148a121c4bb0ae1)))) (q (q (q (w 0xf52122c50d0d52 0x13cc14442498976 0x9360cf85130a1a 0x147212dc3c10965) (w 0x112c1208a0b0b52 0x9fe43d879a84cb 0x2b2097c1ed025d 0x30543b240ad8332)) (q (w 0xa0638b81c283db 0x189c11ec23d0d6d 0x843b242898c52 0x2972146c7c10517) (w 0x13b43e542a3897a 0x19c3b242a991fe 0xec102879b028a 0x13b425d87c30e6e))) (q (q (w 0xace314869705de 0x137c25d8099044d 0x1a543e584b10f6e 0xaa447f864d10b6) (w 0x26631485530b9e 0x17ac24f82891729 0x1d9419e86b3096e 0x40c01084ed0976)) (q (w 0x2643e386470f82 0x18b4314862705de 0x19c3cd40998f72 0xe4c113c03b040a) (w 0x12ec3e1855d0c52 0x1f0401087650206 0x3d41fe839a8513 0x13ec1598a9506a2))))) (q (q (q (q (w 0x40c0b6805f0512 0x91207ac7c30f82 0x11340c58765087e 0xd442ed839d137e) (w 0xa2415986b68513 0x1edc26f861f0976 0x216c34a868f0f96 0x191c3e385cf11fe)) (q (w 0x189c04c87c301ea 0xa04cc7b90c52 0x13141fe40f586de 0x27c41ce8a7b0ba2) (w 0x19c44a585091156 0x1842154c65706be 0x13b435b80030bce 0x22fc25d844b096a))) (q (q (w 0x17142e7866f0cca 0x27c434a86910f96 0xade25d850e8567 0x282c225810309da) (w 0x40e25a85cf0f8e 0xade276844b056d 0x12d4081894b0f96 0x1ee43e182b309be)) (q (w 0x130420a828c8207 0xe7c1ae83fc851b 0x2a5427242b3873a 0x1f2a15cc16902ca) (w 0xff445587810492 0xacc20987650572 0x40c11f82950e4e 0x137c3dc840111b6)))) (q (q (q (w 0x1f1c45f88ce852b 0x1f0434785c50b9e 0xae626f816d0992 0x2b410285450f35) (w 0x12ec144850d0e6e 0x1ee4081828d0896 0x187c33787b70f96 0x1e0421a868f10b6)) (q (w 0xa5427185d10f82 0x1ee414684df0572 0x145411387648513 0x8fc15984bb0826) (w 0x173c2e886750f8e 0x1a5434887cb0b8a 0x264200828913e2 0x1ee446d81030922))) (q (q (w 0x5a40b2884e8133 0x5960d88a428207 0x5a64f884df0281 0x3e40dd858b04a9) (w 0x162c2d1410d821a 0x956329840a844f 0xa2621e844b0775 0xa363ba8021105d)) (q (w 0x212210ac2150761 0x29a14ac83f04de 0x1d0441d826300ca 0x843bc42b98b26) (w 0x3400a83ac8577 0x105407b42c1802e 0xb462258530859f 0x47607884ab0239)))))) (q (q (q (q (q (w 0xf0422f80cf06d9 0x20bc5d581590b4a 0x1ec3248333135e 0xa542c983dd007e) (w 0x81c0fe859b0572 0x171442d816282b3 0x5640b7882f0b4a 0x2bca0acc207007e)) (q (w 0xa5408c82d3867e 0xe5c0ac859b0572 0xb4a0acc20703fa 0x176415c8295037e) (w 0x166c41d8263014e 0x7f42c9820702b2 0x166c131883a82b3 0x2bcc1a0847a837f))) (q (q (w 0xa543388593032e 0x7f4103859b0572 0xfc4e487c685a7 0x166c114820705a6) (w 0x27243e142d382b2 0x8a40ac82d302de 0x133c0534159840e 0x164c40181bf16de)) (q (w 0x166c15c82950ce2 0xae45d48294837f 0xa5610381fd0b36 0x6fc14a826f0ffd) (w 0x81c32b82ef02b2 0x1334001415983fa 0x112c26084d905a2 0xf4456d8712837f)))) (q (q (q (w 0xb0c078886b023a 0x7fc1a688370efa 0x7040ac8657045a 0x164c167803f03fa) (w 0x110208ec225040e 0x195c43583d10e2a 0x8b60ac84a9040e 0x3b42ef85430e69)) (q (w 0xbd4179869f0c4a 0x8b4076c6710cae 0x81c0ff820308aa 0x1f02116c1590b36) (w 0x474116828f1392 0x894167844b09b2 0xe5c10385930452 0x10c54a411d889e))) (q (q (w 0x236c0b6835d05ea 0x4744038a5500be 0xfc0fe85930382 0x240a114c159040e) (w 0x1f8c4eb814b09be 0x20c1af83b314b6 0x21434f8583135e 0x88c2f986270c6a)) (q (w 0x1ec31585d904ae 0xf3427d84ff014e 0x3b449f886b152a 0x80c0fe82290ce2) (w 0x166c32b859303fe 0x115408e8207007e 0x3d2042c1590952 0xbc41b5876b0982))))) (q (q (q (q (w 0x176412b869f06be 0x2a541e684fb014e 0x19c422580ed10d6 0x81c0ff820303fa) (w 0x11542cd86570b26 0x140a076c1590952 0xf4438a872b06ba 0x2d4a0a5c4c3040e)) (q (w 0x88c313814b135e 0x2a541e680a700f6 0x201c52a82f510d6 0x195c254808501da) (w 0x7f42c981c102b2 0x1ee08e8207007e 0x47403d82cf0329 0x81c2c981fd044a))) (q (q (w 0x13ec25d839280f7 0x18e40ac84a904ce 0x19405383cd0382 0x2160fe8593040e) (w 0x3b611582f50735 0x13ec31182ff03b5 0x195c0768499092e 0x70431c818902b2)) (q (w 0x81c03280a7079a 0x52053c1fd0b26 0x179c12284ef09d6 0xa8439b8393042a) (w 0x1de422584bb12c2 0x2e3c05384a7095a 0x5642cd8225010a 0x18e40c483dd050e)))) (q (q (q (w 0x81c2c981c10c7e 0x962042c07b03fa 0x200a053c1890d82 0x70431c80a7010a) (w 0x166c2c9820703fa 0x8ac1cd408580f6 0x1ec04282ef16de 0xc345c740a78b36)) (q (w 0xb440c385170ef2 0x3ca076c44f0896 0x106447780250b96 0x3ce32b86d513ae) (w 0x3cc5c78177004d 0x200c26c80ed09be 0x214424844b014e 0x164c2cd815900f6))) (q (q (w 0x1ee10381ff044a 0x3d2042c4ed04e5 0x9401140a78896 0x27d44e586730832) (w 0x8e0b686910d2a 0x96156844d0c15 0x137c076c4151025 0x23fc3bc86710d22)) (q (w 0x18fc2d240f384d6 0x1de44a585c501e6 0x9da079c26b11fe 0x3d6338865906c2) (w 0x4761da856f0d19 0x52e0fb800f130d 0x119a0acc0c108ed 0xea0cac00f0baa))))))) (q (q (q (q (q (q (w 0x8ba0e0c3f5096a 0x76e276833d096a 0x7fe22580c109b1 0x552101c0f30ed5) (w 0x67c59482990a0e 0xb6409d81ec842b 0x8a649d876b03db 0x74061c1c90185)) (q (w 0x8a40ae87648457 0x7e00f8a1a8453 0x7c138829d0501 0x15fc2a080f101de) (w 0x2e5c0c08851112a 0x8a410385990cae 0x8a61a287c6803f 0x1f02116c59910a1))) (q (q (w 0xf543c3422f8136 0x16a430842458062 0x225c21942598896 0xcfc3f68081107e) (w 0x19240d883290752 0x21441a881810a72 0x99e2cc8207003e 0xa6c4de83ff0469)) (q (w 0x1ffc135c35b0b32 0x22540b8811104ce 0x1664103801f10a2 0x1ffc1af883e84cf) (w 0x2144133844f0976 0x165c41d42678b32 0x99e0ae87c304ce 0x113c14480c91111)))) (q (q (q (w 0x27c442440c98896 0x130416884df0192 0xca40c085970c36 0x326227801f0362) (w 0x57406485970f8d 0x13341a284248193 0xb4408f800307da 0x6c4227844b0b52)) (q (w 0x1304064801f0076 0x275c3e04271803e 0xfb45f484df0766 0x22fc260844b05a2) (w 0x3242a9844f04e2 0x99c0ae803b003e 0x3240ae80988193 0x1404271819284e3))) (q (q (w 0x11e400e81c908ea 0x195c25484550302 0x20da00ec2070b32 0x1ff425d822d06be) (w 0xfb41d9801d0136 0xec22585a9023e 0x130413880c904ce 0xd7c102401d803e)) (q (w 0x7411685971006 0x48a00ec2670192 0xd7c3db87cb0d0a 0x7411689a906a2) (w 0x186c452409b82ba 0x12dc32b81810cbe 0x2972064c01f003a 0xc34086830842))))) (q (q (q (q (w 0x1f2c276833d0a26 0x12dc11683510192 0x7c0d8815d003a 0x57404d87b9089e) (w 0x26e1a989268007 0x197a064c4b70cbd 0x7c00e84b709da 0x7c064801c8327)) (q (w 0x444103826a8193 0x201a0e4c22d003e 0x1a743fa81c9067e 0xbf40b881810c36) (w 0x8b400182070cae 0x32606484fb0326 0xba0b8c6210301 0x293404d81b10652))) (q (q (w 0x5c417e80c901d2 0x12dc001822d0326 0x81c32b801f003a 0x1ae418c81648007) (w 0x236c0b68208803b 0x293437a800300be 0x1d9200fc657040e 0x1dac3b08985068a)) (q (w 0x6b414e838a805f 0x26a40178b9711b6 0x221c1b38a4d0dea 0xc2cc8207057a) (w 0x754061402f8cae 0x30e43f886f03c2 0x26c3cc83450f96 0x4c204dc111149a)))) (q (q (q (w 0x354286848707ca 0x1e02064c43f08fa 0x6c421f80c905be 0x322098c43d045e) (w 0x1ff43c381a50976 0xbf407480c30262 0xbc04d8111057a 0x81c44389a9003e)) (q (w 0x4ca00fc2bd0cae 0x5d4021402f81fa 0x132c1b2409b8806 0x1a442e585d10672) (w 0x3b2061c67710b6 0x252c26f85c502be 0xf0a064c3c113e2 0x122c244804109ce))) (q (q (w 0x192c06d843f0cc2 0x168a020c2c90656 0x5d41b940ed8712 0x15f41e787bb0d36) (w 0x1c4c0108621057a 0x6b207ec27d0e0a 0xbf4077817d053a 0x774002827d01fa)) (q (w 0x3be0e98207172e 0xbdc2be80f1079d 0x1438980ef0c2a 0x81c5cb81dd03a6) (w 0xbf415f80fc800b 0x9ec02383f91052 0xc00282330116 0x1632b82070b32)))))) (q (q (q (q (q (w 0x94a023c0491531 0x1212024c26110b6 0x200a045c4270856 0x6e43b640ef8576) (w 0x3600a800d01e3 0x1d9a00ac0ef1065 0x3be3e787d70042 0x3207ec5ab16e5)) (q (w 0x2741d4400d802e 0x93c01c8b30802f 0xea201cc0750bea 0x2760ad86af0a16) (w 0xe52098c64709a1 0x258c5a9803b0baa 0xf045f482410262 0x105422586470b52))) (q (q (w 0x4c458588488263 0x59647d880682bf 0x20da0b8c44306ad 0x5920bac15f143a) (w 0x1fd40af88370042 0x26f4403415f82ea 0x1f2c03b87b3068a 0x5a0afc79902be)) (q (w 0x5e15581510642 0x1f8400b86bb0f65 0x16a43e580bf141e 0x62c3cc83450896) (w 0x84403844f02be 0x38435d87ca802f 0x4c441b415f8166 0x2c2c3e54017802e)))) (q (q (q (w 0x5c42480770263 0x1ecc0da884882cb 0x1e0200bc01702ca 0x11b43494165941e) (w 0x14ec2e785590c4a 0x720bac6530b2a 0xc44385d906a2 0x5d43ca82210efe)) (q (w 0xaf433b81b1087a 0x1e14194817f0f06 0x7605c8781067e 0xdfc18d82ab02f5) (w 0x1754277878c82f7 0xea405882150532 0x13cc142417f887a 0x1e54324817f085e))) (q (q (w 0x5ec3bf859916da 0x199c1bf8a9b03fa 0x2e43c0831b029e 0xe8c0bf417b887a) (w 0x1e5433282430442 0xaf403081750f22 0xaac19f87850cee 0x1e0c002877f064e)) (q (w 0x1e0400e876102f6 0x763cc843d0172 0x171439d85a91265 0x2e43c085cf0f2a) (w 0xdc2d4856880c3 0x67c13683de806f 0x137c0008173008e 0x11ac2cc84290d22))))) (q (q (q (q (w 0x12bc0b686710ca6 0x2e8c227821e808f 0x11c3bf82ab0b56 0x18404f8a810ec2) (w 0x1a5c05982eb006e 0x58c19f85c5003a 0x19242e585d1072e 0x2e43c085cf0f2a)) (q (w 0x4142278258806f 0x7cc3bf80810f06 0x171400e82cd05da 0x1e54324839702c6) (w 0xdc05c87810b9e 0x7bc0fb873a808f 0x11c08c8783005a 0x173c3ca8649006e))) (q (q (w 0x2e43c0839702c6 0x252c00e402d803a 0x113c168401d805a 0x1e0c0028760805b) (w 0xc9c18d83290efe 0x7605c8781003a 0x50c04282010d6d 0x1cec1a586850712)) (q (w 0xc7c16386671502 0x7bc374873a806f 0x19242b9803703e6 0x2d4499873a806f) (w 0xc3bf81bd0b56 0xdc3c184010bc2 0x12ec39a80b90f02 0x173c2e58795047e)))) (q (q (q (w 0x1d8426f84e309c2 0x15743cc85c50042 0xde00e878708d6 0x8e01b85cf0045) (w 0x13b434284bb0479 0x15743cc8665094e 0x8c254879108d6 0x743c380210ec2)) (q (w 0x1740498982806f 0xb1c18f802b0026 0x11c09d8782808f 0xdc3c28a2b0f02) (w 0x1d8401184a90f22 0x8e00e87870042 0x1a543cc84df056d 0x1d8425b846b0aba))) (q (q (w 0x743c380230042 0x2a542ec8b68806f 0x24840fe80e904aa 0x216c347878501d6) (w 0x11ac2ae87990046 0x1dfa023c01d0f0e 0x16542cc87950c9e 0x1e6433384c1008e)) (q (w 0x843b0846b0aba 0xb1c18f801d0f0e 0x743c380210ec2 0xdc01d87910f02) (w 0xc3968886808f 0x19c3bf405d8e6a 0x187c339823f00ba 0x1a54347816d09c6))))))))) (q (q (q (q (q (q (q (q (w 0xec0238783011a 0x843b080370f22 0x76011801d0f0e 0x72011c03b00cd) (w 0x199c29a401d8172 0x11e18f85ee806f 0x5bc3cc80270f21 0x10c249405d8312)) (q (w 0x1e4425484550caa 0x1e64032816d02b2 0x1e641e383cd003a 0x26f402f855d02ce) (w 0x11ac01f88db14aa 0x6d43ca4043803a 0x1e32021c7870086 0x18639b85870d06))) (q (q (w 0x1e143c186571039 0x1d041bc837f03fa 0x65c0b1408186a2 0x7401f808580ba) (w 0x113c304408d8ce2 0x1e14157885b0b8a 0x2343c183770156 0x19c4328869f0bb2)) (q (w 0xe5c1a880810f32 0x2040c01d001e 0x2c426f82af0732 0x11ac19889f1033e) (w 0x97c18d821d02c6 0x741cb80f9058e 0x2340428782811b 0x3c01f83970ce2)))) (q (q (q (w 0x182042c081003a 0x1e6403286c1032a 0xfc3248081010a 0x7402181b50f2a) (w 0x542021c0b90f02 0x206021877f003a 0x2162278b7f0c11 0x95c34f83510161)) (q (w 0x21432886710bb2 0x1dfc155801d022a 0xc9c0b240858086 0x1e0c021877f010a) (w 0x13c09c40858102 0x31c017404f81ae 0xcb400d804f0e76 0xbe05c87808037))) (q (q (w 0x1d840d884b70036 0x1e0c0138791010a 0x10c3bf801d0102 0x18422685cc8037) (w 0x19436084230c1e 0x454155801b0f32 0x6e00e80430efe 0x4540dd88830015)) (q (w 0x1b1c22682368017 0x1a141c983d30e6e 0x1e0c25d813b0f0a 0x167c3cc81890016) (w 0x10c3bf81150656 0x1e1c0108761003a 0x1e52005c02f0036 0x1e6419d828311fe))))) (q (q (q (q (w 0xd2c16480ed0b46 0x1d8200dc00b0f1e 0x9e43cc81450082 0xd2c00d878300ba) (w 0x6e005878f0f0e 0xa6c45581490f31 0x1aa00eca5506a2 0xc14241847f00da)) (q (w 0x3c2b584d505da 0x8c43ca81d1007e 0x2c3c7864b02a6 0x1a2409040278592) (w 0x52c2e9878d0e76 0x1e5401f825b135e 0x7f410d80270b36 0x743c180f90622))) (q (q (w 0x1e3c3258a5506a2 0x76164829b0016 0x33c07181b91591 0x741a5402781b6) (w 0x6e3c3801b0efe 0x1e0c0a282790f31 0x76195831d0ec2 0x23fc2e2838d0f29)) (q (w 0xd2c0a487991296 0xb9c005878f0c96 0x6c3c38a5506a2 0x1e1c00d801d0efe) (w 0x1ce42ef869c8037 0xd8c20e8071098a 0x19c432880f513e2 0x6e00d834e803b)))) (q (q (q (w 0xbe1fd84510385 0x9a020c2d9069d 0x1174336814102c2 0x47c3c740278c8e) (w 0x2e6c01340438016 0xd643c280430962 0x10d426f84c513b2 0x191c00d865313e2)) (q (w 0x1043c0800b0f1e 0x7dc08340278f0e 0x171426f880d091a 0x1a3c3488b8d0f1a) (w 0x18ec33786830d02 0x2c3c786470c72 0x112c0ed8264809f 0x13c25d80430962))) (q (q (w 0x13e005878f0f32 0x9c2628b050f05 0x2c02789f1086a 0x1043c0801b0ca6) (w 0x2a3c0be40278f0e 0xd6c0ea81e10456 0x2724103803d16ce 0x1062cc865310da)) (q (w 0x1e3a027c41706c9 0x17625d800b030e 0x18601385cf0f29 0x4aa035c4c90d1e) (w 0x236c1db406d897e 0x156c2ac81e9082e 0x6c29d85950016 0x1ac03080270f2a)))))) (q (q (q (q (q (w 0x9c48e87948037 0x16a4064401b8036 0x962013c00b0f1e 0x10f426f805d074a) (w 0x27943bf405d8036 0x24f416d888f03a2 0x1e643c085c500ba 0xdc43bf4027804e)) (q (w 0xb6c44780b303a2 0x1a5430f84df05ba 0x2c3c780270d1e 0x2c3c783c10f02) (w 0x137c5058042804f 0x9c0b186770d22 0x2c3c7801b072e 0x1ae45b68064804f))) (q (q (w 0xaac217877f09e6 0xdfc36080270f2a 0x202c43740438036 0xc8418d87850f02) (w 0xa6407380af0d0a 0x199c00d837f004e 0x67c0c3405d8086 0x13bc3c684eb0d82)) (q (w 0x2c3c7801b029e 0x874022406180ba 0x18e40aa85c510f6 0x9c3ca80611652) (w 0x13bc3c684430cce 0x17600d814f00ba 0xc840588b87167d 0x1dfa030c66706fe)))) (q (q (q (w 0x6c021806100ba 0x43c4cd80448087 0x195c1728b6d0a72 0x1e542cd80430f06) (w 0x10c3c182bd004e 0x1e0c23d801a808b 0xba43c0405d8086 0x203c0458239013a)) (q (w 0x13ac0ad81550b8a 0x1a0c340878d0886 0x1e1402286290c76 0x1b04005878f00ba) (w 0x166c02187830036 0x1ae2021c0270f2a 0x2db42e684f300ca 0x1e5402182af085e))) (q (q (w 0x10e00d86c1004e 0xa640cf84150151 0x6c360800b0f1e 0x151429f824c808b) (w 0x13bc36084150896 0x1dfc005878f008a 0x1e62005c01b0086 0x9c3ca800b11fe)) (q (w 0x1df200dc3450017 0x6ac0054017802e 0x10e070800a804f 0x2c03b80350425) (w 0x91c3f04035802e 0xd60058213006a 0x212434785c50a3d 0x223c0af8b0b0c3e))))) (q (q (q (q (w 0x1f2c00580b9106e 0x282022c017006a 0xdbc09c813300aa 0x1760d2800a80ab) (w 0x20da030c47d0015 0x5ac06a806b8172 0x1f84192800b034a 0xd43e580450f66)) (q (w 0x3540054045802e 0x1de01a813080e3 0x10fc23e80fd1711 0x1dc424806b0c8e) (w 0x2cc15a82db03a2 0xd43e5804510da 0x574022406b8016 0xd43e5806b0f66))) (q (q (w 0xd040054017802e 0x11626d8016806b 0x5a035c44b026d 0xe6c149806b11fe) (w 0x5243cf406b8b2a 0xd441af8353002e 0x1ae2ca879d00d6 0x7ec367805107e9)) (q (w 0xcc30082d501f6 0x192c06d82c7063e 0x134084407781f2 0x3e447f80170976) (w 0xbb2026c59500d6 0x2a035c6490b22 0x6c3d0408181a6 0x1a4426f8248810b)))) (q (q (q (w 0x5c0058b570cee 0x843b1846b0aba 0x4ec3ce4085810a 0xd143d08b570122) (w 0x22e04287a90016 0x192c0458169002d 0x2c04287a901c2 0xd6409f85088117)) (q (w 0x4ec3ce8091002e 0x1e845ab80850f52 0x22c3d5800b068a 0x22e04c87b4810b) (w 0x2363eb815d0f51 0x1ee2048c4e90545 0x11f458e40939722 0x2661d587530a22))) (q (q (w 0x26405c83430ea9 0x1ee405c87fc8133 0x27e05d87fc813b 0x1ea2050c0ad0015) (w 0x1eba054c7a10042 0x20ca057c5950b32 0x2a058c80303f2 0x6a400540bb8332)) (q (w 0x32605081d6818f 0x1432067c27f0f8d 0x2a069c44d0352 0x13ac4bc40d582ee) (w 0x15740d040d78c8e 0xfc16288f701b7 0x1f643ee816f04c6 0x16641cb8593044a))))))) (q (q (q (q (q (q (w 0x36a070c0170b36 0x13d424040e3872e 0x894071845d04c6 0x39e00b85990b26) (w 0xe5c073840d0161 0x39e00b85990b36 0x258c2ea82411755 0x66c1e089370c8e)) (q (w 0x164c073883b007e 0x39e00b859b0b32 0x39c0708279002d 0x9e43ee40e18b32) (w 0x39e00b859b0b32 0x36c112843f01ed 0x3cc2cc83970b26 0x38403d80e70c2e))) (q (q (w 0x299203dc01706be 0x96c4d785d30482 0xfc03d80e30c8e 0x1ee00b859901ce) (w 0x16643238b7f04b5 0x5c1cb80db002e 0x106c547801c81b7 0x236c34789f10ef2)) (q (w 0x19441128a5500ee 0x7633883970162 0x7203bc3430015 0xe5c00b80b1082a) (w 0xc0c00b401d8896 0x2642dc833481c3 0x105406f8671019a 0xba04cc00b08fa)))) (q (q (q (w 0x1de40c6818f01ea 0x148c27d89bd0132 0xa6c005847d1322 0x105422580e10fe2) (w 0x5c1cb80b10ca2 0x1ec06d801d0f8e 0x762c985990b36 0x200a03dc0fb0e65)) (q (w 0x6c5c940cd8036 0x200c06a8b8f0172 0x36e2cd801d044a 0x2a06fc9f90001) (w 0x38e28b80e189d2 0x1f04005898508e1 0x7fc168819c81cf 0x3ae00580e9889e))) (q (q (w 0x2c07584e90a09 0x2e4225844f000e 0x3ae2c9859901b6 0x1c005809101d1) (w 0x6c075844b089e 0x24606d85990b26 0x3a63e7811902c5 0x148c08581470936)) (q (w 0x86426081a500de 0xfc3248017044a 0x1be00584e90896 0x95c10e80f900f9) (w 0x408c80ad0f9e 0x1bc1a187fd0fc6 0x1ff400b800b09d2 0xfc32489af14b6))))) (q (q (q (q (w 0x146c14889d680df 0xf6405682b100ea 0x3e41ee85a7043a 0x112c1d984530822) (w 0x112c005860b01d2 0x88c2e989630ffe 0x894324806f08a6 0x24404e87fd002e)) (q (w 0x36c2cc801d0b26 0xfc5bf8936803b 0x5c2cc80db003a 0x1724128401d8b26) (w 0x15c0d7813880df 0x139c24440578982 0x1fc203ac45f087e 0x5741144091806a))) (q (q (w 0x2c00b82a91006 0xe2c0448234815b 0xc10380af0113 0xd7434b82250292) (w 0x100446d87f106a2 0xa6c3d389bd0736 0x13b400b40ad815a 0x14b431f80d681b7)) (q (w 0x16a45f489630582 0x90420a83c10896 0x12ec00b40d78c8e 0x1e43b8802281d3) (w 0x1fac1a884630f52 0x1e6079839b06b2 0x1fac03c80770f81 0x4f203cc39b06b2)))) (q (q (q (w 0x9448f800b0096 0x1fac1a885d901f6 0x2a74284869d0ea6 0x16ac50285190e0e) (w 0xa7c3d4802b064a 0x171407a829b0b96 0x19c434786910836 0x3cc03c82930ca2)) (q (w 0x9415487d6804b 0x24cc301820e804b 0x7cc0de822f0ea6 0x180c1c6404b8f82) (w 0x7cc02580b50e0e 0x1f0411786490656 0x1d4c07d81248097 0xe74149818b0e0e))) (q (q (w 0x1f5c19280a30736 0x1ea42c9804b0872 0x89a03cc697003a 0x124403c83510046) (w 0x10e43eb802b064a 0x1a5c00e87a90096 0x7607980250b26 0x1f5c105853d0015)) (q (w 0x1a3c2e289330552 0x1f0432486710b56 0x940e287a8804b 0xe740c6802e804b) (w 0xbe22883ee8057 0x116c00e404b8056 0x74015802480f3 0x1e400e8025005e)))))) (q (q (q (q (q (w 0x8ba00ec6a301ea 0x7400b84bb04ba 0xc9421d40259066 0x55c0dd8641039a) (w 0x9600e8017004a 0x9601281130fad 0x5c01284bb045d 0x6d43d44025803a)) (q (w 0x27a012c833004a 0x18a4237402b8976 0x9401f801d002e 0x1960328016805f) (w 0x1e6117801d01d1 0x7400b8a0d021d 0x8dc1c9409f805e 0xbc25d810f0896))) (q (q (w 0x1ea400e8017001e 0xaa017c025013e 0xae00e8017072e 0x1e404fc29b08c5) (w 0x28e01785990222 0x50c0e581230189 0xe5c1c480a3065e 0x7400b802b0d0a)) (q (w 0xbc3d4807905b2 0x1f5c020802e8147 0x10603c87a90146 0xf41a8833d0045) (w 0x152c3b9802b0d0a 0x1e401784bb0082 0x1fda011c01d002e 0x1adc2f684ef02e2)))) (q (q (q (w 0x16ac25d8a11006e 0x8c3eb86670712 0x5c01586850082 0x2a00ec025003a) (w 0x101c296402381ba 0x110c59a40258c8e 0x34c33386c68057 0x1f74342802f806e)) (q (w 0xfbc20080170e3e 0x11f41cf818f081e 0x2c2288021003a 0xde1cd83550fe2) (w 0xdc14b829f0095 0x1a140178144807b 0x1ebc01e80170e3e 0xd543f880370536))) (q (q (w 0x2c010801d08fa 0x8420a801c805f 0x2c22017cb0b005e 0x2cc0e382dd0b8a) (w 0x105440987d50c7e 0x74030802f0c8e 0x13bc00b402f8042 0xf609d879e806f)) (q (w 0x72020c01d0ff9 0x1924105404b8aba 0x28e324857280f3 0xa9a059c5a90e45) (w 0x3c00340c58b56 0x34e1558178800f 0x2d206ec461042d 0x130405340b58b56))))) (q (q (q (q (w 0x1362cd804c814f 0x1ba02ac32500a9 0x3c093406f8cfa 0x3b6271811c81d7) (w 0x40a07ac44f037d 0xbc04f40f782ce 0xe61568038813f 0x5a07ec667002d)) (q (w 0x1a0c00b41038d02 0x41e0c48016820b 0x5a084c6c1002d 0x1ac400b410b8712) (w 0x44e2f28016821f 0x5a08ec5eb002d 0xde400b411f86fe 0x48e1c880168243))) (q (q (w 0x5a092c38f002d 0xe0c00b41278702 0x4c627980168257 0x5a09bc6b9002d) (w 0x1acc00b413d8d6a 0x4634b8010802f 0x2a065c0cb0015 0x12f400540d181a2)) (q (w 0x4fe4a780648017 0x68a04ac1e30129 0xac12741418bda 0x7020a1c5ed0b5e) (w 0x17b40a180590056 0xae2d7844b0106 0x20a02cc0c701c5 0x189c3178557024a)))) (q (q (q (w 0x8c0658788818f 0x144068813881c7 0x346092873080a3 0x61a085c10b0279) (w 0x50e02e813980c2 0x50e0a182450081 0x1d452d80eb0791 0x941c681d1036e)) (q (w 0x3c16c82250c8e 0x9616c809d007e 0x69c34884730709 0x200c2cd81e305c2) (w 0x3a43388111004a 0x3a433888630286 0x98c01440258286 0x12b400780410ffe))) (q (q (w 0x3e3b584a7095e 0x217423c8a7f1311 0x53451881e10c46 0x1f52014c555017e) (w 0x105413a81b700c2 0x16143b580290082 0x171404a8803001e 0xa203ac225004a)) (q (w 0x154c3b580410b0a 0x641128025001e 0x11ac09a400f80ea 0x640a680408033) (w 0x3c401859b03c6 0x13c2007c0250ed6 0xb0403940198182 0x18e40828103004b)))))))) (q (q (q (q (q (q (w 0x443074029820e 0x2ac1bd83a1089a 0x5e07e80168023 0x5a006c00d14b5) (w 0x41c012401781d2 0x960748029008a 0x16bc225844f1171 0x4ac0938082808b)) (q (w 0x1d6070800c80e7 0x200a04ac0fd0215 0x72055c7dd015a 0x2b6079801d8042) (w 0x2d7a007c00f0f41 0x42409e40bf83d6 0x4ec3ee40eb80ca 0x84030804081e7))) (q (q (w 0x6bc2474103872e 0xa4075410b8252 0xa6083806500e6 0x3ae4f884df0059) (w 0x30430685c5019d 0x10bc06b85af0896 0x183a067c1370262 0x4c421780cf0896)) (q (w 0x10c00a40cf826e 0xb1c07941078102 0x1ea093c2c90fe2 0x130418f803300a2) (w 0x1dc3f8405180ba 0x4a6092831080f7 0x15c02880d10105 0x1ebc0558013063e)))) (q (q (q (w 0x4e1cb8107024e 0x1ebc03b8a890fe1 0x14407e801280a3 0x4e3d783970156) (w 0x1dc3f8806d01e5 0x3f407940518026 0x1dc3f880510162 0x4ec03d4051872e)) (q (w 0x8ec085804680af 0x1ccc07d80970066 0xcac1768b5d03d6 0x42c5a780c6808f) (w 0xcac18980330246 0x7c40f587328067 0x31c0d7816a80db 0x1f74023803301fe))) (q (q (w 0xcac058805100ae 0xe5c08381270026 0x1f7409d87f08067 0x192c023805780ee) (w 0x41c00980510066 0x372009c127072e 0x54125806d00c2 0xe5c009810700ae)) (q (w 0x11e38f81868067 0x62c03b87f11512 0xa6c0098015073e 0x40c01987af072e) (w 0x252009c0130ef2 0x4c06640158226 0x108c22680288027 0x14603280338c1e))))) (q (q (q (q (w 0x15e28b88930c19 0x155a036ca311065 0x1f7203dc32517fe 0x20cc00987c7014a) (w 0x4c05c87c6812b 0x11a055c833012f 0x11e04a805d00c2 0x1b2028c10900a1)) (q (w 0x4c3e38779056a 0xad442c82da80db 0xaac08a8050818f 0x9c09c806c819b) (w 0x1de401788030212 0x1f7402380130f8e 0x1f1c06387dc808f 0x10e4401406d8026))) (q (q (w 0x362063c0130f8e 0x1fc404a807114b2 0x1b4063832d006a 0x61a023c0470fba) (w 0x9c04a8061089e 0x11c3bc802f1006 0xd22023c0130f8e 0x4b401b8bc3002a)) (q (w 0x10fc524871f0a26 0x25c419806100e2 0x200c017877900ba 0x5602380130f8e) (w 0x54036c9850121 0x5600987c70f5e 0x424013811f13d9 0x154092807a8123)))) (q (q (q (w 0x174038843f03ca 0x2ac01780610ef2 0x1f1c00a80911006 0x5602380fd0026) (w 0x2bc22581830131 0x1fc402e843f013e 0xbc4c280610ef2 0x1f1c07288030162)) (q (w 0x1ebc00a80470026 0x4c3e387af00da 0xc94038849480ab 0x2c4017877900ba) (w 0x11c00987c71006 0x1fc200ac01500aa 0x5405c80350186 0x29a009c0130f8e))) (q (q (w 0x224c28740158262 0x1560988516808f 0xce08480c10065 0x296c089887b0031) (w 0x1434070800b1126 0x17407484c10896 0x1b63d080130b9e 0x1c60ef829b0889)) (q (w 0x1c403dc0850f35 0x4c036804d161a 0x49409b404d8222 0x8e01180f080db) (w 0x1ea038c1b50025 0x1c43d08763005e 0x130408d402f809a 0x5603f8014809b)))))) (q (q (q (q (w 0x1b6053811d00d9 0x4a2038c0c100f9 0x540a0407d8422 0x181a03fc44b00ca) (w 0x2c4498a5b0226 0x4c40eb409581c2 0xac2eb40978176 0xf6c089811d00ca)) (q (w 0x25404b85ed0282 0xae01785af0896 0xaa03ec0fd00f9 0x11c1ed402b81d2) (w 0xec03240478896 0x112c00a80670282 0x1fa033c02f01d2 0xa94053407f81d2))) (q (q (w 0x12dc06d80e9008e 0x122023c02f00ce 0x21c3f4826903b2 0x153c1fe843707a2) (w 0x1c5404d80f70e02 0x171c0b682b307ae 0x1d9c07684010882 0x502024c0210b9e)) (q (w 0x3f40dd8065030a 0x137c04b808280cf 0x19c01d86950072 0xc7403e80e90896) (w 0xa345138049058e 0xbc05c85cf0eca 0x11c00980410042 0x224428740218056)))) (q (q (q (w 0x12d42e780e90896 0x86009802101b6 0x247446d804f0c39 0xae2e7868f0cea) (w 0x50444981310a1d 0x112c07480650032 0xbc0158595082a 0x66009802108d6)) (q (w 0x43c2e7887b0065 0x15a010c12b085e 0x21ec2268065085e 0x4ac03981b30042) (w 0xca010c5cf0212 0x4c4217887b00ca 0xae00980190b9e 0xac09b887b00c9))) (w 0x6401085cf0212 0x165402840218026 0x2b8b26 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117522257818525302825),(1,60480052191273),(2,463917494554664985),(3,1153050712592744550),(4,6752319071829623316532),(5,1810637),(6,1053962173263904920),(7,864783494277496885),(8,633896030834720706500028784743),(9,1867876),(10,140748159918206),(11,1126030763625996414),(12,15302393982),(13,1581237),(14,14227611673),(15,56628808704041),(16,15301853225),(17,6678451021395375833153),(18,71939720388256304020308070),(19,1581217),(20,8560208090637752320102),(21,869291493562327141),(22,14765531289),(24,121501739647029),(25,1071962825998450790),(26,1581243),(27,14967070846),(29,14362927207),(30,837761894030172200),(31,15369789542),(32,14228652116),(33,14295670933),(34,15973490857),(37,14228119617),(38,140752253616281),(41,106115087376438),(42,9445723872017259946110),(43,9445804944510355374240),(44,1153043565096075409),(46,1319065),(47,696397),(48,1810645),(49,56628808589347),(50,16040050790),(53,69217792390006044389163048),(54,1153043562679705726),(55,495454789661638715),(56,1108016365384810598),(57,106115691053182),(58,1053963822531346584),(59,1532085),(60,1031424932129874068),(61,11274715176),(63,92919001235558),(64,12147957909),(66,12148080680),(68,20937592543553152504557237182979645470),(69,105565331554356),(70,954863187835650101),(72,106115154387070),(73,995412078767800384),(78,116561118920768),(80,1425569),(81,1031424932129742981),(82,5704704053),(84,954868685393428505),(86,116558434132033),(89,15369609380),(90,8449424030210529992807),(92,696373),(94,3247009785483343634437),(95,70124486763725866671612067),(96,1908838),(98,1099007517064077481),(100,140752388325550),(101,12147925139),(102,106114214510694),(103,633897239059564045778283380788),(105,15839273129),(106,1745089),(107,1876181),(109,14967038078),(111,7822257244754672607273),(112,1810651),(113,864790645130305600),(115,954869235954909225),(116,2105470),(117,12953264255),(119,954868686333870134),(122,1044955523026460774),(124,16577388646),(128,959365687549272116),(130,16846119038),(132,17248559230),(134,567032155332675947987733495910),(135,131406606360702),(137,16040943742),(139,8449433037409784758374),(140,69824693100599),(142,16040452222),(143,106115691372670),(144,106115691405438),(149,106115691176062),(151,125908376952995),(152,14966579326),(155,1153052361390276734),(159,1076429587422683172),(177,12147228730),(182,745557),(184,1153049063325278384),(186,549495786166722610),(216,12953329817),(217,12953329809),(221,100616656707686),(222,1031423831812808851),(246,815235099800297496),(257,105563317854232),(270,100617059360870),(279,140751716122676),(299,16040452198),(300,140753327923376),(311,125908511146086),(325,810731501515186228),(381,213862125879372),(384,531478637602889783),(411,7822257244754672566313),(434,477432693832450124),(436,117112149655684),(440,8449599694786327249044),(469,108312768168068),(491,222658218901580),(512,4362526767),(522,1777877),(535,12953460894),(544,3244117),(546,3837215527698396643352),(549,209),(550,1712273),(551,2105537),(593,70125667467945914978197589),(608,1777817),(649,1153043565163249824),(651,1153043565163184288),(658,140753462141133),(659,106114751733918),(736,633895425966095133300089168030),(758,11879653534),(768,9002835366218879410324),(872,6778748987),(889,486445941139087396),(903,3252549),(918,1648386740300103743),(930,125909316288644),(964,864780198695960640),(1002,1031445275444158612),(1019,1053962173800874068),(1080,218255339962372),(1097,1941725),(1133,107),(1177,1062977070777671843),(1189,1040492),(1191,59380540940324),(1242,128655344148651),(1246,4362412064),(1264,6778445877),(1272,1040476),(1302,102266796204086),(1321,1053962173263855674),(1322,4362584105),(1325,1053962173263904832),(1326,1053962173263806516),(1331,609131183648982553635815882901),(1471,1941631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2480834 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xbe00989e100f5 0x4c4217802b0de5 0xe409f81368073 0x47c042879b03ce) (w 0x173c010802f0f3a 0x8600c81090026 0x64010810f0089 0x2c3688a52805f)) (q (w 0x145c02c811309be 0x424009844d00ae 0x8409585270242 0xbc00c80730366) (w 0x33c2ec806e805f 0x105c263822f06ca 0xaf4180869302ea 0x1edc3da85590cee))) (q (q (w 0xac084894f03ce 0x33429d86530556 0xbc2e78327006a 0xae00980190042) (w 0xaac01580270751 0xbc01080190212 0x6601080190122 0x22a010c0cb0045)) (q (w 0xb2c1d540098012 0x173c4a580188047 0x95c03840138026 0x8ba00cc0f9043a) (w 0x10c080402b889e 0xe62a98012805f 0x4a022c0d70025 0x16b400940478c8e)))) (q (q (q (w 0x13e1e080128093 0x4a028c3bd0025 0x7cc00940578c92 0x1be2a4801280cf) (w 0xee2038c5d50025 0x16a400940398072 0x1ee0f7801280e7 0x4a03ec1f50025)) (q (w 0x174c00940838ad6 0x2564998012810f 0x4a04bc5250025 0x9bc009407980f2) (w 0x26e3ea80128133 0x4a01fc03f0025 0x45c009409f8146 0x29e0de80128147))) (q (q (w 0x4a055c3710025 0x1c00940af818a 0x2c605a8012800f 0x4a05ac12f0025) (w 0x96400940bb821a 0x3160b880128187 0x4a035c06b0025 0x1d1400940b38166)) (q (w 0x1ed408c87b68027 0x12c3e740c78f82 0xe638780388197 0xcc04b82af0051) (w 0xa606080650212 0x272019cb7f01a5 0xce02280330096 0x29407740cd8052))))) (q (q (q (q (w 0x1fc04580450082 0x1ee2019c033019a 0x2c52e407f8516 0xb422580f5000e) (w 0x1ee2052c0c1089e 0x3a066c0450096 0x31a007c0cd0096 0x33602280c7806a)) (q (w 0x11406680b90119 0xcc022800f0066 0xcc014808a8067 0x2c01887f6811b) (w 0xcc014403181c2 0xa405c80408053 0x92014c045011a 0x3a42258097000e))) (q (q (w 0x9601f80650182 0xb64022802b0081 0xce02587a08057 0x1dc02581190fc5) (w 0xa4015801b008a 0xac02980ca8057 0x38a014c029008a 0xa401240218042)) (q (w 0xdc07085128053 0x14e19080ba8057 0x19c402980df0f35 0xd40138651008a) (w 0x402987a880cb 0x194402289f109be 0xd403280b90ce2 0x2b404e8029004e)))) (q (q (q (w 0x2a43b14053808a 0x14e029802480cb 0x1c018408d814a 0x114227804d0896) (w 0x14c04681b1072e 0xc602d80a2800f 0xc40038045001d 0x1e012802900a6)) (q (w 0x1e418e809914cd 0x3e16380f90376 0x27c426f80770001 0xfc00c80a1008a) (w 0x6c00780450066 0x4ca000c0070052 0x1e2402e80fb0982 0x180400d807b0096))) (q (q (w 0x418f809f0102 0xa40038057008a 0x1f41b44001804a 0x13c02380ab091a) (w 0x2d40174007816a 0xda003c061000e 0x1c428b8a5d018e 0x112c2278893010e)) (q (w 0x1e6c003802701a6 0x21c00883a8800f 0x124069844f0556 0x1c04880010642) (w 0xda003c0270f36 0x1c428b87f71296 0x113c2e28893010e 0x9c02280d30896)))))) (q (q (q (q (q (w 0x3c06a87a8801f 0x1f0a003c0070172 0x3e000803b0946 0x1edc008c677066d) (w 0x1c0138045006a 0x2e402280e68033 0x10c2003c0070032 0x10c04d401980a2)) (q (w 0x1a012c41500c2 0x542e040078036 0x1304016844b00e6 0x3ac084802b0212) (w 0x1e00384c1004e 0x5602f80390881 0x11402080b900fd 0x8403c401b800e))) (q (q (w 0x4642e280ef012a 0x2b402081631296 0x1c00d8049008a 0x2fc4da81ce804f) (w 0x8403b806f041a 0x2dc00a84788043 0x62c05e887108b2 0x58c220833700c6)) (q (w 0x80c257801b00ee 0x9c05680650ce2 0x1c00080450082 0x17b40508054802b) (w 0x322013c0e9054a 0x21c006811d006e 0x9c30880c50c1e 0x1c00a80e90896)))) (q (q (q (w 0xa60038093004f 0x1c01380b300e9 0xa402b80af00ce 0x162013c0450092) (w 0x2c00c4029806e 0xac4047802914b6 0x30c3038113023a 0x1c225807301d2)) (q (w 0x145c08e80a08017 0x340828037002e 0x2c4498071010e 0x1c00a80e90896) (w 0x9c3d080050f9e 0x1c02280410ed6 0x8403c40058002 0x19c02b82c7015e))) (q (q (w 0x9400d400b800e 0x2e18e800a801b 0x12400581ed01dd 0x6c002800d003a) (w 0xcc4008400b800e 0x1a400183748023 0x1be400a81910e5a 0xf5c39c870905f6)) (q (w 0x10402f816d11b6 0x62c0088a5502ce 0x740058763137a 0x1c000800d000a) (w 0x1e6a005c111000b 0x1c00287b90012 0x3601e879c8013 0x4c03580230105))))) (q (q (q (q (w 0x2c403380490656 0x460008005014e 0xc10384010111 0xa6c2cc839b02ce) (w 0x1c02040038002 0x13040024013808a 0x5e022804a802b 0x22c00cc0b90025)) (q (w 0x643dc401b800e 0x137c007401d800e 0x1cc036804d01b6 0x4c074844b0982) (w 0xa6c1cf818b000a 0x64022804b0012 0x2004c01b003a 0xc7c002400f8b32))) (q (q (w 0x6600387ce8027 0x1f8a00dc0070f41 0x4cc002401d800e 0x8e07d80048043) (w 0x12003c0070f11 0x7c0004025813e 0x7e30080048003 0x12013c05d0009)) (q (w 0x2c22240298102 0x1602680048017 0x15c11280290021 0x1dc00440118012) (w 0xac000801c8057 0x8c00a80208003 0x9400f807b000e 0x9c00080190026)))) (q (q (w 0xa400880570036 0x4400640018012 0x1a4426f8004800f 0x26f446d8003145a) (w 0x5c0748027000e 0x2a001c0010056 0x2140e8800f0536 0xa40008003003e)) (w 0x8800900ae 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h14 h22 h28 h33 h48 h56 h58 h60 h62 h64 h94 h100 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4072 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,Z921,(R u101 Z1889 101),(R u120 Z2896 120)⟩,⟨(R u71 Z332 71),(R u71 Z1161 71),Z2159,(R u121 Z3142 121)⟩,⟨Z526,Z1369,(R Z2404 u48 48),Z3524⟩,⟨(R u71 Z745 71),Z1588,Z2632,(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4119 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,Z966,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨(R u1 Z389 1),Z1199,Z2220,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R Z572 u28 28) u140 140),Z1425,Z2465,Z3668⟩,⟨Z795,(R u94 Z1634 94),Z2677,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4147 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121)⟩,⟨Z460,(R u57 Z1251 57),(R u100 Z2267 100),(R u120 Z3299 120)⟩,⟨Z629,(R u94 Z1529 94),(R u57 Z2503 57),Z3896⟩,⟨(R Z833 u145 145),(R u100 Z1752 100),(R u101 Z2742 101),Z4025⟩⟩,⟨⟨Z286,(R u22 Z1083 22),(R u121 Z2100 121),(R u57 Z3015 57)⟩,⟨Z485,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u62 Z2335 62),Z3384⟩,⟨Z700,Z1562,Z2577,(R Z3939 u14 14)⟩,⟨Z878,(R u100 Z1853 100),(R Z2830 u56 56),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z938 u3 3),(R u101 Z1895 101),(R u120 Z2907 120)⟩,⟨(R u7 Z339 7),(R u71 Z1169 71),Z2166,(R u121 Z3150 121)⟩,⟨Z535,Z1381,Z2412,Z3611⟩,⟨Z754,Z1592,Z2642,(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4123,(R u65 Z63 65),(R u65 Z63 65)⟩,Z974,(R u101 Z1938 101),(R u121 Z2931 121)⟩,⟨(R u65 Z415 65),Z1225,(R u60 Z2226 60),Z3247⟩,⟨Z579,Z1432,Z2476,Z3752⟩,⟨Z799,Z1657,(R u120 (R u100 Z2685 100) 120),Z3990⟩⟩,⟨⟨⟨Z158,Z4157,Z158,Z158⟩,Z1020,Z2052,(R u121 Z2981 121)⟩,⟨Z470,(R u121 Z1268 121),(R u37 Z2284 37),Z3317⟩,⟨Z637,(R (R u94 (R Z1548 u86 86) 94) u126 126),(R u121 Z2523 121),Z3906⟩,⟨(R u65 Z847 65),Z1758,(R u22 Z2760 22),Z4029⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R u22 Z1100 22) u30 30) u150 150),Z2112,(R u121 Z3039 121)⟩,⟨Z493,(R u94 Z1326 94),Z2359,Z3390⟩,⟨(R u7 Z714 7),Z1566,Z2590,Z3944⟩,⟨(R u22 Z883 22),(R u100 Z1859 100),(R u120 Z2839 120),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4092,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u101 Z1901 101),(R u120 Z2911 120)⟩,⟨(R u71 Z365 71),(R u71 Z1175 71),Z2170,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z546,Z1389,Z2420,Z3641⟩,⟨(R (R Z780 u14 14) u48 48),Z1598,Z2646,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4133 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z992 u28 28) u148 148),Z1957,(R u121 Z2935 121)⟩,⟨Z436,(R Z1229 u86 86),Z2250,Z3257⟩,⟨Z594,Z1447,Z2484,Z3757⟩,⟨Z803,(R u101 (R u65 Z1704 65) 101),(R u37 Z2703 37),Z3994⟩⟩,⟨⟨(R u100 Z182 100),(R u22 Z1032 22),(R u120 Z2057 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z477,(R u121 Z1276 121),(R u101 Z2311 101),Z3322⟩,⟨(R Z651 u69 69),Z1553,Z2537,Z3919⟩,⟨Z864,(R (R (R Z1788 u3 3) u33 33) u36 36),(R u62 (R u22 Z2773 22) 62),Z4037⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 Z1137 7),Z2130,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z503,Z1352,Z2370,Z3443⟩,⟨(R u7 Z722 7),Z1572,Z2594,Z3950⟩,⟨Z904,(R u100 Z1868 100),Z2858,Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4115,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,(R u37 Z1911 37),(R u57 Z2922 57)⟩,⟨(R u71 Z369 71),Z1187,(R Z2195 u171 171),Z3227⟩,⟨Z557,Z1393,Z2432,Z3661⟩,⟨Z788,Z1614,(R u60 Z2656 60),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4140 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,Z997,(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121)⟩,⟨Z450,(R u57 Z1244 57),(R u100 Z2258 100),Z3261⟩,⟨Z598,(R (R Z1472 u30 30) u157 157),Z2488,Z3824⟩,⟨(R u1 Z814 1),(R (R Z1735 u33 33) u36 36),(R u37 Z2719 37),Z4019⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1072 u69 69) u86 86),(R u57 Z2074 57),(R u57 Z3010 57)⟩,⟨Z481,Z1288,(R u101 Z2320 101),Z3351⟩,⟨(R u94 Z694 94),Z1557,(R (R Z2562 u58 58) u178 178),(R Z3926 u48 48)⟩,⟨(R u22 Z871 22),(R u100 Z1846 100),Z2806,Z4042⟩⟩,⟨⟨(R u71 Z322 71),(R u7 Z1146 7),(R (R Z2141 u58 58) u170 170),(R u57 Z3116 57)⟩,⟨Z520,(R (R Z1363 u28 28) u155 155),(R Z2381 u126 126),Z3469⟩,⟨(R u71 Z736 71),Z1583,(R Z2615 u179 179),Z3954⟩,⟨(R Z911 u86 86),(R u37 Z1875 37),(R u120 Z2890 120),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4073,(R u1 Z6 1),(R u1 Z6 1)⟩,Z922,(R u101 Z1890 101),(R u120 Z2900 120)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1163 71),Z2161,(R u121 Z3143 121)⟩,⟨Z529,Z1373,(R Z2406 u48 48),Z3525⟩,⟨(R u71 Z746 71),Z1589,Z2637,(R Z3963 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4120,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u101 Z1934 101),(R u57 Z2928 57)⟩,⟨(R u1 Z392 1),Z1213,Z2221,(R (R Z3235 u64 64) u191 191)⟩,⟨Z573,Z1426,Z2468,Z3670⟩,⟨Z796,(R u94 Z1635 94),(R u120 (R u100 Z2679 100) 120),Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4148 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,(R u100 Z2048 100),(R u121 Z2944 121)⟩,⟨(R Z462 u14 14),(R u57 Z1253 57),Z2276,Z3300⟩,⟨Z631,(R u94 Z1532 94),(R Z2511 u33 33),(R Z3898 u14 14)⟩,⟨(R u65 Z840 65),(R u100 Z1753 100),Z2748,Z4026⟩⟩,⟨⟨Z288,(R u22 Z1089 22),(R u121 Z2102 121),(R u121 Z3036 121)⟩,⟨Z486,Z1317,(R u62 Z2346 62),Z3385⟩,⟨(R u7 Z707 7),Z1563,Z2586,Z3940⟩,⟨Z879,(R u100 Z1855 100),(R u120 Z2833 120),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4086,(R u65 Z22 65),(R u65 Z22 65)⟩,Z944,(R u101 Z1896 101),(R u120 Z2908 120)⟩,⟨(R u7 Z340 7),(R u71 Z1171 71),Z2167,(R u62 Z3166 62)⟩,⟨Z538,Z1384,Z2414,Z3613⟩,⟨Z758,Z1594,Z2643,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4130,(R u65 Z64 65),(R u65 Z64 65)⟩,Z977,(R u101 Z1939 101),(R u121 Z2932 121)⟩,⟨(R u65 Z418 65),(R u120 Z1226 120),Z2227,Z3251⟩,⟨Z581,Z1434,Z2479,Z3753⟩,⟨Z800,(R u101 (R u65 Z1692 65) 101),(R u120 Z2686 120),Z3991⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z4161,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,Z1021,(R u120 (R u100 Z2054 100) 120),(R u121 Z2982 121)⟩,⟨Z472,(R u121 Z1270 121),(R u37 Z2285 37),Z3318⟩,⟨Z641,(R (R u94 (R Z1550 u86 86) 94) u126 126),(R u121 Z2525 121),Z3908⟩,⟨(R u65 Z849 65),Z1763,(R u62 (R u22 Z2762 22) 62),Z4033⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R u22 Z1102 22) u30 30) u150 150),Z2117,(R u121 Z3040 121)⟩,⟨Z496,(R u94 Z1331 94),Z2362,Z3412⟩,⟨(R u7 Z716 7),Z1568,Z2591,Z3945⟩,⟨Z892,(R u100 Z1864 100),(R u120 Z2841 120),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4094,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R u57 Z2919 57)⟩,⟨(R u71 Z366 71),Z1182,(R Z2191 u171 171),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190)⟩,⟨Z547,Z1390,Z2424,Z3644⟩,⟨(R (R Z782 u14 14) u48 48),Z1600,Z2647,(R (R Z3973 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4134,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z994 u28 28) u148 148),Z1958,(R u121 Z2936 121)⟩,⟨Z440,Z1235,(R u100 Z2251 100),Z3258⟩,⟨Z595,(R (R Z1469 u30 30) u157 157),Z2485,Z3767⟩,⟨Z804,Z1712,(R u37 Z2706 37),Z3998⟩⟩,⟨⟨(R u100 Z183 100),(R Z1049 u5 5),Z2064,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z478,(R u121 Z1277 121),(R u101 Z2313 101),Z3324⟩,⟨(R u94 Z681 94),Z1554,Z2541,Z3920⟩,⟨(R u22 Z865 22),(R u100 Z1799 100),(R u120 Z2780 120),Z4039⟩⟩,⟨⟨(R u71 Z319 71),(R u7 Z1139 7),Z2135,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z509,Z1355,Z2373,Z3445⟩,⟨(R u7 Z723 7),Z1577,Z2606,Z3951⟩,⟨Z905,(R u100 Z1869 100),(R u120 Z2887 120),Z4060⟩⟩⟩,⟨⟨⟨⟨Z35,Z4116,Z35,Z35⟩,Z958,(R u37 Z1913 37),(R u57 Z2923 57)⟩,⟨(R u71 Z370 71),(R u22 Z1193 22),Z2217,Z3231⟩,⟨(R (R Z569 u28 28) u140 140),Z1421,Z2434,Z3663⟩,⟨Z790,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u60 Z2662 60),Z3981⟩⟩,⟨⟨⟨Z87,Z4141,Z87,Z87⟩,Z999,(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121)⟩,⟨Z454,(R u57 Z1245 57),(R u100 Z2260 100),Z3262⟩,⟨(R (R Z621 u5 5) u14 14),(R u94 Z1477 94),(R u57 Z2490 57),Z3854⟩,⟨(R u1 Z817 1),(R u100 Z1749 100),(R Z2722 u181 181),Z4021⟩⟩,⟨⟨(R u100 Z187 100),(R (R Z1073 u69 69) u86 86),(R u57 Z2076 57),(R u57 Z3011 57)⟩,⟨Z482,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3372⟩,⟨(R u94 Z695 94),Z1558,(R (R Z2563 u58 58) u178 178),Z3928⟩,⟨(R u22 Z875 22),(R u100 Z1848 100),Z2817,(R Z4043 u48 48)⟩⟩,⟨⟨(R u71 Z327 71),(R u7 Z1148 7),Z2145,(R u57 Z3118 57)⟩,⟨Z522,(R (R Z1364 u28 28) u155 155),Z2382,Z3470⟩,⟨(R u71 Z739 71),Z1584,(R Z2616 u179 179),Z3955⟩,⟨(R Z913 u86 86),(R u37 Z1879 37),(R u120 Z2891 120),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4074,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z924,(R u101 Z1891 101),(R u120 Z2903 120)⟩,⟨Z334,(R u71 Z1165 71),Z2164,(R u121 Z3144 121)⟩,⟨Z531,Z1375,Z2409,Z3608⟩,⟨(R u71 Z748 71),Z1590,Z2639,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4121,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R u101 Z1936 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u1 Z398 1),(R u120 Z1215 120),Z2222,(R (R Z3236 u64 64) u191 191)⟩,⟨Z577,Z1428,Z2470,Z3743⟩,⟨Z797,(R u94 Z1646 94),(R u120 Z2680 120),Z3988⟩⟩,⟨⟨⟨Z141,(R Z4152 u48 48),Z141,Z141⟩,Z1018,(R u120 (R u100 Z2049 100) 120),(R u121 Z2945 121)⟩,⟨Z467,(R u57 Z1254 57),(R u37 Z2278 37),(R u120 Z3310 120)⟩,⟨Z632,(R u94 Z1538 94),(R u121 Z2516 121),Z3900⟩,⟨(R u65 Z843 65),(R u100 Z1754 100),Z2753,(R Z4027 u48 48)⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R (R u22 Z1097 22) u30 30) u150 150),(R u121 Z2106 121),(R u121 Z3037 121)⟩,⟨Z487,(R u94 Z1319 94),(R (R Z2351 u14 14) u48 48),Z3386⟩,⟨(R u7 Z710 7),Z1564,Z2588,Z3942⟩,⟨(R u22 Z881 22),(R u100 Z1857 100),(R u120 Z2834 120),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4088,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,(R u101 Z1898 101),(R u120 Z2909 120)⟩,⟨(R u7 Z342 7),(R u71 Z1172 71),Z2168,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z540,Z1385,Z2415,Z3632⟩,⟨Z764,Z1595,Z2644,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4131,(R u65 Z65 65),(R u65 Z65 65)⟩,Z980,(R u101 Z1940 101),(R u121 Z2933 121)⟩,⟨(R u65 Z424 65),(R u120 Z1227 120),(R u60 Z2233 60),Z3252⟩,⟨Z591,Z1437,Z2482,Z3754⟩,⟨Z801,(R u101 (R u65 Z1698 65) 101),(R u100 Z2689 100),(R Z3992 u48 48)⟩⟩,⟨⟨Z179,Z1022,(R u100 Z2055 100),(R (R Z2998 u124 124) u126 126)⟩,⟨Z473,(R u121 Z1271 121),(R u101 Z2304 101),Z3319⟩,⟨(R Z647 u69 69),(R (R u94 (R Z1551 u86 86) 94) u126 126),(R u121 Z2529 121),Z3910⟩,⟨(R u65 Z853 65),Z1765,(R u62 Z2770 62),Z4034⟩⟩,⟨⟨(R u7 Z315 7),Z1129,Z2122,(R u121 Z3041 121)⟩,⟨Z497,Z1338,Z2366,Z3427⟩,⟨(R u7 Z719 7),Z1569,Z2592,Z3947⟩,⟨Z894,(R u100 Z1865 100),Z2843,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,Z1905,(R u57 Z2920 57)⟩,⟨(R u71 Z367 71),(R u22 Z1183 22),(R Z2193 u171 171),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z550,Z1391,Z2427,Z3645⟩,⟨Z785,Z1603,(R u60 Z2649 60),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4135,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z995 u28 28) u148 148),(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121)⟩,⟨Z443,(R u57 Z1239 57),(R u100 Z2254 100),Z3259⟩,⟨Z596,(R (R Z1470 u30 30) u157 157),Z2486,Z3820⟩,⟨Z805,Z1729,(R u37 Z2710 37),Z4017⟩⟩,⟨⟨Z184,Z1060,(R u57 Z2067 57),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z479,(R u121 Z1279 121),(R u101 Z2316 101),Z3327⟩,⟨(R u94 Z684 94),Z1555,Z2548,Z3922⟩,⟨Z866,Z1817,(R u120 Z2791 120),Z4040⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1143 7),(R (R Z2138 u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z512,Z1358,(R Z2378 u126 126),Z3446⟩,⟨(R u7 Z725 7),Z1579,Z2610,Z3952⟩,⟨Z906,(R u100 Z1870 100),(R u120 Z2888 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4117,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,(R u37 Z1915 37),(R u57 Z2924 57)⟩,⟨Z386,(R u22 Z1194 22),Z2218,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z570 u28 28) u140 140),Z1422,Z2462,Z3665⟩,⟨Z791,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2674 120),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121)⟩,⟨Z455,(R u57 Z1248 57),Z2262,Z3263⟩,⟨Z626,Z1499,(R u57 Z2497 57),Z3866⟩,⟨(R u1 Z821 1),(R u100 Z1750 100),(R u101 Z2729 101),Z4023⟩⟩,⟨⟨Z188,(R u22 Z1077 22),(R u121 Z2093 121),(R u57 Z3012 57)⟩,⟨Z483,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2325,Z3380⟩,⟨(R u94 Z697 94),Z1559,(R (R Z2565 u58 58) u178 178),Z3930⟩,⟨(R u22 Z876 22),(R u100 Z1849 100),Z2824,Z4044⟩⟩,⟨⟨(R u71 Z328 71),(R u7 Z1149 7),Z2148,(R u57 Z3123 57)⟩,⟨Z523,(R (R Z1365 u28 28) u155 155),Z2394,Z3475⟩,⟨(R u71 Z740 71),Z1585,(R Z2618 u179 179),Z3959⟩,⟨Z917,(R u37 Z1880 37),(R u120 Z2892 120),Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,Z926,(R u101 Z1892 101),(R u120 Z2906 120)⟩,⟨(R u7 Z336 7),(R u71 Z1167 71),Z2165,(R u121 Z3149 121)⟩,⟨Z532,Z1378,Z2411,Z3610⟩,⟨(R u71 Z751 71),Z1591,Z2641,(R Z3965 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,Z973,(R u101 Z1937 101),(R u121 Z2930 121)⟩,⟨(R Z410 u137 137),(R u120 Z1217 120),Z2223,Z3246⟩,⟨Z578,Z1431,Z2472,Z3746⟩,⟨Z798,(R u94 Z1647 94),(R u100 Z2683 100),Z3989⟩⟩,⟨⟨⟨Z155,Z4153,Z155,Z155⟩,Z1019,(R u120 Z2051 120),(R u121 Z2980 121)⟩,⟨Z469,(R u121 Z1265 121),(R u37 Z2281 37),(R (R Z3313 u124 124) u126 126)⟩,⟨Z635,(R u94 (R Z1547 u86 86) 94),(R u121 Z2519 121),Z3904⟩,⟨(R u65 Z845 65),Z1755,(R u62 Z2758 62),Z4028⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),(R (R (R u22 Z1098 22) u30 30) u150 150),(R u121 Z2109 121),(R u121 Z3038 121)⟩,⟨Z491,(R u94 Z1325 94),Z2356,Z3388⟩,⟨(R u7 Z713 7),Z1565,Z2589,Z3943⟩,⟨(R u22 Z882 22),(R u100 Z1858 100),(R u120 Z2837 120),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4090 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R u101 Z1899 101),(R u120 Z2910 120)⟩,⟨(R u71 Z363 71),(R u71 Z1174 71),Z2169,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z541,Z1388,Z2418,Z3635⟩,⟨Z775,Z1597,Z2645,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4132,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z991 u28 28) u148 148),(R u101 Z1941 101),(R u121 Z2934 121)⟩,⟨(R u65 Z428 65),(R u120 Z1228 120),(R u60 Z2239 60),Z3253⟩,⟨Z593,(R Z1446 u124 124),Z2483,Z3756⟩,⟨Z802,(R u101 (R u65 Z1703 65) 101),(R u120 (R u100 Z2692 100) 120),Z3993⟩⟩,⟨⟨Z181,(R u22 Z1028 22),(R u120 (R u100 Z2056 100) 120),Z2999⟩,⟨Z476,(R u121 Z1274 121),(R u101 Z2307 101),Z3321⟩,⟨(R Z649 u69 69),(R (R u94 (R Z1552 u86 86) 94) u126 126),(R u121 Z2532 121),Z3914⟩,⟨Z859,(R (R (R Z1787 u3 3) u33 33) u36 36),(R u62 (R u22 Z2771 22) 62),Z4035⟩⟩,⟨⟨(R u7 Z316 7),(R u7 Z1135 7),Z2124,Z3105⟩,⟨Z499,Z1341,Z2368,Z3430⟩,⟨(R u7 Z720 7),Z1571,Z2593,Z3949⟩,⟨Z899,(R u100 Z1867 100),Z2850,(R Z4058 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,Z954,(R u37 Z1910 37),(R u57 Z2921 57)⟩,⟨(R u71 Z368 71),(R u22 Z1184 22),(R Z2194 u171 171),Z3211⟩,⟨Z551,Z1392,Z2430,Z3651⟩,⟨Z787,Z1606,Z2651,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4139,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z996 u28 28) u148 148),(R u37 (R u7 Z1973 7) 37),(R u121 Z2938 121)⟩,⟨Z444,(R u57 Z1242 57),Z2256,Z3260⟩,⟨Z597,(R (R Z1471 u30 30) u157 157),Z2487,Z3823⟩,⟨Z809,(R (R Z1734 u33 33) u36 36),(R u37 Z2712 37),Z4018⟩⟩,⟨⟨(R u100 Z185 100),Z1067,(R u57 Z2070 57),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z480,(R u121 Z1280 121),(R u101 Z2317 101),Z3328⟩,⟨(R u94 Z686 94),Z1556,Z2560,Z3924⟩,⟨(R u22 Z869 22),(R u100 Z1845 100),(R (R Z2804 u86 86) u126 126),Z4041⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1145 7),(R (R Z2140 u58 58) u170 170),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R Z519 u3 3),(R (R Z1362 u28 28) u155 155),(R Z2380 u126 126),Z3449⟩,⟨(R u71 Z733 71),Z1580,Z2613,(R Z3953 u48 48)⟩,⟨Z910,(R u37 Z1873 37),(R u120 Z2889 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4118 u48 48),(R u1 Z38 1),(R u1 Z38 1)⟩,Z964,(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨Z387,(R u22 Z1196 22),Z2219,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R Z571 u28 28) u140 140),Z1423,Z2463,Z3666⟩,⟨Z794,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u100 Z2676 100),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121)⟩,⟨Z456,(R u57 Z1250 57),(R u100 Z2264 100),(R u120 Z3298 120)⟩,⟨Z628,(R u94 Z1527 94),(R u57 Z2499 57),Z3868⟩,⟨(R u1 Z830 1),(R u100 Z1751 100),(R u101 Z2738 101),Z4024⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u22 Z1080 22),(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨Z484,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2329,Z3382⟩,⟨(R u94 Z698 94),Z1560,(R (R Z2567 u58 58) u178 178),Z3938⟩,⟨(R u22 Z877 22),(R u100 Z1851 100),(R Z2829 u56 56),Z4045⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1158 71),Z2152,(R u57 Z3124 57)⟩,⟨Z525,(R (R Z1366 u28 28) u155 155),Z2401,Z3500⟩,⟨(R u71 Z742 71),Z1586,(R Z2619 u179 179),(R Z3960 u14 14)⟩,⟨Z919,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2894 120),Z4071⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
