import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2456864 : Store4 := (node (node (node (node (node (lf 155653) (lf 1369121227842846736) (lf 7047274569) (lf 15301640216)) (node (lf 3288604689) (lf 105565532897460) (lf 811059) (lf 12885491776)) (node (lf 14966595743) (lf 1679493) (lf 9445881521099197104318) (lf 14966595743)) (node (lf 56628540153895) (lf 1826911) (lf 3195219) (lf 56628540153895))) (node (node (lf 11074117765) (lf 12953460881) (lf 15906726059) (lf 16912711804)) (node (lf 97866870866067) (lf 173731159212093) (lf 17114783975) (lf 786504)) (node (lf 88521290514576) (lf 1794253) (lf 3178761) (lf 88521290514576)) (node (lf 468396903785332744) (lf 53332488618016) (lf 3285391) (lf 468396903785332744))) (node (node (lf 22541666230281) (lf 1482805) (lf 15906676909) (lf 12215222326)) (node (lf 18143619751945) (lf 17114341567) (lf 17114816747) (lf 16912449632)) (node (lf 29139809902627) (lf 647239) (lf 3178785) (lf 29139809902627)) (node (lf 15772016811) (lf 57731139264549) (lf 12214255623) (lf 15772016811))) (node (node (lf 385031) (lf 34638307581975) (lf 16040911023) (lf 12080382004)) (node (lf 87971467575436) (lf 35738154827808) (lf 17181942010) (lf 87971467575436)) (node (lf 99517413531813) (lf 1522266157645053970) (lf 3326269) (lf 99517413531813)) (node (lf 7449485359) (lf 4353927054535982596134) (lf 15436144742) (lf 7449485359)))) (node (node (node (lf 9518817198302440767492) (lf 11879702701) (lf 7047258153) (lf 11275567144)) (node (lf 14026940557) (lf 12819194011) (lf 2023603) (lf 126456722931776)) (node (lf 14966841503) (lf 12027628456416746422278) (lf 17249067201) (lf 14966841503)) (node (lf 88859811084653856798556166) (lf 12913153249393756454942) (lf 3178845) (lf 88859811084653856798556166))) (node (node (lf 73735) (lf 3557187603) (lf 16846250155) (lf 100066832859176)) (node (lf 1243022085866012676) (lf 35738356211743) (lf 16577781943) (lf 17046683720)) (node (lf 3422855203) (lf 1925339) (lf 3244303) (lf 3422855203)) (node (lf 101716705222823) (lf 6778806307) (lf 3187075) (lf 101716705222823))) (node (node (lf 79791760605864921497911300) (lf 32988906012708) (lf 139104127590573) (lf 1409103)) (node (lf 17593863929864) (lf 12819292335) (lf 2056411) (lf 139653278580836)) (node (lf 55528894308389) (lf 1695943) (lf 3211559) (lf 55528894308389)) (node (lf 130304007577771) (lf 486445941139456036) (lf 548871) (lf 130304007577771))) (node (node (lf 1302673) (lf 531454995955236886) (lf 17248919761) (lf 139650057355316)) (node (lf 2214846487) (lf 141300197744801) (lf 69827243663455) (lf 2214846487)) (node (lf 125906229469349) (lf 14966907031) (lf 3211591) (lf 125906229469349)) (node (lf 11879702695) (lf 135805726941351) (lf 17046757502) (lf 11879702695)))) (node (node (node (lf 1204359) (lf 97318390276241) (lf 128108608659625) (lf 12886179904)) (node (lf 14027202705) (lf 104465551409306) (lf 137455464104114) (lf 1695811)) (node (lf 53330676293663) (lf 57179504164872) (lf 3187075) (lf 53330676293663)) (node (lf 127005338443943) (lf 17114587295) (lf 3277151) (lf 127005338443943))) (node (node (lf 1122439) (lf 1482931) (lf 68726792429645) (lf 11274936360)) (node (lf 10256524826167014998022) (lf 69823216672815) (lf 8389615723) (lf 15302516836)) (node (lf 11476967587) (lf 7315628109) (lf 3178773) (lf 11476967587)) (node (lf 8560118009301034123428) (lf 15504023779) (lf 1277959) (lf 8560118009301034123428))) (node (node (lf 95118293082253) (lf 101716973740197) (lf 1957999) (lf 15436447846)) (node (lf 14698127515) (lf 17114325151) (lf 68727731888189) (lf 14698127515)) (node (lf 10773348921001831055364) (lf 53331750395977) (lf 3178801) (lf 10773348921001831055364)) (node (lf 792728653582860428) (lf 15638241507) (lf 1695751) (lf 792728653582860428))) (node (node (lf 1433759) (lf 9076653869361651925158) (lf 1153052362329948336) (lf 12214460470)) (node (lf 6375596059) (lf 1153027620231119024) (lf 572024230804963390) (lf 6375596059)) (node (lf 125906229436549) (lf 6241869907) (lf 3195211) (lf 125906229436549)) (node (lf 16040452267) (lf 8781695141208057757862) (lf 12080021528) (lf 16040452267)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 1925227) (lf 1695900)) (node (lf 5570207763) (lf 137450900242586) (lf 974903) (lf 16912449603)) (node (lf 53330676293649) (lf 745539) (lf 3260675) (lf 53330676293649)) (node (lf 8486322024707295297670) (lf 53332689952801) (lf 3178861) (lf 8486322024707295297670))) (node (node (lf 1122313) (lf 12282388643) (lf 15906726061) (lf 126455112319016)) (node (lf 819742003734659206) (lf 11732696719070564040734) (lf 17114833147) (lf 17046683727)) (node (lf 15235080355) (lf 1941709) (lf 3211543) (lf 15235080355)) (node (lf 163834346455083) (lf 15504007331) (lf 1409031) (lf 163834346455083))) (node (node (lf 918820095555379332) (lf 12349513892) (lf 13503584176538449985582) (lf 105565196386356)) (node (lf 88521223397517) (lf 35738356162593) (lf 68727664771132) (lf 88521223397517)) (node (lf 125905424130211) (lf 12396644407632502292496) (lf 3326257) (lf 125905424130211)) (node (lf 1062944631225090188) (lf 1892455) (lf 1106016) (lf 1062944631225090188))) (node (node (lf 1187857) (lf 106115288719541) (lf 974947) (lf 126456051843126)) (node (lf 3468267126628559306774) (lf 581699) (lf 140204578824415) (lf 3468267126628559306774)) (node (lf 30239321546787) (lf 68725987057755) (lf 3342667) (lf 30239321546787)) (node (lf 8781505959783715651750) (lf 1908841) (lf 589848) (lf 8781505959783715651750))))) (node (node (node (node (lf 548869) (lf 1369129474381430800) (lf 7047274537) (lf 15435874328)) (node (lf 5436088337) (lf 101717040857256) (lf 549504032302579762) (lf 13893107776)) (node (lf 10671579287) (lf 1876101) (lf 9445881518900173848766) (lf 10671579287)) (node (lf 56628540137507) (lf 69825498701915) (lf 3227987) (lf 56628540137507))) (node (node (lf 1155205) (lf 1466419) (lf 16846282987) (lf 17046929534)) (node (lf 29138736029715) (lf 173731159187508) (lf 2089207) (lf 15301640264)) (node (lf 105563922088080) (lf 1925325) (lf 3326217) (lf 105563922088080)) (node (lf 468400752277372936) (lf 1859683) (lf 3309935) (lf 468400752277372936))) (node (node (lf 40133852274697) (lf 33538661834789) (lf 16980484301) (lf 12886310976)) (node (lf 17593863946260) (lf 140200686117047) (lf 17114816731) (lf 17046683744)) (node (lf 55528088969251) (lf 778319) (lf 3244321) (lf 55528088969251)) (node (lf 15771984035) (lf 59930162520101) (lf 12214919222) (lf 15771984035))) (node (node (lf 385055) (lf 279253416822489110) (lf 17114718383) (lf 125356405981236)) (node (lf 10537353356) (lf 106115691389089) (lf 16980590828) (lf 10537353356)) (node (lf 95119098552453) (lf 1827015) (lf 3211583) (lf 95119098552453)) (node (lf 4228243495) (lf 4353900032388126785574) (lf 16912449543) (lf 4228243495)))) (node (node (node (lf 1106053) (lf 11879702697) (lf 57731139051561) (lf 1409180)) (node (lf 14026940553) (lf 16845889691) (lf 2056419) (lf 138551351017536)) (node (lf 1318945) (lf 12027736546106338197510) (lf 17249050817) (lf 1318945)) (node (lf 100616656707747) (lf 12913288357382577569822) (lf 3195229) (lf 100616656707747))) (node (node (lf 188423) (lf 3691405347) (lf 9224444023324234498218) (lf 105564391079976)) (node (lf 1237015) (lf 69823350956087) (lf 2023607) (lf 786511)) (node (lf 6644097059) (lf 128657491869900) (lf 3260687) (lf 6644097059)) (node (lf 128105521160359) (lf 7181492323) (lf 3219847) (lf 128105521160359))) (node (node (lf 92918464454789) (lf 32988906012692) (lf 130307497500845) (lf 1695916)) (node (lf 10671595675) (lf 12819292319) (lf 2072701) (lf 138553901154406)) (node (lf 55528088969221) (lf 1827023) (lf 3227943) (lf 55528088969221)) (node (lf 130303739125925) (lf 57181383442468) (lf 1105987) (lf 130303739125925))) (node (node (lf 1433745) (lf 531458844581478422) (lf 1153052362330144976) (lf 105565330604086)) (node (lf 4228128799) (lf 141300197695649) (lf 69826438225983) (lf 4228128799)) (node (lf 99517413499013) (lf 135254830006422) (lf 3227975) (lf 99517413499013)) (node (lf 12819243183) (lf 131407143297191) (lf 1277976) (lf 12819243183)))) (node (node (node (lf 1335431) (lf 11879686313) (lf 15638257833) (lf 1278019)) (node (lf 7674638256168252833928) (lf 137451705614506) (lf 2023543) (lf 786499)) (node (lf 35736342700049) (lf 468418346611163144) (lf 3195139) (lf 35736342700049)) (node (lf 127005875314855) (lf 1144036915530023070) (lf 3318163) (lf 127005875314855))) (node (node (lf 1237127) (lf 12148170915) (lf 1639370194860933196) (lf 13892911144)) (node (lf 10256632915856606773254) (lf 69823216672799) (lf 8389615707) (lf 15435874383)) (node (lf 15235063971) (lf 1712333) (lf 3195157) (lf 15235063971)) (node (lf 8560081976655523119240) (lf 15772459235) (lf 1278087) (lf 8560081976655523119240))) (node (node (lf 112711552868493) (lf 101167217918116) (lf 69826438324327) (lf 16912842876)) (node (lf 14698143899) (lf 9371810785588483047582) (lf 68726792364093) (lf 14698143899)) (node (lf 10773348927598900822020) (lf 53331750395921) (lf 3211569) (lf 10773348927598900822020)) (node (lf 1062946280693907620) (lf 15638241445) (lf 1105999) (lf 1062946280693907620))) (node (node (lf 1695903) (lf 9076653869361651925142) (lf 1153052362061512880) (lf 13893025846)) (node (lf 4228112407) (lf 1153027620231119008) (lf 572024230268092478) (lf 4228112407)) (node (lf 6641602578041397330052) (lf 14967070875) (lf 3244363) (lf 6641602578041397330052)) (node (lf 12819226791) (lf 9076843046387410583718) (lf 12214255640) (lf 12819226791)))) (node (node (node (lf 1409359877) (lf 106114751733905) (lf 7449976939) (lf 1278048)) (node (lf 5570224147) (lf 1126004372394033306) (lf 8523800679) (lf 17046683715)) (node (lf 10625756967207516225552) (lf 876635) (lf 3285391) (lf 10625756967207516225552)) (node (lf 1384489) (lf 53332622934096) (lf 3195245) (lf 1384489))) (node (node (lf 22541666164741) (lf 12282388627) (lf 130307900350637) (lf 138549740404776)) (node (lf 18143619768341) (lf 12953575607) (lf 16980599019) (lf 17047347326)) (node (lf 15235113123) (lf 1679501) (lf 3227927) (lf 15235113123)) (node (lf 11745468587) (lf 15772442787) (lf 1409159) (lf 11745468587))) (node (node (lf 918828891648401540) (lf 1499191) (lf 16040943847) (lf 12080144436)) (node (lf 87971467575436) (lf 35738289143856) (lf 563017030879117372) (lf 87971467575436)) (node (lf 99517413499043) (lf 14027432081) (lf 3195197) (lf 99517413499043)) (node (lf 1062946280693858444) (lf 61029808365607) (lf 15301640199) (lf 1062946280693858444))) (node (node (lf 2214731785) (lf 101717107974313) (lf 974899) (lf 138550679928886)) (node (lf 10805829787) (lf 680003) (lf 9445881521099734106334) (lf 10805829787)) (node (lf 56627600613411) (lf 68725987057741) (lf 3178833) (lf 56627600613411)) (node (lf 1450033) (lf 7047274597) (lf 647192) (lf 1450033))))) (node (node (node (node (lf 286739) (lf 97318524526761) (lf 57731273269289) (lf 16912449560)) (node (lf 5436219409) (lf 105565532897448) (lf 2056439) (lf 12885688384)) (node (lf 12819095707) (lf 15302492292) (lf 9408965512754617893054) (lf 12819095707)) (node (lf 56628540203047) (lf 53332690034719) (lf 3277139) (lf 56628540203047))) (node (node (lf 1351813) (lf 3691421747) (lf 16040943787) (lf 11544100904)) (node (lf 29138736029701) (lf 1564735) (lf 17114783927) (lf 15435874376)) (node (lf 1335331) (lf 1794255) (lf 3162383) (lf 1335331)) (node (lf 468400752277356552) (lf 6913040483) (lf 3342703) (lf 468400752277356552))) (node (node (lf 40134926016521) (lf 29140480991253) (lf 16980484269) (lf 1409091)) (node (lf 13745371906056) (lf 140200686117039) (lf 2089211) (lf 126459138850916)) (node (lf 55528894275619) (lf 909391) (lf 3178789) (lf 55528894275619)) (node (lf 1053937981860438178) (lf 59930430971941) (lf 12885426183) (lf 1053937981860438178))) (node (node (lf 9961593105864873607174) (lf 531458844581576742) (lf 9372022478413690945710) (lf 126455917625396)) (node (lf 10738704524) (lf 141300197744825) (lf 17181941996) (lf 10738704524)) (node (lf 125905692598437) (lf 2023647) (lf 3277119) (lf 125905692598437)) (node (lf 7449468967) (lf 4353927054535982366758) (lf 16912539772) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 12953460911) (lf 7047028777) (lf 12080873524)) (node (lf 11879587985) (lf 12013887643) (lf 2056371) (lf 139650862661696)) (node (lf 35736342749209) (lf 126457663250566) (lf 141304291885248) (lf 35736342749209)) (node (lf 127004935774371) (lf 17114587355) (lf 3244381) (lf 127004935774371))) (node (node (lf 319495) (lf 3691405331) (lf 1941613) (lf 11274838056)) (node (lf 30238247673875) (lf 69823350956079) (lf 2056315) (lf 1695840)) (node (lf 3615787041520735256611) (lf 6241787981) (lf 3293455) (lf 3615787041520735256611)) (node (lf 128105521160357) (lf 6913024035) (lf 196615) (lf 128105521160357))) (node (node (lf 79174032212100) (lf 29140413874196) (lf 139104127393965) (lf 1409120)) (node (lf 10537361555) (lf 17114325175) (lf 68727732019293) (lf 139653412798566)) (node (lf 55528894275589) (lf 1958095) (lf 3309863) (lf 55528894275589)) (node (lf 130303739125901) (lf 59380406698020) (lf 589831) (lf 130303739125901))) (node (node (lf 1695889) (lf 105015777091735) (lf 1153052362330144944) (lf 12214362166)) (node (lf 6375612447) (lf 141300197630113) (lf 572024230805094494) (lf 6375612447)) (node (lf 125906229502117) (lf 1794139) (lf 3342663) (lf 125906229502117)) (node (lf 11745452199) (lf 9076870068535266394310) (lf 11274616856) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 15638241449) (lf 1278024)) (node (lf 1204243) (lf 137451705614490) (lf 1040503) (lf 15301640259)) (node (lf 53328528744465) (lf 57179973951496) (lf 3227907) (lf 53328528744465)) (node (lf 6715398561535624495238) (lf 53332690051153) (lf 3342687) (lf 6715398561535624495238))) (node (node (lf 1368199) (lf 12148170899) (lf 15906726117) (lf 11275075624)) (node (lf 12282159251) (lf 11732417495893667069982) (lf 8523833451) (lf 15436734566)) (node (lf 11476983971) (lf 15906513101) (lf 3227925) (lf 11476983971)) (node (lf 8560118009301034123400) (lf 15369789603) (lf 11274616839) (lf 8560118009301034123400))) (node (node (lf 95118293049477) (lf 12349513906) (lf 69826438291503) (lf 17047060606)) (node (lf 14698111123) (lf 1581121) (lf 68727664902236) (lf 14698111123)) (node (lf 95119098552483) (lf 53331750363153) (lf 3244337) (lf 95119098552483)) (node (lf 8707655931444491223180) (lf 15906676901) (lf 1695879) (lf 8707655931444491223180))) (node (node (lf 1695919) (lf 9076653869361651826838) (lf 1153051262549885104) (lf 12214599734)) (node (lf 6375596055) (lf 1153027620231053472) (lf 572022031244836926) (lf 6375596055)) (node (lf 8412526037914533249156) (lf 16846119067) (lf 3260747) (lf 8412526037914533249156)) (node (lf 16040452263) (lf 9076870068535266164902) (lf 12885426200) (lf 16040452263)))) (node (node (node (lf 2483101701) (lf 12953460905) (lf 7315742819) (lf 15302099044)) (node (lf 10403111059) (lf 68723839311925) (lf 8523800631) (lf 647240)) (node (lf 106113677910173) (lf 12175328519692063703106) (lf 3326211) (lf 106113677910173)) (node (lf 26940786647049) (lf 53332622934048) (lf 3211631) (lf 26940786647049))) (node (node (lf 40133852209157) (lf 1466531) (lf 139104127639725) (lf 139649252048936)) (node (lf 13745439023113) (lf 12953575599) (lf 16980599003) (lf 15301640288)) (node (lf 8338730055520019054755) (lf 1695823) (lf 3277079) (lf 8338730055520019054755)) (node (lf 11611234467) (lf 1053968771944571042) (lf 12080021511) (lf 11611234467))) (node (node (lf 139271) (lf 34638307680279) (lf 17114718443) (lf 12080185396)) (node (lf 87971467575436) (lf 35738289143840) (lf 68726725247036) (lf 87971467575436)) (node (lf 125905692565667) (lf 114912791199888) (lf 3244349) (lf 125905692565667)) (node (lf 3288719399) (lf 61029808136231) (lf 15301927012) (lf 3288719399))) (node (node (lf 3288473609) (lf 106115288719529) (lf 1007715) (lf 139650191573046)) (node (lf 10805829783) (lf 811075) (lf 9445881521099734106302) (lf 10805829783)) (node (lf 30239724216359) (lf 1567305453124927564) (lf 3244369) (lf 30239724216359)) (node (lf 35737416622121) (lf 57731273498697) (lf 1695768) (lf 35737416622121))))) (node (node (node (node (lf 548883) (lf 106114751783085) (lf 7047258185) (lf 17046683672)) (node (lf 10805715085) (lf 105565532881064) (lf 2023651) (lf 125357211287616)) (node (lf 14966579355) (lf 1630279) (lf 17249067261) (lf 14966579355)) (node (lf 88858040197222780681601030) (lf 69825498701855) (lf 3342675) (lf 88858040197222780681601030))) (node (node (lf 1105927) (lf 3557187619) (lf 15772442795) (lf 98967321215016)) (node (lf 1243006692703223812) (lf 35738356211759) (lf 2023655) (lf 16912449608)) (node (lf 2617548835) (lf 1925327) (lf 3211535) (lf 2617548835)) (node (lf 128104447402149) (lf 7181475939) (lf 3252619) (lf 128104447402149))) (node (node (lf 40134926082057) (lf 33538661720085) (lf 15906480301) (lf 1409096)) (node (lf 17593863946248) (lf 140200686117023) (lf 2056427) (lf 138553766936676)) (node (lf 29139809902597) (lf 1712335) (lf 3227941) (lf 29139809902597)) (node (lf 97318390292645) (lf 59380608049250) (lf 12886007872) (lf 97318390292645))) (node (node (lf 1187975) (lf 531458844581576726) (lf 17248919785) (lf 138550545711156)) (node (lf 1302559) (lf 141300197744817) (lf 2089087) (lf 1302559)) (node (lf 99517145063557) (lf 1630359) (lf 3350935) (lf 99517145063557)) (node (lf 7449600047) (lf 131407277777095) (lf 17046683655) (lf 7449600047)))) (node (node (node (lf 1335429) (lf 106114751766697) (lf 15638257893) (lf 12215091254)) (node (lf 14027071633) (lf 16845725851) (lf 1859763) (lf 589891)) (node (lf 53328528793625) (lf 57179973951558) (lf 3162371) (lf 53328528793625)) (node (lf 100617059377319) (lf 14967070879) (lf 3277149) (lf 100617059377319))) (node (node (lf 581639) (lf 12282405043) (lf 68726792478821) (lf 11274879016)) (node (lf 30238650343447) (lf 69823350956063) (lf 8523849851) (lf 15301640271)) (node (lf 11208532131) (lf 7315529805) (lf 3326223) (lf 11208532131)) (node (lf 6789194545579406164104) (lf 106993846205060452603936802) (lf 1105944) (lf 6789194545579406164104))) (node (node (lf 95117487743109) (lf 32988905898004) (lf 9298226494919463764140) (lf 15302230116)) (node (lf 120407060603027) (lf 17114325167) (lf 68727732019261) (lf 139654889193596)) (node (lf 10773132748219717271556) (lf 1712209) (lf 3195179) (lf 10773132748219717271556)) (node (lf 130303739076749) (lf 59380608049188) (lf 1105992) (lf 130303739076749))) (node (node (lf 1302663) (lf 7010591510958326464662) (lf 1071986469257216176) (lf 12214403126)) (node (lf 2080595991) (lf 869299194036617376) (lf 572024230805094462) (lf 2080595991)) (node (lf 125905692565637) (lf 6376104027) (lf 3162443) (lf 125905692565637)) (node (lf 12819226795) (lf 9076870068535266394278) (lf 1409048) (lf 12819226795)))) (node (node (node (lf 89070240841860) (lf 12953460909) (lf 128108541542568) (lf 1278031)) (node (lf 1543675923) (lf 137451705548954) (lf 974951) (lf 15435874371)) (node (lf 53330676293657) (lf 630851) (lf 3252619) (lf 53330676293657)) (node (lf 8486285992611741450374) (lf 53332690051105) (lf 3342691) (lf 8486285992611741450374))) (node (node (lf 1630343) (lf 1499315) (lf 16980484331) (lf 125355600674856)) (node (lf 12282224791) (lf 11732696719620923834398) (lf 8523833435) (lf 16913129596)) (node (lf 12013854883) (lf 14027432077) (lf 3277077) (lf 12013854883)) (node (lf 8560118009301034107016) (lf 15772475619) (lf 11275395112) (lf 8560118009301034107016))) (node (node (lf 112711552966797) (lf 12148162724) (lf 13503516619794991923246) (lf 100067638165556)) (node (lf 981871590655615122) (lf 35738356260913) (lf 68727664902204) (lf 981871590655615122)) (node (lf 99517145063587) (lf 12396576851988690042896) (lf 3309873) (lf 99517145063587)) (node (lf 1062946280693907596) (lf 1062977070778040484) (lf 786439) (lf 1062946280693907596))) (node (node (lf 927837191354318982) (lf 9076653868811560468630) (lf 1007735) (lf 125356540198966)) (node (lf 6375858207) (lf 1153027619828400288) (lf 141304358756543) (lf 6375858207)) (node (lf 1368103) (lf 137453853434010) (lf 3293515) (lf 1368103)) (node (lf 16040583343) (lf 9076870067985174806694) (lf 548888) (lf 16040583343)))) (node (node (node (lf 2483200005) (lf 11879653521) (lf 7449960547) (lf 15436316774)) (node (lf 12013756563) (lf 173727132655668) (lf 7986798647) (lf 1695816)) (node (lf 106113677893777) (lf 1695949) (lf 3350935) (lf 106113677893777)) (node (lf 468400752277372964) (lf 53332622835744) (lf 3244399) (lf 468400752277372964))) (node (node (lf 40134925950981) (lf 1466515) (lf 16980484325) (lf 12081004596)) (node (lf 18143619768329) (lf 12953575583) (lf 2072827) (lf 15435874400)) (node (lf 1351717) (lf 663631) (lf 3326231) (lf 1351717)) (node (lf 15772000427) (lf 1876069) (lf 12080701492) (lf 15772000427))) (node (node (lf 253969) (lf 30239992635415) (lf 17114718439) (lf 13893009460)) (node (lf 10738704538) (lf 35738289045536) (lf 140754468946156) (lf 10738704538)) (node (lf 125906229436579) (lf 6107586579) (lf 3277117) (lf 125906229436579)) (node (lf 4228259887) (lf 4353927054535982596166) (lf 15435874311) (lf 4228259887))) (node (node (lf 5435957257) (lf 106115288703145) (lf 1007667) (lf 12885450816)) (node (lf 12819112095) (lf 1876173) (lf 9445881521099733975230) (lf 12819112095)) (node (lf 56628003282983) (lf 1567320846287716428) (lf 3342673) (lf 56628003282983)) (node (lf 35737416572945) (lf 57731273498665) (lf 786456) (lf 35737416572945))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6041f0848104c9 0x1b4e14481d68da3 0x80429285a90aa1 0xb4403b455180ca) (w 0x2428f851c8dab 0x14542d385728a3b 0x92a36bc009063a 0x145c28a46d9844a)) (q (w 0x16ac29345158012 0x145e00480650a26 0xb7236dc05103b5 0x52412446dd822e) (w 0x1b4624f86d08dbf 0x1b86220816d07ad 0xbd2371c18104c9 0x4d40cc46e5842e))) (q (q (w 0x19428f852e8dcf 0x6ca297c56d0a3f 0x120413446e98116 0x1482375c49f07c2) (w 0x19402485250b52 0x1bb620186a48a43 0x11d2377c23104a5 0x110410c81db0112)) (q (w 0x1bce0c083e08de3 0x2e237ac38109d9 0x95237bc103013a 0x16ac2b846f9846a) (w 0x1bee032831d0a4e 0x153a37ec10701ad 0x874321454f8b56 0x55c12946ff8426)))) (q (q (q (w 0x7ac07f80768e03 0x1c0e244827483d7 0x932382c2bf00ed 0x129427e4707844a) (w 0xfec1e547098586 0x121414a470b874a 0x13f2387c2730e1b 0x56c129471188be)) (q (w 0x1c560ad82568e27 0x194a38bc1ef00ed 0xa743024719853a 0x6d409781b68e37) (w 0xb1416380768e3b 0x1c7e25e832a858f 0x1da390c3a30795 0x3fc38b4723840a))) (q (q (w 0x1c1238bc2950532 0x13143674705857a 0x6f414c4725897e 0x1ca610e82ee8e4f) (w 0xa4a36ac2cf0da9 0x15c418e42c98592 0x1cb60b082568e57 0xa52164c1bb0591)) (q (w 0xb2403b80cb0596 0x1cc623f84d88e5f 0x1cce23d847f09e1 0x13ce27a847709e5) (w 0x13d6188807f061d 0x1cd608383730725 0x1c7e21b84430e3d 0x144a39bc4af09ad))))) (q (q (q (q (w 0xe941e447398b56 0x14442b7831c8e77 0x88410680768a23 0x1c4625c87108e7b) (w 0x13f2105c20b00ed 0x16a4298473f8582 0x14c600480a70a1e 0x159629585a10ac9)) (q (w 0xa5215cc0650572 0x6823a0c2370576 0x35a3a1c181080a 0xa4426487458206) (w 0x67a3a3c2770526 0x9a23a4c3ff0302 0x1b8a3a5c02b005a 0x11c06246e3893e))) (q (q (w 0x1d3e02b81da8e9b 0x146e18e851b0ae9 0x139425c86bb0e3d 0x1c7e20883d68aeb) (w 0x1b323a8c13f0499 0x11c0644753892e 0x15ce2b9831c8eab 0xf5a3abc4990cf9)) (q (w 0x5b412b4759881e 0x1d761d283de8eb7 0x1da293c52700c9 0xdaa3afc215040e) (w 0x52438347618702 0x2bc05685168ec7 0x1d9e24482528ecb 0xc4a3b4c4c70e81)))) (q (q (q (w 0x894134476b86aa 0x1dbe0bb82768edb 0xc723b8c23104ad 0xa7434645798af2) (w 0x1dd613f82588ee7 0x1dde25083b90921 0x1de6250845f07d9 0x1dee2d4850f0011)) (q (w 0x92a3bec4af09e1 0x33406f477f8e62 0x1e0e0de813c8f03 0x1e160aa81bd03a1) (w 0x1192212c4250389 0x1de23c3c3b10766 0x12bc26c47898762 0x1e3623d824a8f17))) (q (q (w 0xbd23c7c2370529 0xd1c23947918582 0xecc1eb4793869a 0x1e5e20a8795886a) (w 0x140628184850a01 0x173a281c2250491 0x18ba3ccc5b7081a 0x100431c46ed8dda)) (q (w 0x1402376c6ed081a 0x2ac13a479b8582 0x12543a94275854a 0x1e7611286de8ea7) (w 0xa943be85e90e09 0x1e8611282648f3f 0x193a3d1c2250dc5 0x12543ab47a58292)))))) (q (q (q (q (q (w 0xa5c24682908eaf 0xa5e2d0852a8523 0xadc295c56500c9 0x14942d485408acb) (w 0x1e9e244836a8a83 0x11b22a0c54100c9 0xbd23d4c50908be 0x109427e47ab8a12)) (q (w 0xa4414a8489047a 0x834284873d0196 0x10963c884c50582 0x1eb62f681490c01) (w 0xa4a22ec45d09f9 0x8dc3d7c4c7037e 0x17a425282768f63 0x16723d9c033006a))) (q (q (w 0xc7422b85710b56 0x167626382928ae3 0x1da3dac1bd0525 0x32c104c2190412) (w 0xf24240824c8f6f 0x16a42cc84328f73 0x15122b7c31d0ade 0x240a8850f0b52)) (q (w 0x166605a82728a1f 0xf223ddc4af09a9 0x111c0eb47bd8902 0x1f061da813c8f7f) (w 0x6820f5c08d03d5 0x12c0d747c38302 0x144e28980088f8b 0xad20c8c19103f1)))) (q (q (q (w 0x51c28a41f98a56 0x141215ac229044e 0x1e42295c4a5098a 0x1ce429c47918a12) (w 0xa5c03247398012 0x1f1e1d283e0852f 0x1cd237bc0330ded 0xd3423247358696)) (q (w 0xe4e1a5839288cb 0x6520ccc0350331 0xd40cb4195806a 0x1b9e0f686e6832f) (w 0xd7205cc0330171 0xc4026435d868e 0x1c4e1198712809b 0x1e1a295c2cd0a55))) (q (q (w 0xac0584787869a 0x2ce01580b28163 0xc221acc33f06b1 0xbc1854309805e) (w 0x12601480488617 0xe2a1c4c3430711 0xd1422b438b8686 0xd5e19f835688af)) (q (w 0xeba22cc34508b1 0xbec1b043af85fa 0x626016818886c3 0x1c520c3c02d030d) (w 0x8dc16447158466 0x1cee1fd873a8593 0x1c3a3c8c2170f21 0xa4290470f846e))))) (q (q (q (q (w 0x15c61a285708a43 0x1d1a397c2370e5d 0xac3b24747846e 0x10963c884248ecb) (w 0x192004c5190011 0x149403245198a52 0x19629680648a4b 0xd8218ec5770639)) (q (w 0x16141b045298b02 0x15de2c383608a5b 0xeba1b0c58306c1 0x16a429243af8b2e) (w 0x14ce2d585328a4b 0x162a2adc5ab0ab5 0x16ac2cd45818b56 0x144e2d585128b07))) (q (q (w 0x14a22c2c5ab0e55 0x169c2b545298b56 0x14d62d385348ad7 0x151a29dc5a70a75) (w 0x169c2a545478b4e 0xd862d383608a97 0x192004c5a10011 0x164c18e40658b26)) (q (w 0x148e2b38522863b 0x156229fc5670a7d 0x159c2b045598ace 0xc2617c83088ac3) (w 0xc22185c2f90615 0xd0418543098682 0x159e2ea80168617 0x1b9a186c3490619)))) (q (q (q (w 0x172c00b4587806a 0x164e01b80168b17 0x5a2cbc027002d 0x1754195459b8ba6) (w 0x169e2e780168b43 0x5a2d4c5bb002d 0x17a400b45ab8b6e 0x1b9e2ee80168b77)) (q (w 0x5a2d9c5b3002d 0x16fc00b472b8bc2 0x1f262e380168f23 0x5a3e5c5c3002d) (w 0x179400b45af8b5e 0x17662ec80168f9b 0xcaa212c5090849 0x1f460eb87cf8872))) (q (q (w 0x15142b9843102a1 0x1620a8c77b0a2a 0x159c03b40598046 0x5a3e9c1bb037a) (w 0x35400b47d5847a 0xfc424383f48faf 0xfd6112826687e3 0x1f6630481490c39)) (q (w 0xa423edc23d0531 0x1f7638280770196 0x120a3efc23f0141 0x146c296851d0752) (w 0x1c323f0c3830af2 0x8543ee470d8912 0x12c0494207840e 0x1f8e26282928127))))))) (q (q (q (q (q (q (w 0xa423f2c237059a 0xa523f3c0cb0596 0x75a3f4c4c90fae 0x1d023f5c3390676) (w 0x14523f6c4c901a6 0x1d023f7c2270452 0x1f523f8c0d10992 0xecc24847d5847e)) (q (w 0xa2417381d68fe7 0x1fd6264837685cf 0xafe16082bf0725 0x1fde11f87af0655) (w 0x16760de859d0655 0x162e2c5859b0a2d 0xe24040851f0b29 0xb6c26c80ed06de))) (q (q (w 0xe26257877d05ba 0x1a4c35585d70a2d 0x1af420486348b2b 0xd04297830a8b37) (w 0x5f40bc87648a5f 0x1942d184568ff3 0x1ff6341832a8ff7 0x12f4272844d087a)) (q (w 0x110c19547ff89c2 0xec0d048018c96 0x10408a80c89007 0xe0c1c386fa900b) (w 0x202622284e4900f 0x6041ff83a507c5 0xd44403480b893e 0x8bc129480d86aa)))) (q (q (q (w 0x2046339832a901f 0xcaa409c1170c35 0x14442bd48158cbe 0xffc1e4481786ae) (w 0xabc28c4819874a 0xd3c1cf481b855a 0x207e1ab839e903b 0x138a410c16b04b1)) (q (w 0xbf424144bb8976 0x150408d482385f6 0x3ac07684f08a83 0x1ce639c80b281db) (w 0x20960ff811305bd 0xe7a413c44909c5 0xa12414c33f0686 0x20ae12b8259045e))) (q (q (w 0x9521c2c3850739 0x392416c22f04f2 0xa4063482f839e 0xeb41f148318056) (w 0x20d602381a09067 0x20de0cf801d0345 0x94a41cc0f30185 0xf22129c22f04f2)) (q (w 0x5243dc483b8286 0xacc1588526907b 0x210608b82e0907f 0x13823ffc7ff0c85) (w 0x10fc30e4843897e 0x211e21f864e908b 0x9c2424c6b70655 0x129411782790586))))) (q (q (q (q (w 0x69409381a29097 0x213e08682dc909b 0x214601d814b0349 0x54a429c1130a31) (w 0x1fe413348558a8a 0xea441d485784ca 0x216605e81a09077 0x216e19f83430735)) (q (w 0x31a42ec0470625 0xb8242fc10f015e 0x322430c1ff0226 0x80c0d148638102) (w 0xa4016805d00c2 0x1762bc85590a3a 0x194030c5570405 0x219605980c68ab3))) (q (q (w 0x144c2ab82031099 0x392426c52700ca 0xab416d486780aa 0x9840d1486983fa) (w 0x16c430986fa90d7 0x15cc1d4851490db 0x21563bd885490df 0x15c2438c3a7078d)) (q (w 0x7840cf487383c2 0xa1412c487583ca 0x21e61c0877c90ef 0x16a220fc41f0905) (w 0x7d40ca487b82e2 0xaac24e84f090fb 0x22060c081a290ff 0x220e115822d0a25)))) (q (q (q (w 0x221611c823b002d 0x15ca443c47f09dd 0x99a444c3090ad6 0x82a445c2250556) (w 0x4d40e2420b843e 0x8fc0668294843f 0x1ed611e87b4911b 0x932447c88d0f9a)) (q (w 0x7b410f4891829a 0x144c2b48308843f 0x225608882dc9127 0x5a43ba48978552) (w 0x226e1d883f29133 0x206244ec11705bd 0x12dc27648198292 0x22861db8490913f))) (q (q (w 0x95a451c381073d 0x5043b248a5827e 0x6043a18269028e 0x229e0238225093e) (w 0x31a454c47d09a9 0x92a13ac2dd04ea 0x1bea15ac24f056a 0xf3a455c2ad055e)) (q (w 0x22a41e348ad8292 0x1ef63de8248915f 0x144c3f780a30495 0x1fba458c5270a32) (w 0x93c12488b3814a 0x7fc08c82e0916b 0xa9c08c86fa916f 0x22e616d82e1112e)))))) (q (q (q (q (q (w 0xcc445dc3790ae5 0x136245ec4d909ae 0x9a245fc3790966 0x1d9429388c19106) (w 0x68c0a5814303fe 0x230e15482a70342 0x1fe2435c86b018d 0x220c29348c586aa)) (q (w 0x5f40bc8516918f 0xa9c15485509193 0x233609382489197 0xe7a467c21308d9) (w 0x13f203dc07f00f6 0x117c25084fb0212 0x426207878880ff 0xec4220816507ad))) (q (q (w 0x234608e80768f13 0x2342469c2130e9d 0x110c27148d1823e 0x235e0a2851491ab) (w 0x236612484810795 0x1c4246dc4810dbd 0xf82388c5070942 0x146246ec1e103ba)) (q (w 0xe841ce808501ee 0x3dc1cf48df83be 0x21be1d3886e91c3 0x15cc29684b50905) (w 0x12c421784d691c7 0x8a4051824c91cb 0x128c24848e78292 0x7cc09e48e98986)))) (q (q (q (w 0x132442441f383de 0x1c0c13748eb897e 0x186630c832a84df 0x5d2381c2310529) (w 0x164a476c00d002a 0xf406445938472 0x45c3aa48ef814a 0xd341a584fa91e3)) (q (w 0x23d611a87c891e7 0x149c47bc38709e1 0x13f247cc49d107e 0xbc2162c2c508c6) (w 0x7bc0e248fb8576 0x23f646882ee83df 0x13ba380c2330e01 0x126e24d82ad08aa))) (q (q (w 0x1f7408187690389 0x23f4107821b00ee 0x9cc138818f0316 0x6da081c2370576) (w 0x86e108804b02c6 0x17d23b4c4af09d9 0x1f7630285f1053a 0x22f247fc3550629)) (q (w 0x334071490191ca 0x241605a836a9207 0x222244dc4111135 0x58c3e248898706) (w 0xaec11b82708f8b 0x121e24383d6920f 0xca43f481ef0531 0x35411f8015001a))))) (q (q (q (q (w 0xe941fe83c883df 0x1fa635d832a87fb 0xa62484c14d0795 0xec463490b837e) (w 0x4d40cb48c78082 0x15406685ba921b 0xc32487c0e501be 0xcec02c430d806e)) (q (w 0x23ae26388ea80b3 0x2022488c64b0655 0x111442349138a16 0x24162558904908f) (w 0x14ba400c4451001 0x8d412b452f805e 0x1d661d88758922b 0x1f12162c5090589))) (q (q (w 0x13240f747c58422 0x234e22388d283df 0x21b22cec23d0b39 0x103c3c4486d8c2e) (w 0x40e13e81028f13 0x201a444c3431111 0x165c2c548078686 0x165e01688c88b17)) (q (w 0x231a406c3431019 0x20a446f48c78052 0xd0e1a187e09193 0x1f861a4834d07e1) (w 0x22220f7c01103dd 0x208c1a1488985f2 0x237e22286548687 0x10aa48bc0d10fe9)))) (q (q (q (w 0x24660df843908b6 0x212248dc0d101c5 0x1d92424c4470872 0x8ac0a581ff03fa) (w 0x1b8c13587430346 0x24760c0849f008e 0x9a2445c49d1115 0x247e112849f0302)) (q (w 0x127c02388c31239 0x5543c148c38302 0x1f323c1c23d0772 0x145248ec15b02d6) (w 0x2402490c1470282 0xa7412782491166 0x10c41bc86fa9167 0x12bc472873709b2))) (q (q (w 0x24961bd84dc9247 0xa7445a49278862 0xa5c29e80b29253 0x24b604b80b29257) (w 0x542497c0c70192 0x34414a49318292 0x74249ac4c91267 0x131c3ed49378376)) (q (w 0xa4c0e187ca8fb7 0x130422e4939911a 0xaf40e0829288bb 0x24ee03285a28383) (w 0x24f608a8041018d 0x24fe27881e709d9 0x3824a0c05503b5 0x10540d9494381a2)))))))) (q (q (q (q (q (q (q (w 0x251e152877c928b 0x34440884c71271 0x111c21c88109273 0x38436980d11293) (w 0x170c339870500a2 0x24e2369c641042e 0x15c02a80df0faa 0x190436985c301ca)) (q (w 0x3644a481d68da7 0x24e60dd829101a2 0x11b24a4c23104a9 0x190219ac473066a) (w 0x47439e88d11272 0x1c1436986730b86 0x170c33986d3023e 0xaf615e82908da7))) (q (q (w 0x1c9a3f1c2c10fc5 0x1c9e06884c90faa 0x37c071808700b5 0x252e022876a9273) (w 0xcaa4a6c47709ad 0x111c3e8494f8896 0x10f419547d183ae 0x12fc2718951889a)) (q (w 0x254e009800f0e4e 0x7cc0fb81cf0855 0x131c082872f05a6 0x1c1436a83bb0fb6) (w 0x8f402b80510656 0x6f4009800f0e4e 0xb6c38d85f0839f 0xa7416d41f3822e)))) (q (q (q (w 0xb4e21d894e83ef 0x1f420f9c1f305bd 0x4c00787270412 0xa4c14c8105039e) (w 0x19921ddc23d037a 0x198c32b86270e92 0xb4c0ec494f83ee 0x7ac3e842d382ba)) (q (w 0x3c39381bd039e 0xa2c1dd49558026 0xa2e0e7895501c2 0x10b41ddc13f0791) (w 0x1c8a4aac1d703a2 0x84600987850422 0x167402b81bd0fa1 0x4c00787270516))) (q (q (w 0xa4406582090e47 0xa2e0de80130516 0x16723c1c18d0f05 0x3c3938057039e) (w 0xa7433541cf8026 0x1e163db82908b3b 0x32c14881eb01b5 0x6f40e781d70412)) (q (w 0x254442447b78026 0x4c00787270f6e 0x9ac23d82628f6f 0x3c39387ce84c7) (w 0x8240eb426b8026 0xcac3ed80cb04d6 0x3c39381bd039e 0x66c4a7426b8026))))) (q (q (q (q (w 0x1a243a4866a8f9f 0x4fc0ad87cf0d0e 0x1c9c0de81cf05a6 0x7ec15287b7001e) (w 0x111c0ec400f8026 0x9ac0de81cf001e 0x6f400987230f0a 0xb4e10487be801f)) (q (w 0x6f40e782910196 0x1efa391c26b0026 0x7dc3134727837a 0x18ac22381d902b6) (w 0x3c39381fb054a 0x73c0de87b704d6 0x32c070400f8e46 0x1c9c0f5800f0422))) (q (q (w 0x9ac00981cf0e46 0x3c10387be801f 0x9ac00981bd039e 0x3c3f382d2801f) (w 0x4c0de81cf04d6 0xa240708618801f 0xc94193831f05ea 0x2ac253836a81c3)) (q (w 0x11c0fbc0c7039f 0xd2c070810b0bfa 0x1dc432f42118692 0x844341829d04d7) (w 0x1ad434f84af09ae 0x131425088f28423 0x1f8423382110d76 0x10b403a819b032a)))) (q (q (q (w 0x72c0de86b50d6e 0xefc22781cd0392 0x197a108c327063e 0x1c9e14e872384ae) (w 0x11fc132474989ae 0x1a0c24782a50e92 0x142425087790a0a 0xd241a5834d098a)) (q (w 0x1d263f081770932 0x99432f822304ad 0x7da3c2c4990f42 0xbac0db85fd0072) (w 0x1a0c30c80e50216 0xd2c18f87850556 0x5dc1a48325064e 0x11cc3a486bb0fc2))) (q (q (w 0x18cc209834d068e 0x72c0e481cd0422 0xc9c18f83bf089e 0x19cc35b86b5085a) (w 0x103c10f87e0836f 0x1c8a0fbc3270882 0x18cc20483c90292 0x1f841f681930746)) (q (w 0xd3425482370692 0x8dc0e587268423 0x14ac35d842d0e6e 0x68210fc34d0696) (w 0x197c0a480ab0ede 0x17f413c8047018e 0x38415d810b05e2 0x1a7c319821f0d06)))))) (q (q (q (q (q (w 0x8441fc84670826 0x10b40db82370952 0x7240e586b10d6e 0x1ad40fb844f039a) (w 0x1cda070c327063e 0x206431941b78e4e 0x23ec13c827d0cbe 0x14ac35d81b70d06)) (q (w 0x1ac41a5834d046e 0x8b405682688393 0xd2c1a6879a8397 0x8461ec841683ef) (w 0xf1a10fc3a5078d 0x1c8e1d2842d07f6 0x192c07084410d62 0x1c9e20987e081c3))) (q (q (w 0xc94193880101c1 0x1d2613f825481c3 0x9ee13d822f04a9 0x6a60d581a90f25) (w 0x6ae35a81930ce5 0x125c35d81090d69 0x9a23b7c349092a 0x14743398785812e)) (q (w 0x15e40a2814d0a56 0x12cc1bd82490496 0x135c26e88e508fe 0x142434186ad053a) (w 0x174419e834b069a 0x2b42fe47938d22 0x17440a2814d0a3a 0x641a1479b8d22)))) (q (q (q (w 0x25c3c184ed0ace 0x1cec12686b50ae2 0x174419e85790f36 0xdec1bc86330d22) (w 0x33411284af09aa 0x10b430c80e10522 0x111442484410d62 0xc7c19283270c96)) (q (w 0xf343cd85768f6f 0x1edc1d384830136 0x1e8413482a50562 0x13543568379044a) (w 0x1ac43c986bb095e 0x192c22288490882 0x25523cdc42d064a 0xa441d283fb01b2))) (q (q (w 0x9f415d86b505de 0x1e6c33947b78326 0xa7434186190f6e 0xc7c3c986bb0e6e) (w 0x84c070842d064e 0xc9422288490c66 0x5dc32584410d62 0x1cb6118872c81c3)) (q (w 0x6ae24b84990355 0x197a070c63301c2 0x18cc32580e10e5a 0x203c380819881c3) (w 0x104c0d381a900ea 0x84c1a6834708e6 0x6dc17886828f27 0x1e8415285010d76))))) (q (q (q (q (w 0xd2c3398199026e 0x6a40d5817700ea 0xd1c2398413034e 0x197c0e48213069a) (w 0x104c0d386b50f26 0xd1c1a680e108e6 0x21243198213085a 0x192c2208325088a)) (q (w 0x12bc29586ba81c3 0x159a0d4c34b069a 0x1c8c35a41ab819a 0x38422086b10e4e) (w 0x7da070c6330c96 0xa7439b41b78a12 0x7de0a481a08393 0xf3a391c4410c95))) (q (q (w 0x197c1188727914a 0x102434184d7053a 0x111442484af0d62 0xc9407087230c96) (w 0x5241354793885a 0x1e6e39d826b827e 0x1f841dc852b0329 0x1aec3cd86b50ef2)) (q (w 0x1d41a5834d0f26 0x1ac40cd842d0692 0x192a1dcc0e10e46 0x1e4e2398779842e) (w 0x1e4a3cdc73b0d61 0x1e6a3c9c347069a 0x6523cdc6b104d6 0x52432f82530e2a)))) (q (q (q (w 0x1ede0cd8075027e 0x65409c84a707d9 0x66c1a48075069a 0xe8c1e440758fc2) (w 0x1edc03a84a907da 0x113c3cd86b50fc2 0x10241dc87930a16 0xc7c1a687230d62)) (q (w 0x3842168349064e 0x4e609f877080eb 0x3841fc826b079d 0x1c8c3588075085a) (w 0x38625f84de80eb 0x9ae285877908e1 0xee603a8347069a 0x91c0d281dd0341))) (q (q (w 0x213449f83970f16 0x11c428486bb092a 0x197c05180a50ef2 0x24f4063810f105a) (w 0xee435b81a90e9a 0xdac055869f008e 0xcf41a3834b069a 0x1d434885d10692)) (q (w 0x17f435684ab0d06 0x73c35a43b987f2 0xd241a586e304ce 0xa5417286f8839f) (w 0xd2c1b586f70172 0x122c118834900e6 0x129c1a4834d07ee 0xd1c03a834d08e2))))))) (q (q (q (q (q (q (w 0x15b4185894a85cb 0x29442f851d0b2e 0x174419e804711ce 0x1d8c0c081790d22) (w 0x1a7c172865f0bfa 0x60435a840f0d62 0x19cc1fc877902ee 0x312172c6830772)) (q (w 0x231c44181a1003e 0x24f415882b311f2 0x174419e826904c6 0x20142ac444f8d22) (w 0x174419e801f106e 0x1c8e023869e89bf 0x1a442e8833d109a 0x1d8e05680af07f2))) (q (q (w 0x174471841d0e6d 0x50449082470012 0x1dc41bc837b0cbe 0x10443580850742) (w 0x137c3b18805022a 0x1a442e8833d027e 0x97415880ad015e 0x6dc35d84af089e)) (q (w 0x156202ec3f90d06 0x1740d0819f0082 0x2bc2e8833d0562 0x6dc35d84af089e) (w 0x19cc1fc86830932 0x68202ec5fd0772 0x1a4419e88c7114a 0x137e11180af07f2)))) (q (q (q (w 0x137c0f087230345 0x13bc0e787a10cbe 0x12bc2fe844f00ba 0x19cc24c81b70d76) (w 0xb941fc86830772 0x17413586b680bb 0x1a0c03a8347069a 0x5843ba405d8d5a)) (q (w 0x197c123870a836f 0x1a0c26c864b036e 0x91c1fe41b7895e 0x2640a841cf89a6) (w 0x1fbc1248483028a 0x73c48088e509ae 0x1a442e8833d1212 0x73e1bc83a5092e))) (q (q (w 0x1dd438081670acd 0x197c135c27f0df2 0x18cc34181b7039e 0x5540e941b7895e) (w 0x1cc03685670fa6 0x1fbc12541558baa 0x1a442e8833d1202 0x894482867285cb)) (q (w 0x149a1dcc3490696 0xe741cd80eb0106 0x10bc1a1877d127e 0x174419e87bb0862) (w 0xdec47143fd895e 0x145400483fd06f2 0xee412681450a26 0x1a442e8833d012a))))) (q (q (q (q (w 0x25021dcc3a5092e 0xee40aa83fd82c6 0x197c484864b0c32 0xc9c18f81b704d6) (w 0xe943198683064a 0x142c35d86ad0d6e 0x1ad434f84710a12 0x1054209821d0d62)) (q (w 0xd34341805d0c66 0x1761fc8075068e 0x56c0b581ab0521 0x8bc12b4155838e) (w 0xf4c01283048357 0x10c435841b7863e 0x7f435a86fb0212 0xb7416d86e30232))) (q (q (w 0x1a442e88349067a 0x6dc3b841c7912e 0x9ae0b68770836f 0x71c093809702a1) (w 0x174419e87a107ea 0x71e00f829d0d22 0x71c15284a30a09 0x6a435d82490ce6)) (q (w 0x1cc425684b30962 0x1dfc26e84d90f16 0xa74356834b069a 0x71c23b84d8838f) (w 0x52445941c7853a 0x104c31985fd0693 0x125c3b786b50d62 0x1a442e8833d08ee)))) (q (q (q (w 0x24243f782488773 0x1ac4480814911b6 0x1a442e8833d081e 0x9d21e9c3f90d5a) (w 0x17f41438117008e 0x5dc0c086730956 0x15bc20e841b07c2 0xcf434f8417077e)) (q (w 0xa7416a83f90d22 0x66c32f86ad0772 0xdec1bc83d30d6a 0xa7435681c709ae) (w 0xee602e81b70cbe 0xe9448481cf05c9 0x104c35886b50d3e 0xa741dc8633082a))) (q (q (w 0x6dc32f86ad038e 0x1b720e7c05d07f2 0x25444680a7054a 0x74c0ed80550fa6) (w 0x7c29a88b903f6 0x92c2b98673027e 0x12b425881a90492 0xdec30c81cf08fe)) (q (w 0xc9c18f86ad06f2 0xcf4192807300da 0x1d434885d50ba2 0x6dc32f81c7053a) (w 0x138a02ec64b00ba 0x1adc036c4bf00ea 0x11f41f0405d80ba 0x1414142876680e7)))))) (q (q (q (q (q (w 0x131430c852b02aa 0x2104152829d0cbe 0x84c341850d113a 0xd2c18f834d042e) (w 0x1adc0fd8325064e 0x11bc32586ad0bfa 0xd1c03a805d08d6 0x4b202ec06d069a)) (q (w 0x12fc271406d8752 0x29e255827080eb 0x4b600485370151 0x145a0aac05501c5) (w 0x1340d741a9824e 0x28c052851c835f 0x71e2b082a0836f 0xe7a0e7c84709c5))) (q (q (w 0x31a150c39d065a 0x2462172c8310e72 0x6d218fc3b7098e 0x1b3a048c08b0122) (w 0xa7430841b58ee6 0x1c6432143258c42 0xcf62ce867a864f 0xd1e365829d0d11)) (q (w 0x1c1203bc05d00ed 0x174397434b80ba 0xee602e8716869b 0x8221e9c05d0e79) (w 0x1743cf420980ba 0x109602e8424882f 0x1b52163c05d058d 0x1740f5444f80ba)))) (q (q (q (w 0xcae02e832a83d7 0x1d7a103c05d040d 0x1743fb446b80ba 0x82e02e820a895b) (w 0x40a26fc05d11a1 0x17447e410380ba 0xa2e02e828a8a2f 0x254a29bc05d0fa1)) (q (w 0x174169455980ba 0x3e02e800e85a7 0x1761d0836f0715 0x18922b3c23f0bb1) (w 0x117c1f7459d8f4a 0x65609781948ba3 0x22c22eac0cf06ed 0xa9416e45fd83be))) (q (q (w 0x192e07980c68c67 0xe4a2bac57509c1 0xdfc059836d01ce 0xe042c0853f073a) (w 0xc2c1b585690ada 0xc541888351060e 0x22c22c0c0ab0996 0xb740fe814101e6)) (q (w 0x6d4170824910c2 0x31c47780a30b02 0x1aa4206804711e2 0x11ec24986c3022e) (w 0x1a3435c869b0bce 0x18f424a8499092e 0x141c2704581892a 0x197e2c084e18972))))) (q (q (q (q (w 0x1c94339c2370921 0x169a341c29d067a 0x19bc11c823b0606 0x19be29783108b4f) (w 0x7f416e80c701e6 0x103402382e103fe 0xbfc1954691892e 0x124447484c10d3f)) (q (w 0x124c34885a70d5b 0xec434181170932 0x169e24a84990926 0x169c35283470d21) (w 0x19ca2d3c497022e 0x10b43ac4673898a 0x1a0e124894d027e 0x19ac348c3b10ce5))) (q (q (w 0x160424985a70d12 0x19d22d3c499092e 0x124c2d386bf0d22 0x126424b865f0b02) (w 0x1a4605580c68b4f 0x11c11b82cd04e6 0x124c14e833d0d4e 0x1b7c363433d8932)) (q (w 0x1a741a446a588f6 0xd2635185cd0d1e 0x50407986951161 0x20c406388290292) (w 0x7fc0fe82dd0492 0x2941a4804705c2 0x45c19e86a50f1a 0x904143847708f6)))) (q (q (q (w 0xa7436f433d8b02 0x11ec19e86c10d7a 0xf2a19ec5a70cbe 0x16060a483498812) (w 0x11e42d3833d0d0e 0xa7423d8682867b 0x169e24b86390c56 0x173645988d71201)) (q (w 0x1a0e12580a50146 0x18d414e85a70c6e 0x18c431685b50c76 0x11ec32f833d0c56) (w 0xefc0e7433d88ee 0x169e1668710839f 0x124232fc29d0495 0x1ec434f46a5876a))) (q (q (w 0xcf432a82bb0fe2 0x1ac624a86230eae 0x11e435885810d91 0x117c3844479892a) (w 0xd5c1cd45818a12 0x1ad62c0833c8d63 0x11e424c833d0da6 0x1b943d984de8d6f)) (q (w 0x194428482c5046e 0x124c35b86790586 0x126424b833d092a 0x1ad430746b788f2) (w 0x187c35b84790932 0x11c235ac4970d6e 0x131435a46b7869e 0x13142c0447988f2))))))))) (q (q (q (q (q (q (q (q (w 0x126431484970c72 0x125423c863d067a 0x11e611d8592867b 0xfbc21184c90d3d) (w 0x104418184790922 0x1d5c19e81931136 0x11e624987530762 0x138a2c9c63304ed)) (q (w 0x1b3c392849511be 0x11ec3414629892a 0x1ae434d85e708ee 0x1a3414e84790d92) (w 0x12543618629092a 0x124c13e890688f3 0x11e419e87530326 0x21c09144798eae))) (q (q (w 0x18a606f80e301fa 0x1e32319c38d122d 0x8dc13b4683853a 0x18cc40846b5859a) (w 0x12e4271844d087a 0x10f633d860f0c82 0x19cc41387b10779 0x194425c8559059a)) (q (w 0xcaa226c6cb0c3e 0xda4295455981a2 0x104c22f83f10d6a 0x113435cc1930c67) (w 0x126424b8493087a 0x164a21ec33d08f2 0xa74249811706ce 0x6cc01c8310889b)))) (q (q (q (w 0x19341098249027e 0x113435086bd080e 0xfc424783b1060e 0x11ec249819307de) (w 0xcf4209843d053a 0x1fca226c47908be 0x17522c9c4c1047e 0x164c34f83630986)) (q (w 0xc0c1f7818d0f96 0x117c20983b10212 0xfbe14e85cc831b 0x28c1f7818d0ced) (w 0x19c43078683014a 0x113433a85c10cda 0x11e419e84770926 0x1fca0c6c43d0932))) (q (q (w 0x24141c6869f0982 0x1a7a226c4930476 0x4f424888e90852 0x62c11c83b502b2) (w 0x1b14181844d0e56 0x1a0c05280a307de 0x1afc34b86b3061a 0x124c0c686790bbe)) (q (w 0x125c23c833d08ee 0x19aa09ec43d0932 0x126409e86890d72 0x11e419e8493092e) (w 0x9c42468580827b 0x124c0c982c304fa 0x1b4c307418d867a 0x4f423c818d07df))))) (q (q (q (q (w 0xd4483418d8932 0xbc2081c27d0206 0xb0c13e8509043a 0x63424b84990cf2) (w 0x4f623c833d027a 0x636008800b0e55 0xfc219ec1450a39 0x17d2214c41308be)) (q (w 0x106c439443d8e36 0x11e63f9869e889b 0xe4a2c9c413119d 0x223225ec36b097a) (w 0xe3428245cd898a 0xda428245d58986 0xe461c8807686d3 0x19c624a813d0c0d))) (q (q (w 0x11ec12485a70879 0x4f424c85f30ce2 0xc2c18845a78f5a 0x66c09e85a68d07) (w 0x4241b1852a8b4f 0x4f42f9867108be 0x17ca2d3c5a70932 0x19c42d384990b02)) (q (w 0x13143384581827a 0xe4427f45818b02 0x160409e85ec8723 0x19c424986328b03) (w 0x282249c5810326 0x124c2f94581819a 0x144a249c499027a 0x4f430145a7828a)))) (q (q (q (w 0x36a09ec493092e 0x15c427640db819a 0x1c6431f4493927e 0x19c621b88008c67) (w 0x182c35cc44509c5 0xabc44a46bb897e 0x1b5625f86b88da7 0x65a360c6c10c9a)) (q (w 0x1c1613b829303da 0xa4a384c20903b5 0x4d63828277026a 0xdac382c73501bd) (w 0x7b60f6890c8e23 0x1c5e11b829304e2 0xf82384c4410e11 0x73a274c47d09d2))) (q (q (w 0x15240c34719897e 0x23ac1dc471b8a26 0x4d611b81348e47 0xf2a392c085073d) (w 0x57c2d5472f91b6 0xf74279473582e2 0x1cf61a287fa87bb 0x1c923a9c16b04ad)) (q (w 0x112407047258102 0xfb4097887c81c3 0x34406f43ed87e6 0x112619883ce87e7) (w 0x19322c0c23f0b01 0x95411985d902d6 0xc1212cc6f904b2 0x1ae432147578046)))))) (q (q (q (q (q (w 0xac01682628d73 0x1d8e0af887a8ebf 0x7740f0888704c9 0x1dbe0c087c68ecf) (w 0x8fc066890b0655 0x1dd611f84908ee7 0x5a06bc10501ad 0xd4c28f4105804a)) (q (w 0xd4e22b85710b4a 0x35e14980d70531 0x1de634c84af1045 0x121a102c205126d) (w 0x58c0d9448782ca 0x1e3604283a08eff 0x1d723c9c11905be 0x14742bb475d87f6))) (q (q (w 0x1e6e36a86548a3b 0x1e8404081dd0351 0xfd404b82db05ba 0x131c34f41a9803e) (w 0xe0c278479f8992 0x86436d47a5896e 0xd8424147ad869a 0x1ec06347b78fde)) (q (w 0x1f3e0f183e08f7f 0x147c403857f0d61 0x3443ea82948aff 0x7c423246b18992) (w 0xa8c2b0857883e3 0x712151c4b5096e 0x10bc26a47d1884e 0x11c20681a48fa7)))) (q (q (q (w 0x1f8622084748fb7 0x1b823f3c16f0e11 0x24aa370c75b091e 0x9ac32647f18056) (w 0x1fee3b886608fef 0x18a606686290141 0x16aa089c1130a4d 0x56e312816b02b6)) (q (w 0x5840ab81670b51 0x1cd20adc15b1003 0x59c2d9416982d2 0xbf41ef47358c12) (w 0x4cc00b480f85f2 0x209e07481a89023 0x1dcc423c4c70655 0x1441dc84c90ee7))) (q (q (w 0x33448180df00ae 0x6343b8816b0e56 0x11c0d1400f801e 0x21360868852831b) (w 0x8c430f800f0ca1 0x240c02b8772801f 0x21ee0b5877090a7 0x56a089c10d0225)) (q (w 0x209c281487d8df2 0x209e44582dd0db2 0x1da443c88304cd 0x92a05bc033016e) (w 0xcec3ab488b8452 0x212622288488eaf 0x175235ac4a50d69 0x4f43d045d58946))))) (q (q (q (q (w 0xfd609e83f48f43 0xa52339c4a50ce5 0x4f43b64895897e 0x1dbe1ff876e8edb) (w 0x1f9a23bc47709d1 0xa2c48744e98016 0x21be17e886e8fcf 0xd4a151c4af0545)) (q (w 0x102c4614353868a 0x15fe42d857e8817 0x1dba42dc50b1085 0x91c0d4476f893e) (w 0x1c0638087348353 0x3c4077873304cd 0x3c605a858081df 0x4ee213813b0779))) (q (q (w 0xef6254819304ed 0x109e017802d07c5 0x17ba399c7810e55 0x24d4195473584d6) (w 0x194a44dc2370f62 0xa418948a5923a 0x111c23a48c3805e 0x248405182b4919f)) (q (w 0xeac1ef42b59252 0xa7415a43df8836 0xd62468c84d056b 0x1fca292c5250af6) (w 0x8bc3ad47f3898e 0xcc41b7844c91b7 0xdda226c7370f16 0x1caa46fc36b0dee)))) (q (q (q (w 0x23ce328828b0ee6 0x1d9247cc1610509 0x99413381850306 0x1cbe0a4872e91f7) (w 0x23f6008800b0b5d 0x17ba486c9490be1 0x1f72487c5f10e5a 0xa4a39ac2d50e6a)) (q (w 0x14439141c38386 0x1c8e07180df00ae 0x95a3eec4c71215 0x9ec312490b82ae) (w 0x247643783ca9233 0x1b2495c8e50c9d 0x23e412b406d8372 0xdcc37e41b99292))) (q (q (w 0x23e622f85048dfb 0x1b6a41cc0eb1071 0x8644674941804a 0xa1c139421986b6) (w 0x2124104894086b7 0xa4c0dd8077126a 0x9c2467c2950196 0xad42a84271859a)) (q (w 0xd3432849418a32 0xe3446f494d8bc2 0x1d4c48a85ba91bf 0x8c432a81610516) (w 0x943d649158c46 0x254645483c8929f 0x4400580130b51 0x37a105c20b0426))))))) (q (q (q (q (q (q (w 0x16824a9c0e3010e 0x4fc3d6495791a6 0x235e0a688d68f5b 0x71616781c50531) (w 0x25662b984b31179 0x10a20acc1590361 0x8ec2cc44298326 0x18a611f86288b33)) (q (w 0x246c4adc4390655 0x58c02a83fd11a6 0xb7403e88ca92bb 0xee24afc0c705c2) (w 0x264241496192a6 0xa6416787d092c7 0x55c40080cd0b9a 0x8c430584910ee2))) (q (q (w 0xaa44274157898a 0xd1449d84588fa3 0xd8c47c830c868b 0x13141c0836b0946) (w 0xa9446580ab0e4a 0x45c17086dd12be 0x128c2dc86490c9a 0xd8c0ab863286c7)) (q (w 0x192a0abc6410946 0x5240d240eb81d6 0x192e07a83f486c7 0x2042260c4c11141) (w 0x19cc44687b3004a 0x139c16684c50ee2 0x9412b47b3845e 0x12e625c84e29023)))) (q (q (q (w 0x213e250845f07ed 0x7120abc19b02ad 0x716262888d019a 0x1e3a129c87d04a5) (w 0x21fc2788641054a 0xdfc2c7851b096a 0x245c1c0839d0542 0x138c338836d01a2)) (q (w 0x12543248645097e 0xe2a2c7c1170996 0x20a441882970b22 0xa5e08b839d01ee) (w 0xcaa3c7c4150fc1 0x174221dc44b0876 0xf0c4b1444b8942 0x174648084d70a2a))) (q (q (w 0x10b40fd89251171 0x1f940ec81d10be6 0x15448d832b037e 0x17ac14585af0602) (w 0x17ec2fb85ad012a 0x1b5c0a8892483b3 0x12cc257860703b2 0x5240a681450ba2)) (q (w 0x17ec124824b027e 0x16b42fb85ef11ca 0xa2c31485ae82a3 0x24043f785eb0032) (w 0x16b42f7815108fe 0x17fc16a85fb0bee 0x55407d80e482a3 0x6ec15e415580aa))))) (q (q (q (q (w 0x81c0eb41d989be 0x24d42564207837e 0x1541a580170faa 0xaf6145805700a2) (w 0x136419883df0add 0x129413843df89ae 0x12b6155882684e3 0x10f42e8c6d50bdd)) (q (w 0x17dc2d6882705aa 0x1f8615584950bf6 0x1df4277844d05b5 0x1242226c4af092a) (w 0x12c43e947e5898e 0x209e2ad829e8fa7 0xa2c314895d0f91 0x1d4c31487c890fb))) (q (q (w 0x21f2450c2310e2a 0x63243ec6430dfe 0x454063418d880a 0x32c16948f98086) (w 0x249602b80e3051e 0x171c2df829d0bc9 0x99407980b09277 0x1543ea40b184d2)) (q (w 0x257606880e30e46 0x120a38fc3b10e3d 0x3343e4495f86e2 0xa2c07280df00aa) (w 0x82401281da92c7 0xf3c02a85c7085a 0x190c02a80e301f6 0x1ff24b2c4090292)))) (q (q (q (w 0x254c1dc80570992 0x1f2406689030fba 0xa2c2e389650faa 0x1f7632189630c86) (w 0x2582445c0a31115 0xc0c3ea87c9019a 0xa2c2e389630f3e 0x1f7632187dd0d0e)) (q (w 0x1fc2481c4a10981 0x190a4b0c52f0302 0x1f763ee86591142 0x1041d080850349) (w 0x8cc48541a5822a 0x240446b88b29143 0x10dc19548b3895e 0x225406884e311aa))) (q (q (w 0x222c45986cb097e 0x12b433c8237054a 0x1a5c359861f027a 0x235c49444378bbe) (w 0x10de21b86be912b 0x206c03c879f1299 0x1acc34b85df1252 0x226a46ac2ab0cf2)) (q (w 0x2494195490b859a 0x194430f84c9098e 0x132442349258bc2 0xa2c4338732908f) (w 0x21e643c836a8e67 0x13f2106c20d05e1 0x774297494d8946 0x1f8e11887e292c7)))))) (q (q (q (q (q (w 0xdec1d081150a3d 0xe0c1c383530ae2 0x13521a9c4570b4a 0x2822b8c4b306f2) (w 0x8449c4965846a 0x259e190891b01a2 0x256e0ed844712b5 0x15c479844f0d61)) (q (w 0x19442f0805500a2 0x113c48d895a889f 0x9240fd813f0ca2 0x199411286031082) (w 0x113e366861f001e 0x1acc34b85df0959 0x113c0078665027a 0x1f400e85fc889f))) (q (q (w 0x32416e82e101e6 0x89c12781170186 0x253c395424f8496 0x18a4485828b088e) (w 0xb5426285e10ca2 0x113c30f86cd0cf2 0x23543d68650895b 0x17840e48925085a)) (q (w 0x1b1430f844f0cf2 0x199430186dd086e 0x1b2a227c4ad001e 0x10dc362844f0e32) (w 0x199425686030dba 0x1b543284437801e 0xb540078665068e 0x4f43db4347886e)))) (q (q (q (w 0x2940518596886f 0x4f449e80c504d2 0x75a227c85f044a 0x137c0ec81bb01b2) (w 0x5bc06d872a895b 0x85c256828b03b6 0x36e2f086890882 0xd2c39588471119)) (q (w 0x36c028805500ae 0x178430f86510516 0x56206dc3470d12 0x36c36241598316) (w 0x240446b88b481b7 0x10e42ac418b9116 0x12b40ec8559888e 0x1a2410e85e10e66))) (q (q (w 0x177e1a386510c3e 0xb1e25182c70721 0xbcc17b82210695 0x137c1a5820c8443) (w 0x22b2106c221023e 0x36c2ef86390812 0x1cca007c00f0cca 0x85c007842d095a)) (q (w 0xd1c34486510c3e 0x169c41f400f8bc2 0x3c35f40db8e0e 0x12e025877e801f) (w 0x16ca1a3c4ab0b85 0xc8436a805b1286 0xdc1b581230726 0x9dc15d806f00ce))))) (q (q (q (q (w 0x4c008800b046e 0xe4601980350d6a 0x12541c888790bc9 0x17a41a38277054a) (w 0xd401982370d6a 0x17721a3c5c3006e 0x43c061439191ae 0x142427f45a7815e)) (q (w 0x177e05288908b87 0x25222fec1150f7d 0x122c4a6460384fe 0x1c1422f8509109e) (w 0x6042f084a706d6 0xd401986030b6e 0x171c0858347006e 0x4c2ec85b3022e))) (q (q (w 0x113a30fc00b0022 0xd1c2e585d3008e 0x194627385648c73 0x1784253836b0e0a) (w 0x294051858b0306 0x174c0138033018a 0x43c08a810b006e 0x187c2df85b3022e)) (q (w 0x99c13482a503c6 0x176447e83470932 0x1996009800b0022 0x19462e980270ca1) (w 0x24d42d481bf12ad 0x4424484850526 0x1c4433cc0130016 0x304383813f0ca2)))) (q (q (q (w 0x16fc31c85b70cca 0xa940f185cf0c3e 0xdc019826704d2 0x45408583470932) (w 0x23f42d98117021e 0x2c00880130bb2 0x194632887048c73 0x68a332c20f0f55)) (q (w 0x16a433285b70f32 0x19440ef82b10b76 0x2c00882a504c2 0x19461a380130b8e) (w 0x172c2e981470ff1 0x104c2f04665868e 0x10542ee889111f6 0x1a261a385cb0ba6))) (q (q (w 0x16dc344821d0365 0xc432887a10cca 0x43c08a810b006a 0x17642d981170b8e) (w 0x4fc05f800b0022 0x23f431c80bb0e0e 0x19461a384990026 0xc54188839907b9)) (q (w 0x16da1eec3470f42 0xa9415888a70cf2 0x3c2f4840107ba 0x19441b584a70946) (w 0x172c2e980330b9e 0x17642d98115006e 0x4fc05f800b0022 0x23f431c80bb0e0e)))))))) (q (q (q (q (q (q (q (w 0xa0a1eec3470026 0xbce17a82f3043a 0xdaa328c33b01c9 0x178430f84a7057e) (w 0x1dc409f87430342 0x16dc2e780370066 0x171c1a386030f32 0x2c00885d9022e)) (q (w 0x1d6a15fc01311fa 0x16c3ab83730f4e 0x194415f80e501be 0x18e405f83dd0b7e) (w 0xdc019810b0b66 0x23f4005801100ce 0x258c0d0405b8026 0x2fe02387db0e86))) (q (q (w 0xc5418883550272 0x16dc3cc804710be 0x442ec83051132 0xd1c00988fd0016) (w 0x237a15fc3210b9e 0xaac2dd84c50946 0xdc009800b0022 0x17721eec34704b6)) (q (w 0x1034203816982d2 0x20042db45c78022 0x2584188461f8022 0x171c30f8047104a) (w 0x77405680af0ee2 0xf74132826705be 0x442e982bf0f92 0x126400988fd0016)))) (q (q (q (w 0xafe2e7805b068e 0x56c16fc0470f85 0xd1c00884a7001e 0x5a21eec5c7027e) (w 0xd1c00882df0e16 0x17720b4c5c7027e 0x117c08483f70e42 0xdac1c981690bc2)) (q (w 0xcc09f85c707ba 0x173c0378037006a 0x4263b8801311fa 0x20bc2d442bf857e) (w 0x48c49d84bf09c6 0x19c009800b0022 0xa3424843dd80de 0x1fac1d184a7051e))) (q (q (w 0x1c2c37f83cb0bc2 0x17740ba8305080e 0x4c00585a90b9e 0x1f6a0bac13f0022) (w 0x6fc2db81d703f6 0x173c0ba869f02ca 0x16cc071891b0b52 0x23f409f800b0022)) (q (w 0xf540ba428f8026 0x442d980e3051e 0xc520bac0130016 0x11c22781a1118a) (w 0x1d5c0b285b70f32 0x17642e585d302ea 0xd1c47e85a90b9e 0x4c00585bf027e))))) (q (q (q (q (w 0x16cc1ee82d50022 0x2c008813f0492 0x173c15f85bf11de 0x5d602d801311fa) (w 0x1d3c0e981bf0b41 0xe0448b828f842e 0x114c00743d5873a 0xacc22886fb07ee)) (q (w 0x1df43b4893f091e 0xe7c2f4893506aa 0xe041b2838d082e 0x172c2e98027122e) (w 0x173c1a38037006a 0x1344147806780ce 0x12641ea837b06f2 0x2c00885d9068e))) (q (q (w 0x1344033428f8026 0x245c1c0839d0542 0x15c421c84470b42 0x24ec2d4828f085a) (w 0x17942d983470932 0x2c00880130bb2 0x15cc220839080cf 0x1374258837b0b52)) (q (w 0x44216857109ae 0x174c01380130016 0x2512147c88b0b96 0x235c2db85dd0426) (w 0xdec2d485731242 0x15c426b84dd0962 0x9c009800b0022 0xd401885cb0ba6)))) (q (q (q (w 0x60c00440319116 0x120c200852d07c2 0x1d6420e841b001e 0x13340c585dd0ade) (w 0x174c013837b06f2 0xd1c24c888b0b96 0x16ec251836a804f 0x441ce878b0702)) (q (w 0xdc009800b0066 0x9241478031004e 0x442ec85e500ce 0xafc2df88ef0016) (w 0x16c00988fd0b9e 0x121425e402782ea 0xdc01984b909c6 0x10fc182403180de))) (q (q (w 0x2c01380310886 0x23f40b48770804f 0xd1c01382250b7e 0xdac253800f0026) (w 0x173c01b83810066 0x31401e85ce8063 0x171c0b4866e806b 0xd400d87710b9e)) (q (w 0xacc12e85fd0b16 0x1764018893f09e2 0x4c47e800b0022 0x8b4115847f0932) (w 0xd1c01382250b7e 0xdac1c681088063 0x16fc01885bb0946 0xdc0198027044a)))))) (q (q (q (q (q (w 0x4c0058011068e 0x67c03e81a08017 0x4e07482dc8023 0x9e16084c51299) (w 0xc32018c40f001d 0xf64232403387b2 0xde1d8800e806b 0x3a02dc3b7001d)) (q (w 0x117c007406787d2 0x4261f8800e80df 0x65a0b4c3d90331 0xf642c3417587b2) (w 0x65e254800e8317 0x3a0ccc411001d 0x129c007425d8826 0xafe250800e851f))) (q (q (w 0x3a186c3e7001d 0x116c00741938326 0xd96230800e868f 0x3a1c8c3eb001d) (w 0xf6437643b18eee 0x6460c8800e876f 0x3a1eac7a9001d 0x1d64007407f80fe)) (q (w 0xf9e3c4800e87bb 0x3a1f4c783001d 0xf640f6431f863e 0xfae2c9800e83db) (w 0x4d21f6c3ed001d 0xf6438b413587b2 0xef61de800e87e3 0x3a1fbc429001d)))) (q (q (q (w 0x1304007440f8896 0x104e481800e8823 0x4ea007c71f001d 0xf640f8413b87b2) (w 0x5e005801683e3 0x177c25981451261 0x1cc426c84dd0492 0xe721ecc8e51116)) (q (w 0x19aa20bc38701da 0xac39c442987de 0x110e1848832887f 0xd2a03bc00b00ed) (w 0x2c1a6434b8016 0xee600583b8869b 0x8221e9c00b07a5 0x2c21242098016))) (q (q (w 0x7ae00581ea884b 0x11aa225c00b0fa9 0x2c3eb444f8016 0x117e005888488b7) (w 0x145a230c00b09bd 0x2c16944658016 0x11ae005870885a7 0x233a250c00b0e45)) (q (w 0x2c08244a78016 0xaf600582bc820b 0x25720ecc00b03b1 0x2c10344a98016) (w 0x12b600584ac840f 0x882163c00b058d 0x2c10642218016 0x83614784908017))))) (q (q (q (q (w 0x540de828b01ad 0x12e6021876a81af 0x159a009c0130351 0xd2c14a41a9847a) (w 0x42612e8108897b 0x1762260c06f09f5 0x392119c233046a 0x186c1a58051023e)) (q (w 0xafc03784fc89bf 0xc401b840e89f7 0x145e474869e881f 0x159e111817704e1) (w 0x652138c23704e1 0x65c48341e983d2 0x108448d832a8b0f 0x193402a83fd03a2))) (q (q (w 0xa2c31485d88b17 0x234c2c585938c9a 0xb5430d864d0426 0x162c0b185928b17) (w 0x162e16a864d0c36 0x140c125801304cd 0x37a009c225027a 0x3341dcc9530772)) (q (w 0x193414581a90bb2 0x12b42ac81d88353 0xfcc19544ad8c9a 0xfce32684470872) (w 0xfcc1fe87810bb1 0xa2c342820f095a 0x1c3a1f9c58b0c9a 0xd722acc0fd01f6)))) (q (q (q (w 0xb141634337866e 0xb1e1f9861a858b 0x24da19bc089066d 0xfce08e8461089e) (w 0x113e170810b10cd 0x3940d4816f07e5 0xaf632682bd0f3e 0x164a1f9c7b30c35)) (q (w 0x198430d822f0ea6 0x1a1432686c1053a 0x19d409c87428b17 0x1a841638635008e) (w 0xabc29283148b27 0x126c39b84310712 0xfcc43086c3095e 0x164c416858b0d0a))) (q (q (w 0x1aac2eb85ff008e 0x18d435e83ff0d82 0xe2616384970d42 0xe2433081490795) (w 0xe94163863507fe 0xcdc0ed43898d7a 0x1ada1e5c45108e2 0x634189845103f6)) (q (w 0x19341c4844107ca 0xb1c31a85ff008e 0x1b0a189c4970d42 0x7d43e043f389da) (w 0x11c421181f1006a 0xd3c35684910bb2 0x19d418a845f016a 0xe8c24082690606))))))) (q (q (q (q (q (q (w 0x6340fd864d0882 0x125c05581a1027e 0x17fc02383890806 0x7c635082c70c6a) (w 0x11040f883cb07c1 0x4fc0c681fb0c9a 0xe2420184970342 0x18d435085ff008e)) (q (w 0xd3c18a41f1858e 0x11c326844108e2 0x1a8416386350bfe 0x117c35683f28797) (w 0xe8c23e86750606 0xf2c22883e10dd6 0x17fc24b818d03f6 0x7c41b583810d42))) (q (q (w 0xe242018313060e 0x136a0f8c2c70c6a 0xd64123832f065a 0x1dec2a2857b02a6) (w 0x95a0a9c097003e 0xaf430d42338466 0x8cc330865f0d0a 0xc0c18a808502a6)) (q (w 0x175c240847d075a 0x4fc0c683bf0d26 0xe2420186c10342 0x18d435085ff008e) (w 0x11441e54153858e 0x7ec0f8815307c2 0xe242018497031a 0xb1c31a86a10bfe)))) (q (q (q (w 0xc0c0d4861a82a7 0x54e1c48153090a 0x32406280e90fe1 0x1cdc35686c283e3) (w 0xd6423a832f07a2 0x1dec073857b0412 0x175c0f880a51162 0x193422086ab0d26)) (q (w 0x19d4181845f0956 0x39e360888b069e 0x17c04188ef05c9 0x17fc349888b01ce) (w 0x162a073c6a1062a 0x186c07381f1857a 0x5fc0bd81810cea 0xb1c31a840302a6))) (q (q (w 0x236c33040e78712 0x60433a864d01ce 0xb1c31a838902a6 0x1a8402385fe81cf) (w 0x39e07382c70c6a 0x1c2c09f81490ff5 0x1af20a9c2c70c6a 0xc520a9c1530fee)) (q (w 0x77c2ca8233810a 0x63405681470282 0x3cc2ff804705be 0x19843d0822504d2) (w 0x125c33a818102a6 0x1a8416386350806 0x3ac16e820285cb 0x31c21f806300be))))) (q (q (q (q (w 0x155442682028627 0x7f408d432d8102 0xc4c040832d00c6 0x28c49085430aaa) (w 0x18e0a08147048e 0x10fc44581f10c35 0x18c3a680c901d2 0x5240a381410d7a)) (q (w 0x96c35586930bae 0x11c20181a1031a 0x18d435082e50bfe 0x6ac3304063858e) (w 0x100c0d0813f00c6 0x18d417285ff008e 0x204a031c6a1058e 0xaf435e411b8f66))) (q (q (w 0x3b42a0808106c6 0xb5428486c3095e 0x198430d8403092e 0x11c031817f02a6) (w 0x18d407386a10bfe 0x175c35586c1058e 0x3b4468868481db 0x1b0435586930bae)) (q (w 0x18d4031817f0bfe 0x3b60a98661058e 0x142427b828704dd 0xe04075877d0d86) (w 0x2ac04b836b087e 0x3b447780c70192 0x5dc0bd81530cc2 0x12ac2ff804700c6)))) (q (q (q (w 0x1a8401982e504b6 0xb1c31a84970d26 0x1c2a031c0e70d82 0x3b63b880e7827e) (w 0xf740b7879f0351 0x186c32680630882 0x193410b84ac82a7 0x1b9426f864c8353)) (q (w 0x6a630d864d0352 0x113416e811b0d85 0x5dc05a8277054a 0x65c2c581a10bb2) (w 0xa1409f825102d6 0x1a4c12c87151056 0x18d402380630c9a 0xb1c0a9859b0bfe))) (q (q (w 0x46e36086850d42 0x5dc0cb832d04e9 0xd8c0d0867503fa 0x52414e8503056a) (w 0x11c08d8661050e 0x1a840d486850bfe 0x18d435586930bae 0x166c36086bd00c6)) (q (w 0x19d2031c2c702a6 0x1e7412481a10ace 0x11c3308149053a 0x18d42ff811b050e) (w 0x54c2cd86c10d7a 0x142434286a1058e 0x219c2ec411b80c6 0x186c14584ad0f02)))))) (q (q (q (q (w 0x18c265850d042e 0x18e360811b0c9a 0x182417f835d0f1d 0x18744a08079116e) (w 0xab444588b30c16 0x16c436981fb0dba 0x18c2f586171082 0x143430886230c26)) (q (w 0x18aa08dc4cb064a 0x54e08d87dd10fa 0x24d400b83010fd1 0x195414586290f62) (w 0x46c44b867d046e 0x54c14e86dd054a 0x55409141a980c6 0xa2c31487e7002e))) (q (q (w 0x46c32a894100f2 0xa7417086dd03be 0x54c08b88311052 0x120a0aac1a900c6) (w 0x2cc11385390a52 0x1f420e80c7087e 0xde41bd89410ade 0xaac15781c91166)) (q (w 0x2940aa84af0f16 0xb8436e81df049e 0x20a4418829d1116 0x18c0a98117027a) (w 0x5c180832a82ab 0xa2c31487af126a 0x1a6c3bc82230c8a 0xa9408d84cb02aa)))) (q (q (w 0x4f40a9829d0dba 0x7ec36d415580c6 0x1e7c227816f069a 0xa2c314842d002e) (w 0x1f8430085f30392 0x17bc14e813d02a2 0x46c0a981550c0e 0x46c2e886048237)) (q (w 0x1e6c36a80630b1e 0x54e18088ea82a3 0x48c046843903ad 0x15443380e30196) (w 0x246c180832b037e 0x18a4145801700aa 0x23608d81510ca6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372529668),(5,140750441873565),(7,1062975417483559014),(8,468396903785332753),(9,193138595802898950013824966662),(11,10872832132),(19,140754603065537),(24,15638241382),(25,1630311),(26,1144045712696524903),(27,15369789542),(36,9740205152083120300036),(37,70124191570778093304029317),(38,9664798852),(44,10470162573),(45,15772442726),(46,105785658232688023620026398),(48,1819489437118480400),(49,96),(50,14942214005766452543494),(51,135805726416998),(54,737844303674773939675023573027),(55,17114718310),(57,4538430527368699109414),(58,2072812),(59,11678236816),(61,53332622319625),(63,1153061709117907046),(70,1144019869004996661),(72,8560230603689764896913),(73,62870636635070970534658181),(83,855785096552530086),(88,84024698142543592942665746),(89,1252030385236402194),(91,100616992120976),(92,100066162565266),(95,2109551359485972014285803252555792),(107,1126019765556846755),(109,1416234807144242382560597720137242237185605636),(112,140754468774061),(115,11073806437),(117,34636696854536),(118,12147548261),(119,4686004453566807531547),(120,12282208403),(129,1107991623487529117),(130,11074289810),(132,1071965574308085862),(137,118477608307068424572575750),(141,139650862653493),(150,19949194638158980586717188),(154,75566940379783134308384871),(156,1482789),(157,125359560679527),(158,974901),(169,16845414524),(171,77078318979195461024882713),(172,70126146975197199670255779),(173,99516876472360),(180,819750800901554279),(186,783718705347706983),(195,10846928735012546469922),(196,10847144907794660253730),(197,100067035111527),(198,3800358068347996520473),(200,71938096822548198619160678),(201,100616656707686),(202,819750800968704165),(203,16577388646),(204,128108473950310),(210,31435650392684366317953041),(215,55617081717386495296405636),(218,9372081002112122069045),(219,123615100264523036400721926),(220,864791196161425581),(224,1126029112412356783),(225,1126029112211030179),(226,77077654878394408502534291),(227,224858449903677),(228,572025879401078837),(229,531454995149824019),(231,16980590821),(236,869289846644121754),(244,819752450236145829),(245,12819243169),(246,94019519832167),(247,14698250387),(249,9297969714413217234992),(251,3837377660033761067016),(252,193137991266166129909121024006),(258,788225053888381068),(259,8707921654817823629452),(260,11879686302),(261,11879653534),(262,137454121533542),(264,128108406833255),(268,1153049061714403473),(269,8560118007651766509701),(271,59380608065637),(272,140750441873568),(281,468414496709419016),(295,1967586870150014921061847640735750),(297,869295895434666024),(302,15637749862),(305,34088551759894),(309,15369412781),(312,140200082071718),(317,12282405033),(325,11611168925),(327,2023526),(328,12752076954),(331,2555823798236346395029036312240144),(336,53332622811168),(337,38387933023129165653057588),(346,982962172559717876276863901702),(348,311984466277931287501548421126),(351,17114783846),(354,9445881521099733737616),(356,137451235827885),(361,923333042776555660),(367,31435871668052554829561881),(371,77682191642742458437296268),(377,9445602264933192859808),(388,21878079559),(389,21878325319),(390,131407277514854),(393,413794325523904685681353838556954459439108),(398,14942340130748496445506),(399,15772000358),(402,1135012669683114037),(403,1135012670756855861),(405,15705260236),(406,119686534054625459709353990),(410,1153052362061488304),(411,1712269),(414,1012665479947595263106229518340),(417,1416263397510015110796392331513835558891732996),(418,38085258972452033805811718),(419,16040943718),(420,55531914207268),(421,12953575568),(425,1416267479735343668222032581798070109390184454),(427,1513254010118275088),(429,609124534778335603160186683542),(430,14027423888),(432,218259098591250),(434,16040452198),(436,77078245480485828236394647),(450,436899747496984607),(453,1576329145188302878),(456,131404995551334),(457,139652943790238),(471,15053020601789300105250),(472,1148555355879661670),(475,11275149415),(476,137450900136090),(477,743153319124181090),(478,7010587004609315913830),(489,12953460894),(490,9408902454660233035878),(492,2535551292152566290291470054400006),(494,129757741351014),(495,170161456580986807591347165154803324567612),(499,125905692598374),(500,95119098536038),(501,9445804952204587901030),(502,609136625364764877852272533606),(503,12953501750),(504,75566940379783685070979175),(506,34088551882774),(507,1148526768912932966),(510,8707655931444424056965),(517,17115859162241472142339606384952418310),(519,140203101831270),(520,1148553160681734246),(521,140203504582758),(523,4686022498754461663263),(527,4501537039771236974642),(530,140200685863069),(531,531481937547378695),(532,12214337590),(539,8052418699641302082852530319048708),(541,130307497607341),(542,1135012663307706392),(543,19949268425140223562891268),(545,98531808198624664120246307),(548,468429892825489444),(549,1466500),(550,38388006918186353922916412),(555,1648378493627318318),(556,1648386740300103726),(557,120407396147332),(558,1153061708850094270),(559,12282388612),(560,106114550341789),(562,7121298997547969659037),(565,1031419433430794380),(571,4686026994657910317094),(572,1126035162142556338),(579,9113754549483296104617),(585,2576168112700570624422408457125954),(589,572024229798092847),(592,801735851965104252),(595,75564874290398185013682300),(596,120408134361212),(604,3837359656632313913361),(605,16980476139),(606,1126006021661343888),(608,9445881521099733975142),(624,2089213),(628,1031419433027993733),(633,69826371108926),(634,57179504164881),(637,1153061709118160998),(640,1153061708313116862),(641,32989040255012),(647,247607956609005874137090015236),(648,14352044320389790793794),(649,14499438098204019703812),(650,14647012050793696116740),(651,1148546563209707698),(652,14610172612439680614406),(653,14794766178158820032578),(654,27203893398101660528590852),(655,15089787958356128956422),(656,193140408490553001469529890820),(657,3350793),(659,14462598659850004201478),(661,140203706269879),(662,219908366032914),(663,459406197741830160),(664,19948530510336330769154052),(665,3219733),(666,3252501),(667,981881487401238668),(669,3252503),(671,3350807),(675,3252517),(677,3252519),(679,3219755),(680,23575861470592067547824134),(684,855785096552390815),(685,3219773),(688,3350845),(690,311984466314865308045613858822),(693,3252551),(695,32947139744651717431099458),(696,68726725288027),(697,14610298737421724516418),(698,17181941886),(699,224306412544018),(700,15053020595190753755202),(703,172881056634402425068398018199786461724678),(704,10537320595),(705,3219821),(706,14499618272979467206722),(707,869295895434543206),(715,1582191373794258791636246970105860),(716,1107989974287310995),(718,1026915284315185189),(723,436879402505281556),(724,94568872820868),(725,756693807639068712),(727,89070240825368),(729,89070912028804),(733,1144003375592931454),(737,9408965512753543913662),(742,140200484511891),(746,140203706245310),(751,454892702778204165),(769,12953493673),(780,128657491853468),(793,1135006073687121981),(805,427876053152079903),(815,562985691106394132),(824,16980484314),(825,17114611895),(833,1468230659973128200),(840,83015275585544),(847,15705350362),(850,1126035162142228643),(858,140200014823574),(860,139104999702592),(861,2072732),(872,4058752127206357917737),(873,572010483352567839),(874,2072749),(875,2150158270771006118228631549427716),(876,32989040254996),(878,436884902144081945),(879,454896551270432809),(880,127558718234797),(881,463904850171019305),(882,1153027620231028896),(883,1026909785281298532),(884,70125409069397757016703121),(885,4058752127205888016406),(887,12349513892),(888,9445777926758532939921),(889,35667370430758769427669033),(890,1004372544080232558),(891,12215083159),(892,12349513875),(893,2150158270771006118235229424582662),(894,122606016749714),(895,11879653440),(896,55617266184826682099253288),(897,137451705639066),(899,30240126828564),(901,6913040420),(902,16577446042),(905,101167217877155),(906,12148121763),(908,2072805),(909,1338772745269375909803418336673796),(910,8560118009301034098824),(914,53332622581777),(915,815249396337541221),(916,869299194036560032),(918,12148121769),(919,468429890610700329),(920,68725651243059),(922,1135033004541321240),(923,69827377856572),(925,59380540940324),(926,33551602663442038795665414),(927,9445881521099734106305),(928,137451906982042),(930,981870491076845714),(931,74355948493299905312555154),(932,106115020243113),(933,64874877435911),(934,328785314464317460),(936,90713266470932),(938,328785314934104084),(939,1867917),(942,531485236082286662),(943,4161200135),(944,135253219000415),(945,1031423832014233746),(946,1582191373794443236556237485244420),(947,4686004453566807679023),(948,572025880072536158),(950,30240126844950),(951,495452590638030889),(952,1482916),(953,981896880563921043),(954,137455464104083),(956,1134976933005123634),(958,572025880072405054),(962,4353679326865300561939),(963,1144045712361414830),(965,69827377725500),(966,436899744678412305),(967,9445764404414980137129),(968,810737003167514676),(969,436899745752399889),(970,129208187396260),(971,129207985578148),(973,17047724158),(974,454896551404675113),(975,2056421),(976,34088551882790),(977,463904850171043881),(978,572022030372397118),(984,129205368447149),(985,140200014946461),(986,137451705573539),(988,3984965149811403948052),(989,69827377856604),(990,3984965149811873849380),(992,8449410519962276364451),(994,6789181034780523896965),(995,4353927054535982620710),(996,864780198695960640),(997,819744202422255670),(998,1134996176338190460),(999,35667370430758769427734575),(1000,292766964819157017),(1001,68726658211932),(1004,1026913084486623269),(1005,328789163828871193),(1006,105563652882473),(1007,10335994003),(1009,140200686035114),(1010,135255702651058),(1011,1144009423846613118),(1012,1144042962843959422),(1013,112711754424490),(1014,120409476751519),(1015,14647012061241271173124),(1016,23576045938027306615455760),(1017,135255702675634),(1018,14899962010),(1022,1053962173263904832),(1023,140754468470848),(1025,3837107435809445978117),(1026,436871705521192977),(1027,2576128492272046993798200480104454),(1028,17181941933),(1029,463926291654434857),(1030,2576128492272047016320048250077190),(1031,531485236149411907),(1032,12148162693),(1034,1053962173263806516),(1035,262470492148165809933201719312),(1036,486445391383273513),(1037,119688341966159519812812806),(1038,114905475432480),(1039,101553347939359301575114768),(1040,101167217877125),(1041,67078128689202),(1042,292768063391211537),(1043,216058330325044),(1044,6510207008),(1045,105565264347300),(1046,12953510069),(1048,2147688455),(1050,3837251552646923583513),(1051,468400752277372933),(1052,34636696854548),(1053,486445941138989091),(1054,3984965149811403989012),(1055,118479416146543790589607942),(1056,436884902009765913),(1057,2097405),(1058,139104126992484),(1060,130306759041148),(1061,1148524020133961894),(1062,119686534126683053747281926),(1064,3837377657284981891077),(1065,119858378547347),(1066,247607957051727731906119254020),(1067,19607695129203419520865495694713159684),(1068,31433584114150981452881941),(1069,2072769),(1070,3837283095438648746009),(1071,436879402505281544),(1072,292766963879583761),(1073,220690126978818056),(1074,84022336855708370701795336),(1075,95118494507141),(1076,571992890830872617),(1077,257510570782376071020819980296),(1078,47152018080079915230937104),(1079,250093812170447533423001124868),(1080,59380809400421),(1081,33551602663466231138893873),(1082,499956736397221924),(1083,864791196161343652),(1085,12148121733),(1087,572024229194113079),(1088,3837386668332997222408),(1089,14499438109751106387972),(1091,973056536625236998775969464324),(1092,38387305919409498479984711),(1093,32988905807891),(1094,137451705442451),(1095,76171550863537540275667068),(1097,21763284487978060213174276),(1098,8052426128187346711626014378835974),(1099,436884902009823263),(1100,125907034874025),(1101,918838789870559389),(1102,436884902143983641),(1103,572022031244836955),(1104,12148088995),(1105,122602056712224),(1106,1135006622973837436),(1108,68726725304412),(1109,21103644591356310488466182758950109190),(1111,563009334029361244),(1113,1416267478073626072373962707948512823415554054),(1115,436884902009708561),(1116,144295842289536806560234485352461299482630),(1117,980486293957030778804621639746),(1118,980486294547367123758996799548),(1119,68725987041340),(1120,973056536625205464232729034756),(1121,57179973951495),(1123,1582191373794627758048966672064521),(1124,119687235224564391571881990),(1125,193138293497625538815980601350),(1126,270245118056128547),(1131,119989614136321549866778630),(1132,468429890610700324),(1134,4353900032388126613551),(1135,9408965512753342628022),(1136,436893148548169759),(1137,544517586435451098012144949740729427968018),(1138,68726658211900),(1139,454892702174224403),(1141,16845996156),(1142,1026919682362613907),(1143,328791912003870725),(1144,3578997148809330630676),(1146,7084364974254185283648),(1147,4686022498754461417503),(1148,436889297707253777),(1149,19608202219155280939571775580621897732),(1151,468427692459565064),(1152,980486294547344605760859947068),(1154,122059079737491),(1156,468429893160837125),(1158,12348456984),(1159,11341824024),(1160,128657491853484),(1161,16980123821),(1162,139650124816510),(1163,14899962013),(1164,100617462054952),(1165,14698127500),(1166,2109620689871418346604062975246340),(1167,463901001746030614),(1168,119988322805682997972582406),(1169,172884213632034432662837222096924932440070),(1171,563005485268705340),(1172,982962172559717876276528357382),(1173,1026915281429946428),(1174,1252030385236402197),(1175,10256632916956588220424),(1177,1126020316118007965),(1178,120409275383965),(1180,918828892520923268),(1182,436871705521209361),(1183,572024230804963375),(1184,170154144772228116727640561246114622341126),(1187,860257356205703262),(1188,1507509),(1189,3837359656632314044433),(1192,4612172464368527310884),(1194,53199119402182096639008866),(1196,980486293957030770558150131772),(1199,4501537032623471943730),(1202,99516138307731),(1203,120408067317917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456864,get4 s2456864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x46c091c6bb0c41 0x20e447b408d811a 0x46c35c868a82a3 0x46c34584bf011a) (w 0xdec1d0408d811a 0x12cc14b411b86a2 0x22dc17084d903be 0x1c920aac1170dba)) (q (w 0x155c100805f0716 0xde428d831d0b22 0xb8436e81df06f6 0x6a608b829d1052) (w 0xf64259832f0add 0x6a426e84d90742 0x45c4148831053a 0x23241bd88ba8353))) (q (q (w 0x100418741ab9052 0x7c61a0833f0d3a 0x92212cc40d10b9 0x9642fd426f89a6) (w 0xc3a13ac341067e 0x192215ec341067e 0xaf420386af07ce 0x7c613a863103e2)) (q (w 0x232007c165001d 0x118c013408d8a0e 0x9e212850908c2 0x1562046c50b0119) (w 0x9e412940ff81fe 0x3be24e80ee84a7 0x1c6a13ac3210d3d 0x101416f42bd805a)))) (q (q (q (w 0xb7e24f88fa858f 0x145a0f8c1f10d39 0x212a172c413006e 0xdd4248431d82ee) (w 0x120412f83e28643 0xe04482865684bf 0x3400a8172867f 0x5ce0f88520802b)) (q (w 0x1d9215cc1f10571 0x7c428c434183e2 0xd460f88572869b 0x149a032c1f100c9) (w 0x7c428f435983e2 0xdd60f8857886c7 0x146a1c4c1f10b09 0x7c4288438b83e2))) (q (q (w 0xf2e0f8856e8747 0x20fa1e8c1f10df5 0x7c440d43d983e2 0xffe0f8885687e7) (w 0x232a202c1f10ac9 0x7c445c441383e2 0x10960f885968847 0x238a227c1f11179)) (q (w 0x7c4480449f83e2 0x136e0f88922895b 0x231a205c1f10815 0x7c40fc44df83e2) (w 0x13de0f8886e83f3 0x1542288c1f10fe1 0x7c4151451783e2 0x14660f8884c8547))))) (q (q (q (q (w 0x22aa089c1f10225 0x7c416f451b83e2 0x147e0f8891c85bf 0x205a290c1f10dad) (w 0x7c41ef452583e2 0x93e0f8824e87bf 0x36a293c1f11165 0x7c44a040db83e2)) (q (w 0xd4e0f883528a53 0xcb2009c1f10025 0x7c44ac432d83e2 0x150628a834c83e3) (w 0x9d419580cf1271 0x24e419d80e28a87 0x130615f84c08677 0xc7c00a81310209))) (q (q (w 0x1e5421a84c70856 0xee200ac037068e 0xf2a098c4c901a2 0x92a198c3310836) (w 0xf0c11484830132 0xd721a3c13d11ae 0xe8c2c443b980d6 0x12543be43a386fe)) (q (w 0x10d61a788a28857 0x1516152807905bd 0xf5c23681f50f0d 0x15461a5829283eb) (w 0x98c13482a909bd 0x7f415382da84c7 0x137e44b88b7069a 0x81a2abc7e70ca9)))) (q (q (q (w 0x1c4c2dd42078872 0x200a2acc6f91042 0xb4c3f445658296 0x118406c80d10376) (w 0x7663f381d901f6 0x1dcc2dd8055040d 0xa2c0ec83230652 0x2b40bc851283b3)) (q (w 0x81e441888704ca 0x2cc29c85330151 0x15ac22140b3812e 0xb4e057834d0682) (w 0x110e0a380a50e0d 0x118632a81d90c45 0x14ce13e81930b0d 0x159e37c88210b65))) (q (q (w 0x22022b7c84509c5 0x234070457383fe 0xc94046880881c3 0x1c4c2b345798c16) (w 0x20e041839a8acf 0x115a2bdc08d1085 0x244c32745858836 0x20c1ce45878d0e)) (q (w 0x1be438086ee8107 0x162e3ee86108b13 0xdd220fc4b5083d 0x3a428b41c7838e) (w 0x164e055876c8b1f 0x113a2cac13110a5 0x135c21788d9068e 0x4fc1e74597880e)))))) (q (q (q (q (q (w 0x15662ac86548b37 0xd822d0c237014d 0x20b431f43618136 0xa8615082a28b6f) (w 0x10441d881c50209 0x5a0e2c4c5057e 0xa6414280cd02ce 0x124409d81330fc6)) (q (w 0x1ecc26284a3038a 0x1f92099c2311292 0x21d40ad405b80b6 0x13bc2178353019a) (w 0xf3c19d84af0efa 0xce403a80250ca6 0x1c2c147805b1222 0x17bc0998655092a))) (q (q (w 0x16e4327840700c6 0x259c118813f0c8a 0x33419d40258c8e 0x940af81710b52) (w 0x126c23b84f2804b 0x16e22a817f055a 0x182a099c2cd0269 0xae209ac6550f66)) (q (w 0x77c02381ff01d6 0x4d609a863e8277 0x182c0afc0250ee1 0x1dc4446876282cf) (w 0x24b20b8c63f0c16 0xfcc3aa80c70a76 0x4fc3ed81ff05b2 0x11c12d85b90ee2)))) (q (q (q (w 0x4d431f8167055e 0x246432385ef0c86 0x15ec19341358c7e 0x5c078860a8547) (w 0xed433942b98606 0x233215cc6550572 0xaf644582bd044e 0xe04255891708f1)) (q (w 0x4f41bc833109da 0x182c25783bf046e 0x724193878b0c8a 0x4d415c857b0ca6) (w 0xae63cf80630c86 0xcee0f381e105b5 0xa9403e869104ed 0x146417082dd0402))) (q (q (w 0x17bc11b86430b72 0x15ec32943538aaa 0x10462bd81348763 0x1f424182270625) (w 0xfcc1d282e111de 0x24fc3be84570a32 0xdf41b7837109da 0x1cdc3c585270862)) (q (w 0x16342aa88e5095e 0x4f444588950b3e 0x1162189c6450b72 0x1f1c0c943718676) (w 0x78c16d437d82ee 0x11661d283e111ba 0x11641fb806f06d1 0xdc41be86b506a6))))) (q (q (q (q (w 0x167c47284070c4a 0x16e409e888b112a 0x131416684a50c8a 0x194c19383130caa) (w 0xae432786470822 0x96c32181350bde 0xad40fe832c8573 0x19142dc82dd05b6)) (q (w 0xdec1ab88e08627 0x23240fe813b0a52 0xfcc03181171082 0xc4c43082b50afa) (w 0xae412d86450b72 0xec432181350546 0x9d44884135826a 0x4d609a85ee8547))) (q (q (w 0x4d415cc0270c15 0xcb629986248627 0x17ba11cc2390d49 0x9342d28353836e) (w 0x21d424083a708ae 0x193c2ce883b0792 0xd5e31286450b72 0xa8e01880150545)) (q (w 0xdbc126835306e9 0xf242768481074e 0x16741ab883b0892 0x14cc31282a30c9e) (w 0x90409e86450b72 0x1954257813509aa 0x150c2d443538626 0xc0c0ac84850382)))) (q (q (q (w 0x9f420a810308ca 0x8dc09a82d50dfe 0xd5e3cf847882b3 0x40c31288190c9e) (w 0x12ac11b8935026a 0x182c11b893506a6 0x10241fd832c86a7 0x100c151432d826a)) (q (w 0x8dc49a81590c4a 0x904305832d0c9e 0x1034323415986a6 0xcb63cf820c8547) (w 0x28c2a04353806e 0x18c3a688f9014a 0x5fc07b82770156 0x13bc276817702f6))) (q (q (w 0x4f420e841b07c2 0xc520bdc4ab095e 0xdb41ab417f865e 0x11c0bd817f0796) (w 0x16e432384ab0bde 0xd4c1df82a30c8a 0x1df20bdc625046e 0x6840ee880703f2)) (q (w 0x17bc02387db034a 0x18c2cb84d3082e 0xb5412d86450b72 0x10c42578135027a) (w 0x193c2ce8647085e 0x195431282a302f6 0x182a0acc1590626 0x56425581350206))))))) (q (q (q (q (q (q (w 0xaec09a41038762 0x40e09a85b70206 0x20d209ac08d0c7d 0xf641ff4159881a) (w 0x126420186f282f7 0xc4e01383268547 0x6821a9c22d0f09 0xd4200dc01b003e)) (q (w 0x18fa1abc4b10966 0x132c120860b0626 0xc1640883048627 0x27c2d48137081d) (w 0xddc46f803305ca 0xc0c081838d0946 0x7bc2d4409f8986 0x112c3cf8491076a))) (q (q (w 0x12140e741378606 0x251c49a41cf826e 0x126430589170702 0x122408186410caa) (w 0x27c09b81cf0ca6 0x8f4248409f8d3e 0xce41824137876a 0x7be25f84e3039f)) (q (w 0x210c09a8231013e 0x59e1558166826b 0x14ba172c54b0699 0xac4163831111fe) (w 0x1dc432a813f004a 0x11c42f8407004e 0x9608186410bde 0x18c04f864f0c16)))) (q (q (q (w 0x9c3a48624804f 0xc2c25c40278462 0x5e428984250ad2 0x7dc47382c710be) (w 0x16e4312859d008e 0x8942ef84070c8a 0x7de32781030c82 0x19541a08357127d)) (q (w 0xc4c0a288d70732 0x16e412587070192 0x8942ef84990c8a 0x92e0818641015a) (w 0x134c32a83430739 0xf24189842f099e 0x16e40a283a90492 0x40c32082250932))) (q (q (w 0xe0c27b849e860b 0x165c1898655127e 0x1454004834106ae 0x2b412580bb060a) (w 0x177c20386450b72 0x40c32082250932 0xf2419e85768497 0x1eec1bd84f70906)) (q (w 0x30406d4305895e 0x30611285df0086 0x1f4c26a843106e9 0xf44229876881b7) (w 0xd7c06d837b072e 0x12bc0c483a50906 0xd8c03284050a9a 0x30c1fa88f903c6))))) (q (q (q (q (w 0x72c05685a70cbe 0x89424c80050146 0xde4269830483c7 0x16140c1876c860b) (w 0x3042d285130496 0x1df43b4836306b2 0x20c1cd839d127e 0x135420b84310686)) (q (w 0x12bc2cb83050fa6 0x89424c85df080e 0xefc0fb819b03c6 0x16e432281030c82) (w 0x78e08783848183 0x8ac28a803d0621 0x15ac0e582650616 0x13bc1a881e508aa))) (q (q (w 0x126440382b10706 0x55c14241f7880e 0x92e08186430bde 0x2bc077838701f1) (w 0x141c0b3865481df 0x23431f81030c82 0x235c03640f99086 0xd641a6854f0a26)) (q (w 0x8943b687a101e6 0x5c4152815e80db 0x3e416a83270c66 0x55c31241678c16) (w 0xaac0b88655056a 0x59c36e81f1054a 0x131c2f781170236 0x16e4323809f0832)))) (q (q (q (w 0x194c08186410c8a 0x163a0b3c06301f2 0xb6c16e81dd0102 0x18cc3ce87a107ea) (w 0x193c2dc815f0c7e 0x190407c860b02ce 0x7143b840818206 0x1e743b7863f0462)) (q (w 0x193c2dc8517068a 0x195415382a90c16 0x59c49580810556 0x40c32080f90ca6) (w 0x18940ab85ee82bf 0xaac32a815f03fe 0x3e408186410102 0xe2408985ee82af))) (q (q (w 0x136426e84b30862 0xa9c32786450b72 0xb840b3892b0102 0x190407c865302ae) (w 0xde421141138206 0x55c089806306f6 0x59c32285b91256 0x40c32080f90ca6)) (q (w 0x18cc12589488227 0x20415586550226 0x3e4081864105aa 0xf0c4af83508103) (w 0x10c4124878b068e 0x3e62578737085e 0x89424c86450b72 0x5ea089c1030c82)))))) (q (q (q (q (q (w 0x49428781578a26 0x33403b85a900f2 0x182c49c81c10196 0x112c04f85ef0146) (w 0x7c3cf82ff0606 0x44c32786d90492 0x190c24c86450b72 0x40c32082250102)) (q (w 0x4d419486708227 0x4d2092c1130ca6 0x44c32981250976 0x49615c86548227) (w 0x44e04086430226 0x50c134801105a5 0x81c289888303ce 0x202c0e583090ad2))) (q (q (w 0x102424c81810ede 0x190c2578124826b 0x941e541258102 0x1d2401386250832) (w 0x136426b860b06f6 0x191411888bf024a 0x44c31f80810c86 0x1392012c0630c8e)) (q (w 0x204321850b0ce2 0x4941948026824b 0x9432980810c86 0x96089863f0c8e) (w 0x9e08782b301dd 0x3be040885b0c85 0x25441e4837b09ed 0x562087c2470146)))) (q (q (q (w 0x40c320817d0272 0x180c31285ef0c8e 0xd62089c0810c86 0x20401285b9104e) (w 0x217c47f863f0226 0x18942f78047081a 0x204321863f0c06 0x18c32381030c82)) (q (w 0x131c11e81c28227 0x131c305888d0b52 0x195204fc09f0606 0x9432780c10626) (w 0x18c08986470bde 0x27e04f80258ca6 0x107c1ed812b075d 0x7941b185770906))) (q (q (w 0x12bc3be84ef0706 0x195403c80ad015e 0xb041a587a104ce 0x941df809f054a) (w 0x17bc089822500c6 0x190424c85b90ca6 0x3bc04086430206 0x2060f387ce804b)) (q (w 0x27e088811906b1 0x227a060c36f073d 0x3041d040ef8706 0x40e0cd85888183) (w 0x446041893f0afd 0x14da089c2190049 0x85c01241258412 0x57e262873e8257))))) (q (q (q (q (w 0x59e49f808306b1 0x5a2039c49700e5 0x244035808b0e3a 0x594012408b86ba) (w 0x5760ae802482cb 0x5c601b82310659 0x82c1c0881d08e5 0x1fe037807f0982)) (q (w 0x1d720bdc415090d 0x1bc4012417d892e 0x70e22080248383 0x1da0e2c72d0049) (w 0xab422640938126 0x16ba0f8c4af0936 0xa2c09888530602 0xaac2f9889b046e))) (q (q (w 0x165400b4217854a 0x17c4145887b0462 0x106c3b442198bd6 0xb8408c83970a36) (w 0x4661bd849505b6 0x125416c839709e1 0x92c10b82dc8497 0x1cdc2f580250232)) (q (w 0x16b42fb88bf09b2 0x9208cc4af00c6 0x132c08c843d0432 0x1b54302411985aa) (w 0x9208cc0250232 0x13c274416d82da 0xa54069845b00ee 0x1c40904217898a)))) (q (q (q (w 0x4642fa407180d6 0xfc0bf84328433 0x2c429c85830a26 0xc0c38a85ae807f) (w 0xfc0bfc095004a 0x18042d685f71152 0x2c201fc4990902 0xdec1c4853902fe)) (q (w 0x17dc2fc803f06f2 0xeac1d6876f0c02 0x100c15184810302 0x18c42d86050932) (w 0xa14120890c807f 0xfe0cd825b007e 0x160414583030b5d 0x14c2058c0250bd6))) (q (q (w 0x2c20bfc01b06a6 0xfc2f8891f0156 0xfc3b78600807f 0x21ac0ef8340807f) (w 0x2c605e80bb0036 0x2ee0c688371125 0x144c1b1801b1009 0x18205ec5690ada)) (q (w 0x11c119406180ca 0x18416c87548467 0x60420182330162 0x2c60ef80af0056) (w 0xd8c01d801b10c5 0xc242b4856d0a26 0x2ec0ef80af0162 0xeb420181810056)))))))) (q (q (q (q (q (q (q (w 0xf940e582a30da2 0x1bac01f8499101e 0xe7a00dc1810806 0x1114012403f80ba) (w 0x2c6135802480bb 0x1b3a125c5570c45 0xdec436426b8f36 0x21aa151c6210ae2)) (q (w 0xf8a159c0410e4a 0x6d215cc2f905fa 0x920dac4cb08c2 0x52438541d183a2) (w 0xc4e07b864a860b 0x7960f281e70f41 0xbc20ddc1bb0049 0x5dc04843278582))) (q (q (w 0x85610a80248123 0x920b0c1610049 0x5bc01242138426 0x5ae0b5802482df) (w 0x920b1c1630049 0x10e4012432d888e 0x76e0ed80248673 0x920e9c1d30049)) (q (w 0x15c012405380a6 0x75e0eb802480af 0x920eac1d50049 0x6f4012420f841e) (w 0x15602a8024837b 0x920dfc1bf0049 0x13c01241cd839a 0x1460288024809f)))) (q (q (q (w 0x9219ec7150049 0x1ec401242c98592 0x826104802486a7 0x921acc7eb0049) (w 0x223c01242e785ce 0xdc6372802486d3 0x9210dc21b0049 0x1ed401243758f8a)) (q (w 0xe164aa802486fb 0x921d4c5370049 0xa2c01243af9092 0xec61f380248517) (w 0x921e5c46b0049 0xff401243db8dc2 0xf9e250802487cb 0x92102c2050049))) (q (q (w 0x6e401243f7894e 0xff63c780248373 0x921ffc43b0049 0x219c01244118952) (w 0xfae1f58024883b 0x9218fc31f0049 0x12c01243e987d2 0x3e00780248097)) (q (w 0x9206bc0d70049 0x384012443390f6 0x10e6429802481c3 0x9221dc5670049) (w 0x49401241d983b2 0x5ee0bd8024824b 0x10e2012c2170049 0x4541ec41318262))))) (q (q (q (q (w 0x26604c852c842f 0x82419c81bf03a9 0x1f7c06a847883ab 0x11ba06ac79f047e) (w 0x249c1ab44398f0e 0x8942144357895a 0x22541ab443d85aa 0x10c28b44419116)) (q (w 0x77c3aa80c91072 0x3dc09d881e8087 0xd342be84df06f6 0x7f40ff82b5052e) (w 0x118434682e10dba 0x9ac34d85e7117e 0x1ba41ae40f780c6 0xff40e182ff03ea))) (q (q (w 0x7ec364841502ca 0xb5417084410a1a 0x3dc31e869b0bce 0x3de031879b0d9e) (w 0x188c07b81d90d19 0x3dc0da826a81ef 0x3dc058866881ef 0x4d40c0856483b3)) (q (w 0x122412b41358812 0xc1c05f836b027e 0xd5406380ab0622 0x1b2420486a9008e) (w 0x78c1ce838103b2 0x245431e83790182 0x30603180f70cd2 0x15d428582850ab1)))) (q (q (q (w 0x245412d80c10d9e 0x188a060c0f70cd2 0x20ac0b5801701e2 0x19f448a882d067a) (w 0x30607b86690182 0x149401f80f5073d 0x164440287550186 0x1c2c341403f8716)) (q (w 0x31c04b80a9003e 0x15ac01f86a9008e 0x18c06083510a6a 0x245431e84090d36) (w 0x1b2201fc0f70cd2 0x21c201fc03f03b2 0x7643648409085e 0x3dc33489150c7a))) (q (q (w 0x1d602e80748153 0x2a603a80a90d9d 0x7643648409115d 0x18f41bd83a1065e) (w 0x3dc3348063122a 0xfe13580a9007e 0xfe01f810b0495 0x4ac238833703b5)) (q (w 0x21dc0b681c30a12 0x5c40b6801b08a2 0x137a054c25b0336 0x45c418829d056a) (w 0xd1425884d68183 0x1f4445b833b0662 0x60415c88bf02aa 0x126408b88310806)))))) (q (q (q (q (q (w 0xb5c11582de81e3 0x1d542b9801f10aa 0x19740238159031a 0x45c41880c101e2) (w 0xae401f80a9077e 0x12640c081cb0806 0x162c0e183dd0036 0xec16982628183)) (q (w 0xb1c43a81a10022 0x6c20181810572 0xee423740f18932 0xc40f4819505fe) (w 0x4fc078806f081e 0x162c08b88310182 0xfc0e1825b0336 0x3c601883d48183))) (q (q (w 0xc52005c00b0c29 0xd3c00580f5808e 0x6c201845108e2 0x304284812b01e2) (w 0xfc0e180a90506 0x154a005c25b0336 0xec10182d31182 0x684008819f0052)) (q (w 0x60424c82b910ea 0x67405d40a98806 0xf8c11581cb0572 0xc2205dc1810902) (w 0x217c0d181e1017a 0x120411583e30176 0x2ee0c081cb0572 0x101408583810565)))) (q (q (q (w 0x3cc0f382f50a02 0x2ec3718269054a 0x2ee228818105aa 0xbe017880b0bb5) (w 0x4ac01f85090175 0x126401784030036 0xcd403c835c8177 0x78403080bd88e6)) (q (w 0x11c0c6821110be 0x30622881810336 0xbc06080bb0151 0xfc28482d50036) (w 0x1c94030402f8256 0x1bc15f815e8153 0x2c01f8509005e 0xe0c49f81f88017))) (q (q (w 0x840e9402f8f4a 0x814049402183ae 0x34c22d80230127 0x24a05dc4c906fa) (w 0x1fd40e6844b071e 0x4fc05d8291052a 0x1854203810f0f72 0x96c11282830bbe)) (q (w 0x70c30e85b10482 0x11a417784c906da 0x18c19c832d0c32 0x4ac17a842d0bd6) (w 0x1024087883c8127 0x116c30480190177 0x24c214874104fa 0x4ac16a82ef00c6))))) (q (q (q (q (w 0x187421685eb0b62 0x13241be836d0386 0x24e19c832d0c32 0x30617884670435) (w 0x6405d860904fa 0xb2422d806300ee 0x16c409587410fda 0x70c30e842d0bd6)) (q (w 0x1864264837d06da 0x30200cc339065a 0x2041a040c18256 0xe9416f80c3028a) (w 0xfe412e810f0e76 0x19c1b540d3827a 0x11cc02581690722 0x23c06082eb01a6))) (q (q (w 0x1bdc1b9812100f2 0x16c4309812b01f6 0x13241be836d085a 0x10f42ef82d50852) (w 0x42c0e1861d0032 0xcb430c85eb0126 0x12bc37a40678672 0x11441c881b506d6)) (q (w 0xbac0b4847300fe 0x23c060804b0172 0xdf4095813d00d2 0x42c00680190992) (w 0xce419686190126 0x1862006c0670e1a 0x12e19c832d0fea 0x48403c80d30019)))) (q (q (q (w 0x184c033804b0202 0x10a41b6842d0b62 0x6421e85df05aa 0x24c08581c30c3a) (w 0xce419686190bd6 0x36031809300e2 0x16c430480bb00c5 0xcb430c836d085a)) (q (w 0x6421e85df0672 0x662f581c30c3a 0x3422d844b0529 0x1864264837d0032) (w 0x59a006c339065a 0x4f420b83890686 0x115a00cc3510fde 0x7e42d1806d0306))) (q (q (w 0x59c04180650a26 0x1e941c180ef03ce 0x6609e84170032 0xc2c22a808109dd) (w 0xe64024886d061e 0x148c2b48167022a 0x36c1c480c3018a 0xf14241835f0136)) (q (w 0x28c473824d0786 0x4f420b80190452 0x133c26985b10c26 0x182024c431085e) (w 0xd540ac87db03ba 0x50411382488097 0xd940dd819080c3 0x19e12d828480cb))))))) (q (q (q (q (q (q (w 0xa2422d83590c31 0x19c4a4406d92ca 0x82403640678336 0x10cc2d982cb04da) (w 0x5dc0ac861480db 0x4fc0cb809d04ee 0x1f7a038c22f0ee2 0x16cc0368071016a)) (q (w 0x183c2f5831f0866 0x1822033c94900ce 0x19e19e8067038a 0x1832036c1c307b9) (w 0x18a038c06701c2 0x17ac03a86210882 0x18742bc86130b62 0x1844033860d00da))) (q (q (w 0x15ec310407f827e 0x88c3cf84908103 0xdc03883250492 0x19c306807f051e) (w 0x2364203861480e3 0x1834308807f053a 0x48c038861d00ce 0x1c620a83da80cf)) (q (w 0x143c06a81830b25 0x7c1da8017012a 0x140c36c83d70606 0x70c2bc841502f6) (w 0xefc03386130b62 0x1c430681650336 0x5c05a80d480e3 0x5ec1eb8303076a)))) (q (q (q (w 0x183c0b281c3082a 0x6040bf407180e2 0x21841a0407f8db2 0xa9c0a0814702fe) (w 0x140c0c08013123e 0x24e20184970db2 0x4cc012809d0e89 0x1294164837d052a)) (q (w 0x14a2012c237098a 0x7f40ff85eb021a 0x1c430482dd05b6 0x2762d886130c22) (w 0x1bf40ba84630a55 0x7b414d85990472 0x188c26284a504e2 0x17ac14382b507e6))) (q (q (w 0x182403386130b62 0xa9411b82410c22 0x184403380930c1e 0x20404e85b10c26) (w 0x17aa049c0710c12 0x1c4304809310c2 0x1832038c5790c22 0xcc2038c0710162)) (q (w 0x12bc277842b06de 0x20430640938e6e 0x2761a388d88103 0x1c430e84410bd5) (w 0x184414e85b10c26 0x1dc4306808100c6 0x1c430e806701ce 0x16e02d880680cf))))) (q (q (q (q (w 0x1442038c82d00cd 0x1d343aa880501d2 0x5643ed81dd0e0e 0x8fc25582768103) (w 0x23fc21240b9816a 0x2e4307885f0177 0x11c0bb8081014a 0x103430985eb02b2)) (q (w 0x16cc0b6860d012a 0x594304815d02de 0x1092040c615027e 0x1e841c385eb0886) (w 0x188c30780790efa 0xa9416082bb0696 0x16cc30680950102 0x5bc0b6815d0c12))) (q (q (w 0x206033861302ca 0xd02060c2c707b9 0x1e843b681df0466 0x3040a080bb0346) (w 0x1034309844310be 0x10fc49e40bb808e 0x1cc27786228183 0x7840ef806d004a)) (q (w 0x9603382bb0336 0x80a039c0c10699 0x1554012807300be 0x6840a389210282) (w 0xb5430985b10346 0x183c023840d00ce 0x940bb80b8804b 0x25405d860f0576)))) (q (q (q (w 0x17ac03380810c2a 0x16cc0de87c0804b 0x16ca039c2370606 0x7ec0e981bd0606) (w 0x103403981770346 0x1d32039c5eb008e 0x183c05d80a3015a 0x18542f5802500e6)) (q (w 0x8540e940258102 0x6f411e879f0aa2 0x943b8860c80e7 0x10e2012c0810386) (w 0x7041eb80890a12 0x83c0ed841500b2 0x83c04081d30376 0x70c03380250c12))) (q (q (w 0x1834416860e804b 0x166033813d0932 0x9602c802500c5 0xa94160877d0c45) (w 0xefc2b7405980ce 0x960128621097e 0x40a040c4c50b85 0xb04033408984fe)) (q (w 0x128c0af80668173 0x20604080668177 0x44c02981ad03b5 0xb1430c8327065a) (w 0x2ec04084f9071a 0x128c28480b908ba 0x1c2a040c067043a 0x142427d80810fb2)))))) (q (q (q (q (q (w 0x2e6012861d00ce 0xf84306831d0c1d 0x114405c84970de6 0x142427d84fd074a) (w 0x182420484a300ce 0x1314012861d0102 0x19a040c0670582 0x4bc3a340898112)) (q (w 0x944768105037a 0x2e603380710576 0x3405dc75703b5 0x1024095812311b2) (w 0x18340a480670576 0x2e4012861d00e2 0x524385828f0336 0x9430e80710c1a))) (q (q (w 0x9c025831480e3 0x16c43b8813f00c6 0x1874204806705aa 0x188c038860f004a) (w 0xa0c30a80470102 0x12e038819b0bd6 0x17ac2218049079d 0x10ec30681490f3a)) (q (w 0x48c03382d500c6 0x183c012861d0812 0x12c040862300e2 0xa8c1b0841e8097) (w 0x1e9426d80db09a6 0x132c012861d0c26 0xd341b183f5087a 0x12bc15284ef03ca)))) (q (q (q (w 0x125402c83130b62 0x183c04086230246 0x19c1a580790576 0x4fc05d405980c6) (w 0x1242b8810f0e0e 0x18542038597001a 0x89403185eb0bbe 0x187416a86130b62)) (q (w 0x188c09184af004a 0x164033812b0102 0x12c30480890c1a 0x76c0d3846e804b) (w 0x10b400687368093 0xd4043808f0092 0x168407f818f0242 0x14cc13e83530e52))) (q (q (w 0x183402c80250c1e 0x48c02586090112 0x19c09580810c46 0x9601f8606801b) (w 0x1db201fc16d1055 0x5040bc870710b2 0x12e1a582908093 0x56c12881310019)) (q (w 0x58c10240598ee2 0x1c62c5862a80cf 0x20609e849d0cad 0x21e0cb83bd06b5) (w 0x22605a83210141 0x68205cc0e50019 0x1102014c029005a 0x18c14e81171062))))) (q (q (q (q (w 0x208c26682968177 0x23641e382450ef2 0x1a3c203804309ea 0x1b7408b82e103be) (w 0x172417e831900c6 0x4f426580bb05f2 0x203c0374043853a 0xffc23740bb88a2)) (q (w 0x18b420a80bb0baa 0xc441878047069e 0xec431640bb85f2 0x1a5405d840d0802) (w 0x7ec36e82a50086 0x4f414e811705c2 0xe0448b869e8177 0x30623a834f073e))) (q (q (w 0x105418880470c59 0x12ac3f980c107f2 0xaac111842d0cda 0x9428687790392) (w 0x132c16a868f0176 0x34021869505f2 0x45c17081fb0dba 0x2ee031813d053a)) (q (w 0xf3a060c237010d 0x25c28840d3865e 0x3560238755018e 0xad428c83f305b9) (w 0x1362072c1f110c2 0x24e25784950126 0x92073c4c50049 0x24cc006406f80de)))) (q (q (q (w 0x3c6283802481d3 0x1d2c13281dd013d 0x13c0b181da813f 0x76a027c0690416) (w 0x1702029c0530b36 0xae015802d0eda 0x4c2016c32304e9 0x246c0924069847e)) (q (w 0x107402a80e301f6 0xa2c14e80690f9a 0xa241fb40f7801a 0x1a43e68153051a) (w 0x38c07b80ff8516 0xa7403487cd00aa 0x3de2bd800d0516 0x7c404982af0a2d))) (q (q (w 0x1b9a049c0f701ca 0x1a431b842d07ca 0xa2c36380e50e6e 0x45c17081fb00ea) (w 0x3dc2ed869500c6 0xa4a081c025001a 0x1a43e6815301fe 0x19ec145823707ce)) (q (w 0xaac03a8069801a 0x3dc08b82dd054a 0x10c03180ff804a 0xebc0ed41038206) (w 0xda42818055027e 0x10c00684c500d2 0xb7415281fb09c2 0x104408b80f705c2))))))))) (q (q (q (q (q (q (q (q (w 0x40c006804300c6 0x8e01186e68087 0x1a614585cd1236 0x76c210832d0655) (w 0x1a8a086c05503a2 0x58c28186370276 0x1a4373810d027e 0xa940fd828b0b9a)) (q (w 0x3dc08b86dd05c2 0x10c2ed84e7001a 0x135a021c0630206 0x6a41f084b10836) (w 0xaa4075819d057a 0x77c1df85290126 0x4fc03688410dba 0x2ec12780a50086))) (q (q (w 0x18c09e81171062 0x12c40d4406981ee 0xf8419884eb09ae 0x1c9428783a1024e) (w 0xefc03481ff010a 0x4fc03688410dba 0x2ec12780a50086 0x222c08b8831117e)) (q (w 0x1a607b8063027a 0xeb41d58515089d 0x4fc036806908fa 0x2ec12780a50086) (w 0x18c44581171062 0x4ec184406981ee 0xf7c1f0818701ca 0xcc4240850303be)))) (q (q (q (w 0x24a4464847f09ae 0xefc45f86dd1082 0x15240db856d0086 0x1a412482270a26) (w 0x45c418824f014a 0x4f444580630176 0xd9c1f6408581ee 0x33c14780a10112)) (q (w 0x9d400b832b0127 0xc401b816f02ba 0x106404283b100da 0x24a412481ab0446) (w 0x3442086dd00d2 0x18c08b88310176 0x1a7a034c04301ee 0x6ac11184190126))) (q (q (w 0x57408289290492 0xec40368037027e 0x2ec00688410dba 0x3dc03181171062) (w 0x21603483f90086 0x17c03e853910c9 0x155411382010a26 0x77c49485030492)) (q (w 0x93c05288410dba 0x222c08b88310176 0x21420180f700c6 0x123c499405f80d2) (w 0x1e541eb869f0916 0x1a41fc805f027e 0xa9400680430386 0x17e07b80630dba))))) (q (q (q (q (w 0xda2034c0e10085 0xb7415284c50606 0x3dc031811701fe 0x34034805f0086) (w 0x11602285728087 0xff202fc1c302f5 0x8f406b40698426 0x24e2648774810b)) (q (w 0x13ba05dc47b04bd 0x57403940d7895e 0x56018801480e7 0x13b2018c2b10ecd) (w 0x8ec04440e1892a 0x3963af82068113 0x3e205fc40d017d 0x105c0b340f9892a))) (q (q (w 0x40e252802481ff 0x92086c4c30049 0x14240124113857e 0x48e16680248243) (w 0x92093c4630049 0xb04012412f8586 0x4ce1c680248263 0x9209dc2d10049)) (q (w 0x14040124141859e 0x54e27e8024828f 0x920aac4ff0049 0x139c01a40258a0a) (w 0x5662738392806b 0x320adc4e70a19 0x33c00640cd819a 0x36606c800c819f)))) (q (q (q (w 0x32065c0cb0019 0x15c00640d181a2 0x47e08f800c80af 0x3202ac0550019) (w 0x474006405180a2 0x37e06f800c823b 0x32071c0e30019 0x49c0a9400d81ba)) (q (w 0x57e09183f081bb 0x1f220b3c0d101bd 0x3343e4416d837a 0x5d6065829082df) (w 0x6f404280d10531 0x54e091815282f3 0x2e20bdc7570171 0x144006417f80a2))) (q (q (w 0x13b4155833e801b 0x125433384af01ae 0x11440ad846c8307 0x4dc01980170306) (w 0x70c02f82130606 0x1e5440a84c905aa 0x594036816505fe 0x204277405f8e32)) (q (w 0x60e08f80768103 0x40c0a941018202 0x1f6c0ff851082a7 0xabc1558771027e) (w 0x31c4788097055a 0x18ec0238063022e 0x13c204bc605038a 0x96c06a83870542)))))) (q (q (q (q (q (w 0x20ac45282350372 0x209444e86dd03fa 0x18140318117012e 0x18ec34c824105aa) (w 0x25e3538495038a 0x25e04b823103dd 0xa9415580c10cad 0x120448440c185aa)) (q (w 0x63607b872e830f 0x1d433380430c09 0x1441a54097812e 0x12f20c8c0b905de) (w 0xdf43e6823f019a 0x65602880550696 0x29e11b818f014d 0x1e420c7c1bb0525))) (q (q (w 0x4920cbc23f047a 0x38c07d80d1051a 0x10c0cb80550172 0x252c35340fb8462) (w 0x60407285690616 0xc42072c69904c2 0x2be02380af017e 0x37a05fc4170221)) (q (w 0xa52088c3d30196 0x6fc01040cb8196 0x344066832b0dce 0x3c607888428043) (w 0x63e0738141031d 0x32e073813b0195 0x5c05a80cd0141 0xcf4117825702d6)))) (q (q (q (w 0x67411a81b8833b 0x10cc373419d85aa 0x9ca0cec33d033a 0x2e20cfc1030246) (w 0x47c17a41a180ae 0x63c06583d300ee 0xe0c05f41a78462 0x1d820d4c4af06f2)) (q (w 0x8443b4828f061a 0x6b6238847508a2 0x23e047833306b9 0x23c0d68231039d) (w 0x1a8c02380c70156 0x4ac24c82f50216 0x18c13f86370016 0x1a1c4a482790cee))) (q (q (w 0xbac0bd400b833a 0x25240ce86870016 0x2c171817a8017 0x18040ce86871292) (w 0x1b1c0ce85868017 0x8f40bc400b8016 0x2e40668022811f 0x5fc1a5402381be)) (q (w 0xf4c0de817482f3 0x5e434382f50046 0x36409240238d0e 0xd2c0dd829101a2) (w 0x49608f811d00ee 0x12a011c6870046 0x2140eb802100a2 0xcac26381bf0672))))) (q (q (q (q (w 0x1a1c0d081670256 0x34406c83a88043 0x47403b81bb0522 0x8417482ed023e) (w 0xd4a010c0230d0e 0x10c30040238246 0x2e00586630042 0x86073814101b9)) (q (w 0x39c04780cd0f21 0x23e073808e8097 0x63206ec0e702a5 0x63c03b41538812) (w 0x5d611881b882cf 0x4f412184d10905 0x59e065816682f3 0x6e2009c0f70025))) (q (q (w 0x4c40d3417b84f6 0x676098837082ff 0x20520a9c1530be1 0x54c00541a781a2) (w 0x6b60ba815380e2 0x39c09180cd0e05 0xcf412b816b002e 0x54c0d6822f02d7)) (q (w 0x135c23e83c682a7 0x54e0a985ec835b 0x2b4057814b0259 0x10c0238755018e) (w 0x4b608b88310812 0xcb419580d101c5 0x82409f81db03aa 0x31a0a5c409079e)))) (q (q (q (w 0x19742048047015e 0x10b410481db027e 0x59c03c80510296 0x45c07d86570196) (w 0x11c32e40798086 0x10c0cf80ab018e 0xa1c03c80af81f6 0x5ac0dc4079822e)) (q (w 0x18c07d800b00f2 0x95203cc15300e2 0x10c07d862700b2 0x1e60a980790c56) (w 0x95a074c12301d1 0x76c02a88a111ea 0x99404880768297 0x94152813b0282))) (q (q (w 0x11bc1a7839b0702 0x39c089825d00de 0x1540c581ae804b 0x1be0ed81d300a2) (w 0x3340b385450529 0x1bc0b187c9047e 0xa0411285df004a 0x196409e867f0cd6)) (q (w 0x5a012c08f01ce 0xa540b380cd009e 0x10b40128123046e 0x9604780e7115e) (w 0x72c048c4f7078d 0x4f42e281b102ee 0x43c3dc413b84ba 0x4cc1bb41418f7a))))))) (q (q (q (q (q (q (w 0xce419580d10267 0x4fc09d806f065a 0x177c07385c50282 0x165a037c66b044a) (w 0x1ba09dc4d3099a 0x4ec1bc837b0502 0x171433f8659004a 0x1ff4196805280df)) (q (w 0x8c11b80e902ce 0x1714012813b00de 0x1a0432c80e70cfe 0x101c34040258dfe) (w 0x17d4345802500a7 0x1e4031800b038a 0x1be16c809e804b 0x27e48780f70359))) (q (q (w 0x1540b382370f95 0x54e04781db00a2 0x8943a588230275 0x1e320b5c4cd027a) (w 0x4c211841300de 0x1cc43a588bf0712 0x13340a9813d01ee 0xd5c2908347012a)) (q (w 0x4fc0a68145117e 0x10bc21680f711b2 0x243c2d685f70862 0x4e109809f0336) (w 0x2c00984070bf1 0x1814012807900c6 0x1be02580e28027 0x27e028825d0436)))) (q (q (q (w 0x27c0b4837500dd 0x23c0b3818f00a2 0x3ec0bd825b0502 0xc04025406f8086) (w 0x3a40118295102a 0x3ec02180e70246 0x1e40bd806f0cae 0x9400980fb0086)) (q (w 0x10c32b401381e2 0x4040aa40238be6 0x39c098802105ea 0x1644a440218242) (w 0x12e08e8182804b 0x67202cc12102fd 0x47c0b3406f8242 0x48401082f30912))) (q (q (w 0x49c06e812b0262 0x1bc08e811f00ee 0x2940a040218242 0x1e606c829080df) (w 0x4a010c0210025 0x5ca009c02100b2 0x12c39440218562 0x16613e82bb014e)) (q (w 0x894024844302ad 0x23e4172408f892a 0x27e0e580ad0312 0xd2a04dc09b0185) (w 0x29617b82f1023e 0x29e24e83d90ef9 0x37600984b5038d 0x189a074c1610295))))) (q (q (q (q (w 0x13ac13340f1804a 0xd44444836102fa 0x1f4c21881a9017e 0x12541d284830f76) (w 0x89400984af0016 0x2fc26983c6817f 0x8941d283fb01f2 0x5ba05fc0130016)) (q (w 0x3de05c80df00aa 0x684080c8eb0329 0x15400b41238172 0x4c606f80b9019a) (w 0x402042c4c70109 0xe0c07f405780ae 0x10c42af855b0716 0x13643dd87d3053e))) (q (q (w 0x12bc03184950016 0x34419540ff8026 0x6ec148835901a3 0x47408f82e900ee) (w 0x4ac18f80a50322 0x2960cd82410506 0x38c21980cd0b5d 0x2942f8833d0eae)) (q (w 0x68406880de814b 0x1dc1a5806481a3 0xc7c068811d023e 0x19605285ed041e) (w 0x6ec26483590655 0x47c1e980770592 0xaec1a980d1023a 0xc14005406580ca)))) (q (q (q (w 0x29407685f0814b 0x1542052c0650016 0x58c02885af047e 0x6fc04281d303ae) (w 0x83c1948339098e 0xa4406c8384810b 0x47c03b834b0376 0x83c04280d1023a)) (q (w 0xe941fd80a50bda 0x75a032c0650016 0xd2c03b81bb00f2 0x1e608e811f07a6) (w 0x19e1f48067002d 0x82042c0910015 0x30c1fa80c5022a 0x4c0428021815a))) (q (q (w 0x2424f408580c6 0xa0c19e80168013 0x37c0c88055019a 0x24609581250172) (w 0x85c1fa40a58336 0x28c05683890186 0x1f4c21880190352 0x177c25784950f76)) (q (w 0x2c0098063044a 0x134c0878084818b 0x9c062837906f6 0x2c07c80630bbe) (w 0xfd2042c2250026 0x14056809f0562 0x6204fc0630026 0x12bc3dd87d30862)))))) (q (q (q (q (q (w 0x316005801300c6 0x13dc0a288d70011 0xde41bd84d30282 0x3e4042809f018a) (w 0x8942ef8027092a 0x26005801300c6 0x3141e280a30e0d 0x4c11285df0f76)) (q (w 0x13dc1e640858016 0x8942ef87070146 0x8428e409f8016 0x51412383c10906) (w 0x12bc24a8737013e 0x18c11285df004e 0x8600584070026 0xdec01083c504dd))) (q (q (w 0x2c004808506f2 0xf42004c22500c6 0x72c1af88f9030a 0x1f4c0628431015a) (w 0x2fc2ef80270f76 0x125403183a50906 0x89400984af0016 0xf4422980e08043)) (q (w 0x30c47c8185072e 0x51428e80ad0396 0xdec0b5873b021e 0x120c07c802106f2) (w 0x241d283fb017e 0x2c01382250bbe 0x4c03184af092a 0xb5401584290013)))) (q (q (q (w 0x21c41c5402180ca 0x21614f800b0abe 0x7400fc01f0191 0x4a42bb8482813f) (w 0x2c1e6814f000a 0x29a002c013092a 0x18c0098115072e 0x29c04f83cc814f)) (q (w 0x151c1c583a7000a 0x15742af855b0ac2 0x4c2578737053e 0x18c07f837906f6) (w 0x26406140058016 0x180c0d3409986c2 0x1e404881a101be 0x84002842d063e))) (q (q (w 0x24616a8065014a 0x2ec385801d018d 0x7600583fb0612 0x7401e801f0e15) (w 0x120c115822d0a2a 0xe242b580a70132 0x12bc24a838b06a2 0xde400583a50026)) (q (w 0x87a00ec06306f6 0x7e00583fb085e 0x24400f801d01fd 0x194052802105aa) (w 0x16d430185bc803f 0xf400f83ee807b 0x38a00fc0a50042 0x15c21987cd019a))))) (q (q (q (q (w 0x19c03b4021867a 0x38c08e811f019a 0x7c31d80570246 0x6ec0258122807b) (w 0x83c0058057070a 0x18ec01e83a507f6 0x4201ec00b003e 0x239c047893d01ca)) (q (w 0x177c01e84090292 0x19ec0108667044a 0x2c24a801f0bc6 0x4603280630026) (w 0x4412980590c4d 0x2c203862e803f 0x2c09d862e8043 0xc3c317403d80c6))) (q (q (w 0x15ac03183950616 0x12bc24a83510926 0x4c031837b06f2 0xe5c04d851c80cf) (w 0x1ec064407780c6 0x1df449f81f9022a 0x91c0bc815100ee 0xe9c1e48145029a)) (q (w 0x8401e873700ce 0x96c16a83790a66 0x7c25784950022 0x2c009806300ca) (w 0xf60c385de8043 0x74c02a81bd0b55 0x8a43a8406783b6 0x31404a80a300ce)))) (q (q (q (w 0x1643178407007a 0x8426a842d0256 0x12bc005801105aa 0x860098065003e) (w 0x4401080590b69 0x134c04e83508043 0x4c257800b085e 0x1de031837b06f2)) (q (w 0x12541fd8427043e 0x1ee0058013074a 0x19a047c3a51211 0x254051824d027e) (w 0xd4404780c50fde 0x10c421687d30256 0x12bc16a807b09aa 0xe9424a83fb084e))) (q (q (w 0x19e005801300ca 0x19c1c18083005d 0x109c03d841700b2 0x7c01083a507f6) (w 0x4412d82d50016 0x4c2578063092a 0x401d8864803f 0xc2c12c865c8003)) (q (w 0x15ac2498063072a 0x4c24a84af06a2 0x86031837b06f2 0x239400584090109) (w 0xdec0108067885e 0x86005806306f2 0xd44023856b0d05 0x18c20483830cba)))))))) (q (q (q (q (q (q (w 0x1cf2042c0130016 0x214070893f0106 0x13543e984170862 0x2c03184af0042) (w 0x862de8013092a 0x11c3aa80b3018d 0xe2c29e80010cba 0x20e0098063070e)) (q (w 0xdec1bc80670015 0xe5c041406780c6 0x2a2041c25b00c6 0x102401d885101d6) (w 0x1e4201dc00b00c6 0x76c0e98055037a 0x14841e38095085a 0x1024385813f0286))) (q (q (w 0xde400583a50b7a 0x24fc01d806306f6 0xdec03380830efa 0x8409584af06f2) (w 0x4c24a85bd05aa 0x3fc416806500c6 0x8641682d50b7a 0xde403b806f1079)) (q (w 0x102403181490052 0x7742b2403b8016 0x10c401783d110a2 0x1f4c20b81a5018a) (w 0x239c014803b09aa 0x7c20480210292 0x2c008825b05aa 0x12bc0328063092a)))) (q (q (q (w 0x24b4402401f8026 0x36c1e8853f127a 0x135421884170fa6 0x4c24a8063095e) (w 0x16431d40218016 0x2e2014c01f0022 0xebc017c05700f2 0x10da01dc01f06da)) (q (w 0x3841c383970002 0x12d429d83c90836 0xdfc1d1858d074e 0x524204844911ce) (w 0xec005801300c6 0xa403285e304b6 0x7c008882d0cce 0x77c3ed86a68003))) (q (q (w 0x105c1e8887509de 0x4c0d285e3092a 0xee031800b0812 0x2c23f80dd0dbd) (w 0xf24216802e80af 0xb5402b803b074e 0x20b433381490002 0x1024032801f0022)) (q (w 0x1a9a017c00b0052 0x2c20480d301ea 0x78c49f873c8077 0xc6c25b838301de) (w 0x178c24a803b005e 0x4c0a48001034a 0x7c008882d0cce 0x2c014840900ca))))) (q (q (q (q (w 0xa40a4870b00c6 0x2c00f882d0cce 0x196a000c85b0022 0xbec2418225038a) (w 0x19b4009849505fa 0x147c09c865a8023 0xbec2048483044a 0xbf400380030b92)) (q (w 0x12540058319062e 0x18b200fc66d0026 0x12bc000801f0022 0x52428f40118026) (w 0x1724299862d0812 0xc6418b80070006 0x44416865b0016 0x42001c0010d32))) (q (q (w 0xc14316400780b2 0x20b432d8003000e 0x400586990022 0x71432e400190b6) (w 0x1e0ba86268007 0x19aa008c0010006 0x26021802b0012 0x12e40fb851b0cd5)) (q (w 0x230c1a8856b0616 0xd3c06b80e101de 0x9741f5847508a2 0x12bc03184950426) (w 0x1c00584070026 0x10bc21880090022 0x4621680010016 0x7e00980970d15)))) (q (q (q (w 0x4c0ad80110431 0x19aa008c001003e 0x400485c5000a 0x97405e8516800b) (w 0xc422888310426 0xaac01381f301ae 0x3ec0dc80070cae 0x12540048005022e)) (q (w 0x7c009806302b6 0x410c80110002 0x1e9443940058026 0x195c15581f30102) (w 0x12bc02180fb0372 0x4c24a80630b16 0x2c218842f000a 0x4c10c8001003e))) (q (q (w 0x4b432e40078002 0x6e432b82ab104a 0x4009806301f6 0x20ec0e482190016) (w 0x14204858b000e 0x4c000801f0016 0x196437f80e8800b 0x1e000842d00e2)) (q (w 0x9c0f987930a2d 0x6e432b82ab003a 0x109c003849b01f6 0x12bc03184950012) (w 0x141fd83a50026 0x2c000801f085e 0x2600080130432 0x6e432b840b0269)))))) (q (q (q (q (w 0xe94213818d01f6 0x2c1fd8013092a 0x242c582190002 0x2600280010026) (w 0x2400583fb043d 0x12340dc4005800a 0x23402e865909c6 0x1426580970ffe)) (q (w 0x23e2002c0010026 0x3bc28d80c10156 0xfac001845101ae 0x10bc216815b0c4e) (w 0x20c4000801f0862 0x46408b800b092a 0x9403180070026 0x22dc36984da8013))) (q (q (w 0x18c08b883110d2 0x2272008c0130016 0xe0c01082ad03fa 0x20c400884d3073a) (w 0x8640098063022e 0x1412d80090023 0x1c000801f0026 0x14ec03e892e8013)) (q (w 0xd4442086d309b6 0x10c4217837909a6 0x2c0318013022e 0x2034012865c803b) (w 0x126c00e839d0742 0x125408c8117084e 0x12bc031800504b6 0xe94003842f0026)))) (q (q (q (w 0x7c005800907f6 0x4c00380110002 0x400f800504b6 0x2d402787c8800f) (w 0x35c15283bd016e 0x4c24a823707d2 0xd940008071003e 0x4c0ad83eb08a2)) (q (w 0x5b2004c00100e2 0x4fc0ed81d300aa 0x25411480a3049a 0x18c009800b0032) (w 0x86400085c5085a 0x4c25780771212 0x84c2e28431085e 0x241fd83a500e2))) (w 0x10b40038001003e 0x4c00b000a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1867969),(1,11341987892),(2,15302312002),(3,1135032457738338356),(4,1135032457738338368),(5,1867876),(6,10738679953),(7,129757741391974),(9,1867902),(10,1058471818594418790),(11,10872832132),(13,60480052191273),(15,138553767493756),(17,100067638255670),(22,1876173),(25,1630311),(26,1076488965479981159),(27,15369789542),(30,468429890140708869),(31,125906967765160),(33,4362510361),(34,31435871668058053327265809),(36,3837170494450901999641),(37,12953436321),(38,9664798852),(40,1187981),(41,105560163524672),(45,1416241617112322320978191464731873665345519622),(47,70126146957175101290192948),(48,32988905938979),(49,96),(52,140752857989289),(54,15369273446),(56,12886278208),(57,129757741588643),(58,253),(60,15839273121),(61,8412278304196067344437),(63,160630559239879774058284962843299999318022),(67,58035449928507909817417830),(68,1108009767845421203),(69,574467352129591656399875940455),(73,135255098613907),(87,455617249454662666272987414553),(88,1876149),(96,54407196477893657858924596),(101,11946680446),(103,14698111123),(106,180755567931515437589331124240),(107,572025880072536126),(115,2056318),(120,11274715176),(123,105563989213248),(125,12013019161),(129,16577388670),(130,11074289810),(132,1071965574308085862),(134,16846119038),(135,1393943594172686500523644439379827578997096452),(136,12953460896),(137,16576921702),(140,8523358232),(141,563003284903239712),(144,17248559230),(147,16040452222),(149,1581233),(151,106115691372670),(152,1327264),(153,137453651574910),(155,137455464128675),(160,170159130148033020083452654315839990841348),(163,1153052361390276734),(172,122610177523839),(173,141304157175935),(174,15369281699),(175,75566940352761536543965287),(178,15369314469),(179,11946557566),(184,15369412710),(197,100067035111527),(201,100616656707686),(203,98968060067892),(204,128108473950310),(213,8032143720095996018362022384369670),(220,105565331562674),(225,1941733),(226,1482921),(228,572025879401078837),(229,531454995149824019),(233,129754184630436),(237,129754184581260),(242,61026586763311),(245,12819243169),(249,9297969714413217234992),(261,11879653534),(262,137454121533542),(265,1450153),(268,12885942296),(272,140750441873568),(302,15637749862),(317,12282405033),(327,2023526),(355,3800358072196287201305),(371,9482689409514460110988),(405,15705260236),(416,163424709612943488351884935172),(420,55531914207268),(421,12953575568),(430,14027423888),(472,15369314406),(475,11275149415),(477,743153319124181090),(485,125905088528524),(488,262470491963644309505084358662),(500,11342733414),(511,15906676954),(533,69827377741886),(538,122609573044256),(545,247727119315181573),(559,12282388612),(604,3837359656632313913361),(649,14499438098204019703812),(650,14647012050793696116740),(651,1807988106798641053702),(847,15705350362),(915,815249396337541221),(922,1135033004541321240),(923,69827377856572),(968,810737003167514676),(970,129208187396260),(971,129207985578148),(977,463904850171043881),(989,69827377856604),(1017,135255702675634),(1034,1053962173263806516),(1042,292768063391211537),(1045,105565264347300),(1048,2147688455),(1087,572024229194113079),(1100,125907034874025),(1148,436889297707253777),(1154,122059079737491),(1167,463901001746030614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x1c00480430431 0x1962003c0010026 0x26000807104f6 0xe00584070005) (w 0x42428b83070971 0x7841c3845100c6 0x12540f9842b01ae 0x46408b8831003e)) (q (w 0x6ca008c0630026 0xe412e83a70776 0x23e4063820b07a2 0xab406080ab01fa) (w 0x4c432e8011055e 0x9ec0c9800307d2 0x1eec1bd837901e2 0x2408c81171062))) (q (q (w 0x7c0098063000a 0xe003800b0002 0x10ac0fe838701a9 0x2ac06081f3104a) (w 0x45c32e8047018e 0x1c9c009811900c6 0x46407d80030812 0x7c12d80130016)) (q (w 0x1400480070002 0xe9400383c68007 0xe005800307f6 0x26005800100a5) (w 0x21c0f5825d0365 0x30c06480ab0072 0xf40a0810f027e 0x1cdc07b810b0012)))) (q (q (q (w 0x1eec1bc823707d2 0x4c00f800b0432 0x17140018241000e 0x403180710326) (w 0x1ec3dd4005800a 0x400f80050026 0xc0e48003000e 0x4009801f000e)) (q (w 0x4fc1a4400380ea 0x6e413d882b0c5a 0x46402180fb0cb6 0xc33f82fd0016) (w 0x2052000c0130002 0x65c3f984910992 0xa3c00083031132 0x401b802d01e2))) (q (q (w 0x83418181968007 0xb400a88150992 0x66c002c001006e 0x260b88000800f) (w 0x1c005c0b10001 0x24c1ff40038006 0x3c1f487910226 0xdc0cc830300be)) (q (w 0x1632c80050002 0x12003c03f0001 0x2001c0030012 0x41c0ac40058762) (w 0x3e20a80008013 0x2008c1c30001 0xed400040138766 0x761eb80008033))))) (q (q (q (q (w 0x200fc3030001 0x1a7c000402185fe 0x9e1e58000804b 0x2014c7950001) (w 0x1fcc000402b8e6a 0xbe0348000805b 0x2018c0370001 0x4dc0004015802a)) (q (w 0xe60ae8000806f 0x201dc1650001 0x1e5c000403d80da 0x60398000807f) (w 0x1400a80930049 0xe401881050482 0xe001828f007a 0x4ca002c4c9006d))) (q (q (w 0x560868017019e 0x282018c089002d 0xc405a89050012 0xb9c00640098476) (w 0x444177834b00a2 0x4c195400d8442 0x6ac22982b68027 0x10408a85630346)) (q (w 0x3cc1a085130a2a 0x1e8c48f81cb03ca 0x110c02481810036 0xc600184970806) (w 0x1440c5804d0365 0xec0ed801f03a6 0x3c001821d0022 0x4403c800c806f)))) (q (q (q (w 0x282006c0370506 0x2d4482801306e6 0x5c010845f0012 0xc2558033003e) (w 0x6401c801c8013 0x2400880008027 0x10d40a34001801a 0x42c025812708e2)) (q (w 0x484008812b05ea 0x18c000800d025e 0xccc04540018016 0xc007802f0426) (w 0x19740218680801b 0x114c02d40178002 0x189c08d801b008a 0x8c43f865b0b7a))) (q (q (w 0xedc2578043022e 0x40018219002e 0x18ac01886588033 0x4335867f0b8a) (w 0x8640ad800d0032 0x18c00084cb0502 0x199c021868a801b 0x3400cc0750002)) (q (w 0xd2006c0010432 0xfc236835d00d6 0xbc01d82130042 0x6e001800f0022) (w 0xcaa00ec00100e1 0xb40048021000a 0x6c00e80fb0956 0x132c006821902b6)))))) (q (q (q (w 0x410c80190002 0x12004c1c5000b 0x160008009000e 0x4c00f80150049) (w 0x14007803b0052 0x403880078022 0x4fc02880268013 0x195c16381670196)) (q (w 0x5c05780030c4e 0x45c0038627050e 0x24002804301f6 0x1fc001400d8002) (w 0x40c073815e801f 0x18400780230006 0x1c2f682870806 0x17dc2d685f10056))) (w 0x2403a8005001a 0x18c0008003092e 0x16 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h14 h22 h28 h56 h58 h60 h64 h74 h93 h94 h106 h107 h110 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u108 := (R (R (R u106 (R (R Z2166 u74 74) u105 105) 106) u110 110) u122 122)
  have u98 := (R (R (R u106 (R (R Z2168 u74 74) u105 105) 106) u110 110) u122 122)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u107 (R u106 Z2250 106) 107) 108)
  have u100 := (R u108 (R u107 (R u106 Z2251 106) 107) 108)
  have u76 := (R u108 (R u107 (R u106 Z2253 106) 107) 108)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have u34 := (R u98 Z1712 98)
  have good : Claims4 f s2456864 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1205 u22 22) u56 56),(R u60 Z2655 60),(R Z3954 u76 76)⟩,⟨(R u7 Z342 7),(R (R Z1443 u76 76) u124 124),(R u57 Z2927 57),(R Z4067 u100 100)⟩,⟨(R u71 Z740 71),(R u106 (R u98 Z1756 98) 106),Z3261,(R u71 Z740 71)⟩,⟨Z926,Z2382,Z3699,Z926⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1228 120),(R u101 Z2736 101),(R Z3978 u14 14)⟩,⟨(R (R Z436 u74 74) u105 105),(R (R (R Z1524 u14 14) u22 22) u29 29),(R u121 Z3036 121),(R (R Z4107 u100 100) u112 112)⟩,⟨(R (R Z806 u76 76) u112 112),(R u101 Z1891 101),Z3351,(R (R Z806 u76 76) u112 112)⟩,⟨(R (R Z994 u28 28) u148 148),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3823,(R (R Z994 u28 28) u148 148)⟩⟩,⟨⟨Z158,Z1288,(R u120 Z2792 120),(R Z4000 u22 22)⟩,⟨Z557,(R u93 Z1583 93),(R u121 Z3142 121),(R Z4151 u112 112)⟩,⟨Z866,(R u37 (R u7 Z1971 7) 37),Z3469,Z866⟩,⟨(R u93 Z1064 93),Z2545,Z3905,(R u93 Z1064 93)⟩⟩,⟨⟨(R u7 Z312 7),Z1358,(R u120 Z2839 120),(R Z4027 u112 112)⟩,⟨(R (R Z702 u94 94) u110 110),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z3207 u94 94) u110 110) u122 122),(R (R Z702 u94 94) u110 110)⟩,⟨Z901,(R (R Z2086 u42 42) u43 43),Z3604,Z901⟩,⟨(R u7 Z1139 7),(R Z2616 u179 179),Z3930,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z1212 120),(R u60 Z2662 60),(R Z3960 u14 14)⟩,⟨(R u71 Z364 71),(R u93 Z1487 93),(R u121 Z2938 121),Z4074⟩,⟨(R u71 Z751 71),(R Z1787 u43 43),(R u120 Z3299 120),(R u71 Z751 71)⟩,⟨Z940,(R Z2404 u43 43),Z3742,Z940⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z1245 57),(R u101 Z2746 101),Z3982⟩,⟨(R (R Z465 u14 14) u42 42),Z1559,(R u121 Z3040 121),(R Z4113 u100 100)⟩,⟨(R u1 Z819 1),(R u101 Z1901 101),Z3385,(R u1 Z819 1)⟩,⟨Z1001,(R u57 Z2497 57),Z3866,Z1001⟩⟩,⟨⟨Z164,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2797,(R Z4006 u22 22)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u93 Z1590 93),(R u121 (R u93 Z3150 93) 121),Z4157⟩,⟨Z879,(R u101 (R u71 Z1997 71) 101),Z3500,Z879⟩,⟨Z1106,(R (R Z2563 u58 58) u178 178),Z3911,Z1106⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1365 u28 28) u155 155),(R u120 Z2899 120),Z4033⟩,⟨(R u7 Z710 7),Z1642,Z3225,(R u7 Z710 7)⟩,⟨Z905,(R u107 Z2214 107),Z3644,Z905⟩,⟨(R u71 Z1161 71),Z2638,Z3938,(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1220,Z2677,(R Z3965 u14 14)⟩,⟨(R u71 Z370 71),(R (R u93 Z1494 93) u94 94),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4082⟩,⟨Z768,(R (R (R Z1842 u34 34) u44 44) u164 164),Z3318,Z768⟩,⟨Z950,(R u107 Z2427 107),Z3754,Z950⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 (R u93 Z1268 93) 121),Z2770,Z3988⟩,⟨(R Z515 u43 43),Z1571,(R u57 Z3110 57),Z4121⟩,⟨(R u65 Z843 65),(R u37 Z1913 37),Z3412,(R u65 Z843 65)⟩,⟨Z1018,(R u121 Z2516 121),(R Z3897 u14 14),Z1018⟩⟩,⟨⟨Z287,Z1316,Z2806,(R Z4012 u22 22)⟩,⟨(R u93 Z635 93),(R u93 Z1595 93),Z3168,(R u93 Z635 93)⟩,⟨(R Z887 u22 22),Z2022,Z3545,(R Z887 u22 22)⟩,⟨(R Z1123 u94 94),(R u98 Z2570 98),Z3918,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z330 71),Z1389,(R u120 Z2909 120),Z4039⟩,⟨(R u7 Z720 7),(R Z1654 u94 94),(R (R Z3234 u64 64) u191 191),(R u7 Z720 7)⟩,⟨Z910,(R u37 Z2281 37),Z3663,Z910⟩,⟨(R u71 Z1171 71),Z2643,(R Z3942 u76 76),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1224 120),Z2700,(R Z3970 u14 14)⟩,⟨(R u1 Z396 1),(R (R u93 Z1498 93) u94 94),(R u60 (R u57 Z3003 57) 60),Z4099⟩,⟨Z778,(R u37 Z1882 37),Z3323,Z778⟩,⟨Z969,Z2444,Z3810,Z969⟩⟩,⟨⟨Z141,(R u121 Z1276 121),(R u120 Z2783 120),Z3994⟩,⟨(R Z540 u76 76),(R Z1579 u29 29),(R u121 Z3132 121),Z4130⟩,⟨(R u65 Z853 65),(R u101 (R u98 Z1937 98) 101),Z3424,(R u65 Z853 65)⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R u121 Z2529 121),(R Z3901 u22 22),(R (R (R Z1047 u5 5) u22 22) u29 29)⟩⟩,⟨⟨(R Z295 u69 69),(R (R (R Z1340 u74 74) u94 94) u122 122),(R Z2830 u56 56),Z4019⟩,⟨Z680,Z1614,(R (R (R Z3181 u58 58) u64 64) u190 190),Z680⟩,⟨Z894,(R Z2035 u56 56),Z3551,Z894⟩,⟨(R Z1127 u94 94),Z2594,(R Z3926 u112 112),(R Z1127 u94 94)⟩⟩,⟨⟨Z334,Z1421,(R u57 Z2920 57),Z4045⟩,⟨(R Z728 u143 143),(R u37 (R u1 Z1672 1) 37),Z3251,(R Z728 u143 143)⟩,⟨Z919,Z2332,Z3670,Z919⟩,⟨Z1177,Z2647,(R (R Z3948 u76 76) u100 100),Z1177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z1206 u22 22) u56 56),(R u60 Z2656 60),(R Z3955 u76 76)⟩,⟨(R u7 Z343 7),(R (R Z1444 u76 76) u124 124),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4069⟩,⟨(R u71 Z742 71),(R u106 (R u98 Z1758 98) 106),Z3262,(R u71 Z742 71)⟩,⟨Z932,Z2385,Z3701,Z932⟩⟩,⟨⟨(R u98 (R u65 Z68 65) 98),Z1235,(R u101 Z2740 101),(R Z3979 u14 14)⟩,⟨Z443,(R (R (R Z1525 u14 14) u22 22) u29 29),(R u121 (R u107 Z3037 107) 121),(R Z4108 u100 100)⟩,⟨(R (R Z809 u76 76) u112 112),(R u101 Z1892 101),Z3359,(R (R Z809 u76 76) u112 112)⟩,⟨(R (R Z995 u28 28) u148 148),Z2488,Z3824,(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨Z159,Z1293,(R u120 Z2793 120),(R Z4002 u22 22)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1586,(R u121 Z3143 121),(R Z4152 u112 112)⟩,⟨Z868,(R u37 (R u7 Z1973 7) 37),Z3471,Z868⟩,⟨(R u93 Z1067 93),Z2548,Z3906,(R u93 Z1067 93)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z1362 u28 28) u155 155),(R u120 Z2841 120),Z4028⟩,⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z1638,(R (R (R Z3209 u94 94) u110 110) u122 122),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z902,(R u108 (R u107 Z2201 107) 108),Z3608,Z902⟩,⟨(R u7 Z1146 7),(R Z2618 u179 179),Z3935,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 Z1215 120),Z2663,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u71 Z367 71),(R u93 Z1489 93),(R u121 Z2939 121),Z4077⟩,⟨Z758,(R Z1791 u43 43),(R u120 Z3305 120),Z758⟩,⟨Z945,(R Z2408 u43 43),Z3743,Z945⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z1250 57),Z2748,Z3984⟩,⟨Z493,Z1560,(R u121 (R u107 Z3041 107) 121),(R Z4118 u112 112)⟩,⟨(R u1 Z827 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3386,(R u1 Z827 1)⟩,⟨Z1005,(R u57 Z2499 57),Z3868,Z1005⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2798,(R Z4007 u22 22)⟩,⟨(R u93 Z628 93),(R u93 Z1591 93),Z3158,Z4160⟩,⟨Z880,(R u101 (R u71 Z1999 71) 101),Z3501,Z880⟩,⟨Z1109,(R (R (R Z2565 u34 34) u58 58) u178 178),Z3913,Z1109⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1366 u28 28) u155 155),(R u120 Z2906 120),Z4035⟩,⟨(R u7 Z713 7),Z1651,Z3231,(R u7 Z713 7)⟩,⟨Z907,(R u107 (R Z2222 u105 105) 107),Z3645,Z907⟩,⟨(R u71 Z1163 71),Z2639,(R (R Z3939 u14 14) u76 76),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u120 Z1221 120),(R u120 Z2680 120),(R Z3966 u14 14)⟩,⟨Z386,(R (R u93 Z1495 93) u94 94),Z2999,(R Z4089 u112 112)⟩,⟨Z775,(R (R Z1843 u44 44) u164 164),Z3319,Z775⟩,⟨Z952,(R Z2432 u112 112),Z3756,Z952⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z1270 121),(R (R Z2776 u22 22) u56 56),Z3989⟩,⟨(R Z519 u43 43),Z1572,(R u57 Z3111 57),Z4122⟩,⟨(R u65 Z847 65),(R u101 (R u98 Z1932 98) 101),Z3413,(R u65 Z847 65)⟩,⟨Z1019,(R u121 Z2519 121),(R Z3898 u14 14),Z1019⟩⟩,⟨⟨Z289,(R (R Z1336 u94 94) u122 122),Z2817,(R Z4015 u22 22)⟩,⟨(R u93 Z641 93),Z1604,Z3178,(R u93 Z641 93)⟩,⟨(R Z889 u22 22),Z2026,Z3546,(R Z889 u22 22)⟩,⟨(R Z1124 u94 94),(R u98 Z2583 98),Z3919,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z331 71),Z1390,(R u120 Z2910 120),Z4040⟩,⟨(R u7 Z722 7),(R Z1655 u94 94),(R (R Z3235 u64 64) u191 191),(R u7 Z722 7)⟩,⟨Z911,(R u101 Z2317 101),Z3665,Z911⟩,⟨(R u71 Z1172 71),Z2644,(R Z3943 u76 76),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1225,(R u37 Z2703 37),(R (R Z3973 u14 14) u112 112)⟩,⟨(R u1 Z402 1),(R u93 Z1499 93),(R u57 Z3010 57),Z4101⟩,⟨(R Z782 u14 14),(R u37 Z1885 37),Z3324,(R Z782 u14 14)⟩,⟨Z970,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3811,Z970⟩⟩,⟨⟨Z155,(R u121 Z1277 121),Z2786,Z3997⟩,⟨Z547,(R u93 Z1580 93),(R u121 Z3136 121),Z4131⟩,⟨(R u65 Z856 65),(R u101 (R u98 Z1938 98) 101),Z3425,(R u65 Z856 65)⟩,⟨(R u93 Z1051 93),(R u121 Z2532 121),(R Z3902 u22 22),(R u93 Z1051 93)⟩⟩,⟨⟨(R Z296 u69 69),Z1341,(R u120 Z2833 120),Z4020⟩,⟨(R (R Z699 u74 74) u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z3183 u58 58) u190 190),(R (R Z699 u74 74) u94 94)⟩,⟨Z895,(R u120 Z2053 120),Z3599,Z895⟩,⟨(R Z1128 u94 94),Z2607,Z3927,(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 Z339 7),Z1422,(R u57 Z2922 57),Z4048⟩,⟨(R u71 Z733 71),(R u37 (R u1 Z1677 1) 37),Z3258,(R u71 Z733 71)⟩,⟨Z921,Z2343,Z3689,Z921⟩,⟨Z1182,(R u60 Z2649 60),(R Z3949 u76 76),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1209,Z2657,(R Z3958 u76 76)⟩,⟨(R u7 Z344 7),(R (R Z1445 u76 76) u124 124),(R u121 Z2935 121),(R Z4072 u112 112)⟩,⟨(R u71 Z745 71),(R (R u98 (R Z1761 u97 97) 98) u100 100),Z3263,(R u71 Z745 71)⟩,⟨Z935,Z2386,Z3703,Z935⟩⟩,⟨⟨(R u98 (R u65 Z71 65) 98),(R u57 Z1239 57),(R u101 Z2742 101),(R Z3980 u22 22)⟩,⟨Z454,Z1553,(R u121 Z3038 121),(R Z4109 u100 100)⟩,⟨Z811,(R u101 Z1895 101),Z3382,Z811⟩,⟨(R (R Z996 u28 28) u148 148),(R u57 Z2490 57),Z3825,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨Z160,Z1296,(R u120 Z2794 120),(R Z4003 u22 22)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1588,(R u121 (R u93 Z3144 93) 121),Z4153⟩,⟨Z873,(R u37 (R u7 Z1974 7) 37),Z3488,Z873⟩,⟨(R Z1072 u69 69),Z2554,Z3909,(R Z1072 u69 69)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1363 u28 28) u155 155),Z2858,Z4029⟩,⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z1639,(R (R (R Z3210 u94 94) u110 110) u122 122),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z903,(R u108 (R u107 Z2202 107) 108),Z3610,Z903⟩,⟨(R u7 Z1148 7),(R Z2619 u179 179),Z3936,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1217 120),(R u60 Z2667 60),(R Z3962 u14 14)⟩,⟨(R u71 Z368 71),(R u93 Z1490 93),(R u121 Z2941 121),Z4078⟩,⟨Z764,(R (R Z1814 u97 97) u100 100),(R (R Z3313 u112 112) u124 124),Z764⟩,⟨Z947,(R u107 Z2420 107),Z3745,Z947⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1251 57),Z2753,Z3985⟩,⟨Z496,Z1562,Z3105,(R Z4119 u112 112)⟩,⟨(R Z833 u145 145),(R u37 Z1907 37),Z3388,(R Z833 u145 145)⟩,⟨Z1011,(R u57 Z2503 57),(R Z3895 u76 76),Z1011⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2799,(R (R Z4010 u22 22) u112 112)⟩,⟨(R u93 Z631 93),(R u93 Z1592 93),Z3166,Z4161⟩,⟨Z884,(R u101 (R u71 Z2000 71) 101),Z3505,Z884⟩,⟨Z1112,(R (R (R Z2566 u34 34) u58 58) u178 178),(R Z3915 u100 100),Z1112⟩⟩,⟨⟨(R u71 Z322 71),Z1373,(R u120 Z2907 120),Z4036⟩,⟨(R u7 Z714 7),Z1652,(R (R Z3232 u64 64) u191 191),(R u7 Z714 7)⟩,⟨Z908,Z2276,Z3651,Z908⟩,⟨(R u71 Z1167 71),Z2641,(R Z3940 u76 76),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,(R u120 Z2686 120),(R (R Z3968 u14 14) u100 100)⟩,⟨Z387,(R (R u93 Z1496 93) u94 94),(R u60 (R u57 Z3000 57) 60),Z4091⟩,⟨Z776,(R (R (R Z1844 u34 34) u44 44) u164 164),Z3321,Z776⟩,⟨Z964,Z2437,Z3757,Z964⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z1271 121),(R u120 Z2780 120),(R Z3992 u112 112)⟩,⟨(R u107 Z535 107),(R Z1574 u29 29),(R u57 Z3116 57),Z4123⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),Z3415,(R u65 Z849 65)⟩,⟨Z1021,(R u121 Z2523 121),Z3899,Z1021⟩⟩,⟨⟨Z290,(R (R (R Z1337 u74 74) u94 94) u122 122),Z2824,(R Z4016 u22 22)⟩,⟨(R u93 Z644 93),Z1606,(R (R (R Z3179 u58 58) u64 64) u190 190),(R u93 Z644 93)⟩,⟨Z891,Z2029,Z3547,Z891⟩,⟨Z1125,(R u98 Z2586 98),Z3920,Z1125⟩⟩,⟨⟨(R u71 Z332 71),Z1392,(R u120 Z2911 120),(R Z4043 u112 112)⟩,⟨(R u7 Z723 7),(R Z1656 u94 94),(R (R Z3236 u64 64) u191 191),(R u7 Z723 7)⟩,⟨Z914,(R u101 Z2322 101),Z3666,Z914⟩,⟨(R u71 Z1174 71),Z2645,(R Z3945 u76 76),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1226 120),(R u37 Z2706 37),(R Z3974 u14 14)⟩,⟨(R u65 Z424 65),Z1513,(R u57 Z3012 57),(R Z4103 u100 100)⟩,⟨Z787,(R u37 (R Z1888 u5 5) 37),Z3327,Z787⟩,⟨Z982,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3820,Z982⟩⟩,⟨⟨Z156,(R u121 (R u93 Z1279 93) 121),Z2788,Z3998⟩,⟨Z548,(R u93 Z1581 93),(R u121 Z3137 121),(R Z4147 u112 112)⟩,⟨Z859,Z1958,Z3427,Z859⟩,⟨(R u93 Z1054 93),(R Z2537 u97 97),Z3903,(R u93 Z1054 93)⟩⟩,⟨⟨(R u7 Z303 7),Z1353,(R u120 Z2834 120),(R Z4022 u100 100)⟩,⟨(R (R Z700 u74 74) u110 110),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z700 u74 74) u110 110)⟩,⟨Z897,(R (R Z2059 u100 100) u112 112),Z3601,Z897⟩,⟨(R u7 Z1135 7),Z2613,Z3928,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1425,(R u57 Z2923 57),Z4049⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1678 1) 37),Z3259,(R u71 Z736 71)⟩,⟨Z922,(R (R Z2351 u14 14) u42 42),Z3691,Z922⟩,⟨Z1187,Z2650,(R Z3950 u76 76),Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1210,(R u60 Z2661 60),(R Z3959 u76 76)⟩,⟨(R u71 Z362 71),(R (R Z1446 u76 76) u124 124),(R u121 Z2936 121),Z4073⟩,⟨(R u71 Z746 71),Z1765,(R u120 Z3292 120),(R u71 Z746 71)⟩,⟨Z938,Z2392,Z3706,Z938⟩⟩,⟨⟨Z88,(R u57 Z1244 57),(R u101 Z2745 101),Z3981⟩,⟨(R (R Z462 u14 14) u42 42),Z1558,(R u121 (R u107 Z3039 107) 121),(R Z4112 u100 100)⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),Z3384,(R u1 Z814 1)⟩,⟨Z1000,(R u57 Z2493 57),Z3854,Z1000⟩⟩,⟨⟨Z161,Z1305,(R u120 Z2795 120),(R (R Z4005 u22 22) u100 100)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1589,(R u121 (R u93 Z3149 93) 121),Z4156⟩,⟨Z878,(R u101 (R u71 Z1988 71) 101),Z3491,Z878⟩,⟨Z1103,(R (R (R Z2562 u34 34) u58 58) u178 178),Z3910,Z1103⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1364 u28 28) u155 155),(R u120 Z2896 120),Z4032⟩,⟨Z705,Z1641,Z3211,Z705⟩,⟨Z904,(R u108 (R u107 Z2205 107) 108),Z3613,Z904⟩,⟨(R u7 Z1149 7),Z2626,Z3937,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1219,(R u120 Z2674 120),(R Z3963 u14 14)⟩,⟨(R u71 Z369 71),(R u93 Z1493 93),(R u121 Z2943 121),(R Z4079 u100 100)⟩,⟨Z765,(R (R (R Z1839 u34 34) u44 44) u164 164),Z3317,Z765⟩,⟨Z948,(R u107 Z2421 107),Z3746,Z948⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z1265 121),Z2758,(R Z3987 u100 100)⟩,⟨Z499,Z1563,(R u57 Z3106 57),Z4120⟩,⟨(R u65 Z840 65),(R u37 Z1908 37),Z3390,(R u65 Z840 65)⟩,⟨Z1017,Z2511,(R Z3896 u76 76),Z1017⟩⟩,⟨⟨Z285,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2804,(R Z4011 u22 22)⟩,⟨Z632,(R u93 Z1594 93),Z3167,Z4167⟩,⟨(R Z885 u22 22),Z2011,Z3519,(R Z885 u22 22)⟩,⟨Z1121,(R (R (R Z2567 u34 34) u58 58) u178 178),(R Z3916 u100 100),Z1121⟩⟩,⟨⟨(R u71 Z327 71),Z1388,(R u120 Z2908 120),(R Z4038 u100 100)⟩,⟨(R u7 Z716 7),(R Z1653 u94 94),(R (R Z3233 u64 64) u191 191),(R u7 Z716 7)⟩,⟨Z909,(R u37 Z2278 37),Z3661,Z909⟩,⟨(R u71 Z1169 71),Z2642,(R (R Z3941 u22 22) u76 76),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u120 Z1223 120),(R (R Z2697 u100 100) u124 124),(R Z3969 u14 14)⟩,⟨(R u1 Z389 1),(R (R u93 Z1497 93) u94 94),(R u60 (R u57 Z3001 57) 60),Z4093⟩,⟨Z777,(R u37 Z1874 37),Z3322,Z777⟩,⟨Z966,Z2439,Z3774,Z966⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 (R u93 Z1274 93) 121),(R u120 Z2781 120),Z3993⟩,⟨(R u107 Z538 107),(R Z1577 u29 29),(R u57 Z3117 57),Z4129⟩,⟨(R u65 Z851 65),(R u101 Z1935 101),Z3417,(R u65 Z851 65)⟩,⟨Z1022,(R u121 Z2525 121),Z3900,Z1022⟩⟩,⟨⟨Z293,(R (R (R Z1339 u74 74) u94 94) u122 122),(R Z2829 u56 56),Z4017⟩,⟨(R Z647 u69 69),Z1608,(R (R (R Z3180 u58 58) u64 64) u190 190),(R Z647 u69 69)⟩,⟨Z892,(R Z2034 u56 56),Z3550,Z892⟩,⟨(R Z1126 u94 94),(R Z2589 u122 122),(R Z3925 u112 112),(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1393,(R u57 Z2919 57),Z4044⟩,⟨(R u7 Z725 7),(R Z1658 u94 94),Z3247,(R u7 Z725 7)⟩,⟨Z917,(R (R Z2325 u105 105) u110 110),Z3668,Z917⟩,⟨(R u71 Z1175 71),Z2646,(R Z3946 u76 76),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1227 120),(R u37 Z2712 37),(R Z3975 u14 14)⟩,⟨(R u65 Z430 65),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u57 Z3014 57),(R Z4104 u100 100)⟩,⟨Z798,(R u101 Z1889 101),Z3328,Z798⟩,⟨(R (R Z992 u28 28) u148 148),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3821,(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨Z157,(R u121 (R u93 Z1280 93) 121),(R u120 Z2790 120),(R Z3999 u22 22)⟩,⟨Z551,(R u93 Z1582 93),(R u121 (R u93 Z3138 93) 121),(R Z4148 u112 112)⟩,⟨Z864,(R u37 (R u7 Z1962 7) 37),Z3430,Z864⟩,⟨(R u93 Z1058 93),Z2541,Z3904,(R u93 Z1058 93)⟩⟩,⟨⟨(R u7 Z304 7),Z1355,(R u120 Z2837 120),Z4024⟩,⟨(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z3206 u94 94) u122 122),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨Z899,(R u57 Z2083 57),Z3602,Z899⟩,⟨(R u7 Z1137 7),(R Z2615 u179 179),Z3929,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1431,(R u57 Z2925 57),Z4065⟩,⟨(R u71 Z739 71),(R u106 (R u98 Z1755 98) 106),Z3260,(R u71 Z739 71)⟩,⟨Z924,(R (R Z2354 u14 14) u42 42),Z3696,Z924⟩,⟨Z1199,Z2651,(R (R Z3953 u76 76) u112 112),Z1199⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
