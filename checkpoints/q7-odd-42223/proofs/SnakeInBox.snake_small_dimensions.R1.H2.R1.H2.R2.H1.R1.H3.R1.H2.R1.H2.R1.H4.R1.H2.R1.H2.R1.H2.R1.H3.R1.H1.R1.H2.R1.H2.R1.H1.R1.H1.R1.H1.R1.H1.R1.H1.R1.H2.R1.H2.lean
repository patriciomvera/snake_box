import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1126004372998078634) (lf 69826572574767) (lf 123156577386536)) (node (lf 5838675991) (lf 6241787981) (lf 1711436586065559612) (lf 5838675991)) (node (lf 2886000675) (lf 6107586587) (lf 3457321) (lf 2886000675)) (node (lf 7449600047) (lf 13134568226422340206628) (lf 3424615) (lf 7449600047))) (node (node (lf 10201727113) (lf 4362592303) (lf 132507124990128) (lf 138550948364346)) (node (lf 102814874558611) (lf 1513271052884082704) (lf 9408965512754617893054) (lf 102814874558611)) (node (lf 6912532515) (lf 68725987057693) (lf 3522871) (lf 6912532515)) (node (lf 35737416605713) (lf 57731273498665) (lf 3391859) (lf 35737416605713))) (node (node (lf 1140957193) (lf 140200551866543) (lf 137455463973042) (lf 125358687682646)) (node (lf 4228112411) (lf 46734814781461) (lf 3178765) (lf 4228112411)) (node (lf 101166412513416) (lf 1826911) (lf 3227975) (lf 101166412513416)) (node (lf 483379) (lf 68727060930667) (lf 3383707) (lf 483379))) (node (node (lf 14161240211) (lf 55531042021381) (lf 8389615675) (lf 14161240211)) (node (lf 53330676293661) (lf 122610110882003) (lf 3424537) (lf 53330676293661)) (node (lf 59926672416781) (lf 1585320401457348688) (lf 3424599) (lf 59926672416781)) (node (lf 4228177943) (lf 139104127639725) (lf 92369446043676) (lf 4228177943)))) (node (node (node (lf 2483101701) (lf 35738222026797) (lf 13503521126143666995246) (lf 138549740404776)) (node (lf 18143619768341) (lf 7315497029) (lf 16980590812) (lf 18143619768341)) (node (lf 11476983971) (lf 14832853147) (lf 3309867) (lf 11476983971)) (node (lf 12819226795) (lf 1933541) (lf 3309933) (lf 12819226795))) (node (node (lf 24740957888517) (lf 69823350956063) (lf 1007699) (lf 138551351017536)) (node (lf 85837127663781805736280084) (lf 1728595) (lf 3252619) (lf 85837127663781805736280084)) (node (lf 126455515512999) (lf 123709890977949) (lf 3326269) (lf 126455515512999)) (node (lf 62126769446929) (lf 1925227) (lf 3252619) (lf 62126769446929))) (node (node (lf 5435957257) (lf 35738356260897) (lf 17114783975) (lf 139652339056726)) (node (lf 10805829787) (lf 12544200348022960848916) (lf 3244303) (lf 10805829787)) (node (lf 32438613270563) (lf 69825364451415) (lf 3260747) (lf 32438613270563)) (node (lf 3959840787) (lf 62129722662957) (lf 3506559) (lf 3959840787))) (node (node (lf 46731190542357) (lf 15302492357) (lf 8255135803) (lf 46731190542357)) (node (lf 53330676293649) (lf 9076798002144061571222) (lf 3244315) (lf 53330676293649)) (node (lf 90673421238059478307651596) (lf 1013431976714698912) (lf 3211615) (lf 90673421238059478307651596)) (node (lf 170428463366166) (lf 139104396091565) (lf 116558702215196) (lf 170428463366166)))) (node (node (node (lf 4630683653) (lf 35738221912093) (lf 1080995317913796782) (lf 117659287601196)) (node (lf 1261021641035644936) (lf 14832738501) (lf 69827243663455) (lf 1261021641035644936)) (node (lf 55528088969251) (lf 53332555817045) (lf 3522861) (lf 55528088969251)) (node (lf 16040583343) (lf 13208364209916567371846) (lf 3309935) (lf 16040583343))) (node (node (lf 112711552966797) (lf 69823216705583) (lf 679987) (lf 1867876)) (node (lf 88521223348365) (lf 14430150867) (lf 3350935) (lf 88521223348365)) (node (lf 26940786663433) (lf 123709890928797) (lf 3440961) (lf 26940786663433)) (node (lf 132503030849709) (lf 7449960547) (lf 3375485) (lf 132503030849709))) (node (node (lf 11879456905) (lf 1441187619047702560) (lf 2015416) (lf 139653010145376)) (node (lf 14966579351) (lf 121510330671253) (lf 3457297) (lf 14966579351)) (node (lf 10994736881380318609451) (lf 12913288357932668993566) (lf 3211601) (lf 10994736881380318609451)) (node (lf 12550824099) (lf 68726792429613) (lf 94568200896536) (lf 12550824099))) (node (node (lf 10537312403) (lf 1884359) (lf 16980598971) (lf 10537312403)) (node (lf 123705863938193) (lf 15101272279) (lf 3522845) (lf 123705863938193)) (node (lf 129754184655018) (lf 6913024035) (lf 3375457) (lf 129754184655018)) (node (lf 1515689) (lf 130307497500845) (lf 126454307012636) (lf 1515689)))) (node (node (node (lf 22541666164741) (lf 1564735) (lf 62129722499121) (lf 131952938975276)) (node (lf 32437673631771) (lf 62128917192781) (lf 1720444884026638398) (lf 32437673631771)) (node (lf 1368103) (lf 53332555767885) (lf 3408183) (lf 1368103)) (node (lf 62126769446959) (lf 135255904018630) (lf 3457393) (lf 62126769446959))) (node (node (lf 1433745) (lf 106115691405487) (lf 2023603) (lf 2080894)) (node (lf 2214846487) (lf 14430134419) (lf 3547567) (lf 2214846487)) (node (lf 10920940892388331929636) (lf 139103053717709) (lf 3547567) (lf 10920940892388331929636)) (node (lf 132503030833297) (lf 16040960235) (lf 3473789) (lf 132503030833297))) (node (node (lf 1812127763) (lf 106115624272032) (lf 2056315) (lf 138553901154406)) (node (lf 35736342749209) (lf 1761367) (lf 3211543) (lf 35736342749209)) (node (lf 102816082649251) (lf 1144037465621479582) (lf 3424597) (lf 102816082649251)) (node (lf 1458324) (lf 139104396091627) (lf 126454038577176) (lf 1458324))) (node (node (lf 14295474325) (lf 181426532859980) (lf 16846119099) (lf 14295474325)) (node (lf 8265006124671490523280) (lf 15101272217) (lf 3506467) (lf 8265006124671490523280)) (node (lf 7449485359) (lf 59930162520133) (lf 3514795) (lf 7449485359)) (node (lf 94905178124558541550665770) (lf 62129856929895) (lf 94569274638376) (lf 94905178124558541550665770))))) (node (node (node (node (lf 1335443) (lf 1126004372998078618) (lf 69826438324327) (lf 125355600674856)) (node (lf 10256777031044749778962) (lf 7315529805) (lf 1711436585126035516) (lf 10256777031044749778962)) (node (lf 6644097059) (lf 104576584825608357357961242) (lf 3522857) (lf 6644097059)) (node (lf 11879702695) (lf 13134550210374361710628) (lf 3457383) (lf 11879702695))) (node (node (lf 1155085) (lf 4362592287) (lf 1085498367919390896) (lf 139650460008506)) (node (lf 120409073885339) (lf 132506252353741) (lf 3162371) (lf 120409073885339)) (node (lf 10847144907794660253730) (lf 68725718556749) (lf 3359035) (lf 10847144907794660253730)) (node (lf 62126769446957) (lf 62129454243881) (lf 3424627) (lf 62126769446957))) (node (node (lf 5435957261) (lf 140200551866527) (lf 2089207) (lf 126458199326806)) (node (lf 6375596059) (lf 1531274456545771588) (lf 3195149) (lf 6375596059)) (node (lf 828759099802173576) (lf 69825498701915) (lf 3342663) (lf 828759099802173576)) (node (lf 417827) (lf 68726792478821) (lf 3408255) (lf 417827))) (node (node (lf 1220629) (lf 1459212463857246212) (lf 8523833451) (lf 1220629)) (node (lf 35736342700049) (lf 122610110881991) (lf 3490073) (lf 35736342700049)) (node (lf 90671650296583557193433100) (lf 1585320401457348640) (lf 3490135) (lf 90671650296583557193433100)) (node (lf 170428463464486) (lf 139104396091621) (lf 94568469331996) (lf 170428463464486)))) (node (node (node (lf 4630585349) (lf 35738222026781) (lf 140203907735787) (lf 139649252048936)) (node (lf 13745439023113) (lf 5167947789) (lf 139105000063196) (lf 13745439023113)) (node (lf 12013854883) (lf 14698569883) (lf 3375405) (lf 12013854883)) (node (lf 16040452267) (lf 1876164) (lf 3211631) (lf 16040452267))) (node (node (lf 9887797112474236461060) (lf 4228341807) (lf 1007667) (lf 1736788)) (node (lf 85837127663781805736230924) (lf 5839167571) (lf 3260675) (lf 85837127663781805736230924)) (node (lf 1384489) (lf 139103053766869) (lf 3350935) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 7449976939) (lf 3449251) (lf 91882494582086001678942224))) (node (node (lf 5436088337) (lf 35738356162593) (lf 17114783959) (lf 125359358771296)) (node (lf 12819112095) (lf 1531274456545656852) (lf 3260687) (lf 12819112095)) (node (lf 58827831877675) (lf 69825364418591) (lf 3293515) (lf 58827831877675)) (node (lf 1532083) (lf 68727060930637) (lf 3539327) (lf 1532083))) (node (node (lf 46730922074117) (lf 21878194247) (lf 17114833147) (lf 46730922074117)) (node (lf 87046200935750735069642768) (lf 9076770979996205891734) (lf 3277083) (lf 87046200935750735069642768)) (node (lf 90673421238057828838834188) (lf 6913040483) (lf 3277151) (lf 90673421238057828838834188)) (node (lf 12953526441) (lf 132507057627309) (lf 117658213859356) (lf 12953526441)))) (node (node (node (lf 4630814725) (lf 68723839311917) (lf 1144046262788374702) (lf 123156845821996)) (node (lf 1261025489527685128) (lf 15906480325) (lf 1720444884832075870) (lf 1261025489527685128)) (node (lf 24741763391493) (lf 68725987057755) (lf 3178801) (lf 24741763391493)) (node (lf 1450033) (lf 13208364209916567371814) (lf 3342703) (lf 1450033))) (node (node (lf 253969) (lf 69823216705567) (lf 1666398938913718322) (lf 1884262)) (node (lf 990879889489084564) (lf 14698586323) (lf 3482023) (lf 990879889489084564)) (node (lf 26940786647049) (lf 139103322218701) (lf 3473729) (lf 26940786647049)) (node (lf 97318390276241) (lf 7449960491) (lf 3391869) (lf 97318390276241))) (node (node (lf 11879587985) (lf 1441187619047604256) (lf 16510550200) (lf 131956697071716)) (node (lf 14966841503) (lf 990910679573217476) (lf 3358995) (lf 14966841503)) (node (lf 10994736881380318601250) (lf 12913288357382577635358) (lf 3342673) (lf 10994736881380318601250)) (node (lf 12550824083) (lf 59930162339885) (lf 1245208) (lf 12550824083))) (node (node (lf 14295408787) (lf 15436792007) (lf 17114816731) (lf 14295408787)) (node (lf 123708011454609) (lf 14564384921) (lf 3244321) (lf 123708011454609)) (node (lf 129753983303820) (lf 7181459491) (lf 3408225) (lf 129753983303820)) (node (lf 1515673) (lf 139104127393965) (lf 131951865233436) (lf 1515673)))) (node (node (node (lf 22541666230281) (lf 4362592315) (lf 13577312605488510992432) (lf 138550008840236)) (node (lf 10404368998033204142098) (lf 53331750395921) (lf 1148555360443678942) (lf 10404368998033204142098)) (node (lf 2751782947) (lf 68725987057749) (lf 3424567) (lf 2751782947)) (node (lf 35737416605737) (lf 135255904018598) (lf 3482023) (lf 35737416605737))) (node (node (lf 1433759) (lf 106115691405471) (lf 2056403) (lf 138552693194836)) (node (lf 4228128799) (lf 981902380739747986) (lf 3178761) (lf 4228128799)) (node (lf 10920940892388331929608) (lf 139103053717661) (lf 3178821) (lf 10920940892388331929608)) (node (lf 7084346957107568115856) (lf 15906726059) (lf 3506557) (lf 7084346957107568115856))) (node (node (lf 82814444134824463330082835) (lf 106115221553312) (lf 8523849851) (lf 138554572243056)) (node (lf 53330676293663) (lf 1540282755446358086) (lf 3277079) (lf 53330676293663)) (node (lf 1053937981860438178) (lf 1843297) (lf 3490133) (lf 1053937981860438178)) (node (lf 1507476) (lf 132507057873069) (lf 131951596797976) (lf 1507476))) (node (node (lf 1237015) (lf 15705260236) (lf 2072701) (lf 1237015)) (node (lf 1335331) (lf 1008925627905638552) (lf 3309863) (lf 1335331)) (node (lf 7449468971) (lf 59930430971973) (lf 3539297) (lf 7449468971)) (node (lf 94905178124558541550665754) (lf 69826572574827) (lf 105564391079976) (lf 94905178124558541550665754))))) (node (node (node (node (lf 1327250) (lf 1126004372998013082) (lf 69826438324271) (lf 126455112319016)) (node (lf 86871620378770) (lf 5436448781) (lf 139105000063196) (lf 86871620378770)) (node (lf 6644129827) (lf 14967087323) (lf 3162411) (lf 6644129827)) (node (lf 12819243183) (lf 13134568224772871192612) (lf 3211625) (lf 12819243183))) (node (node (lf 24740152582149) (lf 8523358271) (lf 132507124760752) (lf 1572928)) (node (lf 981871590655615122) (lf 132506252353681) (lf 3195139) (lf 981871590655615122)) (node (lf 127004935774371) (lf 68725718556701) (lf 3391803) (lf 127004935774371)) (node (lf 35737416572945) (lf 62129454227497) (lf 3506547) (lf 35737416572945))) (node (node (lf 2214731785) (lf 1144019871287591070) (lf 2023655) (lf 131955757547606)) (node (lf 4228112407) (lf 1531274456545771540) (lf 3162383) (lf 4228112407)) (node (lf 101166882300040) (lf 69825498701911) (lf 3195211) (lf 101166882300040)) (node (lf 417811) (lf 68726792478765) (lf 3441023) (lf 417811))) (node (node (lf 15944596496403) (lf 125908377247941) (lf 8523833435) (lf 15944596496403)) (node (lf 53328528744465) (lf 9076798002144061571270) (lf 3522841) (lf 53328528744465)) (node (lf 90673421238059478307651620) (lf 1585320401323032608) (lf 3539287) (lf 90673421238059478307651620)) (node (lf 170428463464470) (lf 132507057823917) (lf 102265050841116) (lf 170428463464470)))) (node (node (node (lf 2483134469) (lf 68723839311931) (lf 140203907735783) (lf 102266124582956)) (node (lf 18143619768329) (lf 7315496973) (lf 16980476124) (lf 18143619768329)) (node (lf 97867944738979) (lf 9224371956933029675162) (lf 3391789) (lf 97867944738979)) (node (lf 12819226791) (lf 15839568068) (lf 3260783) (lf 12819226791))) (node (node (lf 9887797121270329483268) (lf 4228341791) (lf 811091) (lf 1753174)) (node (lf 88521223397525) (lf 6107603027) (lf 3285391) (lf 88521223397525)) (node (lf 26940786663461) (lf 139103053766813) (lf 3375425) (lf 26940786663461)) (node (lf 97318524526761) (lf 7315742819) (lf 3187075) (lf 97318524526761))) (node (node (lf 5436219409) (lf 11806208975238779502624) (lf 16577781975) (lf 126458870415456)) (node (lf 12819095707) (lf 117112149942421) (lf 3293455) (lf 12819095707)) (node (lf 58827831861283) (lf 12913153249393756520478) (lf 3342667) (lf 58827831861283)) (node (lf 1466531) (lf 68727060930605) (lf 85772107743256) (lf 1466531))) (node (node (lf 10182728842672787832836) (lf 21878325319) (lf 16980599019) (lf 10182728842672787832836)) (node (lf 123705863954589) (lf 9076798002144061472918) (lf 3326235) (lf 123705863954589)) (node (lf 90673421238059478307602444) (lf 7181475939) (lf 3318163) (lf 90673421238059478307602444)) (node (lf 12953526425) (lf 139104127590605) (lf 123155772080156) (lf 12953526425)))) (node (node (node (lf 78582687194285503361908741) (lf 68723839311901) (lf 1974385) (lf 125355869110316)) (node (lf 1261025489527668744) (lf 15906611405) (lf 1720444884832075838) (lf 1261025489527668744)) (node (lf 55528357437477) (lf 53332555816989) (lf 3309873) (lf 55528357437477)) (node (lf 35737416622125) (lf 13208337187768711561254) (lf 3375473) (lf 35737416622125))) (node (node (lf 148437157003280) (lf 8523341871) (lf 2056439) (lf 1966192)) (node (lf 990879889489084556) (lf 14295916691) (lf 3514795) (lf 990879889489084556)) (node (lf 57727649128457) (lf 123709890863261) (lf 3506497) (lf 57727649128457)) (node (lf 132503030833321) (lf 7181459499) (lf 3416479) (lf 132503030833321))) (node (node (lf 14027071633) (lf 1441187618913386528) (lf 16510550200) (lf 138553766936676)) (node (lf 1318945) (lf 990910679573217428) (lf 3490067) (lf 1318945)) (node (lf 102816082665643) (lf 140202833862871) (lf 3375445) (lf 102816082665643)) (node (lf 1507506) (lf 68726792233005) (lf 117657945423896) (lf 1507506))) (node (node (lf 10537345173) (lf 745549) (lf 17114816699) (lf 10537345173)) (node (lf 8265006124671624773784) (lf 15101272277) (lf 3359011) (lf 8265006124671624773784)) (node (lf 3288719399) (lf 1876069) (lf 3440993) (lf 3288719399)) (node (lf 12953526425) (lf 8855504637150434525356) (lf 138548935098396) (lf 12953526425)))) (node (node (node (lf 1188963496839159812) (lf 35738356244511) (lf 13577312605488510795824) (lf 139649520484396)) (node (lf 10404369013426501148690) (lf 62128917192721) (lf 1148555360443678910) (lf 10404369013426501148690)) (node (lf 3154452519) (lf 53332555767837) (lf 3473719) (lf 3154452519)) (node (lf 26941055115281) (lf 135255433986214) (lf 3539313) (lf 26941055115281))) (node (node (lf 11678236816) (lf 140200686117039) (lf 2056371) (lf 139652204838996)) (node (lf 6375612447) (lf 1744981) (lf 3211529) (lf 6375612447)) (node (lf 10920940892388331913224) (lf 139103053652125) (lf 3227973) (lf 10920940892388331913224)) (node (lf 8855301943827497287824) (lf 16040943787) (lf 3539325) (lf 8855301943827497287824))) (node (node (lf 10134659219) (lf 55531042086981) (lf 8389615723) (lf 139654083887216)) (node (lf 35736342732825) (lf 1540282755446358038) (lf 3375385) (lf 35736342732825)) (node (lf 1417261) (lf 53332690051153) (lf 3539285) (lf 1417261)) (node (lf 4228276247) (lf 139104127639781) (lf 138548666662936) (lf 4228276247))) (node (node (lf 1677910035) (lf 1679437) (lf 1711436586065690716) (lf 1677910035)) (node (lf 2617548835) (lf 6376104027) (lf 3408169) (lf 2617548835)) (node (lf 4228243495) (lf 59930162274341) (lf 3391845) (lf 4228243495)) (node (lf 94905178124557991190806554) (lf 62129856929839) (lf 1376296) (lf 94905178124557991190806554))))) (node (node (node (node (lf 872488965) (lf 1126002723126591642) (lf 69826438291503) (lf 131952670539816)) (node (lf 1253401) (lf 6241755205) (lf 16980590828) (lf 1253401)) (node (lf 87650737709102135901454371) (lf 16846135515) (lf 3195179) (lf 87650737709102135901454371)) (node (lf 11745452199) (lf 13134568226422339960868) (lf 3391851) (lf 11745452199))) (node (node (lf 24740957921293) (lf 69823350956079) (lf 1007715) (lf 131954281152576)) (node (lf 1286173) (lf 123159329734800) (lf 3227907) (lf 1286173)) (node (lf 95668787273890) (lf 139103322218715) (lf 3522875) (lf 95668787273890)) (node (lf 62126769446953) (lf 1621357445551800420) (lf 3539315) (lf 62126769446953))) (node (node (lf 3288473609) (lf 1581121) (lf 2023639) (lf 138552827412566)) (node (lf 6375596055) (lf 1531270608053633044) (lf 3211535) (lf 6375596055)) (node (lf 1400875) (lf 69825498701855) (lf 3244363) (lf 1400875)) (node (lf 3959840803) (lf 68727060930661) (lf 3473791) (lf 3959840803))) (node (node (lf 46730922074131) (lf 14228750533) (lf 8523833403) (lf 46730922074131)) (node (lf 53330676293657) (lf 8191327264458147414166) (lf 3195163) (lf 53330676293657)) (node (lf 90673421184014633310388236) (lf 1013431976714764448) (lf 3490139) (lf 90673421184014633310388236)) (node (lf 170427658059798) (lf 139104396091597) (lf 1277980) (lf 170427658059798)))) (node (node (node (lf 4630618117) (lf 68723570860061) (lf 140203907735727) (lf 1409068)) (node (lf 1261025489527685140) (lf 15906513101) (lf 2089087) (lf 1261025489527685140)) (node (lf 24741763391523) (lf 1810525) (lf 3457325) (lf 24741763391523)) (node (lf 16040452263) (lf 1892455) (lf 3285391) (lf 16040452263))) (node (node (lf 95118293082253) (lf 8523341883) (lf 811059) (lf 1835104)) (node (lf 121506572230805) (lf 5704933395) (lf 3326211) (lf 121506572230805)) (node (lf 22542605918217) (lf 139103322218709) (lf 3408193) (lf 22542605918217)) (node (lf 106114751783085) (lf 7315742763) (lf 3219847) (lf 106114751783085))) (node (node (lf 82209907429036952849055752) (lf 1441187619047702576) (lf 2015448) (lf 131956428636256)) (node (lf 12819095703) (lf 119311307415701) (lf 3326223) (lf 12819095703)) (node (lf 10994736874783114616866) (lf 12913288357932669026334) (lf 3178833) (lf 10994736874783114616866)) (node (lf 1466515) (lf 68726792429645) (lf 92369177608216) (lf 1466515))) (node (node (lf 10268876947) (lf 1753287) (lf 16980599003) (lf 10268876947)) (node (lf 123708011454623) (lf 14564384981) (lf 3391773) (lf 123708011454623)) (node (lf 96768634470540) (lf 6778806307) (lf 3342687) (lf 96768634470540)) (node (lf 1581241) (lf 139104127590573) (lf 125354795368476) (lf 1581241)))) (node (node (node (lf 1122313) (lf 11658900734477227884572) (lf 62129856716849) (lf 126455380754476)) (node (lf 1269787) (lf 1712209) (lf 1720444884831944766) (lf 1269787)) (node (lf 55528088969221) (lf 68725718605909) (lf 3359031) (lf 55528088969221)) (node (lf 35737416622121) (lf 13208364209366475784230) (lf 3408241) (lf 35737416622121))) (node (node (lf 1302673) (lf 8523341855) (lf 2023635) (lf 2064508)) (node (lf 990879889489035404) (lf 14698602707) (lf 3522821) (lf 990879889489035404)) (node (lf 10920688686960707141640) (lf 139103322218653) (lf 3522881) (lf 10920688686960707141640)) (node (lf 106114751766673) (lf 109412288176133265261609002) (lf 3441021) (lf 106114751766673))) (node (node (lf 1543675923) (lf 106115624272048) (lf 1769656) (lf 131956831289446)) (node (lf 18144022470681) (lf 972894631594852500) (lf 3195157) (lf 18144022470681)) (node (lf 102815948431523) (lf 1008928926708973726) (lf 3391829) (lf 102815948431523)) (node (lf 12349489300) (lf 110016382146554406048989228) (lf 125354526933016) (lf 12349489300))) (node (node (lf 14295441557) (lf 876635) (lf 16846250171) (lf 14295441557)) (node (lf 8265006124671624741008) (lf 14564368537) (lf 3424547) (lf 8265006124671624741008)) (node (lf 4228259887) (lf 59930430972003) (lf 3490145) (lf 4228259887)) (node (lf 1531963) (lf 1957999) (lf 139648446742556) (lf 1531963)))) (node (node (node (lf 1188972292932182020) (lf 69823350956091) (lf 13577312604388730732592) (lf 1523770)) (node (lf 102815008792731) (lf 1513262256791060496) (lf 1148555360443547838) (lf 102815008792731)) (node (lf 6912548903) (lf 68725987057741) (lf 3506487) (lf 6912548903)) (node (lf 62125695672361) (lf 62129454243941) (lf 3359091) (lf 62125695672361))) (node (node (lf 1187857) (lf 140200686117023) (lf 1728691) (lf 123159664394326)) (node (lf 2080595991) (lf 51132995624981) (lf 3227913) (lf 2080595991)) (node (lf 101166882300070) (lf 8265136760400524181660) (lf 3211591) (lf 101166882300070)) (node (lf 1466419) (lf 1941613) (lf 3359103) (lf 1466419))) (node (node (lf 10403094675) (lf 46734412128261) (lf 8389615707) (lf 139654889193596)) (node (lf 53328528777241) (lf 1540278906820018198) (lf 3408153) (lf 53328528777241)) (node (lf 33538393350181) (lf 53332555735073) (lf 3359063) (lf 33538393350181)) (node (lf 3422871575) (lf 130307900350637) (lf 139648178307096) (lf 3422871575))) (node (node (lf 2080579607) (lf 5436448837) (lf 1711436586065690684) (lf 2080579607)) (node (lf 6644080675) (lf 6376087579) (lf 3424553) (lf 6644080675)) (node (lf 7449468967) (lf 13134568226422340206660) (lf 3424613) (lf 7449468967)) (node (lf 855786745484361882) (lf 69826572574823) (lf 117659019165736) (lf 855786745484361882))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198616e843103c9 0x78a331c33d04f5 0x10be08f8393085e 0x3b607880ed0079) (w 0x6ac26285ad0a25 0x145c0f240f1806a 0x425884ae8a27 0x19961df8388895f)) (q (w 0x9e425385a90a8d 0x18c0ec46678002 0x19ae1f183888cd3 0x14bc336c5b50aad) (w 0xcac19c827a8cdf 0x14de25c85368673 0x4253c4a9094d 0x12942d784c68953))) (q (q (w 0x14c2338c001006a 0x170428b46738b56 0x78c33bc52d0ceb 0x19e60cd811f049a) (w 0xda233dc1f108a1 0xbdc22942a5854a 0x19fe2da85b28cfb 0x94424086818a5e)) (q (w 0x1a1634082508d07 0x156a341c0e70d05 0x39c12844b5896a 0x1a2622184508d0f) (w 0x11421f2c3e50711 0x1a36312868b83de 0x12c601a84b1099d 0x12ea267c07903b1)))) (q (q (q (w 0xd400f84c50b5a 0x1a462cf84328d1f 0x1202349c1f308a1 0x17042d84695864a) (w 0x167e21984810b3e 0x137a34bc4430cf5 0xac417246998b6a 0x1a762e0852c8d37)) (q (w 0x1582159c2b30881 0x146a2b0c5c50b56 0x1a7e2e2851b8b56 0x762350c0dd04a9) (w 0x11c4220407780ee 0x16042d585c48d47 0x1a9e2e085be8d4b 0x1152290c4b90a41))) (q (q (w 0x1602179c2f3088e 0x1a742df45818b56 0x75a34ec4950b7f 0x1652354c1cf00e6) (w 0x19fc2cb45958d4e 0x1ab61dc83988d57 0x15ca357c2b105d5 0x16ce1b185b30b6a)) (q (w 0x15da33ec1f30cf9 0x1ac629a85778af2 0x1a0412a46b386c6 0x1ade23584868d6b) (w 0xb5235cc33b0911 0x111422743318662 0x1af6221844e8d77 0x131c35fc5af0a89))))) (q (q (q (q (w 0x1372360c03504f2 0x183a28bc5170b82 0x7340ea46c38336 0x1b1e0e681d88d8b) (w 0x19e2364c6a70ae1 0x7c422b46798436 0x1a7634e824e8d97 0x15fa366c43d03a9)) (q (w 0x72c0ea457f8b56 0x141e2d785068d9f 0x75a368c3ef090d 0x1b560e786d380de) (w 0x139a286c5b50a19 0xfa424344e78b5e 0x15f62da857c8daf 0x166c28745978b2e))) (q (q (w 0x13c625c84f08a1f 0x32e0c280cb0079 0xf236cc5790b75 0x111c139423b8476) (w 0x10a42404273888a 0x116c1e8847e8db7 0x121623584848dbb 0x51236fc2f908ad)) (q (w 0x16d42774145836a 0x13be0ab8170836b 0x8f611e823f0079 0x11b411fc46f04f5) (w 0x1b8e0f881d48dc3 0x125a0d6c1ad0079 0x8e411d46e5868a 0xcec15882d48473)))) (q (q (q (w 0x1b9e0ab82068477 0x1ba61aa844b093d 0x90612082430079 0x1202375c54504f1) (w 0x8bc0f246ed8856 0x15662d585588ddf 0x10ac24b46f18b6e 0x1bd623381f88de7)) (q (w 0x94a37bc2ab05b9 0x3e2022c047008a 0x10ba07ac0f5006e 0x3e611283ff0746) (w 0x11fa37cc3e7047d 0x89412746fb88b6 0x17c18480a48dfb 0x157e2e0855e8dff))) (q (q (w 0x4e234ec42b0d39 0x11fa380c3a1023e 0x1c161c08703884e 0x1382383c11f03c5) (w 0x15e427147098ce6 0x9e425685488e17 0x1526104824e895b 0xb1a386c3ed0711)) (q (w 0x23a1c1c383085a 0x15f427e470f81ce 0x155e34c85568e23 0x9e234cc0dd04a1) (w 0x82c34c45478a8e 0x19ce33984fe8d33 0xd92389c67b0c15 0x16ac27f46b18d62)))))) (q (q (q (q (q (w 0x1c56339813c89ff 0x140238bc46b0c71 0x146c38344b38966 0x7bc0ea45018a62) (w 0x131e26380348e33 0x138225cc4b909c9 0x1b6427144e18b56 0x6dc0d7803c89c7)) (q (w 0x1c6e04081e489cb 0x11fc38ec6ab083d 0x1bc637882c48e3f 0x1c8603f807d0ce1) (w 0x1c6a391c4290589 0x70412687258cee 0xc6c162424d8436 0x1ca62ba83648e4f))) (q (q (w 0xe8438087110701 0x72c0ec470186d6 0x1c6c33b82508e23 0x15362a682788e57) (w 0x1202396c1eb03b5 0x1cc6230872f8642 0x76a399c44508a9 0x1124220473583e2)) (q (w 0x112420683988e6f 0x12fe2d484be8893 0x229ec5a90a79 0x125a251c5ad0946) (w 0x16dc23e473988b6 0x1cf60ab810c8e77 0x56a39fc15702dd 0x1ec17443bd877a)))) (q (q (q (w 0xf441e686528e83 0x1d1621482c28e87 0x1b6424147478902 0xaac162455b8ab6) (w 0xc1c18482028db3 0x81421e81fe8613 0x8162c784ca83ff 0xbb2265c45b0901)) (q (w 0x144a173c2e7086e 0x4640a142ed8b82 0xd2c1a486c08a27 0x1bc637884808697) (w 0xc1e1838305093d 0x10242a285af0b15 0x129c274454584f2 0x802253c09b0002))) (q (q (w 0x55c10044e988ee 0x6e40d8803c8b17 0x6e62e086908363 0x148a065c0530195) (w 0x14e429345238b82 0x129625280008a4f 0x1a4613c86bf0ad1 0x2040f346bf869a)) (q (w 0x81610280348e93 0x1d2e155808105b9 0x12021b3c35506cd 0xdac1c9474d8e46) (w 0x1bfa3a8c3ff0e9f 0x62c1de46ff815e 0xef60e086ee8317 0x233cc2090cf1))))) (q (q (q (q (w 0x12dc00a40018956 0x12ae2648034802b 0xd225bc4c50069 0x13440274035899a) (w 0x131626a805a809f 0x41a02dc4d300b5 0x13d408344c989ee 0x41e27c8106899b)) (q (w 0xc0a13cc54b04f1 0x161c1db43038ace 0x13462d08432876f 0x10ca269c5a30865) (w 0x169421944d58b4e 0x16e2e0805a8867 0x160a266c5c10999 0x166c2cc44f58b36))) (q (q (w 0x13e2cd804e89ef 0x131227cc5790ac5 0x15e418144c58af2 0x14962da85248607) (w 0x13421dbc5b5076d 0x16ac26444d18b6a 0x134e2d584d28993 0x140a288c5390a21)) (q (w 0x14e400a45038a72 0x14162d68504802b 0x130a25bc5ad096d 0x16bc26b44c38b5e) (w 0x12962d784a489af 0x150229cc5af0dd5 0x163c2c645418b52 0x62c780008a97)))) (q (q (q (w 0x9e201ac56d0069 0x14ac27642798ada 0x14a6295852889db 0x81a295c1c10cf1) (w 0x27c0ff456383a2 0x181a2b3c239007a 0x159a2b6c603078e 0x120d7c1af036e)) (q (w 0x9c22b3c1d303a2 0xba617382e9089a 0x11360ab84e904f5 0x15e60e0811d03c5) (w 0x704390811b03c5 0x6400d861f0af2 0x19d4270808f012a 0x160e128852d0a62))) (q (q (w 0x160c2c3c21b0c3d 0x18322c1c06901ba 0x99a2c6c20b0422 0xa4e1c583890526) (w 0x16342f182090bc9 0x163e21a84888b1b 0x107a2ccc1ef0c4d 0x163c227459b833e)) (q (w 0x168e27087288b43 0x169628f84f905bd 0x129a2d3c11b0e41 0x7ec24b814905fe) (w 0x5260e084670dea 0x160e2c685830bcd 0x1a32115c22b0af1 0x1c5c24445798b1e))))))) (q (q (q (q (q (q (w 0x15e62bc86368b1f 0x169a2d4c34106c5 0x160c2bc45a7823a 0x160e2fe85d30c56) (w 0x11b423783f304f5 0x16b624485ab891a 0x7522d7c5a703c5 0x16d63628005039e)) (q (w 0x8bc0e085af0779 0x15260cd85488b5f 0x93c0fd85250a5d 0x11022e0c19b0412) (w 0x8c0b645e5839a 0x25c29780b50a1a 0x66c10485c1049e 0x39c0d382528c4f))) (q (q (w 0x19e62a486130c32 0x38c027829d0699 0x8142b484090036 0x8c27584e70a96) (w 0xbfc0a580b50136 0x8242e086f5012e 0x125c23380a70336 0x14cc29186a7092a)) (q (w 0xe6a011c5490a5a 0x1a9c24a804f87ee 0xf9c13d454b8a5a 0x1a342a586788d1b) (w 0x8c308861705e2 0x1f403f8119023a 0x1c6c38383bd03c6 0x19e2011c21b0382)))) (q (q (q (w 0x9ec1f3828f06d2 0x14b42e284970682 0x1c5c01186750a36 0x10d422c846d08de) (w 0x168410d8489091a 0x2fc08981488047 0x17041de862700b2 0x123422c8717077e)) (q (w 0x8240e080a70912 0x14b435385230cea 0x8c2e8821b0a92 0x1b02011c5830c3e) (w 0x1c40eb41138532 0x5263628005039e 0x12011c5ad0045 0x1b14002454b839a))) (q (q (w 0x10222d0c0710b07 0x5ec1d980350b22 0x1646233849503fa 0x1aea011c0230c6d) (w 0xf8413d45c185e2 0x76233cc3f30c4f 0x1bbe24486eb887a 0x5b2346c68d0c31)) (q (w 0x16a013c19d004e 0x110202dc2af00fa 0x39404a419d856e 0xd1c36047298036) (w 0x26c0fe47538686 0x1424275814f0eab 0x12320a7c035040a 0x1504136475787d2))))) (q (q (q (q (w 0x8c2bc47598956 0x15e61ff84948047 0x119c10f824f0b7e 0xc4418c854c8eb7) (w 0xe740c784128ebb 0x119c2bc44138732 0x1d8623386e48ebf 0x1d8e034831d0589)) (q (w 0xd8a2cbc5970835 0x3742f647658aee 0x1c4002476781ce 0x16862d085e68ed3) (w 0x1dae233821f0dc9 0x8a611382290955 0x122a3b6c21f0d31 0x106a3b7c46d07ba))) (q (q (w 0xdc0de45958b2a 0x8cc24b47718076 0xab418882c48467 0xef428b870e8ee7) (w 0x1dd60e781d88e1f 0x17f2363c6c7000a 0x100424a40238046 0x8ca118c4670462)) (q (w 0x125a119c467068e 0xb1205dc0bb017a 0x23a05ec2ad05fa 0xd323bbc0d9018e) (w 0x9423bcc4a50ad2 0x16423bdc0d9043a 0xa1c163477d8e0e 0x1dfe29c8287858a)))) (q (q (q (w 0xb2a3c0c3ef0ca5 0xd8a140c28104fe 0x5e424a47838622 0x1e1e10f85488f0b) (w 0x12a426383fd0a8d 0x2409d43fd894a 0x38412847898272 0x38c04a478b8416)) (q (w 0x4441c0478d8036 0x8dc11a84c68f1f 0x18641f18614846b 0xf8e1f48780846f) (w 0xda23c0c3ed04f5 0x8b40f242a38546 0x6408b813c845b 0x1e46133838c86d3))) (q (q (w 0x7923c9c0e30955 0xe422d3c1e30b4e 0x11bc3c0439187f2 0x1e3e1b7878e87f3) (w 0x46c3cac22f03c5 0xf2c23e4797838e 0x4140fe47998646 0x2fc0fd479b8372)) (q (w 0x6940718254817f 0x1e7e20284948f3b 0x16222a5c1cf0a95 0x1c1a13cc3d704f2) (w 0x45c1c143d78382 0xe0e2be866d04c2 0x16260cb8227049d 0x66c3d0c0e704a9)))))) (q (q (q (q (q (w 0x70403f822c8f47 0x1d561d98754845b 0x1e960bf81790271 0x8f22ebc3890bad) (w 0x6de12c825b036e 0xb0a12cc7690be1 0x11fa12dc5b70ab2 0xc6c34147a78cca)) (q (w 0x1d8434f871a8d07 0x2a23d4c22f0382 0x6e206bc09901ae 0x69c35047ab8762) (w 0x1eb603881d88d43 0xd9a3d7c4f90a3d 0x96c240436785e2 0x153212dc2ad062e))) (q (q (w 0x7ec1d7809b09da 0xebe0fd805903f2 0x1ec622382f1089d 0xe741cc818f024d) (w 0xd142494127888a 0xe662708574831f 0x16d20dbc1ef036d 0x1ad4241449383de)) (q (w 0x117422f854c8d6b 0x45438047b388fa 0x70c0e284a48e03 0xb426184c68f6b) (w 0xb605480ab0182 0x1d2a084c10902b5 0x80a0adc71b0f5e 0x162a0e9c1d30142)))) (q (q (q (w 0x61c08444c383a2 0x61e0f886ce8213 0x162e22382ef0d35 0x94234dc4f70a65) (w 0x9523d7c22301b6 0xd0417447158e2a 0x1ab41c4407b80f6 0xb54148826885d3)) (q (w 0xa46197848884d3 0x106a06fc0df011d 0x140437e46ad8d36 0x23a280c1a7044a) (w 0x1ede06e82c50aae 0x94a3a4c11f0e91 0x16b430647b981ce 0x18361e4841a8b5b))) (q (q (w 0x115a3ddc3bf090d 0x169a17bc2f703e6 0x16fc3dc47bd8862 0x1efe21683848b7f) (w 0x20438d843105b9 0x44e14e811285bb 0x94a3e0c4650d81 0x1f023e1c2270332)) (q (w 0x1a6c20e47c188c6 0x1304015441d84a6 0x118c24a469b896e 0x2123e2c4170226) (w 0xbac17280d100ba 0xbae109824e80bb 0x1f1e37d82250d09 0x24a3a8c39f0ea1))))) (q (q (q (q (w 0x1ce23e4c2510e12 0x16cc24047cb8d4e 0x1f361fd86c08b67 0x117423f47cf8802) (w 0x1c7424143c18782 0x168e2d180948e3b 0x14041ff81a70d39 0x3a43604501844a)) (q (w 0x93c12a87af0442 0xc7c22e85370d3b 0x1c7438f859d0626 0x19fc27e459d883e) (w 0x15e41ff85948e3b 0x1f4618b86c08e3f 0x1f4e033806b0949 0xdfe2e1857d06fd))) (q (q (w 0xcc22cac5950929 0xc141ac433180f2 0x1abc02e80d105aa 0xac417784470b16) (w 0x125c364836281a3 0xd6621882de85ab 0xd8a2c5c7b5098d 0x1b2607386af8636)) (q (w 0xae404280cf093d 0xd5417282e70876 0x33e0f78688810b 0xae608e811b0ce1) (w 0x1c9a172c1f10b69 0x19fc336831b0db6 0xd561cf871e85cf 0x11fa36dc56b06a5)))) (q (q (q (w 0x19ea38fc45d078a 0x14ec13147d5888a 0x10ac23f44a38946 0x11741e1847e8faf) (w 0x1f6e391847c8fb3 0x1b4e0e781ed0da5 0x676239844b0339 0x6260c4818d0219)) (q (w 0xba622282e90825 0x1cba209c1cb0405 0xc842d9472f88b6 0x4fc02881408b67) (w 0xdac1cf838080a3 0x131c1a38496827f 0x1cc0024235846a 0x1f7618784888703))) (q (q (w 0x17ba3efc4710825 0xb12038c00500e2 0x156e03483250ab6 0xd52367c6cf0c3d) (w 0x12521aac45b078e 0x1bea113c227080e 0x9a416b4407879a 0x19b433f874684d3)) (q (w 0xb8e171849a85af 0x64420883b9090d 0x646235849f0936 0x104616f84f90865) (w 0x10941478055054d 0x840a040558842 0x50603c87348043 0x16ca010c0510041)))))))) (q (q (q (q (q (q (q (w 0x17143af4051842a 0xd140ad428f8b02 0x10861f0848c854f 0x94a212c1f10291) (w 0x110c31c44338a62 0x37e04080de8b03 0x1eda2d9c3e1090d 0x148426a4747864a)) (q (w 0x642c547b78e36 0x155c3b1458b8036 0x153413583908aaf 0xab415784af0a86) (w 0x2cc05080048723 0x2ce1f182368143 0x1a3211bc3dd0f01 0x73c3d643e38cf2))) (q (q (w 0x16e0e2805a839f 0x1cc212dc45f04b5 0x744226420f841e 0x1a360958022889b) (w 0x12dc2a783ff0541 0x12ac2a0826d04fe 0x3141b183610096 0x15dc37281810dee)) (q (w 0x16dc2ac82c30b76 0x157c155834505b6 0x12042d886a7031e 0x16a025c31b08b6) (w 0x9cc227405b80ce 0x63e03487468303 0xb1a139c581089d 0x9a2163c55d0cd2)))) (q (q (q (w 0x7a202ec2b100ba 0x1cf2134c0930a2e 0x1bcc38342db83a2 0x1cc6031871086c3) (w 0xc7e1e7831f0905 0x1a1c39ec7cb0a59 0x1e060e584ce8e8f 0x158a274c3bb09d1)) (q (w 0x19fc3ed456388ee 0x6c04947ad8cda 0xf6424640e581ca 0x163e19b858e8f97) (w 0xe0a2cbc3ff0b2d 0x159c373438380d6 0x12222b3c0a308f2 0x11ac373c487052a))) (q (q (w 0x1f861e383868fb7 0x1f8e31a83a50c61 0x9123f2c3f104f5 0x9042b180cd0312) (w 0xc4017827b0472 0xbe0ab856703a2 0x8e60b983df0fc9 0x181c30583550c09)) (q (w 0x6cc0d643558c06 0x49416d41ad8e7e 0xc4017844c824b 0x2041a6402f8ace) (w 0xb6e0e884ce8367 0xbc1a6c1af02dd 0x154414f43df82ae 0x55c0178172853f))))) (q (q (q (q (w 0x1f9614a80b48c07 0x159c30186790c6d 0xbc11c86308fcf 0x94a3f4c56702ae) (w 0x31e05c80c70e7a 0x1ed43d9871d0f11 0x1f3c26384b1062e 0x69c2ca8401018e)) (q (w 0xe940f181e90c72 0x72063c62b078e 0x2e407584f3097e 0xabc262408d811a) (w 0x177c06c83fd038a 0x18c31e8075062e 0x2ec17e87ce8173 0xd7c04680b9092e))) (q (q (w 0x1e2420f841b04a6 0x14b42e2847d0276 0x146c33f84b309ee 0x146428e851f0cea) (w 0x69c1d280a7018e 0x43405b8119078e 0x5bc01f80fb00a6 0x116413e8295012e)) (q (w 0x914261844d03fe 0xf7c0e88039006e 0xbc16d87e70fd2 0x6f201bc56702ae) (w 0xdc0b7810d0306 0x494017815703a2 0x9843f0403787be 0x1c9a01cc3a5022e)))) (q (q (q (w 0x174c31787b90cde 0x1d41b381a70c56 0xaa415d80630dfe 0xb6c00187370e22) (w 0x5bc02982070486 0x90401785670fce 0x7440ab84750402 0x113410c8037806e)) (q (w 0x2362b3827b07b6 0x29e08681890251 0x6b422681d1011a 0xbc0ab8563013e) (w 0x29a046c56704f6 0x76a053c15703a2 0x2342fe407580ea 0x55c2b1809f035a))) (q (q (w 0x18d42b3827b005e 0x18942b3827b07b6 0xbc0ab816f035e 0x2360ab802f02e6) (w 0x5bc08681830251 0x4ac0ab802f03a2 0x64c0d88354816f 0x17ec305822502de)) (q (w 0x7fc23a809f035a 0x55c01782390986 0x2de05b87e70ace 0x27c3f240a7814e) (w 0x32c05381ad02e6 0x55c01780b70e7e 0x55c017834d011a 0x29e2cb813e805f)))))) (q (q (q (q (q (w 0x130c05bc4750c71 0xfac01b8219044a 0x18d4046802f0c06 0x1894046860307d6) (w 0xbc09285fd07be 0xbac34086dc806f 0xbc4137408d8426 0x2ee19b84888173)) (q (w 0x9ea063c1eb0d89 0x39c3e340cb865a 0x1bf434086fa81d7 0x38419086b4821b) (w 0x4a606e824c824b 0x14e40ca81a1098d 0x4fe0d086c08277 0x11440b9c4390e31))) (q (q (w 0x21622580848307 0x7a20c4c1c10f29 0x86c3c54195823e 0x6be1128746835b) (w 0xb720d8c36f0999 0x1ee429686750abe 0x76e1df8166837b 0x93a0f5c05f0e21)) (q (w 0x3f40f34239834e 0x90e1e5848281fb 0x26a126c00b0d1d 0xfdc35642db89d6) (w 0xd36196862685fb 0x18ca1aac46b0d71 0x1e821afc5fd0742 0x1b5c307436f8346)))) (q (q (q (w 0x99413d43db8c6e 0xade15b830c84cb 0xe2a186c32b04f5 0x51c0b7432b84ca) (w 0x189c309416f83fa 0x17841a685f887bf 0x8840cc824e869b 0x8ee03c823a87d7)) (q (w 0x1e9205fc0bf075d 0xebe2a285890ce6 0xd14070845b00a1 0xd8e06d836280a3) (w 0x12ac114819704a5 0x32e1ec80ca8453 0x11bc1fec6630919 0xfa636b83e908da))) (q (q (w 0xe4e21384910725 0x125411384030ea5 0x11361a18782844f 0xaea248c3390bd1) (w 0x69c3ad42bb8616 0x12ce37b862a8617 0xd8633a86a706c1 0x1b9c065c0cb090d)) (q (w 0x66c17544c58912 0x1d60f9807489e7 0x19522b1c7450929 0x1a14265456787ca) (w 0x75c03785828b2f 0x1be30f81f30396 0xd922cbc2150b2d 0x1d040f245e98092))))) (q (q (q (q (w 0x187a21fc1bf087e 0x10e421f46038e22 0x10fe340872e8873 0xd43e285150355) (w 0x47c3a741ab809a 0x11560f984548a2b 0x171c29084f501f1 0x8941ff84990b96)) (q (w 0x194c36b861481f3 0xe8c1c985788cab 0x171428e84f5023e 0x1a7c24b43938a36) (w 0x1152331c4670312 0x1a94217466f888a 0xffc1d185790726 0x10bc2158706885f))) (q (q (w 0x33405243938726 0x85421f8250814b 0xaac1578082885f 0x125c23287ce887f) (w 0x1f0424a44998932 0x1e1c31046738f9e 0x384217468589e6 0x164c14d84b0885f)) (q (w 0x44e08984090a8a 0x1a96070821504a1 0x81a0e8c1d10d45 0x125a052c201014a) (w 0x1ee23383bd00f6 0x3e6112839301f1 0xe4e0d383c70219 0x1a8e070821104a1)))) (q (q (q (w 0x1b40bf80110ac5 0x136426d84d7040a 0x81202bc0570106 0x10fc24a84db02fe) (w 0x15e02b82c50852 0x1b636286d50009 0x3a4129804d06c9 0xd940bc81aa8107)) (q (w 0xd1c1b142c584a6 0x78c02b81e486c7 0x15643df82c280af 0x4416141e38afe) (w 0x131c21887b50e4e 0x1bf4041817900ae 0x12542de85370cea 0x89422d85b10d4e))) (q (q (w 0x15dc1b185b70ab2 0x4618d84cb0b76 0x9b202bc3d10f8d 0x7cc03642c38a7e) (w 0x1ebc09d869c80db 0x10c61a387ce8277 0x12640cc835d0839 0xd921aec7cf0ce6)) (q (w 0xcfa20ec3190532 0xc2624486e70612 0x151a21fc0190129 0xc942cb4405880a) (w 0x4fe38f813e8933 0x10c624a8431092d 0x52265c4710911 0x1b42e940158032))))))) (q (q (q (q (q (q (w 0x13661f2860e89af 0x14e425b84630f3d 0x136e15085510a9e 0x78e13f828303c5) (w 0x119410b85290a99 0x125410bc46708c6 0x3c2141c363058a 0x136a10bc2170f0a)) (q (w 0x11c42d642c58862 0x51c0ed44658912 0x11c40e582010916 0x136e003869a83b7) (w 0x7a2294c7b50b4d 0x22e08e81370116 0x14fe2fc86d70c0d 0xa0416245518a52))) (q (q (w 0x72c33482c58e46 0xe122b1c365089a 0x125426a83ab0582 0x151c1d3846306da) (w 0x77c3e984a90b0a 0x4f409b811f0236 0x14fc09bc06700d6 0x24c03181d703e2)) (q (w 0xa7414d8049012a 0x11341b183650ac6 0x15f427084ff0aee 0x14d429b86a70cda) (w 0x94c296852f0a62 0x1260e5847101ce 0xb542b8842b05d9 0x39c1a3836300fe)))) (q (q (q (w 0x1a9c33682c483bf 0xd94226852d0a5e 0x12fc294801e8583 0x12540bc84ab098e) (w 0x154c15042ed8016 0x19d4294436d8962 0xa142aa855d002a 0x131c1b6828104fe)) (q (w 0xb2a00ac197034e 0x12e43368095049a 0x6640d585cb0b86 0x542fc86d70c0e) (w 0x56073844d06ca 0x254165872305d9 0x19d435384b90cda 0x542b8857b0ae6))) (q (q (w 0x72c23886e301ce 0x1c8a00ac0490e62 0xb542b981ab8cda 0x252126c34706c6) (w 0x11c2d142818732 0x1cc41268015009a 0x10c200ac0e70092 0x119c16a8343083a)) (q (w 0x5fc2a884c68093 0xff42f0404d8312 0x11bc23683e30b5e 0x1ac0248735009a) (w 0x1254160806300d2 0x14d433a86a70aee 0x119c16a83470a5a 0x170c0a683b68093))))) (q (q (q (q (w 0x19c4141854d06e6 0x107420b84190962 0xd1c1a18199034e 0xd94129846705aa) (w 0x19ac0b88618809b 0xe541d086550166 0x7f41b8814704d6 0x149427a85c50b22)) (q (w 0x12a428c851d0a36 0xd1c23385510572 0x26c2a081c1068a 0x8a410284c709d6) (w 0x1db41a38343032e 0x14fc07382530326 0x89c13e827a8167 0x146c29285c50b22))) (q (q (w 0xd1c23385af0a32 0x1bac059414d8382 0x119c16a847b009a 0x187c024876d0d0e) (w 0x39c031806700d6 0x62408081fc82e3 0x13ac338809b0382 0x1a9c24a8179040a)) (q (w 0x5c42b886750a46 0x18c03580670e6a 0x119c16a83470686 0x39c024876d04a6) (w 0x2c16541718c3e 0x12e4336804d012a 0x1c3c2e585c300fa 0xd0c0d3841d0506)))) (q (q (q (w 0x94c343846705aa 0x1df2026c76d01ce 0x137433a85230d4e 0x2cc0ccc019012a) (w 0x704387807d0136 0x814275876d0686 0xd1c0738253032e 0x119c0a682d483fb)) (q (w 0x1f404d819901ce 0x11bc23681c10e1e 0x65c10284eb03fa 0x119c16a83470686) (w 0x39c024876d04a6 0x125434f8188829b 0x534078817902ea 0xb541a3847b009a))) (q (q (w 0x187c024825308ce 0x136073801502e2 0x53639a81f10b41 0x39c024876d009a) (w 0x7a026c0150c3e 0x3c200fc00b034e 0x12ac25f801f0b5e 0x25416581790016)) (q (w 0x1a9c25c866d092a 0x15c42bd85730cea 0xb541a38171009a 0x39c024825308ce) (w 0x94a005c0150c3e 0x7e0d4829d0d62 0x17842fc83e90c0d 0x13614d81368093)))))) (q (q (q (q (q (w 0x13fc2bb809306ca 0x14dc353857d09c2 0x14b429785310a6a 0x12400d81a504a6) (w 0x7c03180690e6a 0x17a404a413781ce 0x14c429a84e10aee 0x114140808282e3)) (q (w 0xd0c005813702e2 0x5430f846705aa 0xc3c377400b81ce 0x135c0058063002b) (w 0x17e401b8768808b 0x73c00241378bc2 0x66630c8179806e 0x17f20e7c30f08c9))) (q (q (w 0x7f60738253034e 0x1a9c11982310ce5 0x7f639a81fd0a5a 0x13ac293809b02dd) (w 0x1f421882050b96 0x2c40e0870f00fe 0x7dc01185e10bf2 0x5c28940b188ce)) (q (w 0x12e429080950312 0x2c40f884310b96 0x94c3e18193034e 0x2c623380e708f6) (w 0x8cc24a82310f99 0x7f4058852d0d4e 0x5400540b188ce 0x15430c401589ae)))) (q (q (q (w 0x191202ac49507ee 0x122c36b8679056e 0x125c1a080550b56 0x254098818880ab) (w 0x1542e584b90a42 0x39c12981930f52 0x6ea098c04908ce 0x3dc01d87710eae)) (q (w 0x1a9c3b0805500a6 0x3d405681310a5a 0x7dc23d806d0046 0x5d4078402388ce) (w 0x85c2e585210312 0xee073868704a6 0x89c10282db0b21 0x62424a849702fe))) (q (q (w 0x14b433a85230d4e 0x1c3c03f807d0076 0x54011812b0382 0x1140e784670162) (w 0xc6418e830f08f6 0x1b426b800b0622 0x1ca40a685fc802b 0x71c04d879a8047)) (q (w 0x1d742a384a909da 0xc740358067057e 0xee29183110632 0x138424a83fb0046) (w 0x94c29685310d4e 0xcc18e80e70352 0x1384219402388ce 0xce0738729034a))))) (q (q (q (q (w 0x1240f886cd0fb9 0x8c37780630066 0xc3c18e8015039e 0x2e11284d70016) (w 0x1a9c33a808b0ce5 0x13fc00f83630bfa 0x107422685310a5a 0x39c12985350aee)) (q (w 0x181c26285e0802b 0x14a421582348047 0xefc1ae40458b4e 0x11c4160830f0916) (w 0x1074226852d0d4e 0x23c03f85350aee 0x126073853109c2 0x15dc073824d0581))) (q (q (w 0x18c02440538a6a 0x17f40f881428093 0x334122818d030a 0xefc0b38147040e) (w 0x10418781db0916 0x5c024801f0066 0x14c428684e1012a 0x39c0d182530a5e)) (q (w 0x1c4403181cb08e2 0x94c3ee80528093 0xcc07384710336 0x18c02486e30046) (w 0x8e23881cb0e22 0x8cc0358067094d 0x7ec29a8577089a 0x62408084670d4e)))) (q (q (q (w 0x148c0e086f50cea 0x39c10482510a5a 0x8143ae81708093 0x1f404d84eb09da) (w 0x7ec0bf814b0092 0x7041de81890dea 0x125411985230cea 0x1134233852d0d4e)) (q (w 0x82412885350aee 0x8e011861f01ce 0x1a8c024c17100a5 0x39c0118069063a) (w 0x2e26b800b044a 0x87c07380490d31 0x18ba011c31d00d2 0x84c341400b8016))) (q (q (w 0x78c39d404988b6 0x116c1b282a1079e 0x15625885530636 0x1c4204dc13703b1) (w 0x5e430f40b18ed2 0x84c10685d1019b 0x173416c801101e3 0x3c40254011885e)) (q (w 0x10bc2e680110baa 0x2c008c06d0bba 0xcc162404b844a 0x14bc336852d0d4e) (w 0x6c02680e481e3 0x3c4035808b008a 0x1a9c2be84e109fe 0x14bc29885370cea))))))))) (q (q (q (q (q (q (q (q (w 0xd9422682530a5a 0x1012026c1df01ce 0x7140e184950952 0x19d42d380450856) (w 0x1ac21f408b8d4e 0x6940cb804481cb 0x137c07285ae808b 0x138407240f78a32)) (q (w 0x22e29685310116 0x4ae116869f0465 0x12e43dc80e50089 0x15ec33a86a70a6e) (w 0x1bca0a1c0e70ae2 0xd14153874b0ac2 0x2e00586368297 0x7620a6c2930c29))) (q (q (w 0xf942f7803700e2 0x1540e582bd029a 0x10bc02681a5032e 0x187c16a83470092) (w 0x39c22d8683041a 0x17ca02ac4150636 0x3c20a6c1a70332 0x5343dc804d002a)) (q (w 0xd0c1a38049085e 0x1a0c106861f05aa 0xc6c073836508b6 0x26c0a181f100aa) (w 0x72c024842f03e2 0x116c341820d0c3e 0x83430f81cb03aa 0xaf4025845b0d06)))) (q (q (q (w 0x2c112848f048e 0x2e2478247057a 0xcc09980530f71 0x11ec1128010802b) (w 0xdf413f82788023 0x125416583650756 0x19b43d68575034e 0x137c27087b90d4e)) (q (w 0xcc04a805309ba 0x7640318137002a 0x8341a1861f0396 0x10bc341804905aa) (w 0xc6c22d81f1044a 0x2c2da801101ce 0x126223867a8023 0x19b402280130595))) (q (q (w 0x137426f86750d4e 0x5402980950f72 0x186a00ac03301ce 0x5e434387b902be) (w 0xc7418c85f50116 0x7640318033002a 0x50c226800b0396 0x4426b822501ce)) (q (w 0x25428b8188808b 0x22c3dc8133025a 0x113401980150632 0x159a019c0e70286) (w 0x186c254865b0222 0x1a140418229034e 0x1962025c0e70f72 0x1c1c24a8119009e))))) (q (q (q (q (w 0x14b433a86a70312 0x70423384470096 0x1342025c61f0256 0x131c07b87d301fe) (w 0x7042338197034a 0x6e41d88494809b 0x1ee429686a70076 0x1ac02582bf009a)) (q (w 0x704095803300ce 0x191c022861f08ce 0x4400581430296 0xce26b80e7044a) (w 0x76403187dd0029 0x89400581cb08e2 0x4c2022c03309ae 0x12e3dc8549034e))) (q (q (w 0x13840c4812f0129 0x12c29685310cea 0xc3c34680f5015a 0x1b415e8063002a) (w 0x894008800b048e 0x8c01980e703e2 0x135c2da80450c3e 0x1c2c07280b28023)) (q (w 0x198c134851f00fa 0x4b40d281a70312 0x10f43dc85490266 0x187c005801103b2) (w 0x8940f88033008a 0x5626b80e70b6a 0x408984eb0ea9 0xafc3d5803a8003)))) (q (q (q (w 0x4bc04a800106ca 0x394226807d0236 0x8ac0c48707092a 0x1a9c2708577077a) (w 0x14c429a86750a46 0x6fc09580150a5a 0x119c011801103b2 0x89400580450c3e)) (q (w 0x7c42fe84d701ce 0xbfc0a740018b6a 0x12543ce80590766 0x8b437a81fb0e72) (w 0x1a9c29b83bd0456 0x16c42de86750a46 0x2e0e0820d08b6 0x1e5a008c0bf0779))) (q (q (w 0x2e2d8800b0cea 0x18ba008c1c10021 0x199408640018002 0x8e07184c6802b) (w 0x272019c1190311 0x29a01dc301055e 0x1202022c1150792 0xc8c29c404b862e)) (q (w 0x13e10a8694809b 0xd2a029c213080d 0xd242a64055879e 0x13a02cc4af0806) (w 0x85435080678d02 0x1161d1804480db 0x23a041c0dd0931 0x3e432c408b89c6)))))) (q (q (q (q (q (w 0x1c4204dc6090cb6 0x17c404ec02f04b2 0x46008861e814f 0x185c2408317014e) (w 0xf3433a85230cfe 0x434296852f0796 0x8940d3845b0dfa 0x185c04e861e814f)) (q (w 0x17c40538213041a 0x7cc07c85d900da 0x1afa053c5b508b6 0x1fc2018323062e) (w 0x65424a84810102 0x19d435383610cfe 0x2ce22d852d0a5e 0x19d40ca80890de1))) (q (q (w 0xc5c15684810b62 0xd840d981948113 0x20413540bf8cea 0x148427a8195072e) (w 0xeb424a85cb0b8e 0x120419186c10756 0x22405f85b10df6 0x36425885430ade)) (q (w 0x2cc2c482510f3a 0x89422d800106b6 0xbc0584089823e 0x84c10686190c3e) (w 0x89404185f30112 0x29c32b81f30bb6 0x3643e8402f8b6a 0x94424083c10352)))) (q (q (q (w 0x1e6411286fd07d6 0x4dc38840a788b6 0x2ce106861f0163 0x14dc33f8053014e) (w 0x15e404185cb0b86 0x116c0f985cf044a 0x16d401786050c0e 0xbe4337402f8136)) (q (w 0x1d603a85ee8137 0x1bec1df83c70bad 0x69c127852f0cfe 0x174406685cc814f) (w 0x29c109820d042a 0xf1c1c48074814f 0x19fc02786fb077e 0x69c22d824f0a5e))) (q (q (w 0x1d4106806e80eb 0x2037c225014e 0x1bc2e780758136 0x2e4174406f805e) (w 0xdc03887108137 0x185400885ef014f 0xefc1e383170712 0x14c3cc86fb0902)) (q (w 0x14bc33a85230cfe 0x1b40d3824f0a5a 0x14a4263401188b6 0x94c1b480d901c6) (w 0x16f433a85370a06 0x7140f240538b62 0xe43c784a900fa 0x14b429786750afa))))) (q (q (q (q (w 0x38c2584039874a 0x153401c825301b2 0x1e6423e83170a8e 0x10041d281a700a6) (w 0x69c1d2859507f6 0x29c30a403988b6 0xf1c01c40538bde 0xe622d806d00a6)) (q (w 0xe241c583f104cd 0x187c01c82bd0c1e 0x8940088213041a 0x404091401180de) (w 0x187c0c481c103f2 0x36401a84fb0162 0x94420081a30352 0x1a9c29b8495049e))) (q (q (w 0x16c42de86750a46 0x20c22d856d08fe 0xe6c019861e8073 0x1a9c24a83f70162) (w 0x4342d881a30cea 0x199422d844508fe 0x894041838f0072 0xcc10980b28067)) (q (w 0x1bc00882250106 0xbfc2a24011805e 0x8ac0fd84950e72 0x116c33a85230d4e) (w 0x1d42ed40338382 0x10241d883848073 0x12542c98261022e 0x15fc25884c70a52)))) (q (q (q (w 0x38c0cb86750d4e 0x4342d885b701b2 0x89422d847f0f8e 0x1e743bd86c080a7) (w 0x120429683170b12 0x5e430f800b0066 0x1d0c1e783c30c32 0x17cc22d865300a6)) (q (w 0x332036c2250106 0x4340cd86190016 0x17cc112845b08fe 0x894041806d0cca) (w 0x5e42f9400b871e 0x83410a86190c3e 0x181c01c800b0426 0x2e31b802f0022))) (q (q (w 0x174a008c0d90f25 0x174a017c0010dbe 0xbe017803983e6 0x13a036c037024d) (w 0x1be06e80690116 0x185a03ac0890c65 0x162044c5f1013a 0x71428a84b304ba)) (q (w 0x13d427c82c70386 0x147c290838309a2 0xaac0f485190a3a 0xdac316811f0102) (w 0x83430f81cb0112 0xaf41af80750426 0x1ec4318808308b6 0x1660178001044a))))))) (q (q (q (q (q (q (w 0x16403a821309b1 0x151202cc02f0016 0xf540f4834902fe 0x20433084950e3e) (w 0x157c353867f021a 0x14b429786410cea 0x116c0cd84f3011a 0x20e04185e680eb)) (q (w 0x3643ac858b0821 0x6c04082510b12 0x131c3da84108117 0x9442c480d90eb2) (w 0xeba046c0810f3a 0x1a9c3a584950692 0xdf4046852d0abe 0xaac22d826106f2))) (q (q (w 0x23602983c3079e 0x15041de826d0b49 0x96c03685470c3e 0x2041e783c3011a) (w 0x18b430780530556 0x894041807504de 0x1d61c782bd0526 0x12bc045806b0121)) (q (w 0x70c0e285370972 0x9b416f84110aca 0x96c2a3854d0a82 0xf3c1e1837706f6) (w 0x18b402982ab0102 0x116c112863100ea 0x14e15e8293071e 0x187c2f3806d0c1d)))) (q (q (q (w 0x14c109820d042a 0x420a87b104de 0x17f4005802f00b2 0xcdc265400b8c6e) (w 0x166193827a80a7 0x121c24486e707ba 0x1d61f0805880db 0x162041c09b0d75)) (q (w 0x121c24486e707b2 0x1eec380405988e2 0xfcc246408b8336 0x1d4243408d8666) (w 0x14a414f40758912 0x107c0558043050a 0xc3c1df80dd00d2 0x14c24484870bce))) (q (q (w 0x10e0d3835b08e2 0x46c03e82ff0ef1 0xef424b871b03f6 0x119c0e0822d0312) (w 0x13dc1b480430c3e 0x148c35381b509fe 0x14bc29885330cea 0xd6c11286fd0a5a)) (q (w 0x1f8c01780010016 0x10e31a81a70c62 0x84403ec6270c1d 0x121c37385e7064e) (w 0x14e23880530912 0x2ec0468421047d 0x8242f3860f066e 0x10c029861f0416))))) (q (q (q (q (w 0x18ca021c0010016 0x14ac094862d0b82 0x9ea029c0dd0336 0x183c236846f011a) (w 0x187a04dc47b07b6 0x14e04d805900a6 0x2ec24687cb0df1 0x14e02985e7066e)) (q (w 0x187c02982090135 0x4005804300b2 0x2343c8402f805e 0x11c4036404387de) (w 0x1dbc1fc848c80a7 0x14c2c683370176 0x140431a40438086 0x10c33580830c66))) (q (q (w 0x2c017848f057a 0x1252000c5fd0002 0x1bec2d886a7044a 0x2e1ff83c708b6) (w 0x2011c0d90045 0x1f7436c400185ca 0x82017c4df0cda 0x834185402183e2)) (q (w 0x15e41b5837e8087 0x1ddc05e86c080a7 0x374034808e80b3 0x20e05c818080db) (w 0x1222046c1cd099d 0x82c094409b88d6 0x29e14a834c813b 0x136a050c0370141)))) (q (q (q (w 0x3a400f40418082 0x1160cf8044803f 0x292059c2ab0721 0xab418140b982ae) (w 0x2fe12f82ca817b 0x1104030c0610575 0x11e413282d2819b 0x52074c43b08ee)) (q (w 0x43154015834e 0x15e109805681e3 0x17207ac3450e8d 0x1ce202ec2ef088e) (w 0x1f643ce858900aa 0x19fc29685c508fe 0x65428c86750a36 0x17431682250102))) (q (q (w 0x3c4043838f04e2 0x1aea02ac4d708b6 0xcc30140f785ea 0x14b41e783c300f2) (w 0x10bc34387c70bce 0xe4c07b862f01ce 0x135c02a8633044a 0x144322403381e2)) (q (w 0x1b2c2fe40558c9e 0x894217410d85ea 0x5c0a241118c7e 0x15c04087c90c26) (w 0x1540888051044a 0x17aa00bc1f101ba 0x10942f640518282 0x5c112805101ea)))))) (q (q (q (q (q (w 0x4342fe801789ae 0x3dc302400b8016 0x15617a86ca80a3 0xd140d7405180a2) (w 0x193202bc6010bfe 0x5c1e387d501d6 0x2c028805709ae 0x2e01980f109ae)) (q (w 0x5e043808300b9 0xd0433a8439099d 0x10bc3a3852d0bc2 0x1804073822504a2) (w 0x9c400b873303e2 0xcc00582ef00ba 0x2e07884d7010e 0x72c00bc4cf0bcd))) (q (q (w 0x187c0788033842a 0x2c2005c00b041a 0x1460e581d503e2 0x18c202ec3590e35) (w 0x1ea005c6370016 0x2a03dc6a70cea 0x3e431940eb8526 0x37405840f58c6a)) (q (w 0x14dc37e82510346 0xffc11284950b96 0x116c07a86070c0a 0xb44074844081eb) (w 0x72c388838b059a 0x3a607a82f5088a 0x19d40ca80810c59 0x8940cd86fd0a5a)))) (q (q (q (w 0x17207ac60f0c66 0x17f202ec6750abe 0x3dc3d883e501ea 0x2c26b803301d2) (w 0xf9407a40e981d6 0x10c31a40f58f62 0x10c00a86568087 0x5607b820d01ea)) (q (w 0x19d42f0852d0d31 0x17fc21b871b0662 0x70417a87b1089e 0x3a430f821f002a) (w 0x56075800b09ae 0x52021c08100b9 0x18b200ac0eb00aa 0xcc3a3405585de))) (q (q (w 0x8943178055068a 0x19d41eb86428067 0x1a1c3a3852d068a 0x156106821f0c5e) (w 0xe2c08582cf03b1 0x154222839d024e 0xcc30f820d00ae 0x2c26b82ef04de)) (q (w 0xb72019c01501d6 0x172c2e4852109f2 0x116c31683450dca 0xcaa02ec2250c5e) (w 0x72c220847708f2 0x17602e82b1088e 0x83402b86bb00a9 0x1540c080d080ab))))) (q (q (q (q (w 0x123c019805d0c3e 0x3ac00584d7010e 0x2e31b82e5002a 0x5618b82ad0de1) (w 0xce1ea83c50a99 0xbec35d40558906 0x69c1a281bc80af 0x17f431686350c5e)) (q (w 0x17623880f10522 0x1224068c3d90619 0x11c402e86e7090e 0x10ec198405d81e2) (w 0x179a05dc2f50176 0x1daa04ec0bb013a 0x69c04e862f0b7e 0x2743ab86c28177))) (q (q (w 0x1ea4317409d865e 0x18b405d8635013a 0x17430f80f10bfa 0x176112800b09ae) (w 0x7441c0409d8f62 0x3c415881cb03b2 0x1ec29640bb888e 0x8ec31785e70f16)) (q (w 0x187c07882ef0562 0x894005809d0176 0xeec103400b80ba 0x2e172800a80bb) (w 0x172029c39f00a5 0x117c025405d88ee 0x1ee19182428097 0x184c30884750dd1)))) (q (q (q (w 0xa24256409d8c3a 0x120424182d708ba 0x1e7205dc67f0096 0x542074c78d0e12) (w 0x4d40d8878f0786 0x1ec36040eb8266 0x14bc33f804b0782 0x1ee07481a704aa)) (q (w 0x2041a982750541 0x15cc04786c906ca 0x2c18d82e709be 0x1e9c03840f181d2) (w 0x3d607d87d908ba 0x109c39184b5020d 0x54436083230902 0x394099872101ea))) (q (q (w 0x12c01a8509012a 0x13bc1c4807081ef 0x1f6422e847f077e 0x1b04191874c81f3) (w 0x19b407cc0f9020f 0x77404e80f709be 0x2c40fb81e10102 0x64c0258219030e)) (q (w 0x1d2c07c809c81ef 0x137426f855f0cda 0x8640c980f7011e 0x8142b5804b069e) (w 0x1c8407a810681ef 0x19b4270808f01ca 0x3dc12a852f0a62 0x153c07887110096)))))))) (q (q (q (q (q (q (q (w 0x3a4102856b096e 0x2c0c380b100f6 0x11d432e40f58e62 0x13240a3820107ca) (w 0xa1c36040f78396 0x109c2168373002a 0x3ec075807101ee 0x7740998721013a)) (q (w 0x25407281e10102 0x15642bf8255011e 0x16f42db85370972 0x3c438880f50b62) (w 0x12dc2b585090a9e 0x3a40fb8205006a 0x8640c380b100f6 0x2f200ac7310016))) (q (q (w 0x52038c45f062e 0x63a00ac2210446 0xb2037c06f0852 0x2ac0238007051a) (w 0x157425c84f1012a 0x1a402784830e46 0xa2c016407b864a 0x2ac1658047000e)) (q (w 0x12e42788559012a 0x1a403d85bd0b6e 0x1c8c0274007864a 0x954297866d0cfe) (w 0xc940348007005b 0x184c3748610800f 0x25c22c8412808f 0x6d433f80a9009e)))) (q (q (q (w 0x1c00a404f864a 0x13e034804e800f 0x14bc003817704a9 0x1e10c8015009e) (w 0x134a00ac6970bfd 0xafc3e987b506e6 0x160424e404f80d6 0x1ec010860a80f7)) (q (w 0x2439080fb0316 0x23c04a804102d6 0x260a3815d010e 0xea422e8109009e) (w 0x864100854d0066 0xc8c18b815d0396 0x1c4a010c4b1098e 0x84027c43508ea))) (q (q (w 0x16dc25c85110043 0xc5c191813f0b7a 0x66c0bb81a10016 0x22047c223000e) (w 0x15341d481090cd2 0x12c428884b902ba 0x1ee0c5807a8013 0x131c0ae84a501f6)) (q (w 0x80c04b805b0402 0x16c40e58219009e 0x27603580be812b 0x12630580490c91) (w 0x16f4004809d0129 0x13c10085b70ab2 0x2602481cb0432 0x2204ac10303cd))))) (q (q (q (q (w 0x25c1a880710066 0x13c25882030ade 0x262dd81cb0432 0x56250844b0029) (w 0xefc00a84230cb9 0x12c40258054802b 0x3fc0b540558012 0x3ec0c580150b3e)) (q (w 0x1ac3e9869b0f6a 0x9d43b9845f055a 0xd0414b856f06a6 0x1abc1b284b1098e) (w 0x16ec28885590aee 0x57410c85bd0b6e 0xf542414015828e 0x80204ec04b027e))) (q (q (w 0x240e58219002a 0x75c0f8860a802b 0x1dcc031801508ea 0x1abc258856f06a6) (w 0x16dc2ac81cb0012 0x1a3a004c5bb0aee 0x20436c809300d6 0x16dc25c85590012)) (q (w 0x88c047809d0b7a 0x6840d181930016 0x26003819b02ee 0x72c027807b0401) (w 0x17b41b385ea802b 0xfc01e809f0192 0x80c270830f0042 0x574024801502b2)))) (q (q (q (w 0x72c10c804f0402 0xb2400981628043 0x10a4333806b004a 0x1ad4240805507aa) (w 0x16c00a80fb0042 0x80c1008097028e 0x72c10c804f0092 0x1434298852d02ba)) (q (w 0x19fc38f804b0cda 0x1c00482550a5e 0x4e11182210016 0xc6c35780bb0db5) (w 0x15dc00582230026 0x14bc33f804b0a6a 0x2ea009c00904aa 0x15a42b585390646))) (q (q (w 0x2c111874b069e 0xb9a010c67f0096 0x72c00980210cd2 0x19fc38f852d0abe) (w 0x1c00482550a5e 0x1b0433480e88027 0x88c11081cb0043 0x4c38f804b0646)) (q (w 0x2412a852f0cfe 0xf540104025800e 0x88411180250d6a 0x19fc009871f0096) (w 0x1c00482550a5e 0x1a441a740098396 0x4e00582230e96 0x131c273803b0ab5)))))) (q (q (q (q (q (w 0x2a405580c102c2 0xc9403485bd09e2 0x314037402182ee 0xc940fb8021013a) (w 0x1c0bb81a10012 0x241928069005a 0x5a40068164800f 0x16f402d85110952)) (q (w 0x13424140098b62 0x86004804b0e3e 0xcc02580710b75 0x51c07d8021004b) (w 0x80c1008015012e 0x5740e5804f0092 0x12c4102856b06a2 0x182c21285f6802b))) (q (q (w 0x54011402d88ea 0x39c07180d90022 0x1ed407e40158016 0x44011800d0012) (w 0x19d4288816902ca 0x1b02004c5b10b7a 0x12c38f84830646 0x2607180d90012)) (q (w 0x1f4c3da80950b3d 0x8c22f831700d6 0x15643a5801300b2 0x16dc33a855f0972) (w 0x39c07185b10b7a 0x4604082ab0442 0xf14008804b0d81 0x25c0a3800907aa)))) (q (q (q (w 0x3640e582030402 0x2c06e802d01c6 0x92c11080150102 0x42004c219000e) (w 0x15ac1a7827504ee 0x16c42af874b040a 0x39c07180d90016 0x3401540118442)) (q (w 0x1c0a006c16902ca 0x142c28784cd0b72 0x70c087811b02ca 0x25c0a380250042) (w 0x2dc0e582030402 0x12c4263856b06a2 0x54a009c2050956 0xc8c0f3800d0236))) (q (q (w 0x1c7c23f84830856 0x159429085110066 0x1424260834f0e96 0xd425b84b10ad6) (w 0x440258081040a 0x86400582210026 0x38c06c80dd03ee 0x24003824b01ce)) (q (w 0x360e980048013 0x4626186e90bda 0x130c008800d0bd5 0x130c0064011808e) (w 0x36008861d0bee 0x28405a805f0009 0x9ec01b83350062 0x11e4328861d0bee))))) (q (q (q (q (w 0x1102008c47508ee 0xb6403080138b02 0x39c0088203001a 0x374004800b01aa) (w 0xaf40e58219000e 0x854005800c800f 0x2c00940098426 0xaf410182d900c2)) (q (w 0x1c00481cb0432 0x2b40ec40098432 0x178c2618004801b 0x340ff40138426) (w 0x18742fb80ed02aa 0x2423a80110ca2 0x8540e582190016 0x12004c0070426))) (q (q (w 0x72c0e9820102b2 0x12e407284a4801b 0x1c9c2aa855d00b6 0x72c02884410552) (w 0xfc26385810fa6 0x3400280fb007a 0x92400582210446 0x25c0048213042a)) (q (w 0x1c101809f03a6 0x4a004c1cb0432 0x80c0f58219042a 0x1c00481cb0432) (w 0x18740bc85f68013 0x854109800908ea 0x113a003c00b000e 0x161a004c44105c2)))) (q (q (q (w 0xbc40424007800e 0x11ac23a8620801b 0x127c0e580088023 0x45409c40098896) (w 0xee413d4013874a 0x122418386e7090e 0xcf42424015893a 0x24310402187ce)) (q (w 0x191c10c80070436 0x86c0084009800e 0x2600380090047 0x18840e580cd0405) (w 0x2c15e85810436 0x2416c80070432 0x52004c0070046 0x2c38b82190b02))) (q (q (w 0x13a413d40098012 0x1b9c2438327002b 0x1c5c10c81cb0912 0x86c31180070cbe) (w 0x121a011c00b0012 0xc2405186e7002a 0xaf401181cb0fbe 0x1c32f87170432)) (q (w 0x2c004821b0c46 0x2605781d8800f 0x15ac364807f06a5 0x19d405d857703ca) (w 0x117c296852f0a6a 0xc6c34182510856 0xcd4151401581ce 0x8e24d840b04f6))))))) (q (q (q (q (q (w 0x56003800b0029 0x1a0c128842b0e49 0x1dfa012c00701ce 0x4141a785690fa6) (w 0xae17f80c3076a 0x8e01183290549 0x1c6a016c6970bf9 0x14bc33a867f0fae)) (q (w 0x68c1e6824f0a5a 0x7e401581fa8063 0x1edc28c85250cda 0x2040e081e502b6) (w 0x160433d402b8556 0xaa01ac00b0067 0xee30f802b88c2 0x21c041800d0c59))) (q (q (w 0xf600a862e801b 0x1aec20682e30891 0x36006803c807f 0x8a01ec06b0571) (w 0x127c207824101da 0x13e43a583410936 0x11d431981950a3e 0x2c01d8081000e)) (q (w 0x20c224835b000e 0x195a011c00b0b02 0x18d2018c0890062 0x65433a852d0472) (w 0x662018c0810062 0xf201dc23909e6 0x1c6c0f48091038a 0x14b4298867509c2)))) (q (q (q (w 0x1f2406c80e30076 0xb0a01dc081000e 0x6c33a80430a52 0x8e401d852d0032) (w 0xd6c015861f0c6a 0xc41c7800b000e 0x1c005802b0c3e 0x34016802306b6)) (q (w 0x64012862e8033 0x3631b85e7001a 0x179a00ac0250029 0x1d200cc00b0b1e) (w 0x3200dc5e30fb6 0x32c04d40238032 0x8dc24340218042 0x2c38b8489065a))) (q (q (w 0x14d41a08764804b 0xee4128802b8936 0x94325827b01ce 0xc3c3738487000e) (w 0x160438b8489065a 0xac1b740258016 0x9ec05380e70772 0xc3c00587170c02)) (q (w 0x39c35987a08057 0xee424d83410c5e 0x160438b815d07ea 0xc60d383750016) (w 0x106c1fb85a90935 0x14cc29a84f70aee 0xc41ef80e70f42 0x18d401581a7074a))))) (q (q (q (w 0xefc2c08025006a 0x121c373830f065a 0x2c38b80210912 0x362f38023001a) (w 0x1b2010c06704a1 0x14ba011c081005e 0xc9412880210356 0x1c00680dd00d2)) (q (w 0x1a401140218c6e 0x8e316800b0e2e 0x96010800d0f62 0x5631780150c6d) (w 0x18c42fe808b0c1d 0x1c5c33586d70c66 0x8634b800b0042 0x18bc18e86b304a1))) (q (q (w 0x1c00a81910682 0x2c2c0800d01ba 0x18ba00ac021004a 0x1a0c31b4021804a) (w 0x1c01f845908d6 0x8400a800b0b02 0x1d8c07287bc8057 0x14c433a866d09c2)) (w 0x7c128852d0a5e 0x37400386350bfa 0x840158035063a 0xd801a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523522113),(3,46733606772761),(4,121507981533339),(5,1040449),(6,9408807798245362728985),(8,140204577882170),(9,89464680070533170950643750),(10,9408875352239773286425),(11,14295646236),(12,139103320940572),(13,77078356178957519290728476),(17,9335016318350896898073),(18,9408852834241636433945),(19,742796666782169733297973993489),(22,2089000),(25,1384574),(26,1384513),(27,102815948365981),(28,1515544),(32,2804112281281264459785),(34,4685981958111746170921),(41,314473646385435442063948152894),(43,1040454673587929240),(46,1067482316853887130),(59,14295646361),(62,1139541012484030508),(70,14295523485),(77,17114833116),(82,75565907348601459046580370),(89,59485244981182859578362135917438976004),(92,619035912999743154159323676818),(99,12953395363),(103,2089153),(104,9335137999114190102732),(107,703177749821822150881258446868),(111,10330613578271906013204),(146,37782916796561984982482973),(157,792313665255936879660489998381),(164,1507485),(185,2023617),(188,12550774941),(193,1581240),(206,140202431144114),(214,1441205211435065373),(218,3416349),(219,140200685969568),(263,1711436584387567645),(286,140200686117008),(313,1769598),(327,13245334264205453803579),(329,1876180),(345,1126035161471426738),(373,11806479192865823391789),(377,14429913241),(379,1745049),(382,11843886117762129264688),(399,14020088501504527933500),(412,139103926198485),(426,140204712829085),(436,89464348029139843910148101),(439,96718234970215894344900633),(448,14295515285),(491,1396172513494917161),(548,140203907670214),(554,16510550169),(584,9335106465116342353948),(585,193),(593,3099395315890317836292),(594,216056316706820),(603,213858098855952),(615,14295646365),(616,1878068121400131634),(626,106114751766686),(634,3481959),(635,3481969),(639,3449129),(641,3547433),(642,3186987),(643,3219755),(646,3416365),(648,3547437),(657,3383611),(668,216061149134924),(670,3252549),(675,217710416576588),(676,11806208975238712369193),(677,179),(683,10367507065323370291225),(702,3416421),(704,2023550),(705,1507474),(710,837764099160416317),(716,131953811390528),(717,111225344855152482161369129),(718,2535581007550171788191001599246384),(729,139105000054957),(730,184),(754,137455463973027),(774,111225344864159682825420845),(826,3383607),(827,2629943),(830,16510525593),(831,3416445),(832,3121473),(836,2089144),(837,2015425),(841,2015385),(850,11806479210458210877469),(852,14295695507),(853,3121521),(858,37782916774043986845630496),(859,17114833132),(862,2089176),(867,148),(871,1507386),(872,139105000005805),(873,12953264275),(875,139105000104109),(880,16980598988),(883,16980590797),(886,1711436584052031539),(898,940942028867007175288410308644),(902,16980418765),(904,1532052),(906,257511175429753319072771342344),(907,16980598910),(911,1711436585058664493),(917,26296534932603932393078809),(918,12953395348),(932,11437445244293652750361),(936,13208440776058035019814),(943,14093884491596093177915),(947,1008892082800304153),(954,1212563),(960,14295720093),(977,96717644530287597777657881),(984,1843415),(1002,1892521),(1005,17114833101)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x5415e808700ad 0x1142006c025001a 0xf1c35a40158b02 0x863408482803f) (w 0x36005800d0c71 0x179a012c00b0c71 0x84c10a860f02f2 0x34106861f001a)) (q (w 0x67419f402b8c6e 0x9ec004805c805f 0xcb424387db0396 0xac00587170912) (w 0x187c104807c8013 0xcb424387db0012 0x2c38b800d0912 0x1ec401740098056))) (q (q (w 0xbe0e584890fb6 0x2401780230031 0xaf4015800b0e2e 0x6417d86bc8033) (w 0x2415e8087005e 0x66005802b0e2e 0xc1412982fd0935 0x9ec3b381a7074a)) (q (w 0x6c2f085f30bde 0x82c36b86d107c2 0x1c30f858d0412 0x12243ed8581006a) (w 0x1c5c0068487077e 0x64004800b0056 0xdba003c00b0c72 0x1af2004c3cd0042)))) (q (q (q (w 0xbbc139400d85de 0x83c34086a48033 0xacc05c401b8436 0x1c443c080730702) (w 0x86c1eb40218396 0xae1e887048047 0x9ba009c19f0025 0x1c2ef402f85de)) (q (w 0x37a018c00b0c7a 0x7cc344403580d2 0x38410882548077 0xaac2ab8034807b) (w 0x5b41458386806b 0x7d422b403f87a6 0x15f408a802a8087 0x2640fd402b8cfe))) (q (q (w 0x1261e6859a808f 0x12e22f831308f9 0x18ca026c4450c65 0x1f54319404f8892) (w 0x55c01b80a480a3 0x1b4c2c140038006 0xacc001403783da 0xbc2274055809a)) (q (w 0x15e17a862e805f 0x18ba02cc2f90c5d 0x3cc317405b81de 0x17e1ad835680bb) (w 0x22030c2130f45 0x1c3437040098426 0x19e02b827280c7 0x151a034c05908a9))))) (q (q (q (q (w 0x17ea035c2630a7a 0x8f412b406d8016 0x16e02d805d09ca 0x1522022c0450099) (w 0x13610d80230cee 0x1caa02ec6a90b05 0x120a037c21b0382 0xad4002407187a2)) (q (w 0x16cc19c848880eb 0xc1402f407b8e2e 0x1f62c0867c80bf 0x164005858108a9) (w 0x10e02c804280ff 0x13a02fc0d300bd 0x15c229402f805e 0xdac12e80b2809f))) (q (q (w 0x124355848280af 0x1c3154049879a 0x20e00586248103 0x67c30640858cba) (w 0x22e14787508113 0x23e06383810e59 0xfd2048c1490be5 0xf84307409382ba)) (q (w 0x25e0db860e812b 0x183a010c0210c1d 0x15430740038006 0x1ee03d860e80ab) (w 0x191202dc05b0c1d 0x176c2288447006a 0x2140008599006e 0x42cc8091091e)))) (q (q (q (w 0x401d865c8003 0x1c2cc8688806b 0x432e80350bb6 0xd60f786248003) (w 0xd400580670061 0x164018403583e6 0x2c2c0804f08a6 0x189401a81828063)) (q (w 0x25a018c0350062 0xd601881ef00b6 0xde01c86890061 0xdc01a80070c49) (w 0xde23a8054806b 0xd401cc0670c55 0x9ca018c031091e 0x39c03740358016))) (q (q (w 0xbbc03d85dd0c8e 0xbdc0058031006a 0x44010861e806b 0x1242008c00b0b02) (w 0x1adc1aa809b012a 0xd41058637057a 0x1cc3ba40118022 0x8340374005800a)) (q (w 0xd60e680368043 0x187c010800d0bd5 0x1dc2e680e7006a 0x4400281cd011a) (w 0x6c01840058062 0x1102002c0050022 0x72c23a803500ea 0x2c2c080050c3e)))))) (q (q (q (q (q (w 0x360d3801e800b 0x4629686750045 0xb400881ad0bcd 0x6e23982b28023) (w 0x1401880790021 0x11040ec84750c3e 0x187a00fc00b0b02 0xc03a40118022)) (q (w 0x4401840038876 0x1400f8003099e 0x152c00585810036 0xe312800b0c72) (w 0xe00181ef00b9 0x15a002c0070ba5 0x1604349401184c2 0x18ac00385d30016))) (q (q (w 0x1a2c001c6250006 0xe2001c00302e6 0x189424785d3000e 0x6e2218069019e) (w 0x18ea00fc0810ba5 0x1892010c5dd000e 0xc60678023803e 0x26c24387db01a1)) (q (w 0x18b2018c03108d6 0x19d433f86ed0e92 0xc84030852d0a5e 0x179c31b8003042a) (w 0x110c2e9802f005a 0xc400d80cf0c4a 0x663c0848f0032 0xc017804d0059)))) (q (q (q (w 0x187c06786250886 0x33c312801f0032 0x1fc31240198076 0x94312401b8086) (w 0xaa00cc4930032 0x84c03840258426 0x560f780148057 0x19418a80d702a5)) (q (w 0x128c0358505096e 0x5fc08083b30a76 0x2240b2802704c6 0xda401f83870026) (w 0x1c08a83a50792 0x15f428681b50422 0x13dc29884ff0a5e 0xbe0cf803d0a66))) (q (q (w 0x7bc036802d0c71 0x84314402d8b6a 0x9429782ea8043 0x642ed40318336) (w 0xde166838c806b 0x18d201cc21d008d 0x82c01c403b8032 0xf610a81248073)) (q (w 0x18e2021c49d0c71 0xcec2f340478936 0x4e408e8040809b 0x152c00b404f827a) (w 0x1202ac62b002f 0x19c312862b0036 0xee40494005802a 0x5b200dc4870dce))))) (q (q (q (q (w 0x4f4288817d0082 0x16f406d82990026 0x3401e804909fa 0xc6c01280310056) (w 0x4541e483a50426 0x18d431b81a70006 0x143158019005a 0x1aa006c6250c62)) (q (w 0x15f40b68385001e 0x109c09d852f0a1a 0x1c7c23f804b063e 0x84c1e881150336) (w 0x9617b800c801f 0x140c111804f02d9 0x16f401882990a22 0x3c1d2859d007a))) (q (q (w 0x66c08a83d10426 0xaf40128003006a 0x18940028631001a 0x3401285dc801b) (w 0x1c02a400d805a 0xf2007c00d0c4a 0x3c001819b07a2 0x3e00286310c4a)) (q (w 0x3404380170041 0x6432d4021801e 0x18a40108003005e 0x340028631001e) (w 0xbcc02f400d805a 0x16040f98043008e 0x6c00f87170912 0xc20a8717000a)))) (q (q (q (w 0x1222007c625001a 0x1c5c007801b809a 0x4315400f801a 0x122402680018032) (w 0x34002800f0e2e 0x7242348038801f 0x129429c84b702a6 0x7425e84bb0a0e)) (q (w 0x5ec1d980290202 0x5b401f80130836 0x13fc27b802702ca 0x14cc291850d0afa) (w 0x1c54296852f0a62 0x38408a819b04aa 0x18c41e483a50422 0x1894001800f000a))) (q (q (w 0x3c0008004801f 0x6007803500fa 0x1c31587170035 0x18c4001802f0c4a) (w 0x43128005001a 0x54019802d0076 0x18c4022868a8003 0x42002c03b0002)) (q (w 0x171c09084d109ea 0x1d7c04580530b86 0x70400084670792 0x18c401d839f06d6) (w 0x1443678001045e 0x2c31281ef0c56 0x1892003c02d0002 0x4003800b011e))))))) (q (q (q (w 0x2c3128005005a 0xfb4000c0030002 0x1e1ee8000800b 0x2005c2930001) (w 0xdc000400d80c6 0x14003827a8003 0x1e2498082800b 0xea007c4930c49)) (q (w 0x5c00183210012 0x140004003801e 0x18dc00685e50566 0x160400186c70702) (w 0x8c2e9854b000e 0x1c03340018926 0x6007801f0002 0x124c000808300f9))) (w 0x16 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h36 h44 h58 h59 h64 h66 h82 h90 h94 h100 h113 h116 h122 h124 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1495 u94 94),Z2815,Z3992⟩,⟨(R u27 Z503 27),(R u37 Z1907 37),(R (R Z3181 u58 58) u64 64),(R u27 Z503 27)⟩,⟨(R u1 Z823 1),(R u37 Z2294 37),Z3512,(R u1 Z823 1)⟩,⟨(R u7 Z1149 7),(R Z2563 u58 58),Z3787,(R u7 Z1149 7)⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),(R u27 Z1558 27),(R (R Z2907 u116 116) u128 128),Z4063⟩,⟨Z631,(R (R Z2034 u36 36) u39 39),Z3263,Z631⟩,⟨(R u27 Z932 27),Z2345,Z3579,(R u27 Z932 27)⟩,⟨Z1196,Z2651,Z3835,Z1196⟩⟩,⟨⟨(R u7 Z335 7),Z1594,(R (R u121 (R Z2945 u113 113) 121) u122 122),Z4141⟩,⟨(R u7 Z719 7),Z2126,Z3372,(R u7 Z719 7)⟩,⟨(R (R Z1020 u82 82) u116 116),Z2382,Z3645,(R (R Z1020 u82 82) u116 116)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2755,Z3881,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z1732,(R u57 Z3112 57),(R u65 Z431 65)⟩,⟨Z774,Z2197,Z3434,Z774⟩,⟨Z1092,(R (R Z2456 u44 44) u64 64),Z3719,Z1092⟩,⟨(R u27 Z1358 27),Z2788,Z3960,(R u27 Z1358 27)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1502,(R Z2829 u39 39),Z3997⟩,⟨Z547,(R u37 Z1911 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z547⟩,⟨(R u65 Z849 65),(R u101 Z2311 101),Z3524,(R u65 Z849 65)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3816,(R u71 Z1169 71)⟩⟩,⟨⟨Z264,Z1563,(R u57 Z2924 57),Z4077⟩,⟨Z675,Z2064,Z3322,Z675⟩,⟨(R (R Z968 u67 67) u91 91),Z2359,Z3604,(R (R Z968 u67 67) u91 91)⟩,⟨Z1202,Z2700,Z3854,Z1202⟩⟩,⟨⟨(R u7 Z341 7),Z1609,(R u121 Z3036 121),Z4146⟩,⟨(R u71 Z733 71),(R Z2142 u58 58),Z3385,(R u71 Z733 71)⟩,⟨Z1028,Z2394,Z3666,Z1028⟩,⟨(R u57 Z1254 57),Z2766,Z3885,(R u57 Z1254 57)⟩⟩,⟨⟨Z453,(R (R (R Z1761 u66 66) u97 97) u100 100),(R u57 Z3124 57),Z453⟩,⟨Z778,Z2219,Z3445,Z778⟩,⟨Z1100,(R Z2485 u128 128),Z3752,Z1100⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2794,Z3971,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1514,(R Z2855 u103 103),Z4009⟩,⟨(R (R Z570 u28 28) u44 44),(R u101 Z1936 101),Z3225,(R (R Z570 u28 28) u44 44)⟩,⟨Z868,Z2330,Z3534,Z868⟩,⟨(R u71 Z1175 71),(R Z2615 u59 59),Z3824,(R u71 Z1175 71)⟩⟩,⟨⟨Z293,Z1568,(R u57 Z2928 57),(R (R Z4108 u36 36) u100 100)⟩,⟨Z689,(R u121 Z2093 121),Z3328,Z689⟩,⟨Z976,Z2368,Z3616,Z976⟩,⟨Z1212,(R u37 Z2712 37),Z3873,Z1212⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z1629 u28 28) u64 64),(R (R u124 (R (R Z3100 u116 116) u122 122) 124) u128 128),Z4152⟩,⟨(R u71 Z749 71),Z2161,Z3395,(R u71 Z749 71)⟩,⟨(R Z1047 u5 5),(R Z2407 u39 39),Z3690,(R Z1047 u5 5)⟩,⟨(R u121 Z1279 121),Z2771,Z3941,(R u121 Z1279 121)⟩⟩,⟨⟨(R u90 Z472 90),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u121 Z3138 121),(R u90 Z472 90)⟩,⟨Z799,(R u124 Z2255 124),Z3458,Z799⟩,⟨(R (R Z1124 u82 82) u94 94),(R u57 Z2503 57),Z3758,(R (R Z1124 u82 82) u94 94)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z2798,Z3975,(R u124 (R u90 Z1435 90) 124)⟩⟩⟩,⟨⟨⟨Z155,Z1553,Z2875,Z4013⟩,⟨Z602,Z2025,(R (R Z3236 u59 59) u64 64),Z602⟩,⟨Z917,Z2340,Z3574,Z917⟩,⟨Z1191,(R (R Z2641 u113 113) u116 116),Z3829,Z1191⟩⟩,⟨⟨(R u71 Z321 71),Z1581,(R u121 Z2938 121),(R (R Z4113 u36 36) u100 100)⟩,⟨(R u7 Z710 7),(R u121 Z2106 121),Z3339,(R u7 Z710 7)⟩,⟨(R Z992 u28 28),Z2372,Z3620,(R Z992 u28 28)⟩,⟨Z1224,(R u101 Z2729 101),Z3877,Z1224⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z1655 u94 94) u128 128),Z3105,Z4160⟩,⟨Z764,Z2170,Z3424,Z764⟩,⟨Z1060,(R Z2432 u103 103),Z3710,Z1060⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2781,Z3955,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z485 90),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z3150 121),(R u90 Z485 90)⟩,⟨Z810,(R u124 Z2268 124),Z3485,Z810⟩,⟨(R u7 Z1139 7),Z2547,Z3763,(R u7 Z1139 7)⟩,⟨Z1469,Z2807,Z3980,Z1469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z1496 u94 94),Z2817,Z3993⟩,⟨(R Z515 u3 3),(R u37 Z1908 37),(R (R Z3184 u58 58) u64 64),(R Z515 u3 3)⟩,⟨(R u1 Z827 1),Z2299,Z3515,(R u1 Z827 1)⟩,⟨(R u71 Z1161 71),(R Z2565 u58 58),Z3789,(R u71 Z1161 71)⟩⟩,⟨⟨Z247,(R u27 Z1559 27),(R Z2908 u116 116),Z4064⟩,⟨Z635,Z2051,Z3317,Z635⟩,⟨(R Z940 u3 3),Z2346,Z3589,(R Z940 u3 3)⟩,⟨Z1197,Z2654,Z3837,Z1197⟩⟩,⟨⟨(R u7 Z338 7),Z1595,(R u124 (R u121 Z3026 121) 124),Z4142⟩,⟨(R u7 Z720 7),(R (R Z2138 u44 44) u58 58),Z3373,(R u7 Z720 7)⟩,⟨(R Z1021 u116 116),Z2385,Z3651,(R Z1021 u116 116)⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2758,Z3882,(R u57 (R u27 Z1250 27) 57)⟩⟩,⟨⟨Z440,(R (R Z1734 u33 33) u36 36),(R u57 Z3116 57),Z440⟩,⟨Z775,Z2201,Z3437,Z775⟩,⟨Z1097,(R (R Z2458 u44 44) u64 64),Z3722,Z1097⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2790,Z3961,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1503,Z2834,Z3998⟩,⟨Z548,(R u37 Z1912 37),(R (R Z3209 u94 94) u122 122),Z548⟩,⟨(R u65 Z851 65),(R u101 Z2320 101),Z3527,(R u65 Z851 65)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3820,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z269 u5 5),(R u27 Z1564 27),(R u57 Z2925 57),(R (R Z4105 u36 36) u100 100)⟩,⟨Z678,(R u57 Z2067 57),Z3323,Z678⟩,⟨Z970,Z2361,Z3613,Z970⟩,⟨Z1205,(R u37 Z2703 37),Z3861,Z1205⟩⟩,⟨⟨(R u7 Z343 7),Z1614,(R u121 Z3037 121),Z4147⟩,⟨(R u71 Z739 71),(R (R Z2143 u44 44) u58 58),Z3386,(R u71 Z739 71)⟩,⟨Z1032,Z2401,Z3668,Z1032⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2767,Z3886,(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨Z455,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u121 Z3132 121),Z455⟩,⟨Z780,Z2220,Z3446,Z780⟩,⟨Z1101,(R u57 Z2490 57),Z3754,Z1101⟩,⟨(R u90 Z1431 90),Z2795,Z3972,(R u90 Z1431 90)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1515,(R Z2856 u103 103),Z4010⟩,⟨(R (R Z571 u28 28) u44 44),(R u101 Z1937 101),(R (R Z3232 u59 59) u64 64),(R (R Z571 u28 28) u44 44)⟩,⟨Z876,Z2332,Z3545,Z876⟩,⟨Z1182,(R Z2616 u59 59),Z3825,Z1182⟩⟩,⟨⟨(R u7 Z304 7),Z1569,(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4109 u36 36) u100 100)⟩,⟨(R Z701 u94 94),(R u121 Z2096 121),Z3335,(R Z701 u94 94)⟩,⟨Z982,Z2369,Z3617,Z982⟩,⟨Z1220,(R u37 Z2716 37),Z3874,Z1220⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1631 u28 28) u64 64),(R (R u124 (R Z3101 u122 122) 124) u128 128),Z4154⟩,⟨(R u71 Z751 71),(R Z2164 u122 122),Z3401,(R u71 Z751 71)⟩,⟨(R Z1049 u5 5),(R Z2408 u39 39),Z3696,(R Z1049 u5 5)⟩,⟨(R u121 Z1280 121),Z2772,(R (R Z3948 u36 36) u100 100),(R u121 Z1280 121)⟩⟩,⟨⟨(R u90 Z476 90),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u121 Z3143 121),(R u90 Z476 90)⟩,⟨Z804,(R u124 Z2259 124),Z3471,Z804⟩,⟨(R (R Z1127 u82 82) u94 94),(R u57 Z2506 57),Z3759,(R (R Z1127 u82 82) u94 94)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z2799,Z3976,(R u124 (R u90 Z1436 90) 124)⟩⟩⟩,⟨⟨⟨Z158,(R u27 Z1554 27),(R Z2881 u64 64),Z4015⟩,⟨(R Z621 u5 5),Z2026,(R Z3258 u128 128),(R Z621 u5 5)⟩,⟨(R u27 Z919 27),Z2341,Z3575,(R u27 Z919 27)⟩,⟨Z1193,(R (R Z2642 u113 113) u116 116),Z3830,Z1193⟩⟩,⟨⟨(R u71 Z330 71),Z1582,(R u121 Z2940 121),Z4138⟩,⟨(R u7 Z713 7),(R Z2112 u97 97),Z3351,(R u7 Z713 7)⟩,⟨(R Z995 u28 28),Z2374,Z3632,(R Z995 u28 28)⟩,⟨Z1229,(R u101 Z2736 101),Z3878,Z1229⟩⟩,⟨⟨Z410,(R (R Z1658 u94 94) u128 128),(R u57 Z3106 57),Z4163⟩,⟨Z768,(R (R Z2191 u44 44) u59 59),Z3427,Z768⟩,⟨(R Z1072 u69 69),Z2435,Z3713,(R Z1072 u69 69)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2783,Z3956,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩⟩,⟨⟨Z493,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3158,Z493⟩,⟨Z811,(R Z2271 u100 100),Z3505,Z811⟩,⟨(R u7 Z1145 7),Z2553,Z3764,(R u7 Z1145 7)⟩,⟨Z1470,Z2808,Z3984,Z1470⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z1497 u94 94),Z2821,Z3994⟩,⟨(R (R Z540 u67 67) u91 91),(R u37 Z1909 37),(R (R Z3205 u122 122) u128 128),(R (R Z540 u67 67) u91 91)⟩,⟨(R u1 Z830 1),(R u101 Z2304 101),Z3517,(R u1 Z830 1)⟩,⟨(R u71 Z1163 71),(R Z2566 u58 58),Z3794,(R u71 Z1163 71)⟩⟩,⟨⟨Z259,(R u27 Z1560 27),(R (R Z2910 u116 116) u128 128),(R (R Z4067 u36 36) u100 100)⟩,⟨(R Z647 u69 69),Z2057,Z3319,(R Z647 u69 69)⟩,⟨Z947,Z2348,Z3591,Z947⟩,⟨Z1199,Z2660,Z3840,Z1199⟩⟩,⟨⟨(R u7 Z339 7),(R Z1604 u91 91),(R u124 (R u121 Z3027 121) 124),Z4143⟩,⟨(R u7 Z722 7),(R (R Z2140 u44 44) u58 58),Z3382,(R u7 Z722 7)⟩,⟨(R (R Z1022 u82 82) u116 116),Z2388,Z3663,(R (R Z1022 u82 82) u116 116)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2762,Z3883,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z441,Z1755,(R u57 Z3117 57),Z441⟩,⟨Z776,Z2217,Z3439,Z776⟩,⟨Z1098,(R (R Z2461 u44 44) u64 64),Z3724,Z1098⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2792,Z3964,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1504,Z2837,Z4001⟩,⟨Z551,(R u37 Z1915 37),(R (R (R Z3210 u94 94) u122 122) u128 128),Z551⟩,⟨(R (R Z859 u82 82) u113 113),Z2325,Z3528,(R (R Z859 u82 82) u113 113)⟩,⟨(R u71 Z1172 71),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3822,(R u71 Z1172 71)⟩⟩,⟨⟨(R Z270 u5 5),(R u27 Z1565 27),(R u57 Z2926 57),(R (R Z4106 u36 36) u100 100)⟩,⟨Z679,(R u57 Z2070 57),Z3324,Z679⟩,⟨Z971,Z2365,Z3614,Z971⟩,⟨Z1209,(R u37 Z2706 37),Z3866,Z1209⟩⟩,⟨⟨(R u7 Z344 7),(R Z1627 u28 28),(R u121 Z3039 121),Z4148⟩,⟨(R u71 Z745 71),Z2152,Z3388,(R u71 Z745 71)⟩,⟨Z1041,(R Z2404 u39 39),Z3670,Z1041⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2768,Z3939,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u121 Z3136 121),(R Z461 u26 26)⟩,⟨Z788,Z2221,Z3449,Z788⟩,⟨Z1102,(R u57 Z2493 57),Z3756,Z1102⟩,⟨(R u90 Z1432 90),Z2796,Z3973,(R u90 Z1432 90)⟩⟩⟩,⟨⟨⟨Z61,Z1516,Z2859,Z4011⟩,⟨(R (R Z572 u28 28) u44 44),(R u101 Z1939 101),(R (R Z3233 u59 59) u64 64),(R (R Z572 u28 28) u44 44)⟩,⟨Z877,Z2333,Z3550,Z877⟩,⟨Z1184,(R Z2618 u59 59),Z3826,Z1184⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u27 Z1571 27),(R u121 Z2935 121),(R (R Z4110 u36 36) u100 100)⟩,⟨(R Z702 u94 94),(R u121 Z2100 121),Z3337,(R Z702 u94 94)⟩,⟨Z989,Z2370,Z3618,Z989⟩,⟨Z1221,(R u37 Z2719 37),Z3875,Z1221⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z1632 u28 28) u64 64),(R u124 (R (R Z3102 u116 116) u122 122) 124),Z4156⟩,⟨Z758,(R Z2166 u122 122),Z3408,Z758⟩,⟨Z1051,Z2414,Z3707,Z1051⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2773,Z3952,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z478 90),(R u37 Z1875 37),(R u121 Z3144 121),(R u90 Z478 90)⟩,⟨Z807,(R u124 Z2261 124),Z3477,Z807⟩,⟨(R u7 Z1135 7),Z2541,Z3760,(R u7 Z1135 7)⟩,⟨(R u124 Z1439 124),Z2802,Z3978,(R u124 Z1439 124)⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z1556,(R Z2883 u64 64),Z4016⟩,⟨(R Z625 u5 5),Z2031,(R Z3259 u128 128),(R Z625 u5 5)⟩,⟨(R u27 Z922 27),Z2342,Z3577,(R u27 Z922 27)⟩,⟨Z1194,(R (R Z2644 u113 113) u116 116),Z3832,Z1194⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1588,(R u121 Z2941 121),Z4139⟩,⟨(R u7 Z714 7),Z2117,Z3352,(R u7 Z714 7)⟩,⟨(R Z996 u28 28),Z2375,Z3635,(R Z996 u28 28)⟩,⟨Z1233,(R u101 Z2742 101),Z3879,Z1233⟩⟩,⟨⟨(R u65 Z415 65),Z1729,(R u57 Z3110 57),Z4164⟩,⟨Z770,(R (R Z2193 u44 44) u59 59),Z3432,Z770⟩,⟨Z1076,Z2437,Z3715,Z1076⟩,⟨(R u27 Z1353 27),Z2784,Z3958,(R u27 Z1353 27)⟩⟩,⟨⟨(R u27 Z496 27),Z1905,(R (R Z3179 u58 58) u64 64),(R u27 Z496 27)⟩,⟨(R u1 Z814 1),(R u37 Z2278 37),Z3509,(R u1 Z814 1)⟩,⟨(R u7 Z1146 7),Z2560,Z3776,(R u7 Z1146 7)⟩,⟨Z1473,Z2810,(R (R Z3987 u36 36) u100 100),Z1473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z1498 u94 94),Z2824,Z3995⟩,⟨Z546,(R u37 Z1910 37),(R (R (R Z3206 u94 94) u122 122) u128 128),Z546⟩,⟨Z833,(R u101 Z2310 101),Z3519,Z833⟩,⟨(R u71 Z1167 71),(R Z2567 u58 58),Z3803,(R u71 Z1167 71)⟩⟩,⟨⟨Z261,Z1562,(R u57 Z2923 57),Z4075⟩,⟨Z652,(R (R Z2059 u100 100) u103 103),Z3321,Z652⟩,⟨(R (R Z964 u67 67) u91 91),Z2358,Z3596,(R (R Z964 u67 67) u91 91)⟩,⟨Z1200,(R (R Z2668 u36 36) u60 60),Z3841,Z1200⟩⟩,⟨⟨(R u7 Z340 7),Z1606,(R u124 (R u121 Z3028 121) 124),Z4145⟩,⟨(R u7 Z723 7),(R (R Z2141 u44 44) u58 58),Z3384,(R u7 Z723 7)⟩,⟨Z1023,Z2392,Z3665,Z1023⟩,⟨(R u57 Z1253 57),Z2764,Z3884,(R u57 Z1253 57)⟩⟩,⟨⟨Z444,(R (R (R Z1760 u66 66) u97 97) u100 100),(R u57 Z3118 57),Z444⟩,⟨Z777,Z2218,Z3443,Z777⟩,⟨Z1099,(R Z2484 u128 128),Z3739,Z1099⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2793,(R (R Z3968 u36 36) u100 100),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1510,Z2841,(R (R Z4005 u36 36) u100 100)⟩,⟨(R (R Z569 u28 28) u44 44),(R u101 Z1934 101),Z3211,(R (R Z569 u28 28) u44 44)⟩,⟨Z865,Z2329,Z3531,Z865⟩,⟨(R u71 Z1174 71),Z2594,Z3823,(R u71 Z1174 71)⟩⟩,⟨⟨Z287,(R u27 Z1566 27),(R u57 Z2927 57),(R (R Z4107 u36 36) u100 100)⟩,⟨Z685,(R u57 Z2074 57),Z3327,Z685⟩,⟨Z973,Z2367,Z3615,Z973⟩,⟨Z1210,(R u37 Z2710 37),Z3868,Z1210⟩⟩,⟨⟨Z360,(R (R Z1628 u28 28) u64 64),(R (R u124 (R (R Z3099 u116 116) u122 122) 124) u128 128),Z4149⟩,⟨(R u71 Z748 71),Z2158,Z3390,(R u71 Z748 71)⟩,⟨(R Z1046 u5 5),(R Z2406 u39 39),Z3689,(R Z1046 u5 5)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2770,Z3940,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u90 Z469 90),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u121 Z3137 121),(R u90 Z469 90)⟩,⟨Z794,(R u124 Z2252 124),Z3452,Z794⟩,⟨(R (R Z1123 u82 82) u94 94),(R u57 Z2497 57),Z3757,(R (R Z1123 u82 82) u94 94)⟩,⟨(R u124 (R u90 Z1433 90) 124),Z2797,Z3974,(R u124 (R u90 Z1433 90) 124)⟩⟩⟩,⟨⟨⟨Z141,(R Z1525 u26 26),Z2869,Z4012⟩,⟨Z599,Z2011,(R (R Z3234 u59 59) u64 64),Z599⟩,⟨Z880,Z2335,Z3572,Z880⟩,⟨Z1187,(R Z2620 u59 59),Z3827,Z1187⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1572 27),(R u121 Z2937 121),(R (R Z4112 u36 36) u100 100)⟩,⟨(R Z704 u94 94),(R u121 Z2102 121),Z3338,(R Z704 u94 94)⟩,⟨(R Z991 u28 28),Z2371,Z3619,(R Z991 u28 28)⟩,⟨Z1222,Z2722,Z3876,Z1222⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z1654 u94 94) u128 128),(R (R u124 (R (R Z3104 u116 116) u122 122) 124) u128 128),Z4158⟩,⟨Z759,(R Z2167 u122 122),Z3413,Z759⟩,⟨Z1054,(R Z2430 u103 103),Z3708,Z1054⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z2776,Z3954,(R (R (R u90 Z1337 90) u94 94) u122 122)⟩⟩,⟨⟨(R u90 Z482 90),(R u37 Z1885 37),(R u121 Z3149 121),(R u90 Z482 90)⟩,⟨Z809,(R u124 Z2265 124),Z3481,Z809⟩,⟨(R u7 Z1137 7),Z2542,Z3762,(R u7 Z1137 7)⟩,⟨Z1447,Z2806,Z3979,Z1447⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z1557,(R Z2885 u64 64),(R (R Z4053 u36 36) u100 100)⟩,⟨Z628,(R (R Z2033 u36 36) u39 39),(R Z3260 u128 128),Z628⟩,⟨(R u27 Z926 27),Z2343,Z3578,(R u27 Z926 27)⟩,⟨Z1195,Z2648,Z3833,Z1195⟩⟩,⟨⟨Z334,Z1589,(R u121 Z2944 121),Z4140⟩,⟨(R u7 Z716 7),Z2124,Z3353,(R u7 Z716 7)⟩,⟨(R (R Z1018 u82 82) u116 116),Z2377,Z3644,(R (R Z1018 u82 82) u116 116)⟩,⟨Z1235,Z2753,Z3880,Z1235⟩⟩,⟨⟨(R u65 Z418 65),Z1730,(R u57 Z3111 57),Z4167⟩,⟨Z771,(R (R Z2194 u44 44) u59 59),Z3433,Z771⟩,⟨Z1087,Z2450,Z3716,Z1087⟩,⟨(R u27 Z1355 27),Z2786,Z3959,(R u27 Z1355 27)⟩⟩,⟨⟨(R u27 Z499 27),(R u37 Z1906 37),(R (R Z3180 u58 58) u64 64),(R u27 Z499 27)⟩,⟨(R u1 Z821 1),(R u37 Z2291 37),Z3510,(R u1 Z821 1)⟩,⟨(R u7 Z1148 7),(R Z2562 u58 58),Z3778,(R u7 Z1148 7)⟩,⟨(R Z1494 u94 94),Z2811,Z3991,(R Z1494 u94 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
