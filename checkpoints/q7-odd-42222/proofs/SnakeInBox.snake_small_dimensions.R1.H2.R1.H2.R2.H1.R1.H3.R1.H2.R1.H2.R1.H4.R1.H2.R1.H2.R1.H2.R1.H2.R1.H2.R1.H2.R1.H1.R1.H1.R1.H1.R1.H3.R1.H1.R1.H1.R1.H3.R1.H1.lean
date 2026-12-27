import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136350985551916) (lf 155653) (lf 155653)) (lf 15503646887) (lf 5436448837) (lf 62129856929839)) (node (node (lf 14026940553) (lf 14227767363) (lf 14026940553) (lf 14026940553)) (lf 26941189365801) (lf 990910679573217428) (lf 3162371)) (node (node (lf 119307280507017) (lf 138553901154406) (lf 119307280507017) (lf 119307280507017)) (lf 1531963) (lf 123709890978005) (lf 3342661)) (node (lf 123705863954585) (lf 12953452704) (lf 1062975421309026468) (lf 10201096216))) (node (node (node (lf 40134925950981) (lf 136351522422836) (lf 40134925950981) (lf 40134925950981)) (lf 1044928033423917192) (lf 1695823) (lf 1007735)) (node (node (lf 29138736029701) (lf 136352864600136) (lf 29138736029701) (lf 29138736029701)) (lf 91880723694654925561987088) (lf 118211594469526) (lf 3195149)) (node (lf 119857371906203) (lf 8389091373) (lf 9298167940976811344076) (lf 3227987)) (node (lf 1368229) (lf 117111747322053) (lf 136904835916005) (lf 12215091254))) (node (node (node (lf 1155085) (lf 138550679928886) (lf 1155085) (lf 1155085)) (lf 7315234853) (lf 101553310987325458780586000) (lf 8121147447)) (node (node (lf 30238247673875) (lf 16912449615) (lf 30238247673875) (lf 30238247673875)) (lf 3959873587) (lf 136903762026649) (lf 3277083)) (node (lf 990879889489035404) (lf 34638576148511) (lf 53332622934096) (lf 3211631)) (node (lf 55528894341157) (lf 126458200178887) (lf 7315742819) (lf 94569274638376))) (node (node (node (lf 1433759) (lf 12885450816) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 14698602707) (lf 2072701)) (node (node (lf 117658348617879) (lf 136353804124246) (lf 117658348617879) (lf 117658348617879)) (lf 99517749035156) (lf 4501428942933745877018) (lf 3326251)) (node (lf 855771900802187414) (lf 140200551866527) (lf 1892579) (lf 647175)) (node (lf 125906229502117) (lf 8560262138234951729288) (lf 68727060930637) (lf 138549740404776)))) (node (node (node (node (lf 4630585349) (lf 102266661453876) (lf 4630585349) (lf 4630585349)) (lf 26940786663461) (lf 7315497029) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 917571) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62125695688745) (lf 1761367) (lf 3227907)) (node (node (lf 972861642219094152) (lf 2080880) (lf 972861642219094152) (lf 972861642219094152)) (lf 4501284809600976371738) (lf 121510733455517) (lf 3342663)) (node (lf 123705863938201) (lf 811075) (lf 61029808136231) (lf 116558433779736))) (node (node (node (lf 40134926082057) (lf 105565330604086) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 909391) (lf 1007715)) (node (node (lf 10182836929063844724740) (lf 14228774996) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 106114751783085) (lf 119311441764505) (lf 3260687)) (node (lf 121506840682651) (lf 8389042221) (lf 9298167940976408625308) (lf 3211615)) (node (lf 1400999) (lf 116561924391109) (lf 136904835915945) (lf 13423050824))) (node (node (node (lf 112161729937549) (lf 109963645616186) (lf 112161729937549) (lf 112161729937549)) (lf 130303739125901) (lf 123709085524113) (lf 2039929)) (node (node (lf 47832447000599) (lf 117661971955796) (lf 47832447000599) (lf 47832447000599)) (lf 12550840499) (lf 136903761928345) (lf 3244321)) (node (lf 4228128799) (lf 106115691405487) (lf 123709823844560) (lf 3342703)) (node (lf 10773348927599370633253) (lf 44535120453641) (lf 7449960491) (lf 105564391079976))) (node (node (node (lf 3288473609) (lf 116561118134336) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 51132995624981) (lf 68727664902236)) (node (node (lf 1253401) (lf 126458870415456) (lf 1253401) (lf 1253401)) (lf 34638307581975) (lf 120960977617050) (lf 3244349)) (node (lf 53330676293663) (lf 9371810785588483047582) (lf 59930162274341) (lf 15033171975)) (node (lf 56628003282983) (lf 745549) (lf 68726792429613) (lf 102266124582956)))) (node (node (node (node (lf 2508919334607006007301) (lf 12080242740) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 26391030841380) (lf 15906513101) (lf 62129856716849)) (node (node (lf 1812127763) (lf 13422420040) (lf 1812127763) (lf 1812127763)) (lf 62125695672361) (lf 531476438915366982) (lf 3293443)) (node (lf 50031738707987) (lf 104466155454618) (lf 123709890928797) (lf 3260747)) (node (lf 106113677861009) (lf 55531042054213) (lf 531485236082032678) (lf 126454038577176))) (node (node (node (lf 92919001391241) (lf 13893025846) (lf 92919001391241) (lf 92919001391241)) (lf 102816082665643) (lf 1712209) (lf 811059)) (node (node (lf 117108525703317) (lf 15301640271) (lf 117108525703317) (lf 117108525703317)) (lf 106114751766673) (lf 136903762043081) (lf 3227925)) (node (lf 121506840682645) (lf 1423205656265392172) (lf 12913153249393756454942) (lf 3342687)) (node (lf 1017911383730471076) (lf 1630279) (lf 128108474212521) (lf 14362574934))) (node (node (node (lf 647185) (lf 117660227125306) (lf 647185) (lf 647185)) (lf 792728653582860428) (lf 6107603027) (lf 16712007896)) (node (node (lf 47832447049751) (lf 14227996756) (lf 47832447049751) (lf 47832447049751)) (lf 1532083) (lf 9150593986187843141784) (lf 3227941)) (node (lf 6375596055) (lf 106115691372703) (lf 1013430876934635680) (lf 10200743943)) (node (lf 12148088997) (lf 43985364631560) (lf 62129722712165) (lf 13892911144))) (node (node (node (lf 5436219409) (lf 126456722931776) (lf 5436219409) (lf 5436219409)) (lf 12819243183) (lf 50583239802900) (lf 16980476124)) (node (node (lf 18143619751945) (lf 17047486560) (lf 18143619751945) (lf 18143619751945)) (lf 531454995955236886) (lf 68725718605909) (lf 3162431)) (node (lf 53330676293649) (lf 35738356162593) (lf 59380406452260) (lf 2080775)) (node (lf 10847144907794660253702) (lf 876611) (lf 139104127590573) (lf 11543371820)))) (node (node (node (node (lf 581639) (lf 123157382692916) (lf 581639) (lf 581639)) (lf 97318121824421) (lf 15906611405) (lf 508967238280806448)) (node (node (lf 1220629) (lf 123158724870216) (lf 1220629) (lf 1220629)) (lf 35737416572945) (lf 118761685926086) (lf 3211529)) (node (lf 102815008792731) (lf 4362559533) (lf 139103053717709) (lf 3211601)) (node (lf 8264866511433774596240) (lf 55531042021381) (lf 1071984270166999238) (lf 17046896664))) (node (node (node (lf 92369178460297) (lf 125356540198966) (lf 92369178460297) (lf 92369178460297)) (lf 3020251173) (lf 62128917192777) (lf 1728691)) (node (node (lf 116558702772373) (lf 917583) (lf 116558702772373) (lf 116558702772373)) (lf 1466419) (lf 136904298930389) (lf 3277079)) (node (lf 8117288054694580748428) (lf 35738356244511) (lf 53332690051153) (lf 3244397)) (node (lf 55528357437477) (lf 98531217821735768159698950) (lf 1049465172316979368) (lf 1278064))) (node (node (node (lf 647215) (lf 12483166266) (lf 647215) (lf 647215)) (lf 1062946280693858444) (lf 6107586579) (lf 8389615707)) (node (node (lf 118208171548823) (lf 123159664394326) (lf 118208171548823) (lf 118208171548823)) (lf 29140413874196) (lf 6241869907) (lf 3309863)) (node (lf 12819112095) (lf 105015911309487) (lf 7181492323) (lf 12080021511)) (node (lf 15369412773) (lf 114912455598217) (lf 59930565189677) (lf 125355600674856))) (node (node (node (lf 11879456909) (lf 17047224384) (lf 11879456909) (lf 11879456909)) (lf 12819226791) (lf 119311307530437) (lf 17114710206)) (node (node (lf 17593863929864) (lf 138553766936676) (lf 17593863929864) (lf 17593863929864)) (lf 104465887019158) (lf 68725718556749) (lf 3350935)) (node (lf 88521357631641) (lf 12953567408) (lf 1062977070778040516) (lf 98966247473176)) (node (lf 100617059377319) (lf 1794253) (lf 130307430383788) (lf 123156845821996))))) (node (node (node (node (node (lf 1161964988953313284) (lf 138550008840236) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 127005875364007) (lf 6241787981) (lf 62129856897071)) (node (node (lf 11879587985) (lf 14362001475) (lf 11879587985) (lf 11879587985)) (lf 35737416622125) (lf 972894631594852500) (lf 3187075)) (node (node (lf 720660063086346376) (lf 17047535718) (lf 720660063086346376) (lf 720660063086346376)) (lf 4228341811) (lf 139103322218715) (lf 3211591)) (node (lf 123708011454623) (lf 565315) (lf 1062977070777794724) (lf 109961363914776))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915957384) (lf 663631) (lf 974947)) (node (node (lf 46730922074117) (lf 138551887888456) (lf 46730922074117) (lf 46730922074117)) (lf 91882494582086001678942224) (lf 123709622509781) (lf 3162383)) (node (lf 119859250970779) (lf 4362510381) (lf 8265136760400524181660) (lf 3195229)) (node (lf 1400997) (lf 125907840344261) (lf 128108608659657) (lf 12483526714))) (node (node (node (lf 1207006484530069517) (lf 17047142454) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 97318390292621) (lf 101553901283135817486237712) (lf 7986798679)) (node (node (lf 47830433718291) (lf 16913129596) (lf 47830433718291) (lf 47830433718291)) (lf 3691405331) (lf 136904298930377) (lf 3326235)) (node (lf 1302559) (lf 11732417495893935505438) (lf 53332622934048) (lf 3244399)) (node (lf 55528357404677) (lf 1646665) (lf 8255283307) (lf 98967321215016))) (node (node (node (lf 113261375897744) (lf 109964048269376) (lf 113261375897744) (lf 113261375897744)) (lf 3154468903) (lf 119861130461395) (lf 8389615725)) (node (node (lf 117659959230615) (lf 138552827412566) (lf 117659959230615) (lf 117659959230615)) (lf 12148048020) (lf 14832853203) (lf 3178801)) (node (lf 1318945) (lf 140200551833775) (lf 1876069) (lf 1695751)) (node (lf 1026919682631073957) (lf 8560262142083443769480) (lf 68727060930605) (lf 17047027752)))) (node (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 22542605918217) (lf 7315628109) (lf 139654017630414)) (node (node (lf 1543675923) (lf 16643981379) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 52232641470535) (lf 3252619)) (node (node (lf 972865490711134344) (lf 138555109113976) (lf 972865490711134344) (lf 972865490711134344)) (lf 105015911211163) (lf 139103053766813) (lf 3162443)) (node (lf 106113677893777) (lf 1613893) (lf 531485236082262086) (lf 117657945423896))) (node (node (node (lf 79790579942186610048679940) (lf 12214362166) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1342104577880981547) (lf 1712335) (lf 1007699)) (node (node (lf 10182981044251920580612) (lf 14362001487) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106114751783081) (lf 123709622509769) (lf 3293455)) (node (lf 86322065875085) (lf 1423172670513905708) (lf 53332690034775) (lf 3244383)) (node (lf 1466535) (lf 125358017413317) (lf 128108608430249) (lf 1278031))) (node (node (node (lf 139271) (lf 12482895930) (lf 139271) (lf 139271)) (lf 97318390243469) (lf 941365585509941392) (lf 16712007896)) (node (node (lf 30238650327059) (lf 123159530176596) (lf 30238650327059) (lf 30238650327059)) (lf 1482931) (lf 9150593986187843240136) (lf 3326241)) (node (lf 6375612447) (lf 106115691405471) (lf 123709823844512) (lf 3252619)) (node (lf 10773348923201055662084) (lf 44535120437257) (lf 7181459499) (lf 11274838056))) (node (node (node (lf 5435957257) (lf 117660629778496) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 46734814781461) (lf 16980476124)) (node (node (lf 18143619768341) (lf 15033303136) (lf 18143619768341) (lf 18143619768341)) (lf 279253416822489110) (lf 1810525) (lf 3277117)) (node (lf 35736342700049) (lf 1581121) (lf 59380406698052) (lf 15301640199)) (node (lf 56628540153895) (lf 876621) (lf 110016382146554406048989228) (lf 105564659515436)))) (node (node (node (node (lf 73735) (lf 13893009460) (lf 73735) (lf 73735)) (lf 22542538801160) (lf 14832738501) (lf 62129722499121)) (node (node (lf 3422740499) (lf 13893173320) (lf 3422740499) (lf 3422740499)) (lf 35737416605713) (lf 531476438915366934) (lf 3326211)) (node (lf 1270046982769172498) (lf 104466155389082) (lf 139103322218701) (lf 3293515)) (node (lf 123705863905425) (lf 46734143692805) (lf 131407277777095) (lf 10201464856))) (node (node (node (lf 110511187435657) (lf 116560447045686) (lf 110511187435657) (lf 110511187435657)) (lf 12550774955) (lf 53331750395977) (lf 679987)) (node (node (lf 117110136316053) (lf 15302516836) (lf 117110136316053) (lf 117110136316053)) (lf 106114751733905) (lf 119311441666201) (lf 3277077)) (node (lf 121506840682637) (lf 1564735) (lf 12913153249393488019486) (lf 3228003)) (node (lf 1351717) (lf 56630687899719) (lf 136904835670185) (lf 15033663584))) (node (node (node (lf 253959) (lf 123157785346106) (lf 253959) (lf 253959)) (lf 1062946280693907620) (lf 5704933395) (lf 16712007896)) (node (node (lf 84023517438318590189256710) (lf 136353669906516) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 9150593986187708924056) (lf 3309861)) (node (lf 6375858207) (lf 140200686117047) (lf 1859683) (lf 1277959)) (node (lf 15369314469) (lf 43985364615176) (lf 68727060930667) (lf 116559507521576))) (node (node (node (lf 2951695242168969035784) (lf 12885819456) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 16040468655) (lf 46734747664404) (lf 16980476124)) (node (node (lf 17593863946260) (lf 126459138850916) (lf 17593863946260) (lf 17593863946260)) (lf 531458844581478422) (lf 53332555767885) (lf 3211583)) (node (lf 10625612834976808763408) (lf 4362477601) (lf 130307497681093) (lf 10470227992)) (node (lf 10847144912193109417990) (lf 876635) (lf 130307497500845) (lf 13892943916)))) (node (node (node (node (lf 1122313) (lf 125356405981236) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 14832738445) (lf 508967238280806448)) (node (node (lf 29138736029715) (lf 125357748158536) (lf 29138736029715) (lf 29138736029715)) (lf 62126769446953) (lf 118761685926038) (lf 3227913)) (node (lf 120407194837147) (lf 8389140539) (lf 121510330736797) (lf 3244369)) (node (lf 8265006124671624773784) (lf 97926090784102505085681668) (lf 1071984270166999206) (lf 11275567144))) (node (node (node (lf 109961364504713) (lf 126456051843126) (lf 109961364504713) (lf 109961364504713)) (lf 3288703013) (lf 53331750363153) (lf 15168323762)) (node (node (lf 116560313385109) (lf 1695856) (lf 116560313385109) (lf 116560313385109)) (lf 3691421747) (lf 123709622493337) (lf 3326231)) (node (lf 990879889489084564) (lf 35738356211759) (lf 53332690051105) (lf 3309933)) (node (lf 29139809902597) (lf 127008023060679) (lf 1117020816129196200) (lf 16644276344))) (node (node (node (lf 9961593105864873607174) (lf 136351925076026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 102157552558725185994768402) (lf 8389615675)) (node (node (lf 118209782161559) (lf 125358687682646) (lf 118209782161559) (lf 118209782161559)) (lf 12148162724) (lf 8255152219) (lf 3326247)) (node (lf 10671579287) (lf 105015911309471) (lf 13060772241828668530754) (lf 12214255623)) (node (lf 99517413531813) (lf 8560262142083443769540) (lf 68727060930661) (lf 126455112319016))) (node (node (node (lf 14026940557) (lf 13422362691) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 117112149942421) (lf 2089150)) (node (node (lf 88520954929301) (lf 17047519332) (lf 88520954929301) (lf 88520954929301)) (lf 100617260679318) (lf 12839366271999406669900) (lf 3178821)) (node (lf 106113677910173) (lf 12953567392) (lf 1062977070778040484) (lf 100065759117336)) (node (lf 127005338443943) (lf 1794255) (lf 138554371571884) (lf 125355869110316))))) (node (node (node (node (node (lf 1409359877) (lf 17047060524) (lf 1409359877) (lf 1409359877)) (lf 1035927981531660455) (lf 7315529805) (lf 13503521126143666798638)) (node (node (lf 14027071633) (lf 15033172035) (lf 14027071633) (lf 14027071633)) (lf 62125695688749) (lf 990909030104334484) (lf 3195139)) (node (node (lf 7969714099905612644488) (lf 16643981424) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4228341803) (lf 123709890977949) (lf 3227975)) (node (lf 88521223381137) (lf 581699) (lf 1892455) (lf 10201194520))) (node (node (node (lf 40133852274697) (lf 17047126068) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881915941000) (lf 647239) (lf 974931)) (node (node (lf 46732801155093) (lf 17047289928) (lf 46732801155093) (lf 46732801155093)) (lf 91882494649641645491191824) (lf 119311441764553) (lf 3211535)) (node (lf 88521223397525) (lf 8389140533) (lf 9298167940976811344028) (lf 3244381)) (node (lf 1466533) (lf 125908377215173) (lf 128108608659625) (lf 12886179904))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 130304007577771) (lf 123709085556937) (lf 7986798647)) (node (node (lf 30238650343447) (lf 2080847) (lf 30238650343447) (lf 30238650343447)) (lf 3959840787) (lf 123709622395033) (lf 3178785)) (node (lf 2214846491) (lf 11732417495893667069982) (lf 53332622835744) (lf 3285391)) (node (lf 55528894275589) (lf 44535120453701) (lf 7449960547) (lf 100066832859176))) (node (node (node (lf 1187857) (lf 12885549120) (lf 1187857) (lf 1187857)) (lf 7449468971) (lf 1744981) (lf 8389615709)) (node (node (lf 963870386419859607) (lf 17047404630) (lf 963870386419859607) (lf 963870386419859607)) (lf 1499191) (lf 14832853147) (lf 3309873)) (node (lf 35736342749209) (lf 140200551833759) (lf 59930162520133) (lf 14227767303)) (node (lf 1368103) (lf 8560262142083443753096) (lf 62129722466349) (lf 98967589650476)))) (node (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 26940786663433) (lf 14027432133) (lf 131407076245678)) (node (node (lf 3422724115) (lf 16912449603) (lf 3422724115) (lf 3422724115)) (lf 35737416605737) (lf 52232641372183) (lf 3260675)) (node (node (lf 972865490711117960) (lf 17047683192) (lf 972865490711117960) (lf 972865490711117960)) (lf 855786745484361882) (lf 123709890928845) (lf 3195211)) (node (lf 123705863938193) (lf 46734412161093) (lf 531485236082262054) (lf 123155503644696))) (node (node (node (lf 79791760533807327459983364) (lf 109963377180726) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1342130966160048171) (lf 1695943) (lf 1007667)) (node (node (lf 10182981059645083369476) (lf 14362992726) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 106114751766697) (lf 136904298930391) (lf 3326223)) (node (lf 121506572230805) (lf 1423205656265441324) (lf 53332690034719) (lf 3277151)) (node (lf 1466539) (lf 125358554284229) (lf 136904835899593) (lf 1695900))) (node (node (node (lf 253969) (lf 13893058618) (lf 253969) (lf 253969)) (lf 130304007577765) (lf 1728595) (lf 2040040)) (node (node (lf 47830836371475) (lf 125358553464916) (lf 47830836371475) (lf 47830836371475)) (lf 12550856883) (lf 8265118743802991411352) (lf 3178789)) (node (lf 2080595991) (lf 140200686117051) (lf 123709823778976) (lf 3187075)) (node (lf 10773348927599370608644) (lf 43985364631620) (lf 4501501009324950700074) (lf 109962437656616))) (node (node (node (lf 3288604689) (lf 123158187999296) (lf 3288604689) (lf 3288604689)) (lf 11879702699) (lf 51132995510293) (lf 2072812)) (node (node (lf 13745439023113) (lf 136354475212896) (lf 13745439023113) (lf 13745439023113)) (lf 531458844581576742) (lf 53332555817045) (lf 3309885)) (node (lf 53328528744465) (lf 4362592305) (lf 59380406698020) (lf 917511)) (node (lf 56628540203047) (lf 745551) (lf 110016824868412175078228012) (lf 11543273516)))) (node (node (node (node (lf 188423) (lf 116560312827956) (lf 188423) (lf 188423)) (lf 26391030841352) (lf 15906480325) (lf 62129789829200)) (node (node (lf 5570224147) (lf 116561655005256) (lf 5570224147) (lf 5570224147)) (lf 62126769446957) (lf 531472590289027094) (lf 3350935)) (node (lf 1270064574955216914) (lf 102816283967642) (lf 123709890863261) (lf 3342667)) (node (lf 123708011454617) (lf 55530236715013) (lf 131407277777063) (lf 136349643374616))) (node (node (node (lf 110512261177481) (lf 117659958689846) (lf 110512261177481) (lf 110512261177481)) (lf 102266259734699) (lf 62127843418185) (lf 549504032302579762)) (node (node (lf 117110136348821) (lf 15435874383) (lf 117110136348821) (lf 117110136348821)) (lf 797232803100295312) (lf 136903762043033) (lf 3211543)) (node (lf 121506572181645) (lf 35738356244535) (lf 12913148743045081579550) (lf 3178861)) (node (lf 29140078370853) (lf 98530627489893313900199942) (lf 1117020816129425608) (lf 15302099044))) (node (node (node (lf 385055) (lf 125356808634426) (lf 385055) (lf 385055)) (lf 1062946280693907596) (lf 6107619411) (lf 16712007896)) (node (node (lf 84023517546408279781031942) (lf 138552693194836) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187605) (lf 1794139) (lf 3211559)) (node (lf 10805829787) (lf 140200686117039) (lf 6913040483) (lf 11274616839)) (node (lf 12148121765) (lf 114912455614661) (lf 62129722712109) (lf 117659019165736))) (node (node (node (lf 9731940489) (lf 136352327729216) (lf 9731940489) (lf 9731940489)) (lf 12819226795) (lf 414377900465750036) (lf 16980476124)) (node (node (lf 13745371906056) (lf 15301738596) (lf 13745371906056) (lf 13745371906056)) (lf 105015642742935) (lf 68725987057749) (lf 3277119)) (node (lf 10625756950164884619280) (lf 35738289045536) (lf 130307766132933) (lf 92369177608216)) (node (lf 12282306727) (lf 12175328519692063703106) (lf 139104127393965) (lf 116559775957036)))) (node (node (node (node (lf 22541666164741) (lf 126455917625396) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 15906480269) (lf 62129789599792)) (node (node (lf 46730922074131) (lf 126457259802696) (lf 46730922074131) (lf 46730922074131)) (lf 62125695639569) (lf 972895731106496662) (lf 3293449)) (node (lf 120409073885339) (lf 3959857197) (lf 139103053717661) (lf 3260753)) (node (lf 8265006124671624773776) (lf 97926681079912863791333380) (lf 1044962122311188646) (lf 11544002604))) (node (node (node (lf 109962438246537) (lf 12214730806) (lf 109962438246537) (lf 109962438246537)) (lf 7315267629) (lf 62127843385361) (lf 8121147495)) (node (node (lf 1237015) (lf 16643981391) (lf 1237015) (lf 1237015)) (lf 3959857203) (lf 136903762026697) (lf 3195163)) (node (lf 990879889489084556) (lf 35738356211743) (lf 53332689952801) (lf 3342701)) (node (lf 55528894308389) (lf 117661570236615) (lf 1117020815994978472) (lf 16912711804))) (node (node (node (lf 1302673) (lf 138550948364346) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 14430150867) (lf 8255266875)) (node (node (lf 118209782210711) (lf 126458199326806) (lf 118209782210711) (lf 118209782210711)) (lf 12148162708) (lf 6376087635) (lf 3244331)) (node (lf 12819095707) (lf 140200551866551) (lf 15504023779) (lf 12482723847)) (node (lf 125905692598437) (lf 7969930299079227113608) (lf 62129722662989) (lf 11275206696))) (node (node (node (lf 10805715081) (lf 647235) (lf 10805715081) (lf 10805715081)) (lf 8781505959783715651750) (lf 121510599237781) (lf 17114710206)) (node (node (lf 84122774184073) (lf 15435956326) (lf 84122774184073) (lf 84122774184073)) (lf 104465886920854) (lf 12839492374438441861196) (lf 3195205)) (node (lf 123705863954589) (lf 106115624206496) (lf 8707908163813707907236) (lf 102264782405656)) (node (lf 127005875314855) (lf 14631420108) (lf 1957999) (lf 126455380754476))))) (node (node (node (node (node (lf 2483101701) (lf 100067638165556) (lf 2483101701) (lf 2483101701)) (lf 1384489) (lf 6241755205) (lf 13503516619794991923246)) (node (node (lf 14027202705) (lf 15301640259) (lf 14027202705) (lf 14027202705)) (lf 35737416622121) (lf 990910679573102740) (lf 3219847)) (node (node (lf 972865490711134356) (lf 16912449648) (lf 972865490711134356) (lf 972865490711134356)) (lf 8254906427) (lf 139103053766869) (lf 3260743)) (node (lf 106113677893785) (lf 680003) (lf 61029808365607) (lf 13892780056))) (node (node (node (lf 40134926016521) (lf 102266795671606) (lf 40134926016521) (lf 40134926016521)) (lf 1400875) (lf 778319) (lf 974899)) (node (node (lf 46732801122309) (lf 14227767375) (lf 46732801122309) (lf 46732801122309)) (lf 97318524526761) (lf 136903762043093) (lf 3244303)) (node (lf 88521223397517) (lf 8389140525) (lf 9298154428528259072156) (lf 3277149)) (node (lf 1859749) (lf 125908377247941) (lf 136904835915977) (lf 1278019))) (node (node (node (lf 112711552966797) (lf 12482797626) (lf 112711552966797) (lf 112711552966797)) (lf 130303739125925) (lf 123709085556881) (lf 7986667575)) (node (node (lf 47830836387863) (lf 2080975) (lf 47830836387863) (lf 47830836387863)) (lf 12282405043) (lf 136904298930329) (lf 3211553)) (node (lf 2214846487) (lf 106115691405495) (lf 53332488618016) (lf 3309935)) (node (lf 10773132750418941878276) (lf 40136939708425) (lf 8255299691) (lf 102265856147496))) (node (node (node (lf 2214731785) (lf 13893107776) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 51132995625029) (lf 8389501021)) (node (node (lf 117659959279767) (lf 125359358771296) (lf 117659959279767) (lf 117659959279767)) (lf 34638307680295) (lf 14698569883) (lf 3178813)) (node (lf 53328528793625) (lf 7084410014100092207262) (lf 55531981545509) (lf 14362001415)) (node (lf 30239724216359) (lf 647245) (lf 68726792429645) (lf 100067101294636)))) (node (node (node (node (lf 4630814725) (lf 109963242962996) (lf 4630814725) (lf 4630814725)) (lf 26940786647049) (lf 14832771277) (lf 139654017433774)) (node (node (lf 5570207763) (lf 2080835) (lf 5570207763) (lf 5570207763)) (lf 26941055115281) (lf 65427317907479) (lf 3285391)) (node (node (lf 1269787) (lf 17047715964) (lf 1269787) (lf 1269787)) (lf 104466155454634) (lf 139103322218709) (lf 3244363)) (node (lf 123708011454621) (lf 55530505183301) (lf 531481387455791142) (lf 125354526933016))) (node (node (node (lf 79791760605864921497911300) (lf 12214460470) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745468587) (lf 1958095) (lf 811091)) (node (node (lf 99516339658901) (lf 15033172047) (lf 99516339658901) (lf 99516339658901)) (lf 97318390276241) (lf 123709622509721) (lf 3178773)) (node (lf 88521223348365) (lf 1423205655862738988) (lf 53332690001951) (lf 3318163)) (node (lf 1859755) (lf 125358554316997) (lf 136904835899561) (lf 14228357204))) (node (node (node (lf 385041) (lf 116560715481146) (lf 385041) (lf 385041)) (lf 130304007577741) (lf 5839167571) (lf 2040024)) (node (node (lf 47832446984211) (lf 126458065109076) (lf 47832446984211) (lf 47832446984211)) (lf 1499315) (lf 9150562459341049888920) (lf 3195173)) (node (lf 4228112407) (lf 106115691372719) (lf 123709555343520) (lf 3219847)) (node (lf 11611218085) (lf 40136872591368) (lf 1941613) (lf 11274936360))) (node (node (node (lf 5436088337) (lf 125357211287616) (lf 5436088337) (lf 5436088337)) (lf 11879702695) (lf 50583239802948) (lf 2072796)) (node (node (lf 18143619768329) (lf 138553498501216) (lf 18143619768329) (lf 18143619768329)) (lf 531458844581576726) (lf 68725987057755) (lf 3326269)) (node (lf 53330676293657) (lf 4362592289) (lf 55531914428452) (lf 16912449543)) (node (lf 10846928735012546469894) (lf 876623) (lf 139104127590605) (lf 109962706092076)))) (node (node (node (node (lf 319495) (lf 117659824472116) (lf 319495) (lf 319495)) (lf 26391030824968) (lf 13758931085) (lf 62129789829168)) (node (node (lf 3025491222364862709779) (lf 117661166649416) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62125695672337) (lf 531476438915268630) (lf 3178761)) (node (lf 1270064576834289691) (lf 4362559541) (lf 139103322218653) (lf 3178833)) (node (lf 123708011454609) (lf 55531042086981) (lf 131407143297191) (lf 138548666662936))) (node (node (node (lf 110512261243017) (lf 123157516910646) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 62128917192781) (lf 1859795)) (node (node (lf 98966516727957) (lf 15436734566) (lf 98966516727957) (lf 98966516727957)) (lf 864788446912512144) (lf 123709622493385) (lf 3227927)) (node (lf 720662262378037388) (lf 35738356244527) (lf 1843297) (lf 3195245)) (node (lf 24741763391493) (lf 98531217785703672605851654) (lf 1117020816129425576) (lf 15436316774))) (node (node (node (lf 647199) (lf 126456320278586) (lf 647199) (lf 647199)) (lf 1062944631225090188) (lf 5839151123) (lf 8389615723)) (node (node (lf 100615985504407) (lf 17047388244) (lf 100615985504407) (lf 100615985504407)) (lf 3557072917) (lf 6376104027) (lf 3227943)) (node (lf 10805829783) (lf 140200686117023) (lf 7181475939) (lf 11543085063)) (node (lf 15369347237) (lf 110514274869385) (lf 68726792478821) (lf 123156577386536))) (node (node (node (lf 10805715085) (lf 138551351017536) (lf 10805715085) (lf 10805715085)) (lf 16040452267) (lf 50583239688212) (lf 2089198)) (node (node (lf 17593863946248) (lf 136354743648356) (lf 17593863946248) (lf 17593863946248)) (lf 104465887019174) (lf 68725987057741) (lf 3309887)) (node (lf 10625756967207516225552) (lf 106115624206496) (lf 130307766132901) (lf 94568200896536)) (node (lf 15503532199) (lf 1695949) (lf 138554371768524) (lf 117659287601196)))) (node (node (node (node (lf 40133852209157) (lf 12080513076) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 8707854109071898083468) (lf 62129655382064)) (node (node (lf 46732801122323) (lf 13422690376) (lf 46732801122323) (lf 46732801122323)) (lf 62126769446929) (lf 118761685827734) (lf 3326217)) (node (lf 102265185861787) (lf 8389091381) (lf 139103053652125) (lf 3342673)) (node (lf 8265006124671490523280) (lf 97926681115943859833552900) (lf 1071983720075411622) (lf 12080873524))) (node (node (node (lf 109962438312073) (lf 136351656640566) (lf 109962438312073) (lf 109962438312073)) (lf 3020201997) (lf 62128917192721) (lf 8121147479)) (node (node (lf 17044108140563) (lf 16644694136) (lf 17044108140563) (lf 17044108140563)) (lf 3557187603) (lf 119311307448473) (lf 3244315)) (node (lf 990878240020267148) (lf 34638576148527) (lf 53332555735073) (lf 3162479)) (node (lf 55528088969221) (lf 126457663258823) (lf 7449976939) (lf 2080924))) (node (node (node (lf 1433745) (lf 17047175226) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 14698586323) (lf 8255135803)) (node (node (lf 100066162573463) (lf 14362214486) (lf 100066162573463) (lf 100066162573463)) (lf 99517749035156) (lf 8255168603) (lf 3309867)) (node (lf 12819095703) (lf 140200551866543) (lf 1876195) (lf 12885426183)) (node (lf 125906229469349) (lf 8560226109437932765320) (lf 62129722662957) (lf 136350717116456))) (node (node (node (lf 11879456905) (lf 1695811) (lf 11879456905) (lf 11879456905)) (lf 1450033) (lf 990910679573217476) (lf 17114710206)) (node (node (lf 119307280507029) (lf 136354877866086) (lf 119307280507029) (lf 119307280507029)) (lf 855784546461073558) (lf 12839492372788973043788) (lf 3227973)) (node (lf 106113677910169) (lf 106115624206496) (lf 1044961022799544484) (lf 105563317338136)) (node (lf 15503581351) (lf 1679437) (lf 62129856929895) (lf 11543642156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbba488c3a508fd 0x14bc19e84930c66 0x180c2c6491381a2 0x147c1fe491583da) (w 0x125248cc50b122f 0x2476323891b8192 0x2154427839108dd 0x63c1be491f9092)) (q (w 0x6340be80629243 0x1a8c3a686e29247 0x2496287866a8dc7 0xfd4344874b0e1d) (w 0x24a61cb89278006 0xd9a495c09905c1 0xff2496c05d00be 0xbba497c5030a26))) (q (q (w 0xff2498c4a1017a 0x1a22499c5070a32 0x1a92344c0030d16 0xc02d86850e9e) (w 0x24d6260864e8d17 0x24de12c81a304a9 0xb7249cc01b0111 0xe2c239493b8132)) (q (w 0x60c0cb8062927b 0x25060c58062927f 0x250e1b0804500c5 0x1ab602d86950d59) (w 0x11412c49458e12 0x25262758668928f 0x19142c6863105e1 0x253605a82e09297)))) (q (q (q (w 0x1a5a4a7c1190621 0x16c01786a30e9a 0x254e226863492a3 0x19ea4aac19300c5) (w 0x117424c495786a6 0x145428283fc92b3 0x25760f5858c92b7 0x126a4afc5cf0cd9)) (q (w 0x56c06f496188ba 0x15742d2859a92c7 0x1946260865092cb 0x12024b3c5a10c99) (w 0xccc33d49698a1e 0x25b628e866e92d7 0x18ea499c9330cdd 0x11e42bf496f8abe))) (q (q (w 0x57c07049718c6e 0x1c324b9c2f705f6 0xfd44bac6a50e9e 0x180c2ff897780b6) (w 0x25ee0d3863a92f3 0x11f4337497d85b6 0x25fe253864e88fb 0x23824c0c5a10c95)) (q (w 0x19524c1c4c90966 0x132432a49858b5a 0x26260ed87fa930f 0x87a4c5c5f10ce5) (w 0x19b24c6c1dd0b62 0xab4439498f8be2 0x1d3c35e49918ffe 0x264e27586708d7b))))) (q (q (q (q (w 0x11ca4cac3610621 0x6540824997889e 0xf8420683ae9333 0x117c240499b87c6) (w 0x267e1a6867a933b 0xb6a4d0c2cb05b5 0xaac03149a383a2 0x269e16782fa934b)) (q (w 0x56403149a983ea 0x18a4d6c2711357 0xaec176434b8696 0x26c61a98678935f) (w 0xb624d9c5550add 0xd8443c49b58576 0x26e61d2857e936f 0x19fa32ac4bd0ca9))) (q (q (w 0xeec24e49bb8b2e 0x1c1e3a28706937b 0x8824dfc67b11e1 0x104c33549c183fa) (w 0xd9417c49c3882a 0x264e2e78992938b 0xb6a4e3c55d0afd 0xeec3ea49c983aa)) (q (w 0x272e31e863f0fb6 0xb824e6c5f10af5 0x15742bc49cf83aa 0x274e4da87c493a3) (w 0x275619183251005 0x18a4ebc3250f2d 0x13d42a341f983f2 0xd541ab806293b3)))) (q (q (q (w 0x1fa24eec37b13b7 0x1ef24efc323062e 0x8c418949339266 0x18dc24049e180c6) (w 0x279628b866e93c7 0xd7c4f3c2d1061d 0xd7417c49e98462 0x27b6275866e93d7)) (q (w 0xde24f7c2a700c5 0xd241a549f18556 0xfd434a87148697 0x147422e84808d2b) (w 0x8cc18a49f38162 0x27de08c831493eb 0x18a4fcc1cf0435 0xd7443c49fb8232))) (q (q (w 0xd7c1b0806293fb 0x28062e5830893ff 0x280e413831d0fcd 0x26fe0c08159137d) (w 0x281647783270ff1 0x1932503c31910b9 0xd641874a098b66 0x1c3638683f49417)) (q (w 0x1282186c2330619 0x173c3394a0d8776 0x28461d28578941f 0x282a4fdc23113f5) (w 0xd6c1884a0b8462 0x282c0318a138232 0x285e119830e942b 0x21b250cc2ad13f1)))))) (q (q (q (q (q (w 0x23da50dc1870312 0x124a50ec821037a 0x19c1ba4a1f889e 0x1740cf4a2180d2) (w 0x9dc187419b8336 0xef20cfc60f04f6 0x187a511c3c10b56 0x289e14f8a25887e)) (q (w 0x15b2514c74f0d09 0x36c4de4a2b8aaa 0x1a0c38583f4945b 0x1c2c3a686fa945f) (w 0xfd4053870b873a 0x196432b847108de 0x18a518c6690c56 0x2562519c08304e6))) (q (q (w 0x118424c4a358776 0x28e6224854c946f 0x15fa51dc45d0c75 0x15741d28a3d8b46) (w 0x290622f8484947f 0x2ac340874d0d5d 0x1d1437a40ab8006 0xa422046af8d52)) (q (w 0x1a0c362871702ea 0x85c133805b0d46 0x732341c06f0422 0xb2416d4a438576) (w 0x291e2728120948b 0xc42524c41907f9 0x2902525c2cd068e 0x7ac1094a418a0e)))) (q (q (q (w 0x293e0f58210949b 0x294600a801705e1 0x2502529c5a50439 0x25061bc838106ae) (w 0x295632281eb05d9 0x15741dd85a30b39 0x296606d82fa94af 0x255252dc43907a1)) (q (w 0xec42cf41818302 0x255630e83cd0bfa 0x3d252ec6290ad9 0xcfc1764a5f8052) (w 0x1a9402d8a6183ce 0x190400186850d0e 0x1a1e16080c1018a 0x1c42531c04704b1))) (q (q (w 0x1c9c347c3f50d1e 0x29960db82168e23 0xbda533c3a70b01 0x10740a04a6983ea) (w 0xdda535c1870ce2 0x2942394a6d84fe 0x29c62d2857a94df 0x193a539c63d1205)) (q (w 0xa407c4a75898e 0x29e61c5847694ef 0xbda53dc4b50c9d 0xe4423b4a7d8666) (w 0x2a061c8899694ff 0x15bc541c62f08e5 0x15542ef856c950b 0x2a260b780f2950f))))) (q (q (q (q (w 0x15c2545c01b042d 0x14ec0794a8d8722 0x2a462aa856a951f 0x210a387c70f07e9) (w 0x10e42a34a938c82 0x2a5e21c83d2952b 0xb8254cc4170b01 0x77c16d4a9b83c2)) (q (w 0x2a7e199837a953b 0x1a1a550c44f08e1 0x2a8e07c80f30046 0x1a8a552c1fd05ed) (w 0x2a9e02d87170e9a 0x13243274aa98886 0x2ab602382569557 0xb72557c5a70c95))) (q (q (w 0x2cc16e4ab1816a 0x1a96352805a9567 0xa84371c6e300b5 0x2ad615480628543) (w 0xecc2c74ab78562 0x2aee0c5834a9573 0x2af6064864705dd 0x23ea55fc1f512e5)) (q (w 0x79410a4ac1837a 0x2b16256864e9587 0x11c2563c0bd0941 0x2a42564c2d90c66) (w 0x6f44da4a918722 0x314060868a9597 0x2b3e3628176959b 0x2b4602d86a30e9a)))) (q (q (q (w 0x194a569c62b08e1 0x13d42384ad58986 0x2b662ac892695af 0x2b642c585ff124d) (w 0xdc1f04adb8726 0x6c0d9821a95bb 0x3e256fc0f905b2 0x18e42414ae1814a)) (q (w 0xc9443c4ae385be 0x217a573c90f15cb 0x18e41704ae98636 0x2bb616582dc95d7) (w 0x231c3df89190cdd 0xbe413c89aa95df 0xca440249ab85f6 0x2bce21d83d095e3))) (q (q (w 0x2bd6463892f0cdd 0x193a57bc2bb05e1 0x130c3274af9897a 0x2bf60de821695f7) (w 0xfd257fc2c905c1 0x117426847158e2a 0x1474580c485090e 0x25d64ba805a9607)) (q (w 0x2922582c2ad06f1 0x2c1e337866d09c6 0x2972584c5610c75 0x13d456b866905ae) (w 0x1a6e3a5869a9617 0x28c2586c0c101e9 0x13d430f84390802 0x2c461b0867a961f))))))) (q (q (q (q (q (q (w 0xbb2589c0c901e9 0x1d2c37f4b158666 0x1d3434080028dff 0x1140c28140962f) (w 0x115429584909633 0x2c7601a82229637 0x94258fc2330361 0x19ea590c1cf0466)) (q (w 0x178c4394b2386ba 0x14a41fc8524964b 0x14a621c861e8a4b 0x2c9e2f485e311e9) (w 0x11ba594c44f0929 0xc40444b2b8c56 0x2cbe4ed867a965b 0x11242a74b318892))) (q (q (w 0xd8c1b280629667 0x269615989a4966b 0x1f6259bc9570efd 0x153a59cc1c1036a) (w 0xd3c0314b319662 0x138c24c434f86a2 0x2cf60af80629677 0x2cfe0c381950a49)) (q (w 0xbe417b80d703f1 0x7742ae857c83f3 0x2d060ee89c68afb 0x15b45a1c2d708e1) (w 0x13ac33486290c56 0x79458a4b458b9e 0xdc2fe821f0cfa 0x2c3c3bf861504fe)))) (q (q (q (w 0x28c423780a50802 0x21e4282886d08e2 0xff4334862b0f4a 0x21bc2d881dd10e6) (w 0x13ac2e78419168a 0x219c43288610786 0xaec32083290fd6 0x27d616889f4962b)) (q (w 0x11ae317846b0add 0x198c5a2c5650c69 0xb5c2358b0b08de 0x148427289f49617) (w 0x11940ee85830826 0x2d263158668968f 0x26d423b84710ad2 0x2c2e32082bb1616))) (q (q (w 0x21b45858b4710dd 0x2c5419487eb0cc2 0x2c56275831f108a 0x2d1e433895b0f49) (w 0x21b258ac829162a 0x16c44378b0b168e 0x2c5641484eb162a 0x1a4c1ce86f90e01)) (q (w 0x19a45a5c0030812 0x11dc238862b08a6 0x21b458589b50376 0x1d7c1e184eb168e) (w 0x2c5c37d4b4d90c2 0x2f400d8108969f 0x21c25a8c2f10426 0x2d440f281eb14ae))))) (q (q (q (q (w 0x11bc227886b0966 0xf0c27582d71696 0xaec32088610ebe 0x1dfc04f80a70132) (w 0x2d464378b4d014a 0x27a4168899500c5 0x151c0b18137008a 0x11bc43c84e50802)) (q (w 0x19a41ff862b0a42 0xc7c4228b511462 0x13ac232866110da 0x219c43288610786) (w 0x1e9404c83290fd6 0x1e94433895b169a 0x2c2c4ad886c932b 0x219c27587a5132a))) (q (q (w 0x27a6227846e932b 0x20a458a89950f91 0x2c5605e82f0932b 0xdf25a6c0a51541) (w 0x2d464ed80630552 0x1e8a598c4ab1661 0xd341be4b5392b6 0x2d5e199837c96ab)) (q (w 0x20d25acc34b10bd 0x14825adc63f0c82 0xc425aec3f707f6 0x2d861688b5f89ca) (w 0x106c09b89fb04a9 0x2d742928b610a42 0x2d8e15d8a5493f7 0x2d844fd84190a41)))) (q (q (q (w 0xc36168830c93f7 0x1fea5b2c34d1009 0x173c3344b67837a 0x11c40d9862b04b2) (w 0x13ac04c81351592 0x4a40bd89e096d3 0x4a62928b5d13f6 0xdda4f0c5cf04b1)) (q (w 0x2da429249fb8316 0x139409b866108ca 0x114044840f0a42 0x149459f82b10066) (w 0x2d62207c66108ca 0x2d745b5c9db063e 0x2db6207866108ca 0x2dbe21f829d0c39))) (q (q (w 0x209a5b8ca5710ad 0x1d143544b73863e 0xd0c357805a8d53 0x2dd6144829d0d5f) (w 0x2db45bbcb3f06f9 0x2de64ca866108ca 0x2d2a186c1190619 0x2a845878009013e)) (q (w 0x85a587cb0b13d2 0x2c3e5508b0f05ae 0x364082812d02c1 0x212c58788510966) (w 0x1f1c42988470eba 0x18c1868b7310b2 0x11945ae85250786 0x13ac18f827f0cc2)))))) (q (q (q (q (q (w 0x2dee18f88529697 0x21425bec063061a 0x21540f281eb16e2 0x212c57e8215161e) (w 0x21643e388470eba 0x18c186831f16e6 0x13ac5be8b4b0036 0x11945ae85250786)) (q (w 0x18a587c27f0cc2 0xaa45874b4b861a 0x2db42078b79055a 0x19842328995167e) (w 0x19842328b76881f 0x1fa45b2837a961f 0x265459f840f063e 0x103e33084650652))) (q (q (w 0x13942908419126d 0xac40228b69026e 0x198423285250316 0x2db64ed885e926f) (w 0x24dc5b54b71863e 0x2dce330846516ba 0x119429282b113f5 0x28bc37d4b778cc2)) (q (w 0x2df65b9837a96f3 0x10dc0d989e11461 0x2c2c05289d91592 0x209c42988471096) (w 0x1194094877d10b2 0x2dcc275831f0cc2 0x58c5b98b770786 0x14945be81310266)))) (q (q (q (w 0x5ec55a866108ca 0x14945b98b7716fa 0x2786330846516ba 0xfd2518c0a508e1) (w 0x15a42e985e10e16 0x18ac228800f0cd2 0x2944da847108ee 0x1fc43f387ff0eee)) (q (w 0x13ac20789e10fda 0x103e19489950786 0x1c2e2628b3f1665 0x153a4f0c0bd020d) (w 0x276c5ac4ab58856 0x1c2c2628b3f156a 0x1c2e18f866108ca 0xfde1fb83fb0a4d))) (q (q (w 0xfee1a688c70695 0x1b3a293c3bb093d 0xc7c42f46cf8e9e 0x11941fb8b6a96b3) (w 0xc7c3d143f78cc2 0x1c2e3858b0e96d7 0xd2c5bbc31f16a5 0x19842328b3f156a)) (q (w 0xaa41588b4b098a 0x295c45b4b4b8e16 0x2f417881e503d6 0x18725bec42d093e) (w 0x2dda5bfc4310bfa 0x2cfc2628ab51696 0x1efa55ac66108ca 0xac455a83f70cf6))))) (q (q (q (q (w 0x20c459843f78e16 0x1c2e3208b5b1526 0xfdc3ce87f312b5 0x2ad62d8858287ef) (w 0x22b40de8b7d1165 0x1f440528b4d136a 0xe02598c2bb0f0e 0x2a844564b4b831e)) (q (w 0x1e1c59880a50956 0x2d2c27582ad12b6 0x2d2e418895a9663 0x2ad43da4b319662) (w 0xe2c33485cf0bb6 0x11c423b81b30c56 0x1dcc3dc80a51592 0x174c2f0869496ef))) (q (q (w 0x114400186690d26 0x11c40dd862b08a6 0x1eac3cd80a51592 0x1dcc3dc87530f4e) (w 0x13ac598869596ee 0x1c2c0c787a09663 0x256c34a470b8c82 0xfdc3858b310fe6)) (q (w 0xca42758995081e 0x103e0ee858287ef 0x250a34ac23304a5 0x2d8443c813706be) (w 0x2d7420c852109ca 0x1a52290c6610a4a 0x21145b4852103ae 0x19842328525063e)))) (q (q (q (w 0x18c4db830c8a43 0x1b12385c2a7055e 0x16c0b986a30e9a 0xadc0f380650d8b) (w 0x1d7c199827105da 0x21e24a1c7c910ca 0x1c2c4a189958cfa 0x148413f861d0bfa)) (q (w 0x15040b1814b10de 0x21cc21c8a951616 0x11942928b5d01d2 0xc7c42282bb0cc2) (w 0x148643684eb0c82 0x5b41fa891512e9 0x2a542e9887102ce 0x21843af89910b4a))) (q (q (w 0x2b32385c64110ca 0x2b8410a816d03ce 0x1c2c3e4802914be 0x173c2c1869504fe) (w 0xe2c1c683930cd2 0x6cc315862f08a2 0x26d456b847710de 0x14843bf80a514fe)) (q (w 0x218c436831f108a 0x1d7c43088651052 0x14861fb832909d6 0x11945ae89370695) (w 0x27ec094470b8cc2 0x11942928b690e16 0xdea385c5210cc2 0xaa4031894382f6)))))))) (q (q (q (q (q (q (q (w 0x14943858b730562 0x1484330846516ba 0x2d7449b8b6c8e17 0x1c2c290866108ca) (w 0xf142484937863e 0x24dc1be49758a82 0x19842328521167e 0x4cc5b8837c936f)) (q (w 0x19a42e78259008a 0x2b2423881b30c56 0x2d744db877d014a 0x198423285250a42) (w 0x4ce38584eb063e 0x24dc18f867d10bd 0x214c21c861d0bfa 0xc7c385884910b2))) (q (q (w 0x4ce099827f07ee 0x4a60c581310251 0x1fa43f5834d161d 0x19fa098c329063e) (w 0x10e430e85218bfa 0xd34098827f0ffe 0xc7c3f487ef15e2 0x4c619487eb0ff2)) (q (w 0x14962d283bf0931 0x1274385c3b114b5 0xa452f80bd0ffe 0x173c2c185250f82) (w 0x113c1c586690fee 0x11dc0d9844d0c56 0x1ddc05289b515ae 0x2c2c3fd813109a6)))) (q (q (q (w 0x4cc3f387f90fde 0x1924232866116ba 0x4c61fb832909d6 0x4c2099c46b08dd) (w 0x231c4ad449d968e 0x19842328b3f16aa 0x18c1a5830c8a4b 0x149446382b10552)) (q (w 0x1144493430d933e 0x2b2423881bb08a6 0x24de4cf87be8a4b 0x21345a9430d861a) (w 0x1274098830d136f 0x224c4ad430d863e 0x224e18f8848893b 0x22da4fdcb4b0f41))) (q (q (w 0xf1c2d288bb15b6 0x190452f80f50fa2 0x22cc1c6887f0842 0x173c2c18ac70722) (w 0xe4433488ad1166 0x113c22984510716 0x11dc0d9844d0c56 0x1e1c0528ac908e2)) (q (w 0x13ac528895b085a 0x127624e82bb0c82 0x1e9c3a985d3124d 0x1144229800f0f56) (w 0x2b2423b838d08e2 0x19a43dc84eb014a 0x1ea405284710c56 0xfdc098849d0ee6))))) (q (q (q (q (w 0x4c44fd84eb061a 0xfde1a6867c861b 0xc343f9895b0261 0xca4186879d0652) (w 0xb341ae8a168263 0x12760988879061b 0x2112456c2cd1429 0x127624e88b7863e)) (q (w 0x11941a3812906f9 0x6f447a41298cc2 0x28560528ac893f7 0x2162563c35316b1) (w 0xc7c3be4adb863e 0x17842e9852495e3 0x149656b862b0cd2 0x211c3ae884b0f8e))) (q (q (w 0x2bc657880a5063e 0x4c40948ac706f1 0x6f43c74129893a 0x176c3344ac78eea) (w 0x18c1a789429617 0xaa4330846516ba 0x4c424e81290562 0x250e01b810c8253)) (q (w 0x256e094886712b5 0xc7c1a3835310bd 0x231c1a74b0f9242 0xac41bd8b3186a6) (w 0x127a587c18f161e 0x2c3c4ad4b3f81b6 0x2112094c1310252 0x106c12a495b93fa)))) (q (q (q (w 0x24dc5b5441b8832 0x2012094c129093a 0x174c3ff449d92ae 0x4a424e87ea961f) (w 0x21e2094c3290262 0x11c1fe413193fe 0x4f41858250968f 0x2d2c02281309697)) (q (w 0x2d760c2813096a7 0x2d2c04c81b31369 0x4a409880451632 0x22dc4338b5d10ce) (w 0xb4418a41319052 0x5640ae813d0486 0x2d762f983fc9697 0x6cc0de825710de))) (q (q (w 0x26408e830b136a 0xabc58c813d0f92 0x2d2c03180450106 0x4a445b827110ce) (w 0x279a098c1311052 0xb4450b430b8492 0x279e12189e6942f 0x4c60988a17116d)) (q (w 0x4a44da81b316a5 0x2d4e3bf80a510ce 0x7941058adf0f91 0x19041768ae1136a) (w 0x2d4c0b180a50576 0x50256fc3330efe 0x1140418b538176 0x2b7c1388b4b00c6)))))) (q (q (q (q (q (w 0x219c094846505a6 0x2d265a48ad695bf 0x248c4368b4b89ea 0xc2c1288b530462) (w 0x26d40d986950b9e 0x219c094846505a6 0x18a185c77f014a 0xb4c5a94695855e)) (q (w 0x21bc0de87c896c3 0x4740318b5d054e 0x219c122831302aa 0x2ad443742458106) (w 0x10e41c58b0b10c6 0x2b5c2a384770c56 0x248c15b886d09ea 0x21cc12282570462))) (q (q (w 0x279c05289b50366 0x2d84041816310ce 0x119456f830b13ce 0x4c445b877f0252) (w 0xb62098c7a51052 0x27f409842458c62 0xbfa098c8b7142e 0x1d34366430b9376)) (q (w 0x1a0600181cb0d02 0x26b245bc04516a5 0xe0409849ad8106 0x26ee27a86688263) (w 0xa4f3c0311431 0x28a435a46858d0a 0x1aa402d49fd8006 0x28661dd8adc8d53)))) (q (q (q (w 0x28a622780c90925 0x163255ac3bb0b31 0x2dfc2a64add8aaa 0x13d45784adf8cfa) (w 0x2d4e4ed8ade95e3 0x183a523c12d148d 0x10bc305460f885e 0x1836217860c8c17)) (q (w 0x2722215c42b0895 0x10bc519444b8596 0x2d861ae867e9467 0x352069c01501a5) (w 0x109c29940d5802a 0x110621184408a67 0xeda1dac0190769 0x641dc43b78032))) (q (q (w 0xae009802a8773 0xba016c0130059 0xe0c1cd402f8026 0xe7e1c1839e8737) (w 0x14d2298c4270a61 0x10a43034535884e 0xe761c1839c8c0f 0x1812221c4230885)) (q (w 0xe242ad46058852 0x116e1c3845a8ab7 0x7ba0f8c01703e1 0x5c0f941ef802e) (w 0x273e16589ce83e7 0x15f2505c2cd1415 0x191448a457d8b4a 0x2da616682f8922b))))) (q (q (q (q (w 0x19ea535c51f14d5 0x4c4a84b6d86ca 0x67e217819e92a3 0x244a56cc38915b1) (w 0x5456649138c8e 0x2dc614d8b74959b 0xa341c4230d05 0x1a3400146938d26)) (q (w 0xe34880028d1b 0x16a348c6a700b5 0x1aac02d46a38d46 0xfd638983f480b7) (w 0x156a22dc72108b5 0x1d34378455b8e66 0x1aae3a6873e8d4f 0x1a82351c74d0d45))) (q (q (w 0x1d3c37e46a18e9e 0x1bf63a787228de3 0x1a12389c74f0e6d 0x1d3c38646858e9e) (w 0x1c163a587048e1b 0x1ada358c74b0d61 0x1d2c36846b78e96 0x1b5e3a586d68da3)) (q (w 0x156a22dc74b08b5 0x1d1438e455b8e96 0x1a363a2868c8e3b 0xa34ec72f0d39) (w 0x1cbc02d40038e5e 0xfd639783f480b7 0x1aea34fc6f90d3d 0x1be436146bb8df2)))) (q (q (q (w 0x1b2e37c86ca8d87 0x1b8236dc6f90db5 0x1be437746e18df2 0x1a4e37c86928ddf) (w 0xeda1dac3850769 0xe141dc43b7870a 0xed621283b48773 0xee21dbc425076d)) (q (w 0x10b41df43b9884a 0xef621683bc877f 0x288a1e0c42d0781 0x191c514442d885a) (w 0x1c863d689328df3 0x1a0a343c0150d0d 0x179c0e546838292 0x2c5c34486cd0e1e))) (q (q (w 0x1c8e15d82ee8397 0x1cbe3cd81bd0f69 0x39a399c6390909 0x1cde08681030952) (w 0xd2c03181190625 0x1f642ed87dc8e7f 0x1d2e2ab86348e8b 0x1cfe15482b10e7d)) (q (w 0x1d36166835d061d 0x1a223a7c20114e5 0x4745254933857e 0x28a6156837e9447) (w 0x18c01882af0435 0xbec17b80d706b2 0x2dce16681cf03ea 0x27860f289e105e1))))))) (q (q (q (q (q (q (w 0x2dd614585d312ed 0x85a5bbc15b01cd 0x17415a4b7d8372 0x2e0620a83a896ff) (w 0x1e8a5c1c57f0af6 0x2e1e3ce8b858632 0x187a5c4c5cf0ad9 0x6e45434b8b852a)) (q (w 0x10944a283b8971b 0x2e3e148861e928b 0x20925c8c96b1579 0x19bc3de4b938cf6) (w 0x2e5e0f38acc972b 0x228a5ccc02914b5 0x192c33789010b4e 0x2e761dd83dc9737))) (q (q (w 0x151a5cfc5cf0c3d 0x10e453b83d308da 0xec424f4ba18052 0x126c23083fc9747) (w 0x2e9e21b8976974b 0x23ba5d4c29b120d 0x241c1c88a970a96 0x2404014898111f2)) (q (w 0xb043cb8a551736 0x7844e34b9b866a 0xe2c1c888f90b42 0x2eae0148a96938f) (w 0x228c47789c7120e 0x238c48084b1095a 0x1e5c5cd8abd14aa 0x271e46a83350582)))) (q (q (q (w 0x2e6e2d384b10c95 0x200a5d6c5df1519 0x208c4e38baf8632 0x1ee24e3c66f10ba) (w 0xa6c3ff4bb18536 0x2ed618b885c9767 0x20824e3c9c70cde 0x20025dbc9c70896)) (q (w 0x271c42d8bb70632 0x271e4e3885b062e 0x11c25dbc1bd05b1 0x12b42a54bb988a6) (w 0x114c06080969777 0x2efe00e8212977b 0x3e407980231599 0x2f0e01482169783))) (q (q (w 0x2f16011816d01f1 0x2f1e11681150611 0x16c35486df0d82 0xe0415889dc9793) (w 0xb2c273897c93bb 0x1e45ca813d0246 0xe041bd89db06ae 0x21dc411890f1186)) (q (w 0x228c1c58baa92fb 0x26042ae84b10afe 0x29416c4b958b42 0x2f2c0d98b949797) (w 0x238c4808bb711f2 0x2e560528abd14aa 0x2e525e6c5550b1d 0x1e5c46a82c112d6))))) (q (q (q (q (w 0xeda5cac85d120e 0x16725e7c6910e0a 0x15742d084c3077a 0x7940f589011302) (w 0xb640de88f905e2 0x2eec47186470192 0x2944878b9511de 0x217448582c112fa)) (q (w 0x271c33788d50f2e 0x271e1d883cc92fb 0x17f42bc85990716 0x157430f861d0b9e) (w 0x2f46218854c972b 0x1c525e9c5fd0c2d 0x15ba5eac4ed09e6 0x9cc3064bd78722))) (q (q (w 0xa442ef852897b3 0x2f665ec867897b7 0x15ea5eec2c705b5 0x18725efc55d0b42) (w 0x5bc1ba4be18872 0xff25f2c29b17c7 0x5bc3d948319062 0x2fa62fe867697cf)) (q (w 0xbec04c80bd01e9 0x8540d981e505be 0x15b25f5c2c7042e 0x204c1fe4bed8372) (w 0x2f0a5f8c5ef17df 0x2f4c33c4bf3836a 0x2fd60148afc97a7 0x2fde00a801301e9)))) (q (q (q (w 0x2d9a5fcc31710b1 0x283c2b64b67836a 0x219e43383fc97f7 0x7945fec0bd05fd) (w 0xdec1a88ab697ff 0x19ec46b4c018702 0xccc2904c038666 0x301e02e82b6980b)) (q (w 0x168c2bc4c0980c2 0x13b42384c0b8746 0x155c2b64c0d88a2 0xeec2cf4c0f8ba2) (w 0x304e4ab890c9823 0x255c4874c15907e 0x26162618984982f 0x305c60cc31710ed))) (q (q (w 0x305e420885d1046 0x2f7460dc1d51005 0x2aba60fc319183b 0x9fc1c04c218986) (w 0x30961a9837a9847 0x307c43b4c27921e 0x210442e8c17184e 0x309e2218544982f)) (q (w 0x25f64be866f182d 0xff260bc5dd0e1d 0x19bc3f047d18fa2 0x1c324bec97d1853) (w 0x303c2b88c2b872e 0x18d42b38472985b 0x6fc3428453185f 0x303c6158a849863)))))) (q (q (q (q (q (w 0xe643424c2b9862 0x30ac31982c508e6 0xa7421f80729857 0xe2431a4c338046) (w 0x15643864c35870e 0x11cc203839c986f 0x1bec342845308e2 0x35261cc6a30d4a)) (q (w 0x27f6227845313fa 0x30aa619c16d1865 0x28c3424c3b981a 0x30fe61d8c3d813a) (w 0x31060b2815101e5 0x310e14c816b06e9 0xe341dc8c370c69 0xf4c1e884530186))) (q (q (w 0x1c140148a5f0872 0x1a943488c390d0a 0x30de6068c3517ee 0x3116402898b11f5) (w 0x400e80d501e9 0x1aa437d86b9073a 0x842623cbf70d46 0xe0c2394c4984fe)) (q (w 0x1c9c27e4c4b870e 0x101c2394c4d8d1e 0xb1461b4c4f88e2 0xa441984c518002) (w 0x17142e0861718a7 0x312c31a8c4f0e1a 0x13cc2a04c55981a 0x312c3424c57886e)))) (q (q (q (w 0xa4410a4c5997ee 0x316e184833105d2 0x45462d82290661 0x316400e80f501aa) (w 0x113c29a8c570e1a 0x312c35e8c0d18aa 0x7462982168453 0x18cc2398685001e)) (q (w 0x312c61d8c510452 0x1cb435286a30dce 0x8a65fb86a90d72 0x18ac32e8c4f0e19) (w 0x303462586a50452 0x159c108422997ee 0xa2430182690ab6 0x10e42b2839c8dcf))) (q (q (w 0x1bec373861d0c2e 0x15961448a2f0e1e 0x15942e285c10c2d 0xa2400082c50c6a) (w 0x7400782168acb 0x10e42e8839c8dcf 0x1bec300861d0c2e 0x1b9c3448b170e1e)) (q (w 0x312c2398c4f0aca 0x15961448bf7181a 0x35261dcc4b0d25 0x314607a821503ce) (w 0x30346258c3b0e29 0x14d46288c57003a 0x30342b2844f08a6 0x1ca435a828917ee))))) (q (q (q (q (w 0x8440dc83309877 0xe7438a86ef04d2 0x1bec23982890dce 0x30346258c4f145e) (w 0x185c2ef833098a3 0x11cc373839d18a2 0x1bec38a86ef0512 0x30346258c4f145e)) (q (w 0x314e134861c98a3 0xa240148439042a 0x30ec3158c5098ab 0x102423b4c3b98aa) (w 0x314621b84f30c3e 0x316621184270a89 0x18d262dc33706e9 0x15a41084a019402))) (q (q (w 0xa2430e861f04d2 0x317e14d837498bb 0x1a3a630c5f111e9 0x13f439386a90c02) (w 0x31963a3860698c7 0x319e201840108ed 0x59462f4c698c3e 0x10a430e4c6b8672)) (q (w 0xb1c16e4c6d8846 0x5400980f698df 0x30d4160882a98e3 0x31ce0148212986b) (w 0xdd263ac5c90611 0x1c3a63bc21701e2 0x1a1434486a50c02 0x844003821498f3)))) (q (q (q (w 0x31366278c4c98f7 0x31f60ea8a6307f9 0x31fe011816b01f1 0x3206148829b0fd5) (w 0x187a641c641100d 0x1e41c04c8597a2 0x2f465e88614990f 0x152a644c63f143d)) (q (w 0x22ec1fe4c8b8956 0x3232647c5ef191b 0xa3c10b4c918bea 0x323e64788f49927) (w 0x276a64ac8a907f9 0x255c4194c97808a 0x326e46183fc9933 0x319c6318bb918f1))) (q (q (w 0x1a92631c6170c3e 0x327630b8c2d04d2 0x1c64352844118a5 0x314e64e85dd0e1a) (w 0x9a4553caa70881 0x1a2264fc6170c3e 0x161c31a8ca1858a 0x1a443a386070c7a)) (q (w 0x25a651c26900b6 0x3bc1628ca58222 0xcdc1ba8c770d12 0x110438d87170d46) (w 0x740118ca30c3a 0xa6c5e18211042e 0x31de32f83f307d2 0x4f41368c070245))))))))) (q (q (q (q (q (q (q (q (w 0x9b60238a63155a 0x1a4c229809d08e5 0x17742e885690e2a 0xcdc132830894c7) (w 0x1a2435182c50222 0x8c220871b0e2e 0x44632f83e90052 0x314c132c45118ed)) (q (w 0x16042e78c62980f 0x1134239838b0dce 0x9b2629c4d50c76 0x157c6298c9b0be6) (w 0xd4c17c426d8596 0x210405e8c53858e 0x11c429f8aa301e6 0x10dc63c8453013a))) (q (q (w 0x22343b786170c3e 0x298c30f843f1182 0x2304446876f037e 0xb1c1a982f6994f) (w 0x1a940f388411953 0x8c64e85dd0e1a 0x303c108821703ca 0x2304446876f194e)) (q (w 0x329e3a08606993b 0x32ae04e80bf01e5 0x303c61685dd0e19 0x3146298840985b) (w 0xd041774cad817a 0x32c60518688995f 0x1a946158cb3813a 0x25145cc4cb58d22)))) (q (q (q (w 0x18f46278473188e 0x8a4312863f0c82 0x157451e4229978a 0x18f423989010716) (w 0x251c0314a3d8c4a 0x173c274811b156e 0x18042b28617089a 0x96c46188c10cba)) (q (w 0x1c3461d49478f7a 0x311e0f4858c9877 0xe8c2c0855d1202 0x185c64d862f0b9e) (w 0x197430089470aca 0x228c51e8c511876 0x22343b7822918aa 0x159647c88771182))) (q (q (w 0x31a251ec63d0b15 0x2ffc10a45e58bca 0x1a9461f8c9e97ff 0x8c3118629072e) (w 0x85c2b6857104d2 0x6e430b8bc30422 0x185a61fc2910bbe 0x79c1784c698c02)) (q (w 0xb0432086910d0e 0x30dc32e87148d0f 0x11c20f4cb78d5a 0x326c2e784310746) (w 0x18044a386170c3a 0x251e62a88a311f2 0x1bec229839d14dd 0x251c38a8a2f0d26))))) (q (q (q (q (w 0x30c24a3ccb718aa 0x5bc62d4c319942 0x328610082fe98b7 0x2a2462f80bd0666) (w 0xb1c31e890102de 0x190442083171046 0xa46518214996f 0x187430f88a30b7e)) (q (w 0x15342a584310956 0x238c3738cb711de 0x1884312863f08e6 0x31ac460888d0ede) (w 0x30da651cc7f0536 0x1a94183801d1856 0x303462f80f90606 0xa6c635816f18b6))) (q (q (w 0x30c4132430398fe 0x1a943488303196a 0x1c52132cc7f18d6 0x18ac32e865f189e) (w 0x11440df8c769863 0x1ab46188cb504ca 0x9961818c7f18d6 0x852618ca6318c5)) (q (w 0x15a430b8c9f0222 0xfa4228847318ba 0x842088c29b1862 0x31ac0888c0f180e) (w 0x27f2088cc7f0536 0xe4410a847303ce 0x31ac088802914be 0x6fc10b41118536)))) (q (q (q (w 0x9940888c07803a 0x9b2088c3030536 0x23e418c880303c2 0x1dbc65183030222) (w 0x208c1b588c1111a 0xa6c3de8c6b062e 0x1e5c63f885d120e 0x30cc62d868a8223)) (q (w 0xb8c0f08bae84cb 0xa6c132426d8132 0x2b7a132c0a3013a 0x6cc171430382ba) (w 0x8c5d7c21715bf 0xc0c031825b0d16 0x230c460888d0ede 0x28c04e80990536))) (q (q (w 0x994477890f0f2e 0x23e461f8803008a 0x4ec0a0804104da 0x22343b781110132) (w 0x31ac18b88231182 0x1e5c42e89070f7a 0x9962af85808223 0x25f4337811111a9)) (q (w 0x190461288408223 0x200c0f0856484db 0x30ec30086170baa 0xb4c64e822911f2) (w 0x21dc460888d0ede 0x8a66068c51121e 0x6ec0de89470f79 0xc7416c88030366)))))) (q (q (q (q (q (w 0x2f141148823057a 0x22343b78c51181a 0x2e5a114c8771182 0xb0417782ed180e) (w 0xdf419983531082 0x200c5a980650562 0x2304446876f187e 0xf3c45143039186)) (q (w 0x295c4a2801d0dce 0x24040f281e7172e 0x295417782ed11c6 0xd4c42082c1157a) (w 0x194158837d0666 0x2304446876f16a6 0x114438645659186 0x187c1ce85d508e6))) (q (q (w 0x29dc07c8441003a 0x1bfc38b8ad10bca 0x179634886a50d46 0x251e461806516a5) (w 0x179454f81e705d9 0x309442082c1128e 0x1dbc46a85651006 0x21dc3cb88c1111a)) (q (w 0x235418188f911de 0x23bc48388770f2e 0x241c487826d0452 0x308c46a879710ee) (w 0xb04177422990ee 0x309407988410292 0x2adc1c04303995a 0x208c18e88030acb)))) (q (q (q (w 0x230c11481430606 0x1e5c43b890f04da 0x30cc5a988ee8453 0x1dbc344868700ca) (w 0x241c46188c1111a 0x50402080a3013a 0x1ef461288410132 0xdf464b88028083)) (q (w 0xc0e461827f0522 0xc0c0208cad195d 0x50461288410582 0x26405288230f7a) (w 0x2354487826d0452 0x10648388770f2e 0xbba114c6cd0399 0x2992136c2ed172e))) (q (q (w 0x17963448303803a 0x19bc42e81110081 0x118431d404192fa 0x1f1c18b87c28223) (w 0x19044ab87c4928f 0x29960208c2892fb 0x22c4443876b12ed 0x30a604c893c953f)) (q (w 0x30c65fb8c4b12ed 0x30ce2ae85a30af5 0x1c3405f86010d45 0x1c6c38c87170d12) (w 0x30de30f86170882 0x303c4bb8cab124d 0x8c61b8289041e 0x29dc07980f9003a))))) (q (q (q (q (w 0x1b1c300870c9877 0x25a300c17715a2 0x1c6c34482c508a6 0x199c53c8580987f) (w 0x7461f4a798b9e 0x51452f80f50882 0x185c0378601028e 0x312c61d46018c3e)) (q (w 0x155c4934c3b98e2 0x15ac628c389187f 0x30ec04e80a308da 0x10a430a4c3b98e2) (w 0x13e461d8c5b8846 0x176c33484f509e2 0x1c5c2204c3b8cb6 0x11dc00e839c98c7))) (q (q (w 0x249a635ca7701f2 0x303c318862f012e 0x3d400e820f0ada 0xa745688147028a) (w 0x2fdc62586010512 0x325e528875a98ef 0x31d264ec6e70739 0x110423986150c66)) (q (w 0x2c5c37d8717073a 0x30e4655814f029a 0x29dc6388c370512 0x3e4011801d01e6) (w 0x53c0a68308986f 0xed42c78606829b 0xa2410686250c5e 0x185430f8473132e)))) (q (q (q (w 0x1c6437d8441073a 0x1c3451787470e06 0x7453b8c3707ea 0x20b261bc0f90046) (w 0x19045ad88371916 0xb840f087e698eb 0x31aa651c2b90582 0x2de66258c0d16f2)) (q (w 0x32b61c3838308dd 0xa74352822d0299 0x1b340e68bc30512 0x1a2458b86850dba) (w 0x315437d8c9c8dbb 0x32d64bb8a2f0512 0x32de21184270a81 0x2fdc23b8c0d1969))) (q (q (w 0xb6a65accb7195a 0x32ee1638cb983b2 0x5160a481450611 0x32f662d8bf70c01) (w 0x32fe14e806f0c3d 0x3d464e86e70db9 0x19a236ec023053a 0x330e27c8cc18bc2)) (q (w 0x172c58b8145159d 0x13c42348635124e 0x30d46618669197e 0x325c051809d0cb6) (w 0x172e19080991946 0x2f145bc81671969 0x92c1bb4acf996e 0x1a24343424b85c6))))))) (q (q (q (q (q (q (w 0x1904160826d0682 0x330c61d8c368d0f 0x19a42788c5b1896 0x30fc2b54b798cb6) (w 0x30de430875f10de 0x25da65ac44d0c75 0x741368341067e 0x314c4194cc58046)) (q (w 0x1d940798aa3017a 0xc22629c8a71102 0x1bdc0608091068a 0x83c02d82c501ea) (w 0x187c62e85c918f2 0x314c0b3853f0c2a 0x303c2ab81bf0ad6 0x21a445388810eca))) (q (q (w 0x7462946f7978a 0xa2430f4c5381f2 0x31760b3853f12ee 0xbc2388c71109f5) (w 0x3e2663c0f5041a 0x13dc2778cc518ba 0x196c33482c1178a 0x79c10a4c5d8c82)) (q (w 0x33144bb8cc98512 0x11646524cc58582 0xb0400e80ef0d0e 0x30cc52d889488b3) (w 0x7ac0f388cf128a 0xa41e746878eca 0x59c06280f6994b 0x333613f86169997)))) (q (q (q (w 0x92e022834f0495 0x333e3b6888912ed 0x33463b8888f12ed 0x30dc669c1e105c5) (w 0x26404e80a308da 0x157c53c4c3790ca 0x784171809919ab 0x3366228846e99af)) (q (w 0xb8266dc06d01f1 0x334c47a4cdd8596 0x334c4024cdf8ffe 0x2d142374ce191f6) (w 0xb04344870f08a2 0x504125883d0c82 0x22ec3b687b90ffe 0x50245dc099195a))) (q (q (w 0x1efc402824b8496 0x1cea671ca93118e 0xa922f5c5eb07ea 0x339602d873b8dca) (w 0x295245dc8b91175 0xc7c4054ce78582 0x6fc5424ce98636 0x78416d4ceb8732)) (q (w 0x11cc0a389fc99db 0x27f61c88a5f14ee 0x33be2b082010b35 0x21141938cd70fd1) (w 0x337604c8cdc99e3 0xba410a4cf383c2 0x218c645886a99eb 0x51c0a58a5f1912))))) (q (q (q (q (w 0x32fc300828915a2 0x1d7c430886516f2 0x13c461b84f510da 0x19a427c83210fd6) (w 0xc6c439865b0636 0x335c3f5460194ca 0xc6c2ed85e310de 0x33de45c8c30986f)) (q (w 0x33e63a987a712ed 0x22d2667c8b9199d 0x10942a9855d147a 0x114c34448b58852) (w 0x32cc656847119d6 0x1b410b4a3d995a 0x8c23b80f90ad2 0x30dc18d88729967))) (q (q (w 0x15aa300ca650c02 0x30ec2ab8c7708da 0x19a427c84f109ea 0x32f261bcc5b0cb6) (w 0x13d41b58b791846 0x196c33484f909e2 0xfc43454c3b87e2 0x92c63a85ca997b)) (q (w 0x1d5c638876b079e 0x6400987630ea6 0x316c27a832106d6 0x196c334846d0132) (w 0x31a61448c688b97 0x1144598b5111f5 0xd041364cfb8282 0x33ea67fc64119fb)))) (q (q (q (w 0x9b2669c14319a6 0x328c3d083330c82 0x1ed455b8cbb06fa 0x334e0a18cd30f5a) (w 0x32ec6518cff0fcd 0xfc465e8cd30ff6 0x8a658b8228997b 0x334e011829d042e)) (q (w 0x28c2e58c69197a 0x30dc61d8099013a 0xc841b582d307e2 0x18bc2c74c3798b6) (w 0x834239863d1877 0x185430f839d0c0e 0x3d41da8441003a 0x52c0a38c8914be))) (q (q (w 0x1d0437d817700aa 0x32fc38186c70e32 0x2de43868a2f18ee 0x13e427884f51896) (w 0x2de662d865b0cd2 0x20aa63bcadf0ae1 0x1e9c1258c350c82 0x249c43fc87f0fda)) (q (w 0x11b463b85cb197b 0x2de404c809d0146 0xc841b58c5b186e 0x196c33484f909e2) (w 0x2de661289088b97 0x18d41608c37907a 0xe4463acb7918ea 0x33ee2ab856b08ce)))))) (q (q (q (q (q (w 0x3e453b801d1871 0xfc41f7836b15a2 0x190441e4c3997ee 0xfbc1608cfc99ff) (w 0x51c53b4cfd87e2 0x3146574d0194be 0x341661b8d038582 0xb04683c33f04d9)) (q (w 0x2982684c3f107de 0x30e461b8d0b8582 0x30e65bc8cff1a0a 0x280267fcb7919fd) (w 0x114c0608091068a 0x1b343538b17058a 0x2cba1a2c3f1039a 0x295c47e43f19166))) (q (q (w 0x24241f8889f11be 0x265c1e98c3703d6 0xdac16983450dce 0x33fc10a81e5042e) (w 0x3d407c806f00da 0x13c02680650046 0x2fdc67d8c39068b 0x1a9e2ab856a87e3)) (q (w 0xfc404c846d19be 0x19044fe8c7487e3 0x312c5fb86230c4a 0xb0402c8d069167) (w 0x341461b8cf713fb 0x30e667588b31896 0xb142298c2f042d 0x1c3c07c868900da)))) (q (q (q (w 0x22cc61c80510046 0xb166258bf719d6 0x30dc1608a6119ed 0xc22459ccff1a0a) (w 0x265c31980d505d2 0x4373811508e6 0x85c10a822d039a 0x1b7c36986c100da)) (q (w 0x1a3c07a80f90d6a 0x134011870d07ea 0xb144598051009e 0x337a459c2d31896) (w 0x22cc04c846d18ee 0x13c427c85cb07e2 0x196c334832109ea 0x154116814487e3))) (q (q (w 0x1b7c37d8c6b02ee 0x1c341fa8a2f0d8e 0x172e0f08580828b 0x22ce3f888b1116a) (w 0x28bc0a286fb0db9 0x1144229838b1166 0x2b3c23884770c66 0x196c5fb8c4b0cce)) (q (w 0x174c2e7836b05a6 0x5162f085e30bb6 0x84a36ec0991979 0x1b740098017039a) (w 0x27416983f50da6 0x1b7604c887f0146 0x20ec0f0855d0b01 0x338c61288390fce))))) (q (q (q (q (w 0x2f0a45ac6410c7a 0x1bec0e6839d1846 0x29861698b170d9a 0x1dac1258ca3192d) (w 0x29843b187530eae 0x1144237838b116a 0x21fc051809d0dba 0x12c669424b8132)) (q (w 0xdf44ed8ce08dbb 0x1fc40a0827f008a 0x92c21087ab18da 0x17840a280990cce) (w 0x196c2e985db0bc6 0x13c416241458b9e 0x179c2eb865b09ea 0x28f4387424b87e2))) (q (q (w 0x11c42288c4b17ee 0x15c02c8cf6858b 0x11c46598451058a 0xfc42f385d70496) (w 0x14c0bb8c708497 0x1c3c36386890096 0x28c04e836b0e1a 0x13c445c809910fe)) (q (w 0x179c2eb865b09ea 0x984108404b8bd2 0x12c45d417784d2 0x179c125809d0146) (w 0xfc432d85e90bae 0x92e22986348097 0x3352162c66707e1 0x108641c87e703c2)))) (q (q (q (w 0x1d8e67e8d090d15 0x84c062825d19c9 0x74373800f01ea 0x10841a28bf70ec6) (w 0x102445985eb16f2 0x189422884530716 0xb1423884770642 0xdac32d8bf71896)) (q (w 0xb1602583f10b9e 0xb1404c832119bd 0x18041f881450096 0xc6c434404b94ca) (w 0x235a0a2c04b14ca 0x13bc27b8c5d0dee 0x19a445388810eca 0x31456842c58cb6))) (q (q (w 0x25021a2c289198e 0xd145a9805f0562 0x232c46b8c53197e 0xdac4538765058a) (w 0x20cc16086410f5e 0x22a419087f51802 0xb1404c89ce858b 0x235a162c3210fea)) (q (w 0x187c29f83f198a6 0x17ae08a8a008843 0x1a44354845b0d82 0x31406080c90666) (w 0x108413f8cc706fa 0x13bc5e28c5d18d2 0x19a445388810eca 0x300441982c10c82)))))))) (q (q (q (q (q (q (q (w 0x22a432d83210fea 0x8c65f80f88843 0xccc00e826c8c03 0x9fc1a2837d01f2) (w 0x1804642834586d6 0x22043b284211196 0x20cc32082c1114e 0x22a419087f51802)) (q (w 0xb1446681e119ba 0x1a1a162c3210fea 0x116407a82150192 0x340c45388810eca) (w 0xbb2210cbc50c82 0x32407783330d0e 0x108413f8cc706fa 0x1d945e28cc507e2))) (q (q (w 0xb042e788a71102 0x9b21f8c6411a06 0x220407c801d1806 0x31ea210c2c1114e) (w 0x108456889fd03ce 0x229c4408765068a 0xd1668182c106d6 0x157461989551129)) (q (w 0x7ac36e88cf0dce 0x854060806f03ca 0x8c14e80f501f2 0x220416983f1068a) (w 0x7842f085d30b9e 0x20cc32085db119a 0x22a42f187f51802 0x23343fa81e119ba)))) (q (q (q (w 0x234416285db0bc6 0x12e532804b028a 0x2d4a0a2c31b0efd 0xdf43cc827f0562) (w 0x452162c7870666 0x89c18480918122 0x7842af82cb0362 0x1a943608c2b0f1e)) (q (w 0x1e143a887810d52 0x5342e48bd0822b 0x22c2f543458582 0x1aa408a86c108d2) (w 0x1e6208ac7850ea2 0x454032829d16a6 0x1dec16282c1068a 0x24208ac7871802))) (q (q (w 0x1b841168309029a 0x79408a87150d86 0x1e3416282ef05da 0x1e0433489bb09e2) (w 0x330c68582c10f0a 0x1ddc600877b0c82 0x24632d87870642 0x2442ed8cd70f1d)) (q (w 0x150a048c3210eee 0x1e4a08ac14702a2 0x12c0a287890122 0x276c412404b94ca) (w 0x1f941bd83810562 0x33a418f88130642 0x2152025ca650096 0x214a048c5db19e2))))) (q (q (q (q (w 0x19a427a81458a9a 0xa6c30f843114ca 0x536025884f108a 0x2740518401124d) (w 0x195c32c847108de 0x187c0a6862b0cca 0x211c3ae829b0122 0x21143be884f1096)) (q (w 0x12c42c804b14ca 0x21546798ace8123 0x13d44dd85db0ba6 0xb0c31a414d9986) (w 0x8340a482f2845b 0x110407a80f30c3e 0x18043548d01018a 0xfd463481d519ba))) (q (q (w 0x211c3ae866909e2 0x19040a68cc31096 0x3374238414d8e3a 0x215434781e108a2) (w 0x53433385db0ba6 0x211c19586eb0dda 0x330c11b82d31096 0x2134600882710b2)) (q (w 0x5361b5877d109e 0x187c27a84310289 0x5162f182910cd2 0x2162162c55717d9) (w 0x213c0a687e9028a 0x53634486e8828b 0x211c3ae82370656 0x1c3a1a2c36b05a6)))) (q (q (q (w 0xa4430f85e50802 0x28c1a287e910b2 0x198c238846f013a 0x18ac33286570cb2) (w 0x1d745328091028a 0x1df4427884b108e 0x114c23940918096 0x214c5a9885e828b)) (q (w 0x9fc158885915e2 0x213419487e90262 0x2444048325108a 0x12e532804b109e) (w 0x2461a0833f0d21 0xd1640785a71039 0x26ea1f8c1d517b9 0x10dc4bc44218bb6))) (q (q (w 0x116630f8617087e 0x2762234c5c50c69 0xb7a2f5c43f02da 0x26456b4601858e) (w 0x2f7c5c0857e8cc7 0x16842ae859d0342 0x15ac317846e8d0f 0x192a36ec3910d87)) (q (w 0x17a45f646e1895a 0x202422587e88def 0x85238ec325064e 0x18a42b5476383d6) (w 0x10862ed84210722 0x1a623b5c2cb19d9 0x1a123c3c39b0de2 0xa4452748138586)))))) (q (q (q (q (q (w 0x30c345487f8372 0x115c49340c3818e 0xb1c17d48a988aa 0xb162ec82c49167) (w 0x37a45ac5010a95 0x6f42b748bb82ae 0x25560f28a7c9283 0x25e60de82451281)) (q (w 0x25624ecc1db1489 0xd5c33d49fd894e 0x28f60e282d89403 0x298634287030769) (w 0x189422784530b1e 0xc841f887ea94cb 0x208a53ec84519d2 0x1c72567cc1f062e))) (q (q (w 0xc6c404471d8636 0x34a5a9c32515e3 0xbb4346814f0d72 0x143c3374b7985e2) (w 0x2f460ef82e29703 0x16725efc6390901 0x21341fe4bf78aba 0x307e14d8bc29807)) (q (w 0x2afa611c5af0c99 0x24545664c2b8596 0x30de25c864e985f 0x30e62278465123d) (w 0x24ba4bcc0a512f1 0x1832497c66f109a 0x314e33d867704f6 0x297a4bcc39112f1)))) (q (q (q (w 0x2945654c5d8192 0x31d6253864a98d7 0x19bc63bc84d1231 0x255c42f4ca38f46) (w 0x32f615983809967 0xd543064cbf8316 0xf32662c67b0cee 0x16e2663c4390766)) (q (w 0x10643374cd38b0a 0x335e33685f919ab 0x185a66ec4bd155d 0x16a43264cdf8bbe) (w 0x16a41df89fc99c3 0x338e0de8a2a93fb 0x12025d3c43f174d 0x18bc2c54ce58a0e))) (q (q (w 0x6c13f821a99e3 0x33de05782dc99e7 0x305a67dc45d08fd 0x113c2484c178ba2) (w 0x20240de885499fb 0x34060ed82da99ff 0x1872682c1b5042d 0xe4442a4d078a7a)) (q (w 0x343621c85449a13 0xb82687cab706f1 0xb3c6504d118366 0x32ce65988449943) (w 0xf42689c6290cd1 0x75c3f44d158766 0x1fa43b588549a2f 0x328c42e85e30bb6))))) (q (q (q (q (w 0x34660528ad68ed7 0x16cc32a4d1b889e 0x34761c584848cab 0xa6c68fc1bd0421) (w 0x217438e8cb29a43 0x344c2b54cb39946 0x119427a891e9a47 0x343a48fc3c30ac6)) (q (w 0x343e0c5817b069e 0x30e2671c5db19c5 0x14ac4bb4c3989ea 0x9c2a08d258a5e) (w 0xecc21c8a5b0c06 0x163c2c8855910b2 0x191c3ae88471096 0xecc659882703d6))) (q (q (w 0x58c0814d2790a6 0x11bc1c68d269a53 0x113c651885d09ea 0x131c42984c1109e) (w 0xe441e64d278c9e 0x13040d08b829a57 0x16842ae89810b3a 0x213c227891e9a5b)) (q (w 0x217426384c110a6 0x34b432788551946 0x12241de8d2710ae 0x29ec4284d278786) (w 0x213a693c77d1a4e 0x130442888531872 0x328c42e84b5098e 0x217261cc64f1846)))) (q (q (q (w 0x30e2696cca30e3a 0x1df469387c70786 0x30e455588489873 0x33d407b4c398efa) (w 0x349e61e80f499eb 0xbc4697c6330929 0x34ce40986a49a63 0x127c06f815f0cf5)) (q (w 0x3241d98d3081bf 0x1dac4044d358c8a 0x30e456b8669014a 0x217427a862f0c52) (w 0x12b442788531946 0x7ac69a8851094e 0x193c65988271872 0x32e4404476b9092))) (q (q (w 0x32cc41382b90576 0x34de0ec89a09973 0x6ec17885eb185d 0x32e469b88091796) (w 0x213c429842110aa 0x1dac32784a7095a 0x328c42e88471096 0x212469a88510c8a)) (q (w 0x32cc4138c3903d6 0x6cc2bf476b90b2 0xae449d84709973 0x32468d880905e2) (w 0x213c428844f09ea 0x130c25e84b110a6 0x19140f5876b0c9e 0x32cc4138ca310ba))))))) (q (q (q (q (q (q (w 0x169c266476b9872 0x3a4232864d0c9e 0x30e4244876b10ae 0xa449d80f49a37) (w 0x215c61c8cdd1092 0xaec40482b90ed6 0x346c4278cb3104e 0x32cc4138c390192)) (q (w 0xe4449d84729a37 0x212442a84b9109e 0x346c61089670c9e 0x18cc15c876b10ae) (w 0x32cc41382bb1012 0x212448f884e9277 0x259c5cd897f10aa 0x2b144298ca310ba))) (q (q (w 0x215c319893b10a2 0x108442a491f8ed6 0x328c42e85a110b2 0x213c326876b10ae) (w 0x2e6c424864f094e 0x1dac42b8ac510a6 0x82c07a493b90a2 0x346e2758d1c9737)) (q (w 0x3da68ec1e70d15 0xa407b4d3982da 0x2dc455e4d3b8192 0x34ec0b384390c3e) (w 0x2154651885d0bb6 0x21642d388490b42 0x24ec326876b10ae 0x1d746598827123e)))) (q (q (q (w 0x2b4269dcc391096 0x34f617880f703ce 0xf4c1c88c37109d 0x169c4248c390052) (w 0x215c32685a110aa 0x34fe69d88530ed6 0x32407b81491579 0x350e1aa893e9a83)) (q (w 0x34fc21e8d411a79 0x247c696875d1096 0x32cc41380c90c8e 0x169c424802910b2) (w 0x24ec3b588570c9a 0x3da3b5cd3b1872 0x17845ba491f82ce 0x32fc3d1493b853e))) (q (q (w 0x21341bc885f13b6 0x2cba5bac76b0f8e 0x2dd442f8c398566 0x1dae3b587c7109a) (w 0x21743b5871d1089 0x18c42c6476b9946 0x13a2426ca5503d6 0x30ec2484b758236)) (q (w 0x1ac03385449877 0x2cfe1dd8b3e9947 0xe02659c009073d 0x1ac30f4d2d830e) (w 0x34f60178d3b80d2 0x268269fc2bb1721 0x3516194880903be 0x351e0c5817b00c5))))) (q (q (q (q (w 0x87a6a4c1bd0ae1 0xd5433c4d4b83ca 0xe6a6a7c6091a9b 0x15ba6a8cb170df6) (w 0x9161c58099048a 0x5326a9c52b12e9 0x26d4196809f014e 0x3556318856c829b)) (q (w 0x15a4531845108e5 0x11cc317856a94c7 0xafc04d82d89aaf 0x2b4c3344d59837a) (w 0x2e6e5cd82f09ab7 0x2a626aec42f0ced 0x9e40d8441d883a 0x29e46ad427584ea))) (q (q (w 0x17bc1fe427989ea 0x1eb41fe4a99917e 0x1a5613886948f5b 0x357e10e807f0441) (w 0x3586167820105f5 0x121a4b4c4a312d1 0x3826b1c0b1097e 0x5bc53b415b82b6)) (q (w 0x2e9c30885cc9acb 0x35a62ed8a2a9acf 0x1efa6b5c9571081 0x9f46a34d6d92ae) (w 0x10541d7427d86ee 0x35be38b8442875f 0x1c724d1c2cb1345 0x7441714d71948a)))) (q (q (q (w 0x35d62ed86169ae7 0x35de166834714d1 0x35e618f83210fc9 0x208c6bdc31d1005) (w 0xb3c5344d7d9af2 0x2afe1678abe94d3 0xe02575c1d115d5 0x350e61c83791a86)) (q (w 0x19da6bfcb350cf5 0x255c41c4d818b26 0x361630686769b07 0x351a6c3c4630c75) (w 0x36261c0837906aa 0x362e17d815f05ed 0x36361c78395124d 0x151a6c7c5551571))) (q (q (w 0x351a6c8c43b02e2 0x364e1bc837b0556 0x2a1a4fec9fd18e9 0x147c3384c758382) (w 0x357c01d82209b2b 0x18bc49e857e8077 0x16945fb4d5f8aa6 0x364c65f834e97ef)) (q (w 0xd1c16682f6869f 0x127c22e84d29b2f 0x7f45fb4d998942 0x33c667884949b37) (w 0x3676469845d11c1 0x359a6cfc40d0855 0x231c1fe4d678c26 0x140428683fc9b43)))))) (q (q (q (q (w 0x34d60f58d349b47 0x120a6d2c4390799 0x20401c4da7874a 0x36ae00280aa9b53) (w 0x34ce011801d1a65 0x243a6d6c29b0421 0x31161928323188a 0xff242dc76b10b5)) (q (w 0x1fcc1fe48bf917e 0x318663087fe8fe7 0x25123a7c74f1525 0xc6c56749458032) (w 0x302e2ae8c0a959f 0x2ef253ec71d14f9 0xc846a24bbd8586 0x28b62598a2c9a8b))) (q (q (w 0x33e2020c2070081 0x23146684cf98f56 0x22a61c388a899a3 0x33c26a8c3831aa1) (w 0x540614cf18c86 0x2136322884c8187 0x349268ec0171a39 0x108c5d34d25884e)) (q (w 0x36361c18d8c974f 0x2cba699c0131a65 0x11546a94b2f9aba 0x31e62148c789aa7) (w 0x1162532c62f14c9 0x31b464f445998da 0x35762118d66993f 0x2ef24b4c45d12d1)))) (q (q (q (w 0x945794bbd813a 0x29961c38a649acf 0x183269cc0231a71 0x5c64f4daf80be) (w 0x15e631b8578993f 0xbc26d8c11d09d1 0xaec6d9c64503d6 0x15840e78b1e9b6b)) (q (w 0xcd455e4b1f85a2 0xb044718a750f2e 0x2df447c4a759082 0x34d414689010d0e) (w 0x228c47187e10052 0x21dc2328841077a 0x36de1b589a103a2 0x1f84014828d17d5))) (q (q (w 0x3a44518db71856 0x85a60ecc1d17d7 0x11cc04c8aff0366 0xa6c34388f90722) (w 0xa469a89071202 0x228c22789d90fc2 0x216c4718841077a 0x19242328c1d14ea)) (q (w 0x29d45f5880294eb 0x1f8253acafb158a 0xe046a1827f1786 0x6cc45187bd031e) (w 0x21dc32789a10986 0x461c8c314ea 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1823994134176776196),(21,9740061028098951421956),(22,9740205143287027277828),(23,9740205152083120300036),(29,8560190063046580011160),(32,66498742336049359281422377),(37,544757697216952384430357291049),(45,14942214005766452543494),(72,119686534117683002794442758),(85,25389877290222879466635268),(97,215425143324316050159313223684),(105,10256777031044749778962),(106,10256777044239291965458),(111,9408812373322172383384),(136,124259512541362),(138,53332488216599),(148,8154023897059201384501),(152,435807185773673309542933856309),(153,3726656680788855390229),(162,46733807747091),(166,20604758102909936560849114974008934406),(173,117658147291287),(187,61026049794084),(192,1013423177534283929),(205,1008911880453062808),(207,139654017278130),(229,1393944955634238029669111417719568725748793348),(247,1324087980348211239),(248,1324114368627277863),(249,1324114369164197927),(252,62266690297158011813306512),(276,247607957051759258752778289156),(278,4501537032622733451283),(290,887291046986686500),(293,4501537032622934736915),(306,129757741613220),(310,19607695129203419520865495694713159684),(314,1017918531092996260),(316,69219341839917901845012500),(318,589321725500850157404000927901),(336,1582186420220897410657437207363590),(354,58830650449961),(385,216197523877076997),(389,77077544292515455434113174),(390,140200283398317),(418,9187527986383426224180),(421,927847638929727632),(423,927847638392709277),(461,11953868503918762827780),(462,11953940561512800755716),(463,11953940565911115702276),(471,130307430449349),(474,179226167279687),(475,179227241021511),(476,179227241136199),(478,14362935495),(479,15436677319),(480,15436792007),(504,12282405037),(506,14942340130748496445506),(507,140203706032315),(509,106115691405456),(519,8707908163811694452905),(525,995408229403304106),(526,1031448573240443021),(528,4612194980717128228937),(533,114912656949392),(534,128107467563177),(544,12396644407632368042000),(545,12396716465226405969936),(549,1482925),(556,2292179711394543328832672076382214),(557,14647120165776485146642),(564,4501537039771236974642),(565,454910297178931221),(574,139102785282197),(590,106115154411564),(656,17114316911),(658,170159960773531231882384267237159247970310),(659,1040450275608436886),(660,508966138030923824),(664,1576312652513886238),(665,1576312652513853470),(666,1576312102422495262),(685,1787987333028282467),(690,927847637721546910),(700,1062977070777917636),(702,8707903660212067082409),(741,8707894651363544965293),(754,982944340239705695252302151686),(757,4612194978517299175441),(768,100617461989524),(770,1648379043718709294),(771,1648378493627318318),(773,17047609574),(774,16040902830),(775,17047609518),(808,136904768659609),(810,136903493492905),(817,671105070465196114),(832,247607956756593339174915981316),(833,1947311891208839670930036022845446),(834,1769950938648330244),(835,9187519006129589387462),(836,1787965337157812228),(837,193138595101778536932424335364),(838,1805979735667294212),(839,14794766178158820032578),(840,14610172612439680614406),(841,1842008532686258180),(842,7600918843215553306782),(845,3252489),(846,3318025),(847,3350793),(848,3219725),(849,14351918195407746891782),(850,14462598659850004201478),(851,59380809375812),(852,14794640053176776130566),(853,3187055),(854,15089787958356128956422),(855,193137991266184144307630505990),(856,3252501),(859,3252503),(861,3350807),(862,3219739),(865,486444291267928132),(866,193137990638882247014325813254),(869,3350817),(871,3219749),(872,3252517),(875,3252519),(877,3350823),(878,486444291267928137),(880,136904768757975),(881,11252865191024542220294),(883,310774765319299077),(887,3350845),(888,3219781),(891,563005485335552041),(892,423386199433338905),(894,3219805),(895,3252549),(898,3252551),(899,3285319),(901,896278454763855880),(902,14499618272979467206722),(903,14610298737421724516418),(904,262472305979671137239970709570),(905,3219821),(906,15053020595190753755202),(910,12483272769),(912,14295466108),(913,531458844581601302),(919,1026913084486623269),(921,990909029164671124),(923,64382015229984645896634504),(925,122105640140007374858846224),(927,62266800995636303092859037),(930,1026913082406707240),(933,4501537037571811065906),(934,140200283398314),(935,139649184899191),(945,463901001410486280),(949,16711630906),(963,9777152703221035737092),(982,14631403676),(1000,119860459012136),(1017,119860459044908),(1033,14499438109751106387972),(1048,119860459126838),(1062,495452588020785193),(1069,12483231802),(1075,119860459208768),(1087,4169428086949006385193),(1097,900822188444680245),(1108,32039744327098153717252100),(1110,7600900832115578609808),(1113,100617462005910),(1114,1013430327178862752),(1115,544757696995613973544315322513),(1117,100066363900055),(1119,136354073247864),(1121,631425591549671619974199418905),(1160,8449599696438547857609),(1161,436896996973273119),(1162,508963389318815791),(1163,1139532216391024797),(1164,139103053660317),(1165,4353823459647710224409),(1166,391858252256043033),(1167,436866207963070472),(1168,1013416031782568093),(1169,1013423177534283933),(1170,139104060448981),(1171,262470492037476332790507159556),(1172,17614319690375003757726382730969661444),(1173,99517749035029),(1174,864796144299327633),(1175,139103321931834),(1176,64987511328574877718732850),(1177,14647012061241271173124),(1178,16711852185),(1179,12953542812),(1180,7674638256168252833801),(1181,20771479616322655426023469252228661254),(1182,108307600261140),(1183,1013423178809458849),(1184,454917442998018089),(1185,7969898756287098986644),(1186,3763523139640452431888),(1187,837768498012233768),(1188,121504424476780),(1189,495452587550883862),(1190,959366238378950813),(1191,855786745484271773),(1192,193140408490553001469529890820),(1193,950326599504117810),(1194,100617259835431),(1195,17114341559),(1196,118761685950662),(1197,864796144097034298),(1198,4353927053985890885673),(1199,2072685),(1200,118761685950614),(1201,100065961246871),(1202,1071983720276500646),(1203,16711999717),(1204,1139534415213011092),(1205,2089023),(1206,16980287645),(1207,15369650354),(1208,8560320693827207323812),(1209,963870937517965464),(1210,292183169190877664491053064261),(1211,2150158270771006118235229424582662),(1212,3726625148993387438105),(1213,14094319781),(1214,9408708764687051710504),(1215,16711868629),(1216,136904701681880),(1217,977391630326628438),(1218,136904567431369),(1219,136904768561305),(1220,8412530542063915925548),(1221,139103590645933),(1222,69218419556783805007446152),(1223,16980418733),(1224,797230050293841964),(1225,16979435613),(1226,130854770163776),(1227,47834460618772),(1228,68010047216041584393093256),(1229,70126110225840184923570312),(1230,990912329042010260),(1231,17114341563),(1232,1482916),(1233,1482921),(1234,927847637990056094),(1235,12282282134),(1236,12282306710),(1237,7600882814967484694672),(1238,113262516904097),(1239,531458844581601318),(1240,140203706032311),(1241,56631627382820),(1242,30240126828564),(1243,123709890707514),(1244,8560320698775009566884),(1245,563017030879158357),(1246,8523368657784919367830),(1247,88521357598816),(1248,8560329682331811217544),(1249,16980222149),(1250,1148518522240098454),(1251,109406776270916),(1252,12148162733),(1253,7416487426324184358952),(1254,9335097462319832473764),(1255,12148121748),(1256,1062977070912282820),(1257,6715371476707417817108),(1258,138550008356917),(1259,1134990673343586328),(1260,102816485318825),(1261,1148531167630712976),(1262,1148531167630565536),(1263,102266124640309),(1264,534840575527900425226289602610),(1265,1022438076189417620),(1266,16980385949),(1267,7121222428107295891601),(1268,50583374045252),(1269,1148520721599053974),(1270,2072669),(1271,7600855790621478338704),(1272,106115624198313),(1273,9335025397028340605081),(1274,12550774938),(1275,842270998262964381),(1276,792728653515767944),(1277,1026882291248734245),(1278,1121514519011066025),(1279,1148531167496462480),(1280,17114341535),(1281,837769597792206901),(1282,1135030262943187009),(1283,1135009369000779821),(1284,16711753897),(1285,102816619552941),(1286,1040449725517078678),(1287,16980344941),(1288,8707908163813708046537),(1289,842273747578904733),(1290,414377898519330841),(1291,12752216237),(1292,574474001664461016664517189785),(1293,725165861937872960),(1294,9150611980239077974053),(1295,531476438915391510),(1296,35738288791561),(1297,986394433817075869),(1298,508966138030718993),(1299,508966138030858257),(1300,869299193298362528),(1301,59380540940324),(1302,8523364151435908800665),(1303,14352044320389790793794),(1304,414377900465627161),(1305,131403519107230),(1306,1040450275608535241),(1307,120411020517574),(1308,1013430875927609489),(1309,124259244089522),(1310,454892702778163205),(1311,1040457422299799716),(1312,1139531116543770772),(1313,88255274428408691668852740),(1314,12550840484),(1315,121506639339669),(1316,130306960736462),(1317,106115422937242),(1318,463901000940683272),(1319,463901001410486308),(1320,64874877435911),(1321,8523427183136846692516),(1322,463904850171019305),(1323,1040457422434017446),(1324,968374537145335961),(1325,508960089106333704),(1326,67627213692964),(1327,328785314464317460),(1328,25994561772653000066646020),(1329,153825742628440598316199483745690800144388),(1330,31132976175407585912995844),(1331,8707894651364686012580),(1332,12752183465),(1333,9334975845334053494932),(1334,106115624075313),(1335,382851052867067929),(1336,8707903660214080315556),(1337,139653412757623),(1339,328785314934104084),(1340,69219341839917902650318868),(1341,16711868569),(1342,105565600014461),(1343,454914145604149268),(1344,454911396825079828),(1345,54431530385428),(1346,454910296172298260),(1347,508963389520060452),(1348,436884899660742676),(1349,75319768064036),(1350,486444290798067748),(1351,3579096243393221804052),(1352,486445391383535689),(1353,139650191532151),(1354,508960090381426720),(1355,508960089106317320),(1356,9335169524312118607992),(1357,1031423832416952468),(1358,125906229543081),(1359,564532698138107373520033136656),(1360,50583374045204),(1361,164709626901478246635922841812898878111748),(1362,1040435979809603753),(1363,1947311891813782304172406491709446),(1364,2271830445472209030955562512285702),(1365,16711753881),(1366,8707786535833684967581),(1367,136904701575369),(1368,117110136520861),(1369,117110136520857),(1370,8781695141208057897161),(1371,927847637990088862),(1372,4353895526038982172710),(1373,7600927858112328900765),(1374,391847256133091353),(1375,117660026478744),(1376,1144039653234778149),(1377,91812442480648),(1378,16711950551),(1379,8412471985915394564120),(1380,414377898519330836),(1381,454893802491289620),(1382,193138595433891991701994733572),(1383,138550746554427),(1384,237708063957665923211175526406),(1385,67626139820052),(1386,136904768757961),(1387,563003285440184340),(1388,255045572327589054522597621764),(1389,102262970908725),(1390,531485236082286630),(1391,12147916837),(1392,382835107532316680),(1393,7969952814327443783828),(1394,139650862653493),(1395,139654889734197),(1396,139650460000321),(1397,116010624819348),(1398,1482900),(1399,2081021),(1400,837768495126552628),(1401,436889300727111688),(1402,17047724257),(1403,531454996156563478),(1404,16711852233),(1406,454892702644117512),(1407,102816485245076),(1408,614085967448973804700899147924),(1409,5132063715691063278097326744469652),(1410,106115624181929),(1411,16980271310),(1412,15503868082),(1413,563017031214735452),(1414,247711724743057416),(1415,774687862700204076),(1416,17114292383),(1417,391843405828882440),(1418,680108418610380838),(1419,1751936540138848260),(1420,8117346601489669456017),(1421,531478088451285062),(1422,8560194570494699421841),(1423,1040434329870999718),(1424,842269898952745100),(1425,17114292407),(1426,864759855247261741),(1427,125352715067437),(1428,531472590490353686),(1429,67626139820100),(1430,62870636635070971071570060),(1431,17114341520),(1432,106115691372688),(1433,1013428676904353937),(1434,1148531167496429712),(1435,1148518520494489624),(1436,1026913077574344741),(1437,995415928669397190),(1438,927846538276954256),(1439,8523368657784315240601),(1440,8560329707622390669481),(1441,414377900465627173),(1442,36876591420795475506798642),(1443,981897980075548813),(1444,4612172460519632576532),(1445,563009333559468052),(1446,414379000178581529),(1447,1463706163987136516),(1448,77076621928280824799805584),(1449,102266662002753),(1450,1148524020402356384),(1451,106114684551231),(1452,139650460000309),(1453,117659958976631),(1454,1067479020399607981),(1455,995415926924337330),(1456,140203705983159),(1457,463904850171043881),(1458,869299743993724972),(1459,1026915276597567525),(1460,104466155495574),(1461,102265051390005),(1462,17114259615),(1463,508967237542289425),(1464,279798025256529416402686427142),(1465,7600900832115578708121),(1466,990912328638914717),(1467,117659959255191),(1468,19607857388478132929523068392725069828),(1469,1008908579501768757),(1470,454889953663721480),(1471,797232803100295327),(1472,16980386005),(1473,8560320698774942449828),(1474,102265050898477),(1475,102266125385793),(1476,130298906689572),(1477,508966136890007597),(1478,508963389520060457),(1479,508966136889843753),(1480,1148465737426681881),(1481,12752158772),(1482,70126220964796988389924912),(1483,1582191373794258791633498526580740),(1484,4169401049959085973529),(1485,292170473846228521325665894420),(1486,69823436044572959950012552),(1487,130299711848496),(1488,34155733455309677091094553),(1489,118761685434439),(1490,972895730838110358),(1491,2292174757820739162940200003551238),(1492,1134975280180764713),(1493,4169401049958951755801),(1494,4169419070954866581540),(1495,815232899636076552),(1496,85766269444137),(1497,774654873324322857),(1498,1135009369000779829),(1499,454892702778335252),(1500,50583239294995),(1501,1121520017039089824),(1502,382836206641291283),(1503,184668477859241989),(1504,1582191373794443268085283301785604),(1505,328789163828871193),(1506,436871705521192977),(1507,3323194893363826760661510446543267181711573010),(1508,11145132046658270196481835483415064152001717862406),(1509,382835108740366361),(1510,531481387657117734),(1511,252563344724350988826827685894),(1512,125906229469332),(1513,1148522366168301616),(1514,123314344747336099095494722),(1515,454917444139032612),(1516,140203169136817),(1517,4169419077551936348201),(1518,12282405028),(1519,990910679572963476),(1520,508967237542551600),(1521,436884902143983641),(1522,4169401045560502591513),(1523,1008892082800304153),(1524,2089071),(1526,486444291670253609),(1527,119860459110452),(1528,9335119980317432512564),(1529,2693463351933144473625),(1530,3726571094802407170073),(1531,1040457421292904614),(1532,102262098108469),(1533,1139531658782588964),(1534,855784546461073431),(1535,57430728741692988197101576),(1536,927847638392742048),(1537,119860459159610),(1538,17113669695),(1539,454889953395154949),(1540,105564995911839),(1541,1062976521022054601),(1542,53332421550100),(1543,62129588445220),(1544,8781690634858913144998),(1545,136352395354232),(1546,136352394838070),(1547,119687825596956837415600194),(1548,1135012667535614005),(1549,1135006622973657132),(1551,4169292959168036372505),(1552,136904701649097),(1553,16711983273),(1554,140200686051488),(1555,831929559901816484800003047440),(1556,108311895253074),(1557,963870937719316632),(1558,973055026759360682935169073188),(1559,18777434771310937015454889897082617860),(1560,17614096571487847502423012084151386128),(1561,1062976521022021796),(1562,819722210310119483),(1563,16711950549),(1564,1148531167630598313),(1565,4353895523839958892582),(1566,14499523684189595672582),(1567,2048768509300306193827614299308036),(1568,427877700808679444),(1569,292768063391211537),(1570,1144035258342580277),(1571,4353927053985890820137),(1572,97309530832932),(1573,5704802324),(1574,20605184107796781495969785073182982164),(1575,46734747738132),(1576,250093812170447533423001124868),(1577,2089190),(1578,4169401049957542469657),(1579,508960090515742797),(1580,6510207008),(1581,7584186447),(1582,3210062261837581459476),(1583,508942496181854240),(1584,1139541005369638956),(1585,14315105791298161410064),(1586,1819515279467397166),(1587,46734680629268),(1588,508966138701799465),(1589,3726625139097782788121),(1590,7583948848),(1591,12282405012),(1592,2147688455),(1593,328785315336847385),(1594,508963389520125997),(1595,1139532214243139642),(1596,18777597010780121137229795922674761732),(1597,26391030841349),(1598,71334667065520299525382301),(1599,292756517445337105),(1600,864785694038827049),(1601,819754096349077556),(1602,8302025713055834144816),(1603,106113610686605),(1604,544987237797502998),(1605,1013430876867469472),(1606,14631403632),(1607,1139541012483276900),(1608,1139541012483776624),(1609,202684525636100104),(1610,119860996178004),(1611,100063477383175),(1612,1148534466164719670),(1613,138553096503420),(1614,802215371406646180177395392537),(1615,2292179709278148300181285718179856),(1616,127006345191574),(1617,53332622319625),(1618,328801260268757017),(1619,1765472083938951214),(1620,1148524020133961894),(1621,382823562593116179),(1622,6174711875),(1623,4353697344013394501654),(1624,119989023840495796924596230),(1625,11953940565911115702281),(1626,15168061523),(1627,6510313551),(1628,1044961022799544357),(1629,15369429173),(1630,106114214789265),(1631,106114214764689),(1632,563017031214661709),(1633,563017031214604365),(1634,17114644673),(1635,4169428084752130842692),(1636,508936997617082376),(1637,436879402505281544),(1638,97314363261036),(1639,33853834064318994309169168),(1640,76770700660638330011238416),(1641,1049464070926041191),(1642,16980484301),(1643,16980410540),(1644,50583642480708),(1645,220690126978818056),(1646,136904701550793),(1647,508967237810782253),(1648,16711999657),(1649,4612194981816908029993),(1650,9335038908376978964628),(1651,463904850439495721),(1652,105565196886075),(1653,454910294360227845),(1654,125906229543085),(1655,130857454854327),(1656,495452589698629654),(1657,761199607496974345),(1658,19042611016973841802141704),(1659,99517748977817),(1660,47152018080079915230937104),(1661,990910679707459780),(1662,531476438915391558),(1663,8412553066102185599013),(1664,99517749108905),(1665,531457195313979417),(1666,238717171549937672),(1667,4169459609950059102241),(1668,8412553013876390142010),(1669,531457195314110505),(1670,508960090515644448),(1671,7600927853713342865565),(1672,99517748903973),(1673,68726725304412),(1674,463918595744276488),(1675,1031426580322664492),(1676,4612122914325990383641),(1677,959382179283705925),(1678,1582191373794258791636246970105860),(1679,454892702644117542),(1680,4169419059958408093734),(1681,563009333827960900),(1682,2150175607069896720337866078683142),(1683,118780098020881167816916998),(1684,689133216292995105),(1685,454910296977907782),(1686,106114684526745),(1687,531472589483565078),(1688,4353823453049633685526),(1689,1582191373794627758048966672064521),(1690,3800421132487614603289),(1691,1876149),(1692,436871705521209361),(1693,62129654865929),(1694,79793273545154528748314628),(1695,1148465737426706457),(1696,3209981194294838632456),(1698,1031426580591648813),(1699,927847637788663965),(1700,486444289657053225),(1701,8560081976655388672039),(1702,140203706032303),(1703,140203236270255),(1704,25390246441303524050518020),(1705,35666890761363059643064389),(1706,59380406312996),(1707,486444290798026772),(1708,454892702174224403),(1709,563009333223923732),(1710,1360499281025226840769628169463433708523732998),(1711,8560320664682497744916),(1712,15503646870),(1713,8117526769666905841817),(1714,3578997148809330630676),(1715,436889300727177233),(1716,563012082741321764),(1717,1148556456397602870),(1718,12953510044),(1719,14315177848892199338000),(1720,99516809191489),(1721,12148088980),(1722,563012083211083824),(1723,106115422937257),(1724,98967590248507),(1725,1135001672419336245),(1726,138550546104379),(1727,140201558466704),(1728,140203370799303),(1729,1148543262257872950),(1730,17114644654),(1731,1017933376916193458),(1732,1148531167630590109),(1733,100617260679327),(1734,262473817026211141840734928902),(1735,4353895527688249614374),(1736,436899746289295377),(1737,927847638862471325),(1738,139104060285085),(1739,106115422937254),(1740,74961665925835915047141526),(1741,1040457421293019305),(1742,1117008714118381652),(1743,114912388489360),(1744,17047437516),(1745,123709890928846),(1746,508960089106333764),(1747,8449581680390569533588),(1748,114910240637065),(1749,25389877290222879466659846),(1750,508942494772543524),(1751,16040902801),(1752,990912328639144093),(1753,463901001544704022),(1754,463901001746030614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xccc2fe867f121d 0x241c14d8be517c2 0x240469a88e294eb 0x25e447c8967158a) (w 0x243c42088c31046 0x230e4518a7511de 0x1e5c53acbe511dd 0x62c58c818d10ee)) (q (w 0x12dc2a84afb920e 0x12bc2a54beb8a22 0x350e2aa8bec983b 0x3526dbc1bb0d11) (w 0x2cf206ac6a90d72 0xe041bd827100fe 0x36e608e8310967b 0xb826ddc05b0e8d))) (q (q (w 0xe446ab4dbd83b2 0x18ec22684709b7f 0x264190884113da 0x7543f381a7104e) (w 0x37064d082cb05ba 0xc3a6e1c3490625 0x37044218dc5869a 0x37064d082cb0346)) (q (w 0x15b46e3c09915bd 0x13d46e4cd131ab6 0x373605a8aec9b97 0x7ca6e0cdc11066) (w 0xa241ca86850daa 0x2f0c1098a2b0ae2 0x2745dc4dcf8052 0x374e0518cea9ba3)))) (q (q (q (w 0x29451e8a6305b1 0x37566aa82d894c7 0x375e09e804516a1 0x20c24fac11d13e9) (w 0xb726ecc5070a32 0x1dc0244ddb8592 0x2bca03bc13b027e 0xa6c302413f804e)) (q (w 0x16c342874718f6 0x9b2579c4290d4a 0x85c01186890586 0x33543364c07980e) (w 0xe8428d847e99ab 0x377e19288249bbb 0x1dfc4318bc30f91 0x378e2ed85709bc3))) (q (q (w 0x378c6f2c3251035 0x37a6192881e9bcf 0xc943e14de79bce 0x10544bd8aac9bd7) (w 0x25ee11982d10756 0x11fc6f6c51b07f9 0x25ee4fa897b1bdf 0x25ec6f783a707f9)) (q (w 0x4b4241497b93ea 0x1cfc1b4412d88fe 0x37741fe448384e2 0x25326eec9f512f6) (w 0x17d41fe4def83aa 0x27d428e86731be3 0x37d64fa83fc9be7 0x37de4fa8b471641))))) (q (q (q (q (w 0xef25a3c9f5168d 0x18ec0cf859f08ba 0x1f226fdc9ff1bf3 0x37fe3f08dfd864a) (w 0x10e430a4e018f86 0x203c19288629c07 0x380c62f886c9c0b 0xc944394e079c0a)) (q (w 0x381c705c81f1c13 0x17f40b18e0115f6 0x49422e83bd0b3e 0x2246a383150c76) (w 0x146c6fd841100be 0x6840d385b907fa 0x95412885cf0aee 0x27d43268df7007e))) (q (q (w 0x37cc1688def0466 0x1de201fcb470666 0x2af2092c16f13ae 0x38144514afb8576) (w 0x381e192886c9bf7 0x502706c8ef1032 0x37b409e4e0f9bda 0x4941ba4e1193ea)) (q (w 0x37ee2948dfa824b 0x1e4c40f8afb1079 0x129c6ee4dfb9bf6 0x37ec4354ddd88ba) (w 0x4947064dfb90da 0xb446f78dfb024b 0x9fc1998ddd1be6 0x173c01f82330e7e)))) (q (q (q (w 0x15841008df89bbb 0x16e43264dfb85a2 0x2d746ee874d1bf6 0x18c157823313ea) (w 0x26b4708815d04e2 0x383a6eec03f168e 0x37bc0924dfb8132 0x9fc1998df305a2)) (q (w 0x3784119803f0e7e 0xabc6ee82570366 0x1cfc708815d00c6 0xfc13f89ad04e2) (w 0x23aa01fc233168e 0x299a092c7d70536 0x285a533c1d70be6 0x27fc241403f807e))) (q (q (w 0x8cc5908b73055e 0x1fc0864b73968e 0x5744d6827100c6 0x37e42dc864a9bbb) (w 0x293c480464b8982 0x20726fcc7e11082 0xc9440387c3149e 0xa6c3e14e139bf2)) (q (w 0x2ea43f04e15903e 0x2ea67098e15064a 0x192c4ff8ded1631 0x9541288b5d0342) (w 0x2d1c0ae8b731bba 0x25ec31b830f062a 0x27d401f80b10982 0x95a01fc2d10466)))))) (q (q (q (q (q (w 0xfa325c1d716ba 0x169c1e0403f986e 0x37e21e0c3e507ba 0x25ee43b89070536) (w 0x2dce4058ce310dd 0x2be401f4ce390e2 0x37761928870807f 0x21dc6f6cc5f120d)) (q (w 0x377e6ef88789bf3 0x2ea45b94e13921e 0x317c4384b739bf2 0x38046fc8e0b16e6) (w 0x58c1998e1306ba 0x37dc12881b31576 0x192c1688def135a 0x2aee4fa8233168e))) (q (q (w 0x19a4314856d11f5 0x25ee4bd87e096e7 0x25ec5d48ce310e5 0x1f6451587da92f7) (w 0x1594709835d12f6 0x146c20f456592da 0x15542b7838b07fa 0x18c04385db1202)) (q (w 0x173c12a815d04e2 0x8cc5a38abb1c22 0xc94437497b93ea 0x206c6fbc8f91753) (w 0x173c12a873f12f6 0x2d1c32582d11bde 0x241a4bdc9f50466 0x95439f897b1c16)))) (q (q (q (w 0x8cc32585650b9e 0x2aec708815d13ea 0xb446f78b4712da 0x1f744fd881e8acb) (w 0x27ee0de8df692f7 0x17fc179814715e5 0x213448a81eb0586 0xdd41ae880714aa)) (q (w 0x207431e8555104a 0x1d64406881b1016 0x27ee700833313f6 0x25ec4fd8a1d0fbd) (w 0x9c439f806300ca 0x15940d9825104fe 0x27d4119864b007e 0x25b455d8e1102ba))) (q (q (w 0x15961688def168e 0x5742b286951641 0x2d1c4b68abb1c22 0x1a564e987c28acb) (w 0x9442e781b30ad9 0xabc4f749d384aa 0x159450b49ef9642 0x1f8c6e28dfc8acb)) (q (w 0x1f0c6f987e10466 0x2c7a55dc2d11bde 0xc944144af383ee 0x13ac0588b18963f) (w 0x18b407786690ef2 0xdd417682f3042a 0x2084403880b0c82 0x37dc68f8ba89bef))))) (q (q (q (q (w 0x208c68f88f89bef 0x38440ae80631bee 0x9fc39f89ad0b9e 0x7fc100825104ae) (w 0x8cc32581e50342 0xfc1688def13ea 0x2bcc5a38abb1be6 0x37de50b83330aca)) (q (w 0x6cc4208dfb1369 0x208c2b08df70362 0x15944fa82d11bde 0x8cc50b8b47135a) (w 0x1d344874df99be6 0x37e61198df31bf2 0xe2c1d08de71bc1 0x2c452383fd083e))) (q (q (w 0x5742b081b10366 0x18c0438df91c1e 0x26b41388e1102ba 0x192c13f873f049a) (w 0x2bcc5a38def13ea 0x15846fb81b1142e 0x378616882330aca 0x379e04c84eb0281)) (q (w 0xc9443a8dc51219 0x379c4da4df99042 0xd2c421818b16e6 0x2aa5b9cdc5068e) (w 0x3524045800d04da 0x190415d89b50e46 0x1d7c43288611052 0x27fc0328ba9064a)))) (q (q (q (w 0x11945b98ae50e9a 0x9542e78df90666 0x37dc0d881b31bc2 0x37bc01f8a170ac2) (w 0xb4411989f50c96 0x15945798b471576 0x58c545808895cb 0xa6c30f83750862)) (q (w 0x20946e289ff1016 0x9542e7833315ca 0x15846fb81b10366 0xb446f78de1142e) (w 0x2d1c2b28af31576 0x2dcc7044a8b8466 0x9542e78a8b103e 0x15846fb81b10366))) (q (q (w 0xb446f78de1142e 0x8cc5a3864b0aca 0x37144874a8b93ea 0x22c0758daa95cb) (w 0x26d41ba8723042e 0x21dc420829b0c82 0x22343b78dc50e9a 0x208c4858907121e)) (q (w 0x37dc0d881b31516 0x2bcc55d8a170666 0xfc6f985650ac2 0x8cc16884651bde) (w 0x15966f8890e807f 0x9140a04a8b84aa 0x95a122c51f083e 0x27d41198b470aca))))))) (q (q (q (q (q (q (w 0x2aee5178c628acb 0x29c04f81471a39 0x318e4da872316e7 0x36ae34287190881) (w 0x9344878d9507f9 0x2d1c54589f50aca 0x24e22b2c9f50466 0x6cc30f82170862)) (q (w 0x24e612a82510b9e 0x15b40f285530361 0x15840d84a8b8422 0x2954176890103ca) (w 0xcbc37486890586 0x93454581bd037e 0x8dc16883010b9e 0x3656446876f0466))) (q (q (w 0x7541088c631045 0x24e46ca82570366 0xa6c320837502c6 0x223443b87e11082) (w 0x19411988d51182 0x91612283fc98c7 0x205c28b84af0aa1 0x51c0b48c891032)) (q (w 0x301c35487790296 0x201c37486eb03ce 0x9144068815065e 0x4c108833306ea) (w 0x201a603cc6d042e 0x9166038641048a 0x2184414814d1015 0x53612288690ebe)))) (q (q (q (w 0x91608180bd0e45 0x190404c80a50eea 0x1f0c3e987c50d2a 0x26b403f8087029a) (w 0x9540d981d504fe 0xc046318df104ae 0x371401f89f5046e 0xd844f783330e9a)) (q (w 0xc3c4ff8065168e 0x5362b282d10466 0x26bc1ba8b731369 0x6cc0ea881b0e46) (w 0x37c414d864104ae 0x221c43788cd1072 0x53447c87d91162 0xd844ff89ef00ca))) (q (q (w 0x37143a6830f0666 0x2d1c32582d10aca 0x53601f89f50466 0x26405282450f25) (w 0x207c41e8641136a 0x9143a68908848b 0x9c446882b700fe 0xb441878333135a)) (q (w 0x73c0ea81b3007e 0x2d1c12a873f04ae 0x241a122c14d0466 0x27d40a682451be2) (w 0x91658b8696829b 0x1596656809f0d09 0x2eaa34ac4b11739 0x203c40a88190722))))) (q (q (q (q (w 0x27d448b4b738ef2 0x25e443149178ce2 0x183c2cf4b9d8efe 0x1d3452c83bd180f) (w 0x36562fe8be098c7 0x14544778de18cee 0x174631848307fa 0x6841688271056e)) (q (w 0x95439f827f034e 0x228c4bc8797120e 0x192c47c803f11aa 0x1f840ea882313ea) (w 0x2d1c1198257039e 0x9cc3074c63922e 0x318e6318a168c1f 0xeb4631841f07f9))) (q (q (w 0x8cc4fa864b007e 0x9c450b441f968e 0x1cfc20f8087056e 0x8cc12b81cf04aa) (w 0x31ac3cb441f968e 0x379e42087e118c7 0x13240828c290781 0x183c3a68b771bce)) (q (w 0x1fc043844f062a 0xeec15b88e30106 0x169c2cd859d04e6 0x69c0d082d1083e) (w 0xfc46a82550e7e 0x242c4fa864b11f2 0x245c0ea8823029a 0x2d1c1198257039e)))) (q (q (q (w 0xf06527884084e7 0x107e480890f0e9a 0x9fc48b87e104e6 0x95c12a81b3039e) (w 0x285a139c233168e 0x158420f49178666 0x6f410881e50362 0xbb26f3c23305a2)) (q (w 0x8426fbc6310c46 0x24042b081b103ca 0x1ba41974df9949e 0x1dbc17682c30d12) (w 0x113c48d4dfb911a 0xf7c47183b11237 0x9bc15b80870d2a 0x38262b085a70362))) (q (q (w 0x37e40df83011bf5 0x208c5ee884104fe 0x169c4cd4df985a2 0x238c48084b10776) (w 0x38226fdc6470c8a 0x6c413782b700fe 0x7ac6fc4e098ac2 0x21041038e091202)) (q (w 0x2f7443b88c305a2 0x1fc01c4df99046 0x230c48b8df91bf6 0x2bfc42080af0f2e) (w 0x81c6f3882317ba 0x23e446a8233046e 0x4f201cc87704fe 0x27dc4f748c38832)))))) (q (q (q (q (q (w 0x1cfc12680390fc2 0x5346f8890b05a2 0x192c01f8273075e 0xe64fa8233168e) (w 0x243c3a68acb1081 0x2643f0882311f2 0x9cc6f8864b0282 0x9440ea8b2113ea)) (q (w 0x27de1198b470072 0xef44bc8a590f2d 0x166c2cf85a71146 0x106e20d83fc9bcf) (w 0x8cc4fa803913ee 0x37e654688a293ef 0x37ee47c859b0b4e 0x67c4ff818518c5))) (q (q (w 0x23542e788411bf6 0xfc0a6890b11f2 0x6cc59087e10c96 0x75441181a70342) (w 0x37c45a3803904a2 0x27dc18789f504e6 0x379a4fbc2d10466 0xb444fb874d033e)) (q (w 0x192c47c803f11aa 0x2c843f0814d1216 0x75441181a70342 0x8cc5a3803904a2) (w 0x107c4fa82731be2 0x1f8448388770536 0xe412881b31642 0x9cc6f88233168e)))) (q (q (q (w 0x9cc6f88ae513ea 0xe64fa823305a2 0x203a0a6c1d51049 0x20542ed8273951a) (w 0x27de2fe8d74883f 0x6cc20f85a70b36 0x95413f803f034e 0xe40ea8233168e)) (q (w 0x2b962318b08883f 0x2a341c588630d2a 0x21a403f80871bc6 0xc3c1388325056e) (w 0x95439f85db039e 0xe40d989f5168e 0x107c1688233007e 0x1cfc0ea80391c16))) (q (q (w 0x107e1198b4704aa 0xb442d3819f0b35 0x9ce139881498c7 0x2e761928b9d10d1) (w 0xbdc1de8359180d 0x318c1398b9d14b2 0x8cc168874d1b2e 0x13d453f42738b9e)) (q (w 0xc94706881506b3 0xd644364a598cc2 0x2eec7028a5910d2 0x6140a0809915ca) (w 0x248c5ce8b7286b3 0x106c1ac80bb0282 0x377c187835f13fe 0x8cc20f824d05a2))))) (q (q (q (q (w 0xfc01c81d513ea 0xb445844359968e 0x27d401f84630837 0x169c2ce83bb14b3) (w 0x285a1acc1a706b2 0x23b21a4cd470692 0xe02572c8190262 0xd261a482330e7e)) (q (w 0x2bcc40d82730f85 0x8040d881d50366 0x8cc12a82d10ac2 0xeec0cf859e96e7) (w 0x1584100874d14b2 0x2ea252cc23305a2 0x9545b987e304e6 0x8040d881b303aa))) (q (q (w 0x8cc3a682d10ac2 0x67c677427395e6 0x192c52c82730b7a 0xe401f89f5168e) (w 0x8cc3a6834915e6 0x183c677419f85a2 0x192c3a68af30b7a 0x8cc0cf89f5168e)) (q (w 0x1d3420f88fa84e7 0x9344fa8b470c96 0xb442b082010362 0x9ce1398233033e) (w 0x183c2cf83bb1b0d 0x8040cf82730e9a 0x27d411982d10ac2 0x37f401c419f807e)))) (q (q (q (w 0x21a2139c34915e6 0xd241ac460f8252 0x5dc65343598342 0x27c30b8685181e) (w 0x29662ed89b5014e 0xf9626185a707c9 0xfc434858514b1 0x67c41488610ebe)) (q (w 0x21bc13988730072 0x8cc5a3864b0692 0x6144ff4a5993ea 0x21e4052877f061e) (w 0xd6443a8131136a 0x21cc52c827f04a2 0xb4443788691052 0x8cc5a3864b0072))) (q (q (w 0xd240cf803f13ea 0x68420f4a5984e6 0x107e5a3823304ae 0x296601c832514b1) (w 0x9cc52c81bd1751 0x27d41198b470c96 0xbb2139c3490072 0x7546b84a598c82)) (q (w 0x2e762788c7896e7 0x2d1c3258b731035 0x9cc01c89f50466 0x2ea6014821496e7) (w 0x17c02e8369142d 0xada1b4c19f0692 0xade12881b104de 0x8cc1688369029a)))))))) (q (q (q (q (q (q (q (w 0xd245798561168e 0x31a4351414d84e6 0x110438c87170e1a 0x854278861f0052) (w 0x317c0b781651ab6 0x264057877b0536 0x176c1ff84190282 0x20ac419875b105e)) (q (w 0xffe04c8d5a86d3 0x20c0f2836907f9 0x201c0ea82510362 0x2dcc139819f0ac2) (w 0x27d45a3803f0072 0x8cc18789ff00ca 0x2e746a8436985a2 0x19a41c184010796))) (q (q (w 0xb0c2b58015028e 0x37dc17982150c5a 0x2a2c0f281bf14b2 0x187c30b824d0362) (w 0x19041ba81631272 0x93603285db0536 0x204c01680c105d5 0x1c6c38c869b0d12)) (q (w 0x189c17549398026 0x110430f42eb85e6 0xe646f142f39272 0xbcc10a4939837e) (w 0x13e42ed829b1272 0xf9443d42f389ea 0x21c179888b110a 0x7940d0825100fe)))) (q (q (q (w 0x2082179c4f500ca 0xd6613981d506b2 0x20840578ba90f29 0x2ea43c643e58536) (w 0x2bc58484631776 0x2ec263855094b3 0xf9452c88191517 0x13ac27a82f30282)) (q (w 0x2a2a179c1e50536 0x29240a043e5948e 0x20621f2c3e51493 0x176c14d83e50a52) (w 0xf7c2cb867687cb 0x16141f2880f068a 0x1fc041864b075e 0x2f8c44c43df810e))) (q (q (w 0x11d22cbc29b0f06 0x2c2422682f30722 0x35943c444758132 0x2eec2cb84751196) (w 0x26452380af0d2a 0xf7c5848aff08c6 0xd8401f83af04e6 0x1fc04181b1062a)) (q (w 0x9341ac8251010e 0x192c01c856106d2 0x27fc5a38b7313ea 0x5341688233061e) (w 0xbac077821486b3 0x292223ac37507bf 0x93446982f307fe 0x21c1d7814d06d2))))) (q (q (q (q (w 0x95c0d882b70106 0x192c16881d504a2 0xfc4fa8233168e 0x9cc1a48af30ac2) (w 0xbce01c8b730bb6 0xda647981bd1039 0x9d4102874d0fc5 0x81611982d10362)) (q (w 0x81610281d51bd5 0x31e213ac0af05c5 0x13e42788617001e 0x5945de8d5b1aae) (w 0x264057877506ea 0x1f643aa87cb021e 0x6f440543ff8fa6 0x6cc128873f10de))) (q (q (w 0x207452788068b2f 0x23f4527883c8d2b 0xa6c1928694948f 0x2d1c325803919c6) (w 0x163a34ac9f50466 0x203c26483dd0762 0x2ec4fd882107ca 0x27fc0a0806500fe)) (q (w 0x19841878315135a 0x81c1288c090536 0x95c2088419075e 0xfc2aa8df50366) (w 0x6f4403864503d6 0xb4401c85971bca 0x2d1c325869506d2 0x6f441289f50466)))) (q (q (q (w 0x192c34a85971bca 0xe44fa8233168e 0x9c46c28482875f 0x7541288c09061e) (w 0x8cc5a382d1075e 0x7ac23a4271840e 0x21cc47e883d0f26 0x291a1d7c27f0666)) (q (w 0x9c41d743e58366 0x9fc13883e4875f 0x2bc4bd8a4e87cb 0x10640a088fd107a) (w 0x26b41d783e504ae 0x8cc5a3864b04fe 0x9c41038df513ea 0x9440ea8e0a875f))) (q (q (w 0x9c401c8233168e 0x9c41d78a1684e3 0x1f240d3820484e3 0xebe1198b2104a2) (w 0x69c19282db0f85 0x9c43e482d1040a 0x230a102ca170072 0x73c4f782570232)) (q (w 0x285c1d789ad040a 0xe41198b4704e2 0x68413e42059bea 0x8cc5a3873f04a2) (w 0xd2c0c5838084e3 0x1cfc6e2860b04e2 0x81611982d1040a 0x377a138c34704e1)))))) (q (q (q (q (q (w 0xe4305827107e2 0x81611982050e9a 0x502138c14f01e5 0x81213ec793015e) (w 0xffc2b6414d829a 0x10640f281411bee 0x95c0d8827f135a 0x1f0c3a281d504a2)) (q (w 0x1f243ec87c50fba 0x19419985610c96 0xf9616889c8875f 0x2a342fe8c11101d) (w 0x118c0d981a10c2e 0x38541268b0904ae 0xf9440388151016 0xebc19985610bb6))) (q (q (w 0x534187831513fe 0x2bcc1a4819f04e6 0x2d1c01f8df5040a 0xe416889f50466) (w 0x192c5b9886e849b 0xd244fa8233168e 0xbcc43a43f1840a 0xfc4199824d1042)) (q (w 0xc3c18a89ff075e 0xd240cf8273029a 0xe46fa820515e6 0x27d41198b47007e) (w 0x11d413e424d85a2 0x9fc4d6841903ca 0x75412882570362 0x93441e8873103e)))) (q (q (q (w 0xc5419989ff075e 0x37d4168814d061e 0x8cc5a3803f0072 0xd24579856113ea) (w 0x5361028273033e 0x207c405891706b1 0xd241f8841f07ca 0x9360a6820504e6)) (q (w 0x118c5dd8ad70fad 0x1f4c1688b09089a 0x106415b80830132 0x754128825715fe) (w 0x9cc0a6824d0f86 0x8142b08af30692 0x2d1c01f80391bea 0x53616889f50466))) (q (q (w 0x93665f834b1b25 0x9ce2178677118d 0x9f616180c105e1 0x84a179c08b05e1) (w 0x974109434b837a 0xebe05a8c6e86b3 0xbaa1f2c1db05c5 0x5c435643f183d6)) (q (w 0x107e0f08afe87ff 0x10be016869b0d21 0xb223ac2c91561 0x36dc38744838d36) (w 0x182e0b78d0c8b2f 0x31ba325c0af18dd 0x6f46ea46958166 0x231e0c383769187))))) (q (q (q (q (w 0x10e421f86970059 0x245e30f8217162e 0x12424e4cd1d05e1 0x4ac12b49ef8766) (w 0xc36981c693eb 0x27ee15681308da7 0x1872523c6930e11 0xe445374a4980d6)) (q (w 0x2a2e4b687ba94b3 0x242a590c3251216 0xe2c65c4b47864a 0x189c0528a6f05b2) (w 0x12944ac4b738c4a 0xbea5dec3bb1777 0x14643d64c07859a 0x326a608c51d0a0e))) (q (q (w 0x23543de851b0a12 0x150c201854498c7 0x83610680f6994f 0x234c3dd851d1215) (w 0x236c2f887f69973 0x1fd44c588cc99c7 0x35c61d2848699df 0x35d64208dd91065)) (q (w 0x23426c2cc61120d 0x12b44714d8792f2 0x20026efc90b11de 0x22fa6f2c3231316) (w 0x379e33785130a06 0x361e47a8d87113d 0x225c464897911b5 0x6f43138bca9be3)))) (q (q (q (w 0x37ee31382d89beb 0x14146fec4611b61 0x38266fa88f89c0b 0x15b2705c627176d) (w 0x38360de86230bb6 0xb62707c4a51221 0x384631384810132 0x34e407b81670d15)) (q (w 0x16a42d387cc9c27 0x16a42d087d89c2f 0x1f3452c87d89c33 0x28c270dc6250fa6) (w 0x74c01d4e1d8c4a 0x11fc4e183aa9c3f 0x141c28c88be9387 0x388e1c58b029c43))) (q (q (w 0x294a70fc5a51c3d 0xe2c2434a5383a6 0xc5c50b885a9c4b 0x142c6d04e278c92) (w 0x142c3d24e2999aa 0x38ae66a866f10ce 0x2794716c5030f59 0x1e92717c66f19aa)) (q (w 0x38ce3de8e31864a 0x192442d8a7d1831 0x21dc19487ea94fb 0x191c4714c1993aa) (w 0x191c3d84e359082 0x37d44194e378f42 0x48a71cc7c51072 0x4de09b814109ca))))))) (q (q (q (q (q (q (w 0x38ee4028329121d 0x38f618f899f10b5 0x2b9a714ce290cdd 0x191c4354e3f95de) (w 0x19144384e419052 0xc947204e439052 0x2c7c4204e459c6a 0x37766ee8900963f)) (q (w 0x391e3ce850b0fe5 0x392628985031b41 0x18a491c2731245 0x9cc456406384e6) (w 0x24fe139893e915b 0x2c1a0c0c2730301 0x9cc4d54b0784e6 0x7e613981f89357))) (q (q (w 0x27fa4edc27313b5 0x9cc5a849ff84e6 0x2cd61398b3496a3 0xff24d6c2731359) (w 0x9cc39f43fd84e6 0x2e961398ba48e7f 0x300255bc273156d 0x9cc63e4c0184e6)) (q (w 0x277613989dc98fb 0x30e26a3c2731a8d 0x9cc6874c3984e6 0xd3e139834e9a1f) (w 0x364a6bfc2731afd 0x9cc01f4d9384e6 0xe61398038807f 0x375a6d1c2731b45)))) (q (q (q (w 0x9cc6c44dd784e6 0x2d761398b5c9b13 0x26926f9c2731be5 0x9cc59e49a584e6) (w 0xd261398348967b 0x8120cfc273033d 0x9cc0a6420584e6 0x936139824c829b)) (q (w 0x383a139c2731231 0x392e288891988ba 0x39362a384d70a69 0x1f02727c7310a69) (w 0x240259ccb3916ce 0x190c41a4b678c86 0x1fdc32187fc9ca3 0x2d9e5b388e29ca7))) (q (q (w 0x395641d864711b9 0x23ca728c6451ca1 0x1f5272bc8db0c86 0x236a3edc7db0c86) (w 0x225a72cc8390c8e 0x18ea72dc82d0c8e 0x190c3db497192e2 0x25b447c4e5d8f62)) (q (w 0x121a72fc1bd0e5e 0x257c2b64e6189d6 0x21ac32188709cc7 0x39467288e549ccb) (w 0x6ae0d581a112e1 0x25c646a898f0fe9 0x39564198645119d 0x399e48086451081))))) (q (q (q (q (w 0x39a646786431191 0x3da5cfcb9f0ce5 0x2392247c029091e 0x6a417b4e6b8c86) (w 0x29f65918a7c9cdb 0x2e644844e6f8cc2 0x39ac4814e718762 0x195467089fd1ce7)) (q (w 0x27f61c58e608cab 0x54c6864e618132 0x39de0a780f69ceb 0x123c46b84a711c9) (w 0x242447d860b12f2 0x123e0b787e3114a 0xd7417b85950cf1 0x165618b885b059a))) (q (q (w 0x1652305cd870fb9 0x259c2d3848f0c92 0x39e6327864d0b52 0x129c722896d1c6d) (w 0x39ee73c864f06d6 0x22544168c6b1135 0xa6c6f04c6b8f9a 0x39fe28587d09cfb)) (q (w 0x123c6358e7d1c35 0x19342d489670b4e 0x182c73d8e790c9e 0x16a44b385a71cf6) (w 0x263c402448f8c9a 0x182e1928323121e 0x31ae451898f0fdd 0x39f43f0898f0f81)))) (q (q (q (w 0x31ae192832318d6 0x241c191898f0ffd 0x16b43058c6b1bd2 0x2eda305c64d05a6) (w 0x39a43ed8e57014a 0x193c31384b1097a 0x37723edc48f0c16 0xc944b688e30c86)) (q (w 0x1f6c2dc4bb786d6 0x182e247864d0c16 0x229432a8a5911ad 0x16cc611862511f6) (w 0x3972305c64d0c16 0x123c32784a7176e 0x1f6e1ae8e268cab 0x216c1918e550fea))) (q (q (w 0x13ac5188649062e 0x195424786250cde 0x2c8c73346558c16 0xc9418b885b0caa) (w 0x123e305848f0c92 0x19bc305c50b1929 0x25b4477465599aa 0x31ae61b8bb78e42)) (q (w 0x1eba6f4ce4911e1 0x23a2713c8cb0a2e 0x389a724c8e71522 0x189433784eb1462) (w 0x31ae247832518d6 0x12245b385951c89 0xc94635890f1bbe 0xdac327864d0c92)))))) (q (q (q (q (q (w 0x12b4735448f891e 0x1fba635c8f11206 0xc7c194885b115a 0x20c0cc896d1146) (w 0xd4c612837916da 0x192407484a71cb6 0x229424788630c9e 0x2db45e5889496db)) (q (w 0x189c70b889b037a 0x2db632685a712ce 0x188c6efc1bd0ad9 0x141c3da8e178fa2) (w 0x3354337896d0b9e 0x383447d4e558cda 0x16a448787e31212 0x38d272bc9670c9a))) (q (q (w 0x39ba71ac87712ae 0x267c7224e6992ae 0x38d418f885b1cd2 0x193c2538e551cae) (w 0x193424785a912ce 0x25e446b4e358c92 0x233272bc7e311f6 0x28c46efc6231bbe)) (q (w 0x173c4b38e350c4a 0x39a633784eb0cda 0x189470c8a590fa5 0x2db43268e690b52) (w 0x377a5b6ce350a6e 0x377e46688d50bb6 0x377c0528ad71c11 0x2db470d86251b0e)))) (q (q (q (w 0x169c4b385a91c6a 0x255c72c4b6d8c9a 0x25b472e4d8790de 0x235a6efc64f094e) (w 0x13ac6628e099c3a 0x2db47158ddf0cde 0x343c6004ddf891e 0x38ec32287bf1086)) (q (w 0x390a600c8791206 0x2f641bc4a7d94fa 0x399c18f885b069a 0x123c6008a7d0c92) (w 0x123c6008a7d12ae 0x395a53ecb6d1bbe 0x2db647888a5186e 0x19344b385a91ca9))) (q (q (w 0x13342818e1697b3 0x335433785cf17b2 0x2db46c3864f0cda 0x259c53e85a90b4e) (w 0x1336074864d091e 0x23ac4738e0d11dd 0x16a44b38c370fae 0x21ba5ecca7d0c9a)) (q (w 0x38e2600c8691bea 0x37c43238c0112ae 0x123c2668bd91c36 0x16a44b385a716da) (w 0x232a266ca7d0c9a 0x1f5c473889912f2 0x169c2668ac512fe 0x29f432685a912ce))))) (q (q (q (q (w 0x2db64ab8e50899b 0x1334635848f1cca 0x20da5ecc64f14fa 0x23a43228c0192ae) (w 0x31ac5ec8ac510da 0x193c2478a7d099a 0x23243238832891f 0x29f66fa88d6899b)) (q (w 0x152a562c4491afd 0x36bc0314bd99246 0x2d9e1928b66986f 0x18fc4728a3514e5) (w 0x3ca635c48f121a 0x2f463588d7014a 0x239453983bb093e 0x5bc247890d0c7e))) (q (q (w 0x127a635c87911e2 0xa407b80bd1ce2 0x18fc4728c6b114a 0x23c40b7848f121a) (w 0x15745b94c6b90f2 0x382c47d85a31a1f 0x29cc25288d7014a 0x123c486863f11ca)) (q (w 0xf3c1d88d989aff 0x2b9c05e8b030716 0x359407b80990f7e 0x35fc45284d30052) (w 0x3a4478816f18d6 0x243431f88e510f2 0x37a46224c6b891e 0x2b02622c0a51c16)))) (q (q (q (w 0xb3c31d8dfb0aba 0x29cc54989690132 0x243431f88e508ba 0x25a66358ae7091e) (w 0x25a446b8c4515cd 0x21e43f18c6b0a6e 0x17d422f88be92d3 0x32e433988011c22)) (q (w 0x1984232848f0646 0xd746dc88be9583 0x200442d85f5059a 0x32e419183170ce6) (w 0x20fc330848f0f76 0x21d44708647188b 0x338a635c465091e 0x168c2ae8a110646))) (q (q (w 0x14745fd4d7f8ac6 0x35fc46d81bd0f62 0x18f431f88dd10d6 0x383a5fdc62318d6) (w 0x2b02635c45d1c42 0xb4c43a8c6b143a 0x25a45fd84a5091e 0x25a45de8bfa9583)) (q (w 0x35fe28e87b698d7 0x38426c3c45d1c1e 0x31ac6c383691afe 0x11742528ac10c7a) (w 0xda64b482d317f6 0x1f52560c4a50931 0x1f7c31f89cb1776 0x37921b4c48f06d2))))))))) (q (q (q (q (q (q (q (q (w 0x2e7a4e5c6611972 0x32e4482829b0872 0x123c43a88ed1142 0x35925cfc66108ca) (w 0x237c14d8bc305ae 0x14a43f74bbb912e 0x2fee339898b0b9e 0x13ac28e8a950f51)) (q (w 0x5bc14d832317f6 0x31ac167883c98d7 0x2eec22e863b0c82 0x35fe2ae8b9f0c7e) (w 0x11746c3c2cf0c75 0x35fc43588291b33 0x15745cf86410c7e 0xb3418b88529aff))) (q (q (w 0x20dc46c845d0c76 0x18fc2ae8d7f10da 0x388a6bfcb9f0c82 0x382c2b787a90132) (w 0x123c311889b037a 0xb5c60f4daf81d2 0x1ee4711856e983f 0x26460f88f512f6)) (q (w 0xb4c3118daf1aca 0x212260fc0e9091e 0x36be416835d062e 0x1e946e7851d141d) (w 0x21843208e0b0136 0x218c43981bd0ebe 0x35fc5cf8c1f10de 0x4945e14b9f86d2)))) (q (q (q (w 0x239c4368899037a 0x4961b48d7f173e 0x272e24789cb10e9 0x21c44748c6b11f9) (w 0xda423289cb0c7a 0x191462249cb824a 0x1194247887511fe 0x21c460f88e8973f)) (q (w 0x4944e58b9f0c7a 0x1f1a092c36912d2 0x36c43e849cb862e 0x19cc3e087c70bea) (w 0x13ac3cd8323062e 0x11743ee816f152a 0x1f5c3e6863f0faa 0xda409287c90fbe))) (q (q (w 0x2d1c43a4125891e 0x2e7e092848f06d3 0x377451f81d713a9 0xb3431d4c1f8c7a) (w 0xc5c58f885d188b 0x2eec22e8c6b864a 0x307c320863f0aba 0xf6a5ddc63d1bba)) (q (w 0x12941dd83e11b52 0x21121edc3a50b46 0x117462283e199d2 0x21c443588290aba) (w 0x18f41698bbb10ee 0x23ba5ddc6410c7e 0x2e7c0928bbb1c0e 0x275401f885c973f))))) (q (q (q (q (w 0x2eee7198325062e 0x176c4394c1f824a 0x21bc0de856d19d3 0x188c5cf8c1f10ee) (w 0xc943f04b9f824a 0x4945cf8dfe983f 0x147c28588be824b 0x37946bfc7bb173f)) (q (w 0x373e192890b1b53 0x287416c4ddd891e 0x234c0528ddd143b 0xb4c31387df10ea) (w 0x33ba6eec125091e 0x182a6efc56316e6 0x377c5b987af0a3e 0x215a305c55d0b46))) (q (q (w 0x377e3db87fd029a 0x19cc3f78ba118c1 0x158c0b78cef1316 0x1fd4186884e9743) (w 0x13ac518830d9066 0xc5c6ef860b1742 0x190431e86250646 0x23440f28d208c17)) (q (w 0x213c166835d05ee 0x3ca5d0c8cd1066 0xd745b48cef817a 0x382c41c885516d3) (w 0x19040928ba1014a 0x182c18b89691bba 0x5bc6ee812512d2 0x21740528b688c17)))) (q (q (q (w 0xc9418b8b1f11aa 0x3774320812512d2 0x272a305c60b02de 0x1f4c3e280a516d2) (w 0x4944b4816f0c16 0x1faa305cddd0c82 0x28c40da84eb1316 0x294312862705b2)) (q (w 0x2da4705886e96d3 0x2b5c43b4b69814a 0x21a43e480a516d2 0x49609286250c16) (w 0x1ecc3fc814d10a5 0x239a305c323062e 0x182c4364b699c16 0x123c6f34125824a))) (q (q (w 0x21d45a381251a43 0x392c3de4b47891e 0x1ec26eec8d511c6 0x37a6f2c8c912da) (w 0xeec2938a5705ea 0x37966f284ab0cf6 0x233c46e8e4b0f6d 0x23526eecddd1bca)) (q (w 0x397c5c44bbb9776 0x188c46488db124a 0x1ebc7138bd89713 0xeec4ac80df06c6) (w 0x379633d84ab0a6e 0x233c3db843117d5 0x317c6f2861d02c6 0x19ec33b83330bfa)))))) (q (q (q (q (q (w 0x3a46ee8bbb1712 0x18fc31e812512d2 0x31aa467cb470536 0x2404471845d0aba) (w 0x190431f863d11aa 0x2eee4b687209713 0x25c65c4832312e2 0x2e2647c8bf51145)) (q (w 0xc5c397896d1741 0x2e2433d8daf1786 0x19044b488cf12e2 0x233e1928b470536) (w 0x23424b8c63f11bd 0x233c09289071702 0xfcc2f648cf864a 0x1ce422084fd0c3e))) (q (q (w 0x1bc437f87190e4a 0x262c3f34739993a 0x1046038b1f1072 0x8540b180bd03ca) (w 0x1ce40148a7714be 0x28c45378c4f09d6 0x382c192832318fe 0x190407486250536)) (q (w 0x2fe239cc0a508ca 0x190441e867b06ba 0x2d1c467873912d2 0xf3a39cc1250a6e) (w 0x2643d285111c4a 0x2f4431802914be 0x256424d83b10776 0x18f4438845d0946)))) (q (q (q (w 0x1e92467c63f10d6 0x2b142a44b8993ca 0x21ac32088290956 0x2e2443b81290c7e) (w 0x27aa562c8cf10d2 0xc7c42289eb859a 0x20a452f80bd1743 0x21dc56288630c82)) (q (w 0x233c43480a51712 0x2d1c09289690e72 0x1ce61ae89ca824b 0x19043e287c90cf6) (w 0x4965a3812512d2 0x1d32467c48f1515 0xfc4004969848e 0xc7c19487bb10b6))) (q (q (w 0x123c46988cf1216 0x2a6428587ba807f 0x285a4e5c66f0cda 0x243418f885b069a) (w 0x242c1948801091e 0x189c50e848f1396 0x294247812505a6 0x14744c5403f807e)) (q (w 0x33542838da0943b 0xb345ac4a8b8cde 0x23ec2ae8ac58c76 0x11745398a931c1a) (w 0x2a2c487863f11ca 0x2ff2545c909007e 0x59c4a24b47859a 0x19a25accbc514ee))))) (q (q (q (q (w 0x2fae1cf84eb0812 0x2d6404c80a1090a 0xee41c587030de2 0x10e462a8b9907a6) (w 0xa431f863d0c42 0x2a2e54588d697eb 0x3662603cc630909 0x210448088e30aba)) (q (w 0x190431f863d12da 0x19ae2f7866a98ff 0x31fe01f8c7f0e41 0x1ed26d7c9571075) (w 0x25b43118e5f1cc6 0x15bc1c58c069bbb 0x11743118e0b0132 0x23e40de863f11c6))) (q (q (w 0x301e01f8c7f1bba 0x284442889690fed 0x168c5ad831f0652 0x157431f83db147e) (w 0x31545ac8b9887b7 0x212422e8c4492d3 0x2d6618f8969112e 0x1c0c24386f117d5)) (q (w 0x2e641e983b90716 0x225c26880290872 0x224a44bc0e90c42 0x225c22e8bf5188a) (w 0x123c5ac80990142 0x224e2b1863f0c7a 0x2d6c416845d17e9 0x3a42ae83db1126)))) (q (q (q (w 0x301c2b18a8b0c82 0x292c42b43db807e 0xe94252812d063e 0x237422e8bf5113a) (w 0x18f409283db1076 0x301c2b186410c7e 0xb3456d412d807e 0x237c22e863b107a)) (q (w 0xfc320863f0aba 0x224e1d383fc87b7 0x18f409683db11f9 0x2dea096cc07007e) (w 0x20dc2ae845d188a 0x18f409688e911b2 0x301c01f86410c7e 0x15746228b6a825b))) (q (q (w 0x1ec43db87a108ba 0x4b4320863f0c7a 0x236a096cc07007e 0xfc706863f177a) (w 0xf6c5fa889a87b7 0x18fc70688db08ba 0xf6e01f8c07025a 0x97442c8b471c25)) (q (w 0x85c109831f03ca 0x382c01480a10136 0x1db445c8889113e 0xb4c1a988f512f6) (w 0x25c45de883d024a 0x4b4545864107b6 0x23f21edc03f180e 0x18f41ed88f31c1a))))))) (q (q (q (q (q (q (w 0xf6e0968c07007e 0xf6c4738e0d11d5 0x3262096c12d180e 0xfc09681250c82) (w 0x13ac704412d9516 0x243c09684650cde 0x225e28583fc87b7 0x326a44dc2730cdd)) (q (w 0x200c02085f31446 0x6d4275838b0b06 0xb645188a6f0366 0x238c52b82031a8e) (w 0x189c2d1889b1082 0x18fc09280e90c4a 0x4b405284650c82 0x6d450a489d807e))) (q (q (w 0x263c33787fd09d6 0x241a46dc63d1202 0x227444d88a312d2 0x29431f863d11b6) (w 0x387244ec03f025a 0x23bc46dc66f09d6 0x360a44ec12d113a 0x4b405286411c16)) (q (w 0x22741ed8125007e 0x189456b88f087b7 0x189456b489d814a 0x4b41ed80a511e7) (w 0x46455b8ae491fb 0xca452587f912d3 0x2ad43048d470096 0x236441b855d0b46)))) (q (q (q (w 0x3a416988fd11d2 0x190431f863d091e 0x22741b5812908ca 0x49401f812d07b6) (w 0x292c0b18968913b 0xca442987f914ee 0x23cc41b8899063e 0x19041b5848f05a6)) (q (w 0x4b41ed889d014a 0x2da201fc125007e 0xfc09680a511fa 0x4b446d87bc807f) (w 0x34643d943db807e 0x1894096803f07b6 0x19141a9883e807f 0x242a096c8ff0cf6))) (q (q (w 0x243a1edc48f1396 0x255c5ad489d95ea 0x23ce289866a91b7 0x140c230811f09d1) (w 0xd4c1ab834d1062 0x279447988db0cf6 0x22743208d6b0c82 0x128c70843db87b6)) (q (w 0x235a44ec50f08ba 0x6f4472889d1796 0x243448788fb0c7e 0xfc1ed848f0c4e) (w 0x255c41f489d824a 0x23f624788f38c8e 0x12ac47f83bb01bd 0x25e441f88a10c8a))))) (q (q (q (q (w 0x2e0433d88d306a6 0x242c47b88fd11c2 0x23f61ed848f01d2 0x20b422484ab0a9d) (w 0x20cc4bc893f00c6 0xd4c1ab83551072 0x190446d8b810cf6 0x227447e86411ad6)) (q (w 0xf6e01f812507b6 0x1574549845d1589 0x243431f88e514e6 0xac4456489d891e) (w 0xc7c71d837d10be 0x494549818f0cc2 0x123c486803f07b6 0x23f41a3804a91fb))) (q (q (w 0x235c09487bf031e 0x4941b580e9113a 0x243454983db007e 0x14341fe489d891e) (w 0xd5449f854b116a 0x216a45ac4a30cf6 0x25a61a688fd863e 0x49444e8e3d07b5)) (q (w 0x2d6c45a883292e3 0x190445ac67b06a6 0x292e33d889c9447 0xd341aa893f0095) (w 0x3a451184651496 0x25c4092803f113a 0x288c09488b49447 0xfc44e83db06d6)))) (q (q (q (w 0x22764b88641024a 0x1efc206818f0aa1 0x36847058099090e 0x243431f88e50946) (w 0x10c41e848b5891e 0xeec45280290a92 0x128c45a8a370762 0x243431f88e514e6)) (q (w 0x29f447d48b5891e 0x14443df4971913a 0x49447d8971116a 0x19ec45ac89d007e) (w 0x22844bc88d292e3 0x23842a58c8b0946 0x23dc41f893f0c8e 0x128c71c4a23891e))) (q (q (w 0x19045ad893f0a96 0x25c41a983551446 0x49401f88b5113a 0xd4c6d18832913b) (w 0x38f432081290cf6 0xfc1ed88b5113a 0x49201fc12506d6 0xfc3ef87e312fa)) (q (w 0x3664472403f891e 0x29cc2ae8a930c7e 0x235a092c48f121a 0x16942ae812516e6) (w 0x123c486803f14e6 0x13ac54a8908824b 0x29cc5de88a50cde 0x21e40b7863f11ca)))))) (q (q (q (q (q (w 0x243c478848f121a 0x87a1edc879064a 0x6c45282af0b56 0x2b8452c88ad0366) (w 0xc5c3df885f05b2 0x18943138323100a 0x24345398a9303fa 0x2276052803f091e)) (q (w 0x235a45ac50b0cdd 0x49447d83db113a 0x49643c88f102de 0x4941edc34f0f7d) (w 0x123c4868a93007e 0xc440ad82fe824b 0x216c0adc35d059a 0x191c41f81fd062e))) (q (q (w 0x49401f80e911c2 0x22fa44ec48f10ea 0x216c33985f51b62 0xc5c3dd8cb91002) (w 0x117449fc90b0646 0x123c43a8465113a 0x190c6ce893e913b 0x2274247846511fe)) (q (w 0x21d4192848f10ea 0x224c2bf489d891e 0xc5c0ad8850927f 0x56e5ad88dd03fa) (w 0x18f4092803f01d2 0x215a4b8c89d0c7e 0x24043db87fd1be6 0xc5c191863d12fb)))) (q (q (q (w 0x11946088c629447 0x288e5de8a229497 0x18ec16782d1104d 0x3ca53ec3170aba) (w 0x21641ae82cd17fa 0xd7416682fe9517 0x13fc20383cc85ff 0x128439483b10dfa)) (q (w 0x343462084d70a6a 0xbfc4248439152a 0x7f454580f3017a 0x36c44184a8b82de) (w 0x35d43f386730bea 0x119442088270f42 0x2bcc42a4ac588ba 0x13ac54a4adb8ff6))) (q (q (w 0xe2c5818b010f52 0x2b6e3118adb0ade 0x2b6e56d8b2310b9 0x14743398db11921) (w 0x241c3dc87ff10b2 0x2a2c04c82d715b6 0xfc24780e914fa 0x2b1422e863f08ca)) (q (w 0x5bc3208323062e 0x49444e89711446 0x17d408e83fc9447 0xd7416686730622) (w 0x1c843fc88530a3a 0x2b144be8a2311de 0x18f40928323062e 0x25c64b8889d0c82))))) (q (q (q (q (w 0x56e31f863d02b5 0x1e924bec55d1b0d 0x89c1284a238a3a 0xccc422812b0612) (w 0x2d84087815d023e 0x17d443384e90cfe 0x6cc11d8b010fd6 0x15b413f838b0bfa)) (q (w 0x173c30f856b0c2a 0x218c21c8a230ce6 0x188c3108627177a 0x11744be886f01d2) (w 0x1904414863f10d6 0x123c436863d10e2 0x25c444e812510ee 0xc9408fc97110e6))) (q (q (w 0x21142fe8b608257 0x176c21c831f0c2a 0x21b4320882910e6 0x2ef4431897d10de) (w 0x21c4435882908ba 0x18fc320811f0256 0x47e092889d0c7a 0x236c24788f311c1)) (q (w 0x2002095c11f024a 0xca444ec85b15e6 0x233c46dc90b063e 0x47a467c48f007e) (w 0x19ba479c12512ae 0x23cc4b8c8411bb2 0x15b2479c8cf0c82 0x58c2ed80f305ae)))) (q (q (q (w 0xc7c1bb885910aa 0x37470f89a50c46 0x2ef417e8d97017a 0xfc07481fd06a6) (w 0x209c57987e681bb 0x25f618f832905fb 0x49401f88f301ba 0x233c320812b023e)) (q (w 0x238432188fe81bb 0x18f431f88dc8257 0x123c096412b8256 0x4b6092811f01ba) (w 0x49408f86411b5d 0x37606e812d0c7a 0x216c40082ad16a9 0x227208fc31f0652))) (q (q (w 0x4b601f8323062e 0x21d244ec0bd1745 0x22da096c48f025a 0x1eec4008d47173e) (w 0xd344ed885b063a 0x3a46a782d30cf6 0x123c09280dd025a 0x4b6247803f11b6)) (q (w 0x1eec400803910b5 0xc9445bc323062e 0x255c43a48cf891e 0x23fc322883f119e) (w 0x4b6092848f025a 0xc5c3fa8af3109d 0x21aa467c8690646 0x16720adc63f02b6)))))))) (q (q (q (q (q (q (w 0x7f42d583bb0ac2 0x169468748db807e 0x2122479c03f11bb 0x2f417f8a6f1a12) (w 0x5bc18b88f301e6 0xfc0fe81250c4a 0x237443748f3814a 0x1894479886314b2)) (q (w 0x37446788db007e 0x3a401f812d02b6 0x147c418415b824a 0xc5c17e48cf8a16) (w 0xfc0ad88290646 0x213a0adc12d0c82 0x235217ec869062e 0x2ed246dc869064a))) (q (q (w 0xf8443b48dd864a 0xe442b43e191ba 0xc8c18b87b70ffa 0x56c46ec871064a) (w 0x380a0adc12d0c7a 0x2bcc42948f38bfa 0x21b419183170ff2 0x18f401f815b11d2)) (q (w 0x43c184415b825a 0x274c27582271bae 0x20e46a380451462 0x209c501898f0f42) (w 0xd5c1a689db134a 0x189c6a7867b0666 0x20cc31286230c42 0xfc092815b12ae)))) (q (q (q (w 0x89e06e812d0c82 0x20cc1138d191081 0x374092862512ae 0x3004096815b0c82) (w 0x56c0968641024a 0x18f4320815b1b5e 0x217a06ec125025a 0xc8c18b880515e6)) (q (w 0x22dc43a412590f2 0x56e18b87a2825b 0xd744f282278f4a 0x37401f81250cf6) (w 0x21d4192812c824b 0xc2616983e0825b 0x49457383e19646 0x18864f287a0824b))) (q (q (w 0x49406e8d210c82 0x2c7c32083688c4f 0x49624781250c4e 0x494096863d11b9) (w 0x10b42cd4125891e 0x63c3dd43698b3e 0xfc6f3890b023e 0x49406e848f121a)) (q (w 0xfc1ed8a92823f 0x1882216c11f024a 0xab4490448f92ae 0x209c3f387a1069a) (w 0x123c420831f0652 0x47c320803f12ae 0xfe09280dd085a 0x1dfa06ecb191159))))) (q (q (q (q (w 0x5343be411f93ae 0xc5c092c7730eee 0x188c5eb442d8646 0x16a42d983be891f) (w 0x12d406d849f0ca6 0x189e14d8be08c43 0x10b2329c03300c5 0x123c44f48ad807e)) (q (w 0x38fa45bc8d111ea 0x1ed22cac64d0b2a 0x383443b48dd8bb6 0x1f2443788731c56) (w 0x165632685a10b2a 0x1dfa490ca7b1159 0x190c3c849d394f6 0x263c72949d78f16))) (q (q (w 0x193426485b90646 0x16e601f89d70c9e 0x1204243845f1125 0x39942dc8b6693af) (w 0x16e44e989210b73 0x7e22cac03f0b2a 0x1f6c3b545b9966a 0x1f6e19183171ca6)) (q (w 0x3992490cc050c39 0x1dfa3edcce10fb6 0x1884216c03f085a 0x165671f85950fb6) (w 0xc5c400819f10b5 0x17c42c0419f8646 0x1f6e18b885a8c43 0x67e095819f0f75)))) (q (q (q (w 0x1f6a4e9c2af13f1 0x1e540cf80db13d6 0x38fc2ca8875007e 0x2b1c247878e833f) (w 0x1e243c1803f12ce 0x1e2c32784a70962 0x1dec32286470f22 0x191c3ea4595807e)) (q (w 0x225c33747db8f8a 0x391444d8e3693f3 0x28c673f879a9407 0x280a52cc1bd091d) (w 0x326a2cac59514f6 0x67c2ca4a038a0a 0x181c00187468b2b 0x2a2e66a83fc94fb))) (q (q (w 0x188c23982d70add 0x33842ca4adb8c4a 0x1dec323878a8b2b 0x364018806295cb) (w 0x1e4257ac107021a 0x29ec580c77b0c8a 0x67c01f85951ca2 0x2c0e25489f28b2b)) (q (w 0x15aa4e6c1dd1399 0x12641dd88a10722 0x173c2fa88bf08c2 0x23dc5a3c66d0c46) (w 0x242c40088d31b52 0x21d419283231642 0x191c470864511fe 0x2c862ca819f107e)))))) (q (q (q (q (w 0x11747108a351385 0x28d62df86069387 0x2d562ca8dcf10e9 0x23dc56dc39115b5) (w 0x12cc46988a116aa 0x191c4708b210952 0x67c2ca8795107e 0xe444a0419f807e)) (q (w 0x23ec45288d70fc6 0x193467085a70c46 0xfc3cc893512ce 0x16544ab8ae48b2b) (w 0x123c3c14941807e 0x19342d485a7158e 0x1e3c4a0897f0f12 0x13324a0c967007e))) (q (q (w 0x396472d87db14b2 0x193467085a712ae 0x25042ca893512ce 0x39ca266c94114f6) (w 0x255c2cac79914f6 0x1f6e01f84cd1602 0x12d401f8b6d0b29 0x67c32784cd0fb6)) (q (w 0x6440bf8062899b 0x1f6e266890c8b2b 0x272a4a0c19f12ae 0x2e7c33749cb899a) (w 0x270c4704ac78f76 0x272c4a0883f0c8e 0x19ec3ed4ae5899a 0xc745a388009603)))) (q (q (q (w 0x20fc32388e111ee 0x2b9446989cb1282 0x2c041a6885b099a 0x270a572c19f0fb6) (w 0x234e47088d30952 0x11ca470c9a50701 0x321c09b49c38c4a 0x276c4e180990f76)) (q (w 0xe445808357069a 0x234c57289831142 0x23dc4a0883f0c8e 0x1f6c6a785951396) (w 0xfc2668795033e 0x242c4b48b00826f 0x13340cf890d026e 0x1f6e06b89c4826f))) (q (q (w 0x4dc47f86451829 0x187a09bc19f099a 0x25820cfc43912be 0x7f44d344cd81b6) (w 0xb3c3a782fa907f 0x18fc4728a9301b6 0x1d3e09b803f0f32 0x1fda469c3170ef9)) (w 0xc8c47187b1143a 0x232409b863f064a 0x47bc1370c7e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1823994134176776196),(21,9740061028098951421956),(22,9740205143287027277828),(23,9740205152083120300036),(28,102815948316796),(29,8560190063046580011160),(31,7986389017),(32,66498742336049359281422377),(37,544757697216952384430357291049),(45,14942214005766452543494),(49,11678236816),(59,8117486221324723634324),(72,119686534117683002794442758),(85,25389877290222879466635268),(97,215425143324316050159313223684),(105,10256777031044749778962),(106,1744480360882367976155257424183302),(110,66497819985342022083092628),(111,9408812373322172383384),(136,124259512541362),(138,53332488216599),(143,1135012669414613016),(146,83566776385560),(148,8154023897059201384501),(149,136354878636151),(150,136352327729205),(152,435807185773673309542933856309),(153,3726656680788855390229),(155,8054038581),(159,436889300727308305),(162,46733807747091),(166,12550774941),(173,102265050898485),(187,61026049794084),(192,123706736386201),(205,1008911880453062808),(207,1139472834641862704),(213,8560320698775278100647),(229,1393944955634238029669111417719568725748793348),(247,1324087980348211239),(248,1324114368627277863),(249,1324114369164197927),(252,7010587004609315938448),(258,126456387969181),(262,1807965588250882678806),(275,105565599793205),(276,247607957051759258752778289156),(278,4501537032622733451283),(290,1193490186344906756),(293,4501537032622934736915),(294,106115422822557),(306,129757741613220),(310,19607695129203419520865495694713159684),(312,283744370790965268),(313,16980353181),(314,99516809453721),(316,69219341839917901845012500),(318,531454995149824019),(336,1582186420220897410657437207363590),(347,4584299993203945413842448470376588),(354,58830650449961),(373,34088551759894),(377,4353679326865300561939),(382,954868686601748533),(383,1148520721598955670),(385,216197523877076997),(388,138551351525429),(389,77077544292515455434113174),(390,9408794286896254992428),(418,9187527986383426224180),(420,106115422855325),(421,454892702174330888),(423,106115154387101),(428,220702223016165384),(436,8781690634858845773990),(461,11953868503918762827780),(462,11953940561512800755716),(463,11953940565911115702276),(471,117110270763165),(474,179226167279687),(475,179227241021511),(476,179227241136199),(478,14362935495),(479,15436677319),(480,76169041809067450147610660),(493,139650930237609),(495,18740379562070184911183897),(496,1148556456330977333),(498,99517413531796),(504,463904850170945558),(506,14942340130748496445506),(507,140203706032315),(509,106115691405456),(510,1786060),(511,1012664271464551554390421651462),(519,8707908163811694452905),(525,15503868091),(526,1031448573240443021),(527,1031427131153162388),(528,4612194980717128228937),(533,114912656949392),(534,105563317788725),(535,1582206226354241226135316910358532),(544,12396644407632368042000),(545,12396716465226405969936),(549,1482925),(556,2292179711394543328832672076382214),(557,14647120165776485146642),(564,4501537039771236974642),(565,454910297178931221),(570,117110539198621),(574,139102785282197),(577,14647039066893768007684),(583,535983886699143204),(590,106115154411564),(614,972895731307700377),(656,17114316911),(658,170159960773531231882384267237159247970310),(659,1040450275608436886),(660,508966138030923824),(664,1576312652513886238),(665,1576312652513853470),(666,1576312102422495262),(685,1787987333028282467),(690,118780356360881985766342660),(700,1062977070777917636),(702,8707903660212067082409),(714,106114550341785),(715,17614096554156082120614530692296097798),(732,9408663734191557648528),(741,8707894651363544965293),(754,982944340239705695252302151686),(757,4612194978517299175441),(768,100617461989524),(770,1648379043718709294),(771,1648378493627318318),(773,123151745294389),(774,16040902830),(775,66800973817955370804969525),(784,9335083949869669654692),(787,4169459609948582846505),(805,100617461932185),(808,136904768659609),(809,905319193217540233),(810,139102449279060),(817,671105070465196114),(821,139103590645965),(832,247607956756593339174915981316),(833,1947311891208839670930036022845446),(834,1769950938648330244),(835,9187519006129589387462),(836,1787965337157812228),(837,193138595101778536932424335364),(838,1805979735667294212),(839,14794766178158820032578),(840,14610172612439680614406),(841,1842008532686258180),(842,117110270763161),(845,3252489),(846,3318025),(847,3350793),(848,3219725),(849,14351918195407746891782),(850,14462598659850004201478),(851,59380809375812),(852,14794640053176776130566),(853,3187055),(854,15089787958356128956422),(855,193137991266184144307630505990),(856,3252501),(859,3252503),(861,3350807),(862,3219739),(865,486444291267928132),(866,193137990638882247014325813254),(869,3350817),(871,3219749),(872,3252517),(873,163423802844818829279664062468),(875,3252519),(877,3350823),(878,486444291267928137),(880,136904768757975),(881,11252865191024542220294),(883,310774765319299077),(887,3350845),(888,3219781),(891,563005485335552041),(892,423386199433338905),(894,3219805),(895,3252549),(898,3252551),(899,3285319),(901,896278454763855880),(902,14499618272979467206722),(903,14610298737421724516418),(904,262472305979671137239970709570),(905,3219821),(906,15053020595190753755202),(910,12483272769),(912,14295466108),(913,531458844581601302),(919,1026913084486623269),(921,990909029164671124),(923,64382015229984645896634504),(924,77076068480919862084280360),(925,122105640140007374858846224),(927,7121285482900595490973),(930,1026913082406707240),(933,4501537037571811065906),(934,140200283398314),(935,17046626357),(945,463901001410486280),(949,16711630906),(963,9777152703221035737092),(982,14631403676),(1000,119860459012136),(1005,1148518522240098457),(1017,119860459044908),(1033,14499438109751106387972),(1048,119860459126838),(1055,127005875314838),(1062,495452588020785193),(1069,12483231802),(1075,119860459208768),(1087,4169428086949006385193),(1097,125908712857797),(1099,139103053643933),(1101,2072733),(1102,118761684787223),(1108,32039744327098153717252100),(1110,83570870198325),(1113,100617462005910),(1114,16980336797),(1115,8412670170691707732004),(1117,100066363900055),(1119,136354073247864),(1121,486444288650321940),(1123,869299193499590809),(1127,1139532213974704182),(1129,837753097937133592),(1133,1135023667215499317),(1134,1026906485336973421),(1136,106114214789278),(1145,1076422440597069897),(1147,8449572621505811456053),(1150,102262970974261),(1160,8449599696438547857609),(1161,436896996973273119),(1162,508963389318815791),(1163,153825576393764435997749855806019287957508),(1164,1031445275377049801),(1165,4353823461296977666073),(1166,391858252256043033),(1167,436866207963070472),(1168,1148480032755671088),(1169,123706736386205),(1170,139104060448981),(1171,262470492037476332790507159556),(1172,17614319690375003757726382730969661444),(1173,99517749035029),(1174,864796144299327633),(1175,139103321931834),(1176,64987511328574877718732850),(1177,14647012061241271173124),(1178,16711852185),(1179,12953542812),(1180,4612194980716322562053),(1181,20771479616322655426023469252228661254),(1182,108307600261140),(1183,8560320698775345209508),(1185,7969898756287098986644),(1186,3763523139640452431888),(1187,837768498012233768),(1188,121504424476780),(1189,495452587550883862),(1190,959366238378950813),(1191,855786745484271773),(1192,193140408490553001469529890820),(1193,950326599504117810),(1194,100617259835431),(1195,17114341559),(1196,118761685950662),(1197,864796144097034298),(1198,4353927053985890885673),(1199,2072685),(1201,100065961246871),(1202,1071983720276500646),(1203,16711999717),(1205,2089023),(1206,16980287645),(1207,15369650354),(1208,117110203187254),(1209,963870937517965464),(1210,292183169190877664491053064261),(1211,2150158270771006118235229424582662),(1212,3726625148993387438105),(1213,1026919682362179621),(1214,8523215510103115874357),(1215,16711868629),(1216,136904701681880),(1218,136904567431369),(1219,136904768561305),(1220,8412530542063915925548),(1221,139103590645933),(1222,69218419556783805007446152),(1223,16980418733),(1224,797230050293841964),(1225,16979435613),(1226,130854770163776),(1227,47834460618772),(1228,68010047216041584393093256),(1229,70126110225840184923570312),(1230,990912329042010260),(1231,17114341563),(1232,1482916),(1233,1482921),(1234,106114751733918),(1236,12282306710),(1237,824256599149428880),(1238,12819243169),(1239,531458844581601318),(1240,140203706032311),(1241,56631627382820),(1242,30240126828564),(1243,123709890707514),(1244,8560320698775009566884),(1245,563017030879158357),(1246,8523368657784919367830),(1247,88521357598816),(1248,8560329682331811217544),(1251,109406776270916),(1252,160626238498417080042890779954383341879300),(1254,9335097462319832473769),(1255,12148121748),(1256,1062977070912282820),(1257,779215655408902280),(1258,138550008356917),(1259,1031445275444158612),(1260,102816485318825),(1261,140200686117008),(1262,140200685969568),(1263,102266124640309),(1264,534840575527900425226289602610),(1265,1022438076189417620),(1266,16980385949),(1267,7121222428107295891601),(1268,50583374045252),(1269,140200283398294),(1270,2072669),(1271,4353895523839958990921),(1272,106115624198313),(1273,9335025397028340605081),(1274,71333006696414731956347029),(1275,1076429038002413616),(1276,16980213917),(1277,3914933431841384533235083862605877),(1278,972894627433259077),(1279,140200551866512),(1280,17114341535),(1281,9298172444575498739836),(1282,1135030262943187009),(1283,1135009369000779821),(1284,16711753897),(1285,102816619552941),(1286,1040449725517078678),(1287,16980344941),(1288,8707908163813708046537),(1289,842273747578904733),(1290,414377898519330841),(1291,12752216237),(1292,574474001664461016664517189785),(1293,725165861937872960),(1294,1139536614101721245),(1295,531476438915391510),(1296,35738288791561),(1297,1139532216055365696),(1298,508966138030718993),(1299,508966138030858257),(1300,869299193298362528),(1301,59380540940324),(1302,8523364151435908800665),(1303,14352044320389790793794),(1304,1139532215451189288),(1305,131403519107230),(1306,1648378493828644910),(1307,120411020517574),(1308,1013430875927609489),(1309,124259244089522),(1310,454892702778163205),(1311,1040457422299799716),(1312,1139531116543770772),(1313,88255274428408691668852740),(1314,12550840484),(1315,1472713363241877508),(1316,508967234253758473),(1317,14832803964),(1318,463901000940683272),(1319,463901001410486308),(1320,64874877435911),(1321,1040457419816509606),(1322,463904850171019305),(1323,1040457422434017446),(1324,4390779999839381266473),(1325,508960089106333704),(1326,67627213692964),(1327,328785314464317460),(1328,25994561772653000066646020),(1329,18777556473198315224145453590945931270),(1330,31132976175407585912995844),(1331,1031448573777649837),(1332,12752183465),(1333,9334975845334053494932),(1334,106115624075313),(1335,382851052867067929),(1336,8707903660214080315556),(1337,139653412757623),(1338,623989484221031550559092809753),(1339,328785314934104084),(1340,69219341839917902650318868),(1341,16711868569),(1342,274854729019007262602865721348),(1343,454914145604149268),(1344,454911396825079828),(1345,54431530385428),(1346,454910296172298260),(1347,508963389520060452),(1348,436884899660742676),(1349,2072794),(1350,486444290798067748),(1351,3579096243393221804052),(1352,486445391383535689),(1353,139650191532151),(1354,508960090381426720),(1355,508960089106317320),(1356,9335169524312118607992),(1357,1031423832416952468),(1358,125906229543081),(1359,564532698138107373520033136656),(1360,50583374045204),(1361,164709626901478246635922841812898878111748),(1362,1040435979809603753),(1363,1947311891813782304172406491709446),(1364,2271830445472209030955562512285702),(1365,16711753881),(1366,8707786535833684967581),(1367,136904701575369),(1368,117110136520861),(1369,117110136520857),(1370,8781695141208057897161),(1371,106114751766686),(1372,4353895526038982172710),(1373,2150173129678439523142843855552528),(1374,391847256133091353),(1375,117660026478744),(1376,968391031967523014),(1377,91812442480648),(1378,64987621936985024204554284),(1379,16980574328),(1380,414377898519330836),(1381,454893802491289620),(1382,193138595433891991701994733572),(1383,138550746554427),(1384,237708063957665923211175526406),(1385,67626139820052),(1386,136904768757961),(1387,563003285440184340),(1388,255045572327589054522597621764),(1389,535983886699143221),(1390,531485236082286630),(1391,12147916837),(1392,382835107532316680),(1393,7969952814327443783828),(1395,139654889734197),(1396,139650460000321),(1397,116010624819348),(1398,1482900),(1399,2081021),(1400,837768495126552628),(1401,127006143783081),(1402,65289927142860925175013524),(1403,531454996156563478),(1404,16711852233),(1405,391847256133115929),(1406,454892702644117512),(1407,102816485245076),(1409,1139528917520195737),(1410,106115624181929),(1411,2072787),(1412,15503868082),(1413,563017031214735452),(1414,247711724743057416),(1415,774687862700204076),(1416,17114292383),(1417,391843405828882440),(1418,680108418610380838),(1419,1751936540138848260),(1420,8117346601489669456017),(1421,531478088451285062),(1422,8560194570494699421841),(1423,1135012671427887157),(1425,17114292407),(1426,864759855247261741),(1427,125352715067437),(1428,531472590490353686),(1429,67626139820100),(1430,62870636635070971071570060),(1431,17114341520),(1432,106115691372688),(1433,1013428676904353937),(1434,140200551833744),(1435,1148518520494489624),(1436,1026915284315185189),(1437,995415928669397190),(1438,106113610735753),(1439,8523368657784315240601),(1440,8560329707622390669481),(1441,414377900465627173),(1442,36876591420795475506798642),(1444,4612172460519632576532),(1445,563009333559468052),(1446,414379000178581529),(1447,1463706163987136516),(1448,9408708767438448345232),(1449,102266662002753),(1451,106114684551231),(1453,117659958976631),(1454,130307497607341),(1455,995415926924337330),(1456,140203705983159),(1457,463904850171043881),(1458,869299743993724972),(1461,102265051390005),(1463,508967237542289425),(1464,279798025256529416402686427142),(1466,990912328638914717),(1467,117659959255191),(1468,19607857388478132929523068392725069828),(1470,454889953663721480),(1471,797232803100295327),(1473,8560320698774942449828),(1474,102265050898477),(1475,102266125385793),(1476,139103321980992),(1477,508966136890007597),(1478,508963389520060457),(1479,508966136889843753),(1480,1148465737426681881),(1481,12752158772),(1482,70126220964796988389924912),(1483,1582191373794258791633498526580740),(1484,4169401049959085973529),(1485,292170473846228521325665894420),(1486,1393950400982937126613093883445492111445639172),(1488,77076105374398117925355573),(1490,118761685876886),(1491,2292174757820739162940200003551238),(1492,328789163828887577),(1493,4169401049958951755801),(1494,4169419070954866581540),(1495,815232899636076552),(1496,85766269444137),(1497,774654873324322857),(1499,123159597514848),(1500,50583239294995),(1501,16980287612),(1503,184668477859241989),(1504,1582191373794443268085283301785604),(1505,328789163828871193),(1506,436871705521192977),(1507,3323194893363826760661510446543267181711573010),(1508,11145132046658270196481835483415064152001717862406),(1509,382835108740366361),(1510,531481387657117734),(1511,252563344724350988826827685894),(1512,125906229469332),(1513,1148522366168301616),(1514,123314344747336099095494722),(1515,454917444139032612),(1516,1013430876934357149),(1517,4169419077551936348201),(1518,12282405028),(1519,990910679572963476),(1520,508967237542551600),(1521,436884902143983641),(1522,4169401045560502591513),(1523,1008892082800304153),(1524,2089071),(1526,486444291670253609),(1527,119860459110452),(1528,9335119980317432512564),(1529,2693463351933144473625),(1531,1040457421292904614),(1532,102262098108469),(1533,626466878999043531105802518572),(1535,57430728741692988197101576),(1537,119860459159610),(1538,17113669695),(1540,105564995911839),(1541,1062976521022054601),(1542,53332421550100),(1543,62129588445220),(1544,16980353237),(1545,136352395354232),(1547,119687825596956837415600194),(1548,138551351410741),(1549,1135006622973657132),(1550,1013430876867133593),(1551,1134999469436608552),(1552,136904701649097),(1553,16711983273),(1554,140200686051488),(1555,831929559901816484800003047440),(1556,108311895253074),(1557,963870937719316632),(1558,973055026759360682935169073188),(1559,18777434771310937015454889897082617860),(1560,17614096571487847502423012084151386128),(1561,1062976521022021796),(1562,819722210310119483),(1563,131407075983518),(1564,140200686002345),(1565,4353895523839958892582),(1566,14499523684189595672582),(1567,2048768509300306193827614299308036),(1568,427877700808679444),(1569,292768063391211537),(1570,124258908332215),(1571,4353927053985890820137),(1572,97309530832932),(1573,5704802324),(1574,20605184107796781495969785073182982164),(1575,46734747738132),(1576,250093812170447533423001124868),(1577,2089190),(1579,508960090515742797),(1580,6510207008),(1581,7584186447),(1582,3210062261837581459476),(1583,508942496181854240),(1584,1139541005369638956),(1585,138553297174612),(1586,1819515279467397166),(1587,46734680629268),(1588,508966138701799465),(1589,76170665509904433950408757),(1590,7583948848),(1591,12282405012),(1592,2147688455),(1593,328785315336847385),(1594,508963389520125997),(1595,1139532214243139642),(1596,18777597010780121137229795922674761732),(1597,26391030841349),(1598,8707845087027290022045),(1600,864785694038827049),(1601,819754096349077556),(1602,8302025713055834144816),(1604,544987237797502998),(1605,1013430876867469472),(1606,14631403632),(1607,1139541012483276900),(1609,202684525636100104),(1610,119860996178004),(1611,100063477383175),(1613,138553096503420),(1614,802215371406646180177395392537),(1615,2292179709278148300181285718179856),(1616,127006345191574),(1617,53332622319625),(1618,328801260268757017),(1619,53332622811168),(1620,1148524020133961894),(1621,382823562593116179),(1622,6174711875),(1623,4353697344013394501654),(1624,119989023840495796924596230),(1625,11953940565911115702281),(1626,15168061523),(1627,6510313551),(1629,15369429173),(1630,106114214789265),(1631,106114214764689),(1632,563017031214661709),(1633,563017031214604365),(1634,17114644673),(1635,4169428084752130842692),(1636,508936997617082376),(1637,436879402505281544),(1638,97314363261036),(1639,33853834064318994309169168),(1640,76770700660638330011238416),(1641,1049464070926041191),(1642,2072781),(1643,16980410540),(1644,50583642480708),(1645,220690126978818056),(1646,136904701550793),(1647,508967237810782253),(1648,16711999657),(1649,9335119972063175688236),(1650,9335038908376978964628),(1651,463904850439495721),(1652,864759855247564864),(1653,454910294360227845),(1654,125906229543085),(1655,83015275585556),(1656,495452589698629654),(1657,761199607496974345),(1658,19042611016973841802141704),(1659,99517748977817),(1660,47152018080079915230937104),(1661,990910679707459780),(1662,531476438915391558),(1663,8412553066102185599013),(1664,99517749108905),(1665,531457195313979417),(1666,238717171549937672),(1667,4169459609950059102241),(1669,531457195314110505),(1670,508960090515644448),(1672,99517748903973),(1673,68726725304412),(1674,463918595744276488),(1675,1031426580322664492),(1677,959382179283705925),(1678,1582191373794258791636246970105860),(1679,454892702644117542),(1681,563009333827960900),(1682,2150175607069896720337866078683142),(1683,118780098020881167816916998),(1684,689133216292995105),(1685,454910296977907782),(1686,106114684526745),(1687,531472589483565078),(1688,4353823453049633685526),(1689,1582191373794627758048966672064521),(1690,3800421132487614603289),(1691,1876149),(1692,436871705521209361),(1693,62129654865929),(1694,79793273545154528748314628),(1695,1148465737426706457),(1696,3209981194294838632456),(1697,486445391383207977),(1698,1031426580591648813),(1699,106114550341789),(1700,486444289657053225),(1701,8560081976655388672039),(1702,140203706032303),(1703,140203236270255),(1704,25390246441303524050518020),(1705,35666890761363059643064389),(1706,59380406312996),(1707,486444290798026772),(1708,454892702174224403),(1709,563009333223923732),(1710,1360499281025226840769628169463433708523732998),(1711,8560320664682497744916),(1712,15503646870),(1713,8117526769666905841817),(1714,3578997148809330630676),(1715,436889300727177233),(1716,563012082741321764),(1718,12953510044),(1719,14315177848892199338000),(1720,8449599696438547783828),(1721,12148088980),(1723,106115422937257),(1724,98967590248507),(1725,1135001672419336245),(1726,138550546104379),(1727,139104865722488),(1728,140203370799303),(1730,1067421288924741676),(1732,140200685994141),(1733,100617260679327),(1734,262473817026211141840734928902),(1735,4353895527688249614374),(1736,436899746289295377),(1737,106115624149149),(1738,1076422439858675760),(1739,106115422937254),(1741,1040457421293019305),(1743,114912388489360),(1744,17047437516),(1746,508960089106333764),(1747,8449581680390569533588),(1749,1947311891209171793375510361325572),(1750,508942494772543524),(1753,463901001544704022),(1754,463901001746030614),(1755,119988322805682997972582406),(1756,986392784549593245),(1757,13540261456164526620678),(1758,125906229543060),(1759,486444290798067732),(1760,869294795788623926),(1761,869297544165146778),(1762,1148524020402372778),(1763,12147007509),(1764,6678284364016685645909),(1765,6678284364016685686869),(1766,14295670941),(1768,50583239335955),(1769,454910294360268805),(1770,486444288650280980),(1773,12550840468),(1775,126450682773548),(1776,1148480033896603696),(1777,563012082606833700),(1779,139104865755256),(1780,139654957080672),(1781,810740300292562984),(1782,9297717495241696944160),(1783,959366238379024541),(1787,54429986775078),(1788,76169705891856856027668516),(1790,990912328974688413),(1792,1135012671294603304),(1794,1013430327111540893),(1802,810740296265924657),(1807,8523427196330986225816),(1811,1139532215987470420),(1812,17047724189),(1813,16980115520),(1814,1139534415615590556),(1815,2072801),(1816,105563586273333),(1817,138551351279669),(1821,139654889570357),(1824,963875885588340800),(1827,1139532215451222060),(1828,69521647352004485703180361),(1830,105784588312519601408966686),(1831,1837520880809984030),(1840,972894623742074901),(1842,1035945574925262912),(1846,104465887019179),(1850,4169401049958616137759),(1851,283744370790965256),(1854,9408348437680977616937)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b144f982cd02b5 0xc8c18b8c6b0c76 0x4dc320845d064a 0xc3247fc55d085a) (w 0x23fc4a0c323062e 0x4dc3a7864111ee 0x20a4266886891ef 0x190431f88f710d6)) (q (w 0xff247bc42d026e 0xb345af88ff8a3e 0x1fdc428898b06ba 0xc8c18b88e30f62) (w 0x18fc5ad886b064a 0x1fca4b0c1370e9e 0x28b4230898f19aa 0x21240b18a9492d3))) (q (q (w 0x79400d82ff020a 0x26416b8211042e 0xa6c5fd84eb08e2 0x260e18b83230c4a) (w 0x25a44c18d850cd9 0x36c2b1874f0c16 0x1d3c1f08323064a 0x25a621688f712c2)) (q (w 0x1e843f388cf1315 0x25a44c1c323163e 0x187a4b4c1370c82 0x269e2e785f11902) (w 0x41424f801b0e15 0x11c454a809902c6 0x10e44d3867309d6 0x20a406d88730c4a)))) (q (q (q (w 0x198c06e470b8c82 0xc247198c190252 0x218c312870b10ee 0x10b43208829167e) (w 0x25844b4886d026e 0xc94471466391ee 0x214401c87f68e17 0xc5c192832311ef)) (q (w 0x258609b863f0f62 0x4dc32089f30619 0x347c0f282fe861b 0xa6c18687b502b6) (w 0x10b4191831701b6 0xc343dc49698e9e 0x1d3c191831712d2 0x2b14419430d885a))) (q (q (w 0x19041918317061a 0x19844b08663026e 0x2c463180dc861b 0x2c7c71983091832) (w 0x1904186832511b6 0x2152186c42d026e 0x236e33087fb0072 0xbfc0f28dad113d)) (q (w 0x236c0de848f1092 0xc8c06d874f167e 0x36b43dc48db862e 0x56c39782ff03ca) (w 0x36c3a788db040e 0x173c467867282b7 0x20e40de87a10ada 0x4dc320862302b6))))) (q (q (q (q (w 0xc344b08663085a 0x56c1f0874e82b7 0x4dc320815b163e 0x1904266882882b7) (w 0xc3609b863f10d6 0x21ac3208b3f1051 0x4dc0ad842d0c7e 0x133452c8862899b)) (q (w 0x21bc216830d10d2 0x24ba0adc66302b6 0xc3633d831706ba 0x1e8446781810a95) (w 0x190433b8609061a 0x10b40ad874f026e 0x30742898ba4861b 0xf8458f41818302))) (q (q (w 0x1d3c320830d07c3 0x2e24184430d826e 0x127c31c830b06ba 0x21ac41480db0936) (w 0x18fc216815b061a 0x56e09b874f0c82 0xc8c18b88f70f61 0x198409b863f10d6)) (q (w 0x4dc31f886b0e16 0xbfc63b82268617 0xa6c5fd821103ca 0x19b2186c3170646) (w 0x13ac5a1442d98c2 0x10b414d8bfb061a 0x260c4a080db0c16 0x19043a786250ac6)))) (q (q (q (w 0x12cc2548323026e 0xc36185815b115a 0xbf4424848f10a9 0xa6c10881e505fe) (w 0x12cc25483170e9e 0x22b418580db02b6 0x12cc18684a9116e 0xbf6185815b115a)) (q (w 0xbf40de89eb10a9 0xc3418b874f01b6 0x20b217ec30b115a 0xbf441c883314b2) (w 0x4dc18684a90c82 0xc2c0ad88ad0966 0x1d3c09b864107c2 0x142c28f886685fb))) (q (q (w 0x269c186c6730f4a 0x218c43688730872 0x56c01f877f0966 0x21ba1f0c2fd0616) (w 0x12a443483e114b2 0xfc3bf84b310c6 0xf8617e830b02b6 0x36c1f08ba110ed)) (q (w 0xfc17e877f1052 0xc2c09b874f0c82 0x19ec1ae88d285fb 0xbf4257877f0ef6) (w 0x190401f815b0616 0x1e820adc1370e9e 0x19044ab866f119e 0xbf63a7815b026e)))))) (q (q (q (q (q (w 0xc2e3a7895702b5 0x1df43b983490eed 0xb3c17c43e18652 0x1e841a487e6885b) (w 0x190418f8329104e 0xc2c420813702b6 0x56e17e81370c82 0xc5c3bb8af30ef9)) (q (w 0xfc0ad87750646 0xbf63a7803f166e 0x18fc0ad8a690fa9 0xc5c428430b826e) (w 0x18fc435830b06ba 0x2cfa185c74f026e 0x36c65043498966 0x1d3a247c2fd0616))) (q (q (w 0x56c3e4815b0e72 0xc2c06d883f091e 0xbf63a7895705fa 0xf8c2068a371061) (w 0xeec01b85ab1432 0x27cc3d0430b8966 0x2b6c41943e38952 0xc8c3f343e387c6)) (q (w 0x10362ae85a5139a 0x19043bd83e316b5 0x20e21f1c137007e 0xc2c41683e3081a) (w 0x56c3e2803f0ef6 0xbf409b864116b6 0x19ec1ab88e08617 0x20a46a7859507c7)))) (q (q (q (w 0x1dec0ad87c50616 0x190417e874f007e 0x25f4420430b826e 0xbf40ad87c50616) (w 0x21c20adc1370c82 0x36c4f58857062e 0x1e44320883b14e6 0x56c324812b007e)) (q (w 0x29cc4ab81370c7a 0x56c31e86411076 0x754402403f826e 0x4ae0d98217051a) (w 0x1740ac803d0205 0x2d4c1848822826f 0xe440998a7e82b7 0x202418c87e48267))) (q (q (w 0x307c3e142fd93be 0x208c19387e48617 0x2ca43b3440d93aa 0x2012247c0150032) (w 0xc8c42f849f829a 0x10945e744cd862e 0x209426687be8c17 0x188e04580aa899b)) (q (w 0x4ea312c0bd1911 0x6424b46638a16 0xecc3d4470b802a 0x1d3e29784968e73) (w 0xc3a364c6c902e5 0x20b616687919cda 0x3fc41dc1a11165 0x215e2aa8bd6907f))))) (q (q (q (q (w 0x7ba438cab311ad 0x1e7a456c6850daa 0x36c4d448b7862e 0xa9c1578062919f) (w 0x234e0e7821b054f 0x2ca246dc7410c09 0x1c42a248e1817a 0x41c03e89aa91ef)) (q (w 0x24be06d807d8212 0x118a4a0c5550ded 0x53c249496189ce 0x1d603a804892d3) (w 0x27024bec44d0921 0xb7a4c1c5a503a6 0xe443f749a783a2 0xe642b749ab8ff6))) (q (q (w 0xbbc0678d1c9383 0x1b447b49c385da 0x2716164863a91ef 0x16722bbc5770cd9) (w 0x47433149cb8342 0x275620585708cc7 0x35224f9c39713d2 0x2a2516c66d0b9e)) (q (w 0xeda346c68d0d66 0x5c1754a37948e 0xb246764a47802a 0xffe0b483fe94b3) (w 0xbb2539c6b501a5 0x31ec0164a7f84d2 0x27060df89c0958b 0xa4e0b8829306e9)))) (q (q (q (w 0x2b7202ec05d0091 0x22744a54adb83d6 0x376a44ec1eb0b22 0xef43434add815e) (w 0x261e2d389868d0f 0x2ee2090c15d0241 0x114c069415d813e 0xc6c3f44ae5889e)) (q (w 0xb4431d4b019006 0xc3c0908314963f 0x2c861d98c3a8243 0x28f20a2c09f0289) (w 0x1c42a34b3f814e 0x2e2a5a1c17106ea 0x9d25a3c5df0872 0x376c38e4b5583b6))) (q (q (w 0x2d6e2d2857e96b3 0x87a5b3c45f19c9 0xeda5b4c1cf03ee 0x17d43384b6d8e06) (w 0x217a5bdc51f16e7 0xc8c18b88050072 0x2e063df866110f2 0x2bfa5b6cb6d1651)) (q (w 0x7645714b898366 0x76451f4ae3874a 0x2e861658cf6973f 0x2cc5764ba38f7e) (w 0x2e045d18824974b 0x2e8e2ed89089703 0x2d62573cb8115cd 0x2bc3df4bb58166))))))) (q (q (q (q (q (q (w 0x243c573882516b2 0x2752573c8791702 0x29bc3c049d5880e 0x22061c383831102) (w 0x29be07c8cf306e9 0x2fe01780bf0489 0x198401c4b5992a2 0x13cc21b85469703)) (q (w 0xa8e37182a29773 0x3e2371c4eb1591 0xe644994bbd803a 0x2f3e34f871e9267) (w 0x319c1e58443005e 0x11dc2a380f900d6 0x2fae2fa886697af 0x165a5fac2670b19))) (q (q (w 0x165e0528c0d1ba2 0x2df25fdc50b1bf9 0x1bbc38a4bfd851a 0x301e1638d009803) (w 0xdd260ac81304d9 0x5343e04c1d853e 0xa8a61dc79b183f 0x31345694c5584ba)) (q (w 0x9b40f38d3295a7 0x19aa626c211042e 0x28c5de466b8a3e 0x12c6258864e977b) (w 0xc9c38e89a31875 0x35600a80d498c3 0x318e400814d0f75 0xbaa635c00f08ed)))) (q (q (q (w 0x5ac352420d841a 0x321e0d98a4498ff 0x1f02648c2c70f21 0x1ee264cc1d103aa) (w 0xe242c54ca18bc6 0x139c18a4cb9870a 0x337a672c9c50242 0xa45534ced852a)) (q (w 0x4c0788c670046 0xe0c1c4856a954f 0x1ed40a687fa99e7 0x1edc10287fc9a03) (w 0x1a1c2568980840b 0x34262898b728ffb 0x34266848e2d0cdd 0x17bc3f94d0f970e))) (q (q (w 0xb45e784409a33 0x34ce11b85f89a43 0x355c00f809d0da5 0x353e1c88a8d07a6) (w 0x30fa63fc16518fd 0x355c2b5809d0146 0x17cc5f74c3f8722 0x13e42f386689ad7)) (q (w 0x318e631885a9aeb 0xc6c3ff814d10b1 0x27a26c1c7b9064e 0x18ac5694d8589d6) (w 0x2b744ec879c95a7 0x2c045aa87a295bb 0x2d561b5831b02b6 0x361260ec16b1839))))) (q (q (q (q (w 0x204c1774d858716 0xc3c0d18a449b0f 0x187420284409b33 0xa6c10a4d9d8c2e) (w 0x4e00980170eaa 0x86a5f8cbf10ce5 0x15744e64da38062 0xeae20b83aa939b)) (q (w 0x56a6d4c2cb1bdd 0xfc4d7415b86d6 0x1c8e01f8722935f 0x262a533c55f14cd) (w 0x16945a04daf8a16 0x363e3218d8e9683 0x182a509c2cd1425 0x15745ad460b8032))) (q (q (w 0x2bde01f8af696b7 0x28c250cc4b31431 0x81c0254a318832 0x4de0af81368097) (w 0x60248fc0c7123d 0x190c5904181895e 0x33961648ce49643 0x28624e1c6471385)) (q (w 0x191456d4a198b56 0x2d561938b5495b7 0x22722b2c0a70ac9 0x16944e6489d8c8a) (w 0x36c622884e0939b 0xb8a113c2270f3d 0x375e0578dcf9932 0x149a6ecc22f0361)))) (q (q (q (w 0x15bc44345278956 0x15aa443c3830712 0x1b6c3a44ddd8bce 0x6400b858e9bcb) (w 0x37c66dc83fc9bdf 0x299c1fe4df3859a 0x157c4dc4df588be 0x76c4d049b98b62)) (q (w 0x34be6978abc9bf7 0x34ba6fec3270fcd 0x15642c54d2f8192 0x20dc69a88e89bff) (w 0x3d2474c89911b2 0xc9c6314bff97fe 0xb244a64c638636 0x381e26a88929c07))) (q (q (w 0x3826250896309d1 0x1ec43d08d350f6d 0x38361608abc9c17 0x1f7223ec47d1bb5) (w 0x35bc2a24e0f852a 0xe841fe4d6f994e 0x19ba709c47f1c23 0x7b45664e179822)) (q (w 0x355a70cc2ed05de 0x13c466c4e1b85ae 0x3876409863499b3 0x207640e83bb102d) (w 0xea2710c31b0249 0xc6c3e343a9882e 0x281a711c7e1082f 0x2c065808a07864e)))))) (q (q (q (q (q (w 0x36c2712cc510add 0x1e826d8c65909e2 0x268c3eb4e2d829a 0x38de0d7863a9c6b) (w 0x118e6dc830f08c6 0x25da71cc2c90f3a 0x20123b3c8830ece 0xc9c199896b142e)) (q (w 0x38fe31f8cfc9c7b 0x22aa721c31b10b5 0x2ba2722c42519fa 0x37a574ce3d12d6) (w 0x22ac3b340df895a 0x9c60a482708ecf 0x363a71ec4271c89 0x5bc6384e4583ca))) (q (q (w 0x5bc62c4e4b8ed2 0x18bc6ae4c59915e 0x254400484730c56 0x312c29a85451a1a) (w 0x1aa43968c0d01f2 0x16c36f822b1abb 0x1ef428a88ee8457 0x394e0dc82109ca3)) (q (w 0x183272ac45108e1 0x3ac5ff427784ee 0x313c6134e5781de 0x9041084c278a6a) (w 0x147c5f74e598c2e 0x397621f85469cb7 0x243a6f3cde711d9 0x25ac5748e5f95de)))) (q (q (q (w 0x3cc5e280d495d3 0x399e22383fc9cc7 0x1f72716ce2d0fcd 0x14141fe4e699346) (w 0x19dc2c98c369cd7 0x1b8406f836106be 0xd7417b45938cf6 0x26143fe83be986f)) (q (w 0xc3c0d18bdc9cdb 0x2f0a737c2c706ba 0x2641708e718366 0x1ff447c839108e6) (w 0x11944518d351202 0x210422787e10536 0x21fc0a688029ce7 0x26142d388f91202))) (q (q (w 0x164c4718e7315aa 0x241c3f080e90592 0x240256ac8411346 0x1b8406f8a551b02) (w 0x1b863f0884101d2 0x3606012801f1c31 0x1ff43d480df1c15 0x1e6c07489851cda)) (q (w 0x1ff66708c5281bf 0x2d1c2758a0f1a9d 0x26160b78a950872 0x10aa697c6471a5d) (w 0x10ae2a6892d0822 0x2fba496c4611c11 0x322c2154d4f8a16 0xaf4413442b8cf6))))) (q (q (q (q (w 0x9ec1b34c8b8576 0x19ec21581590cee 0x197432f8ad282b3 0x19046c080f886cf) (w 0x128622684a08857 0x197e38283b71651 0x1f02569c5850c19 0x36063fb87ef1a6a)) (q (w 0x1ffa704c20718c1 0x39b65748a0517ca 0x1f340b784f51529 0x1f367048e350fba) (w 0x1ee2739c14d0f65 0x39ee5748e7997ca 0x1f347368e73029a 0x39ce19380e90b26))) (q (q (w 0x39fe63f8c3d08e5 0x3dc34381e71356 0x3240148ddf042a 0x1fbc3f88d81089e) (w 0x11943fb87570fda 0x38b461d814d0536 0xe440f38e7e9b03 0xa4680821501ee)) (q (w 0x1ea406f844f0192 0x1e9c3a987ab0f62 0x360c61d829b1b02 0xc6c19384651c5a) (w 0x53473640df9c12 0x39ec3d94d01864e 0x37c3e68d019a02 0x2ccc03140df9ce6)))) (q (q (q (w 0x38e41af83611246 0xc6c42d832708ca 0x2cce2758d5a8f9b 0x1f326c0c0c907e1) (w 0x216c63184c3029a 0x36043d847cd8636 0x30ec61082050f9a 0xc9c5748e2d0b26)) (q (w 0x3a463180df1c12 0x1eca06fc31b10b6 0x297433442059cf2 0x37c6808c608b27) (w 0x216c737831b10b6 0x2b543de40df8636 0x268c5f287e08f9b 0x241c57487cd11de))) (q (q (w 0x2ba43708a748f9b 0x238a370c9070fc2 0xb044d186e1157a 0x2ba442087cd10b6) (w 0x216a06fc0df1216 0x37e06f8acf1cde 0xc94370c14d0f3d 0x37c3e6c15b081a)) (q (w 0x56c0a687bc94eb 0x37c53a8acf881a 0x2945318d5681bf 0x2b1e56380de94eb) (w 0x2b1a56ac31910b5 0x226c06f47fd8ffa 0x1ff473d879a958f 0x37c71787b3158e)))))))) (q (q (q (q (q (q (q (w 0xd1432640df958e 0x27fc733854c868b 0x19ec1af8e051246 0x2b1e1af8bd88ffb) (w 0x27fc5638a39099d 0x3a4231835f1246 0xb2406f864908ca 0x145473544638ffa)) (q (w 0x157c65a446388c6 0x11941c583ad08e6 0x200c1418acc875b 0x2b5c62584730012) (w 0x31641ba8a8901f2 0x133e502816f15d2 0x36623fecdfd1081 0x69c65a49238592))) (q (q (w 0x1ff403282db099e 0x264491835d13fe 0x53416482dd0592 0x534206446388c6) (w 0x184c5eb446388c6 0x11dc6ad80f90012 0x1c62267c4f50a8e 0xe6422082ed1026)) (q (w 0x6cc53747fd993e 0x248e4d789b503ca 0x28e65748c4304d9 0x28e4563c1bb1369) (w 0x2f5e15d80a5007e 0x126a5ecc6d31aa9 0x16025f2c44d0956 0x319c3fe4c2196ba)))) (q (q (q (w 0x187c3208dbf1aae 0x30ee62f88588ffb 0x241da8a830b15 0x1a240f880f90856) (w 0x3041768abd187a 0x10ae382864105de 0x161c31a84511791 0x7c421583670bfe)) (q (w 0xbbc06082ed187a 0x1b6434886a50582 0x30743208d0300b6 0x22344608237120e) (w 0x97410385370ede 0x190442e82c105da 0x1c744208ae906ea 0x2a0e2318b0101be))) (q (q (w 0xf3c23983b10941 0xeb413288f90722 0x7b435143ad8786 0x367429387171202) (w 0x14dc3b788c11146 0xeb616583ac8943 0x23e42af811116b9 0x1dbc44685cf0ffa)) (q (w 0x126c2c389529793 0x128429384ab1202 0xb2c5e444a19146 0x190417780bd075a) (w 0x241c250885d0582 0xdcc07580ef06ce 0x238c05e8a8302d6 0x340c55e82ed05de))))) (q (q (q (q (w 0x190444688c115d2 0x217442082c101be 0x2c040ed85370e3a 0x11da1b3c46302b6) (w 0xdcc02084eb0dce 0x28c00e80f902c6 0x230423280e91472 0xb0406f8641111a)) (q (w 0xd9c3f0885d1082 0x1caa1b3c4630e3a 0x3e429a80a30d12 0x2d0c51088f709da) (w 0xeb60b78ae906ea 0x35744bb85c90855 0x1a443528abd181a 0x974681805b0db2))) (q (q (w 0x2ee432082c105da 0x81c1518c3d0857 0x1a94477888d046e 0x9743b788c11a06) (w 0x190442e82c105da 0x1f845de8a388943 0xdd406083ad0942 0x5bc6818abd05de)) (q (w 0x1904160836711de 0x22343b7885d1082 0x37c574871d1182 0x29ba1b3c4631602) (w 0x76c171809903ea 0x2ba461d44a195d2 0x30ec3e345878636 0xd9c5808ae90942)))) (q (q (q (w 0x1286231831b02b6 0x2f4469801b01e9 0x2640fa89a91b16 0x172616381db05c6) (w 0x12840b189b70095 0x17243e3846501d2 0x37c0ad8b0106ce 0x161a250c31b08c6)) (q (w 0x1f1c250885302de 0xd9c580831b0b92 0x2c02250c46302b6 0x118c0ad8367180e) (w 0x10428a8a028b0f 0x1f844838c5f02c6 0x2ba423280e90b0e 0x26a22c3c4630942))) (q (q (w 0x76c171809919de 0x1cb438b8c268b93 0x398c35486a308a6 0x1c6a373cc0d14ee) (w 0x1514480c4430d12 0x32ac08a8c4109e6 0x2ef46218c5f0dce 0x29dc5748375050e)) (q (w 0x3cc061816f01e6 0xdd41438bbd1886 0x3892061c16f15d2 0x1b9e27984ed08da) (w 0x151c23784011201 0x83c014846b0dce 0x37b43f04901813a 0x161c477816f0b92)))))) (q (q (q (q (q (w 0x56c1b38b0115d2 0x87a1b3c4630942 0x1ed40f287b70b4a 0x204c6df82ed1c32) (w 0x81c32087a712a2 0x1d4c3d586a50036 0x1ea45f2847288c7 0x24ec231801f0012)) (q (w 0x1b0429981131b62 0x1ee414586a90e5a 0x31406080c90f62 0x3e40798a21017a) (w 0x14dc3d587530f4e 0x37c574837504fe 0x2f6456682ee88c7 0x1ee414f828b0bb6))) (q (q (w 0x274051841f0f6a 0x2ba41ba84630132 0x1eac3a987a70602 0x76c10380df0c82) (w 0x118e3cf83270f3a 0x12862ae85a51705 0x5ac3d587a71599 0x356c6338b9c8b0f)) (q (w 0x1eda2e4c6170c3e 0x29e42a9855d122a 0x161c2e488dd91ba 0x1e740ed87530f4e) (w 0xdcc0b58165064e 0xe4c00845878182 0x319c22081c90086 0x33e2008c61f0ffa)))) (q (q (q (w 0x36c400885d30bc2 0x1cb438b81130a66 0x1a8c35086bd0d9e 0xc9c5748c7f0d52) (w 0x5943d587530f4e 0x1282008c37302d6 0x180c3da87b70a4e 0x4446e86170ffa)) (q (w 0x32407787b10b0e 0x2ba423280bd0182 0x14dc06f87530f4e 0xc9c3ce81db040e) (w 0xdcc0b581650f3e 0x31fc13185cc8023 0x244938d8718f2 0x11c423984f10cce))) (q (q (w 0x18c431982c31986 0xbac17780f50c5a 0xc0457487b90022 0x19043d587530f4e) (w 0x118c0b5816501be 0x176c5ec40118f42 0x107c17787b50f72 0x26404e80a301d6)) (q (w 0x2ba410384630022 0x1e743cf87530f4e 0x37c3d08641064e 0xa1c566820c8023) (w 0xf7a021cc4306ea 0x10c0b283731a3a 0x1ed46e98a390586 0x2ba43cd8a591886))))) (q (q (q (q (w 0x1e8432087ab0f4e 0x133c04c8afe8087 0x445f387b306ea 0x2ba4021820703b6) (w 0x37c193879d0f3e 0x178464e84768023 0x1bc430f86670bb6 0x59414d8c7f154e)) (q (w 0x185c2e78c328087 0x7845b085fd0c1a 0x13e42788aba8393 0x176c6ad8c690c3e) (w 0x1ea402181c90f6a 0x1d4c3d38bff14be 0xa6c72b8c430f56 0x1e6c57487b918be))) (q (q (w 0xd74193879d13b2 0x9a430b40438592 0x1ed461e85db0d4a 0x264078841f042a) (w 0x317c14d81650086 0x1d4c3d385370f72 0x1e6c6218a0b0f56 0x2ba4193879d13b2)) (q (w 0x444ec879b040a 0x2ba4193879f0f3a 0xd9c1b58e330f7a 0x1ef418d87a28023) (w 0x323a008c3670022 0x13ac22186731b7e 0x14d42a18545194e 0x1aa4351872d0e2e)))) (q (q (q (w 0x8f41418bfb181a 0x3243ff88df11d6 0x3e40798a21018a 0x27945748e4b18b2) (w 0xb0c65840438022 0x1aa406282ef1512 0x1f9c37486eb0c82 0x1d5c3f687f1065e)) (q (w 0xa54145829f0ff2 0x37c574837515d2 0x279416983010cc2 0x10c1ba40f18022) (w 0x3c441e8ddb0132 0x1ffa021c14d15d2 0x201a078c81f0646 0x3c20e4c7e70646))) (q (q (w 0x288462a40f18086 0x2b844d78bd7018a 0x20f444488b90e46 0xdd40788237103e) (w 0x3c60218c7115d2 0x1f043f280a51245 0x2a220e4cae90392 0x1aa40628cab1962)) (q (w 0x206419786e90dd6 0x31646388661101a 0x304003868a840b 0x2b844da8881018a) (w 0x316410280a50e46 0x31c4574846501d2 0xc0400889e5040b 0x20e461f802e841b))))))) (q (q (q (q (q (q (w 0x265c2e785f10012 0x1a8c11586970cda 0x2ee4417882b18e2 0x2fec4184263981a) (w 0x20dc13180c7106a 0x3cc18089e516f6 0x2a04003802e84c7 0x1a941158697185a)) (q (w 0x8ae6068c710d46 0x201c052826315c1 0xa5414581c9041a 0xdd40788c5f183a) (w 0x10e021801115d2 0x1ff4473866b07f9 0x23fc3b48885141e 0x3132078c8b511d6))) (q (q (w 0x1f5c52281b30606 0x20dc32088af110a 0x239c2ef8d548393 0xb8417781b303be) (w 0x724078809901d6 0x20dc32082c90ff2 0x19844f2803911d6 0x3c64f280108073)) (q (w 0x239c4758a630ff9 0x23645fd83fd0cd6 0x1da40528afb0576 0x20dc40c8885115e) (w 0x5bc1b9803901e2 0x2ba4021816502d6 0x376a01cc01101be 0xe423280e90172)))) (q (q (q (w 0x2e614a83748087 0x1e74078c3230f3d 0x83601c87b88393 0xe40088d090391) (w 0x8143d042638086 0xdd41458c1d01e2 0x10c131820d15d2 0x10e01c83010022)) (q (w 0xe40218e2f17cd 0x301c3ce40398022 0x2c8c01c40438f36 0x216418c87fe8073) (w 0xa8c5de8b9681e3 0xbb4060825d075a 0xb046818abd05de 0xdd442c88890632))) (q (q (w 0x23ac3208c7118b2 0xe406f8ae9107a 0x2d62106c01113ca 0x2682131cd570732) (w 0x83462f80b91932 0x1ff4473420d95d2 0x2214339898b0b9e 0xbbc07588970ed2)) (q (w 0x190416087f916f6 0x214c41b88eb0632 0x5940b5816f06e6 0x37c57489e5041a) (w 0x207a0b2c0390022 0xe442c416b97f2 0x83418b881e841b 0x2062151c165041b))))) (q (q (q (q (w 0x2af2197c853062e 0x202441388511916 0x201c706881686cf 0xd9e5748367062e) (w 0x56628b81590ce1 0xbf411b8205104d 0x2ba41ba828b183a 0xbbc0518acc840b)) (q (w 0xeb621586410582 0x204440688071032 0xd9c0ac8205062e 0xdd460e8c710516) (w 0x2ba41b582a318be 0xe40b2801101be 0xd9c0ac832e840b 0xdac0b2820502de))) (q (q (w 0x2aa20acc0390022 0x11bc07b81510802 0x4cc48085430a8e 0x23d414386e708d6) (w 0x2a6c1ba8c430366 0x26404e80a305c6 0x1db473480f10186 0x2ba447588891172)) (q (w 0x56416382e50072 0x1f02061c01113ca 0x173c13140f19346 0x142c3ec8673130a) (w 0x3cc07c83fd1b5e 0x1d543e587cf16f6 0x59404c8dce82cb 0x301c1ba8c1d0516)))) (q (q (q (w 0x317c05c8e3501e2 0x5641698ae90186 0x10205cc01113ca 0x58c0b78e3504e6) (w 0x119407489e50172 0x10601c80110cc2 0x1c05f40b9841a 0x215461f8dd50456)) (q (w 0x31dc339898b0b9e 0x211c3ae8c5f046e 0x2b8460e80f31096 0xa2c5dc80a5181a) (w 0x20244298ae906ea 0x396c4c5400785fa 0x98c07c40bf9b5e 0x1b4c2b640c381e6))) (q (q (w 0x30c04e80a318a2 0x8dc2e78bef09aa 0x2ee440688110eb2 0x30c6a786728187) (w 0x1d6462f8b7b130a 0xdd41458c1d101a 0x2fc40d8ae9062e 0x279400383171032)) (q (w 0x10417e80110172 0x58c64240078072 0x5ac33885cf06e6 0x1c0b7832f0a2e) (w 0x1e01c80110082 0x30743d0828b0759 0x1ecc62f804306ea 0x1e9c3a987ab0f72)))))) (q (q (q (q (q (w 0x2e1c11b8ae90f46 0x4406f8d0f17ce 0x1c1138039000e 0x127a003c36b0072) (w 0x46003890f064e 0x23c40b78c5f1211 0x444d189e50fc6 0x1c3df800715d2)) (q (w 0x217c18d8e5e8023 0x1c26680070022 0x463718670800f 0x1efa01cc1c50d11) (w 0x268c2064041829a 0x1f8419387c08087 0x14243f940438086 0x268c3e940b98a36))) (q (q (w 0x205205fc66f0a3a 0x10c05f832312da 0x25b43fa40bf800e 0x10e0038043017e) (w 0xb341ae866b1be1 0x30e19387e0817f 0x1e7206fc0430f75 0x3c602187bd064e)) (q (w 0x2e1c0e4847d0c9d 0x37c02180070f5e 0x318c485404381e2 0x3c66fd882281bf) (w 0x1c7402189d90dc1 0x10a078c04301e2 0x3c41b58e33029a 0x3c6078836b0612)))) (q (q (q (w 0x10c3cd8237183d 0x3c43f08e4301e2 0x1c32a87ae8087 0x124a021c0431c2e) (w 0x36ec30240f189ae 0x52473b41598852 0x5ae16382f682cb 0x2b9a102c63f1571)) (q (w 0x544391420d8b2a 0x98e1b786c48457 0xa1e0d081a505ed 0x2112151c45f0245) (w 0x21dc3f5832f8642 0x68c18743679602 0xf7e1468e0e875b 0xa8a0aac1550245))) (q (q (w 0x17609d814100ba 0x1f22151c33519cd 0x10ae43787eb0372 0x27c05386e70265) (w 0x18d2231c391150a 0x14056808f011a 0x234a046c0f301ee 0xa44729408f83ea)) (q (w 0x1244068860a815b 0x33c51b447d8926 0x127e2278c890922 0x181a250c4a319f5) (w 0x13361cd86fb0d56 0x19ba267c3f90bf1 0x1c3cc45279446 0x10ac5d6453391ae))))) (q (q (q (q (w 0x33844b3887310de 0x259c62945878fd6 0x1fac6408bf28b93 0x103e2d7840e8bf3) (w 0x370a306c31f1af5 0x37fa335cd470462 0x380c3b9468b8bfe 0x1aae165863a8d43)) (q (w 0x9dc33c46cf88ba 0x161462946e1861e 0x1bc637f871a8dc7 0x175e32b85d70cd1) (w 0x218c225858718a5 0x25da2c3caab10f2 0x21a238ec29d0512 0x33c22c3c587126a))) (q (q (w 0x1d560648d2f180a 0x1ede1608d031391 0xedc0118d270e05 0x7ac0f381530c16) (w 0x125437c82f1157a 0x18d23ecc0c9089e 0x6d410847fd8cb6 0x20d62f988669063)) (q (w 0x38ca41cc29d0429 0x220660c8309029a 0x384a44bc20b03e1 0x2fac3f548d38c6e) (w 0x1e7c5b587bc91b3 0x23fe0e989b891bb 0x34a07dc0fb1175 0x22ee17882ed029e)))) (q (q (q (w 0x11544548d8d1bb9 0x6441fd48a988ae 0xf42480c38106f2 0x1a9421986850042) (w 0x1aa2491c13f12ee 0x29c249dc289053a 0x16ac11049538aba 0x5341844221806e)) (q (w 0x20d42c049858fd6 0x21dc1948984906b 0x9ac0678922930b 0x18c42ac8df705e2) (w 0x81458d85910a5e 0x18fc0f583b31642 0x2614558880a840b 0x346c2b849238c72))) (q (q (w 0x21bc21585e90b26 0x7ac06a49b7846e 0x34dc4db40d5928a 0x202c10380b510ee) (w 0x1faa491c923130a 0x261440589231b52 0x2642af82789247 0x120e241874284f3)) (q (w 0x21bc0f0827905c5 0x21a443b88730bb6 0x9e64c2880b1246 0x21dc13c8b250fd5) (w 0x34dc494886e84f3 0x356c6e8846f0146 0x26ec31586570cb2 0x1d7c43288610efe))))))))) (q (q (q (q (q (q (q (q (w 0x21a427a89851016 0x24a613c88771246 0x1bdc1cb8c010655 0x18ac32b865908de) (w 0x218418089bb1a26 0x13d413c898510ca 0x1bde43b892310d2 0x21144dbc65b1375)) (q (w 0x248c43486f71393 0x21da37bc27910ee 0x9e449188691392 0x9e41648dbc84f3) (w 0x24a405786f710de 0x1d5213cc9851016 0x2c8c41446f78766 0x176c2b5475590f2))) (q (q (w 0x24a631b8c209247 0x4f24c2cb5d04c9 0x368c2dc466b8cd6 0x240a4e4c2cf03ea) (w 0x11ec494490398a6 0xd444d2447b88be 0x1a22494c38106f6 0xb2454e49d98732)) (q (w 0x282e1648dc49407 0x19a2511c5e3171d 0x1d2251bc65909de 0x47403b4a398d3e) (w 0x12a42404a6f87f2 0xac41fd4a7188ba 0x303a53cc38106f6 0xdc1124a838072)))) (q (q (q (w 0x149627a8524844b 0x25da310c1dd0c41 0x187a541c6911506 0x181a544c43f053a) (w 0xacc1fd4a9b9bca 0x3ca553c90106f6 0x1852554c0c502ce 0x28451e4ab18bb6)) (q (w 0x28ac007856a947b 0x99c0f5860a9573 0x3243208abd05e2 0x2aee53682148c17) (w 0x84a573c0291499 0x3952574c21100d2 0x259c4814b2189e2 0x16ee2c285ba92cf))) (q (q (w 0x16d21dfc585077d 0x16142db45b58b0a 0x15762ae89028b6f 0x240a2ccc5991205) (w 0x166c481459d8b3a 0x167e2cf89028b37 0x240a2d1c5a31205 0x16ac48145a78b4e)) (q (w 0x16a62d489028b57 0x240a2d2c5a51205 0x7f448145a18b42 0x15862b0890283fb) (w 0x240a304c6091205 0x80448143bb8776 0x7de0fb89028403 0x240a0fdc1fb1205))))) (q (q (q (q (w 0x7fc48142038406 0x26064c0890283ff 0x240a4dec9bd1205 0x28fc4814a5794ae) (w 0x2c265848902947f 0x240a2bec57d1205 0x30cc4814b25972a 0x2d76605890296b3)) (q (w 0x240a5cacce11205 0x27444814b9d99ba 0x2ad655a890293a3 0x240a5dec5851989) (w 0x2bcc4814bc997ee 0x2836506890295e7 0x240a5ebce1f1205 0x294c481441b8836))) (q (q (w 0xda61b4890294a7 0x240a50cca191205 0x16147244b419682 0x25964b2890297b3) (w 0x240a5f2c5851cc9 0x358448143498692 0x1a1e343890297cf 0x240a4e5c9cb1205)) (q (w 0x2da448149839306 0x2d6e5ad890296d3 0x240a5cfcb9f1205 0x366c48149cd939a) (w 0x2a96552890297e7 0x382a557caaf1205 0x16144744bf78b0a 0x886110890291d3)))) (q (q (q (w 0x240a370c5850dc1 0x261c481495392a6 0x9de2c282769207 0x19b42e78be90c31) (w 0x261e1d98d2a8b0b 0x209a5f4c2910c2d 0x143c2504bf99c5a 0x15742d0857e8943)) (q (w 0x2ffe0dc8a8c97f7 0x300642c899f10e5 0x1212605c1c11455 0x32404c8493089a) (w 0x30044844c1d936a 0x8cc0a681209803 0x84c11d82148243 0x24040bf8ab68467))) (q (q (w 0x2944da4c1f94f2 0x97c034842e9843 0x2d8c0a78a4f0696 0x7ac15d803f05e2) (w 0x10be336890680d3 0x25ec45c876d00d1 0x29c3ee82d30ac6 0xb4c2b1897b10ae)) (q (w 0xb4c2b1897b136a 0xb4c2b1897b1842 0x55c041806292f7 0x2422137c37b04de) (w 0x2c9c2174c2192ae 0x26446c4442f8b9e 0x29c628499186d6 0x10c45114c27828a)))))) (q (q (q (q (q (w 0x30ee4c787f89867 0x13ac23b4c3f863a 0x2ef44b34c418cde 0x313606b80629887) (w 0x314e120823b0c2d 0xff2418c2911061 0x1ecc50d8a6b0cc6 0x255c41b89b50132)) (q (w 0x46c5a8466386d6 0xff4285813b1632 0x2643d98a1b14d6 0xaf418e82d90ff2) (w 0x1e341b5866310a6 0x239a331c8ef11e2 0x286e0de81b51876 0x1eca331c8ef0cc6))) (q (q (w 0x28044784a6b9a5a 0x198c3eb8a6b134a 0xd3c3d946638f1a 0x16ac01a8b68869f) (w 0x2cfc1c88e191132 0x30fc3fc88e714ea 0x1da444288af063a 0x1944d282bb007e)) (q (w 0xd5c4ed834d10a6 0x20dc478867b0666 0x232c47788eb069e 0xfec188434f8cc6) (w 0x1ecc1a38db89403 0x1fe41fe831d10a6 0x230c47385f10bde 0x286c4774a6b8b9e)))) (q (q (q (w 0x29aa50dc34f0fae 0x286c16c80110572 0x198c46580a511de 0x26d21a7c34f0fae) (w 0x198c46580a51436 0x27e21a7c34f106e 0x1eca331c8ef0bea 0x1fe250dc67104e6)) (q (w 0x21b419187b30cc6 0x2edc477834f1436 0x198e2528cfa869f 0xdd24dec4a51379) (w 0x126a50dc28b0676 0x335c477496392c6 0x189445948ef846e 0x18ea312c21103ca))) (q (q (w 0x34dc40c48b38aa6 0x8dc66b4a6b869e 0x23be53588ee94eb 0x2064477844b0ff1) (w 0x112c40c434f869e 0x29ae0dc8bac91df 0x1eca5a8c2070085 0x129c3eb88e9075e)) (q (w 0x259c611864f097a 0x1fe41488b7c96d3 0x23ac3eb80290896 0x22645b488e70b52) (w 0x16a6327864d097a 0xb1c16d81a112e5 0x129c07488e912e7 0x38d432785a9097a))))) (q (q (q (q (w 0x22642ed8bd88b53 0xd3c32685b311d6 0x158c3eb85a91196 0x23a461188e691d3) (w 0x23a63eb8b950fae 0x19342d38a8d1131 0x23ac2ed89a10366 0x26862d488cb069e)) (q (w 0x282e52281a31415 0x339c41b4a4590b6 0x1dac33d833306a6 0x23c447489a11416) (w 0x16a4465800710da 0x16a469b88e68b53 0xb2c67b87b28b53 0x19aa2d4c5a90f1a))) (q (q (w 0x1cfc55b82430232 0xd3c19487f88cd7 0x23a60f2859c8e7f 0xb2413a81a31b89) (w 0x281442987b310da 0x1fe41a786610642 0x2686478873f1032 0x1ff25b4c19113b5)) (q (w 0x93443647fd8582 0x19841908a0510a6 0x2ede3d987f9069e 0x204c0608b9b0d05) (w 0x1c6c38c85e5182a 0x1a0e181806f0882 0x13c02a80c118f1 0x2c843418bc101e6)))) (q (q (q (w 0xb8441b809918ce 0x288c181876917ba 0x232c14885e30c2e 0x22bc1a787f9129a) (w 0x206416587b3110a 0xc0e4d0878d0e7e 0x232c0038ca910d9 0x23c441b83af0402)) (q (w 0x1f5c181863d0c82 0x16a447687b3176e 0x26843c6873f1032 0x23c2100c3c311d6) (w 0x2814429886d1b8a 0x198410081a30642 0x2064165834f0ff2 0x2b3452f42018e7e))) (q (q (w 0x2f7417088370132 0x6dc0d988af110a 0xa410a82691786 0x10f414885e30c2e) (w 0x20644d0878d1446 0xb2c1a787f90e7e 0x239a181c73f1032 0xb8c54e80991b7e)) (q (w 0x7443d9894d1196 0x80444c83030fae 0x23ac3fc85e30596 0x8061a7873f1032) (w 0x10041cd86f10881 0x85401186908607 0xc42dc443d8bca 0x17963308b548b53))))))) (q (q (q (q (q (q (w 0x1a0e166835d0dc1 0x1b86429814d0401 0x1672378c34d06f1 0x1b843d947198762) (w 0x164a1a7c34f063e 0xd3c47746e18bb6 0xccc62f42018402 0x10cc27b8546869f)) (q (w 0x1094214858a8867 0x23044f287aa8e37 0x3114425473f8652 0x1e3637188c48ed3) (w 0x1c6e248862f0e35 0x108c3d9c02907a1 0x108c69547d7884a 0x32424b47f9884a))) (q (q (w 0x22e455888b09033 0x16be21484230b5e 0x20de10084f50a81 0x20da3fcc7f91161) (w 0x20de2138423098e 0xe7a261c4c30401 0x6541be439f969e 0x31b413f829b10ca)) (q (w 0x20bc39183331172 0x117424d80bd01b6 0x25f423f48539156 0x12ec250850f1156) (w 0x1eaa250c427084a 0x150427584870162 0x143e21384230952 0x13ac3d580b10909)))) (q (q (q (w 0x113421384230a82 0x109428788ab0922 0x2192287c03f084e 0xb6419280991332) (w 0x21b40de839e90db 0x23043198457017a 0x214c2508491092e 0x119428782010976)) (q (w 0xf9c3b08427084a 0xe7e01f838b10fa 0x219445c829b18d9 0x231418f884b133e) (w 0x1c8c41744a19182 0x9ec0c080bd01b6 0x231433d86770666 0x264c2a041818942))) (q (q (w 0x10a421188b90c2a 0x13d465b44a1884e 0x80425088c10a1f 0xe7c4538e3d0302) (w 0xf441e6801b0042 0x108c01f87b30f0a 0x19d44604181884a 0x185427585cf0bb6)) (q (w 0x10a421188b90a82 0x316c45c439f884e 0x16944e886758b9e 0x1f3c3c6839f1162) (w 0xe2c1e6439f8302 0xe7e2128423073e 0xe2c1c8857d1161 0x1d862128423079a))))) (q (q (q (q (w 0x2302429c1dd12a5 0x214c45885db124a 0xa543f88761114e 0x1e3462d8c6d0b9e) (w 0xe7c10081810f9e 0x267c42547619172 0x212e46088c5063e 0x21941cf8201124a)) (q (w 0x1fc233ac6750ec2 0x6043e786210e7e 0x15741c5839f0402 0x10941e683911162) (w 0x1e3433a88a70846 0x6063b088651096 0x2d721cfc3bb0b39 0x12dc10046218bde))) (q (q (w 0x63e0c78200896f 0x80225cc4b90401 0x131c10044ad895a 0x12ee25d8200898f) (w 0x80228bc5170401 0x624100418d831a 0x144628882008313 0x802222c4450401)) (q (w 0x145410045138a26 0x143628682008a2b 0x802224c4490401 0x13141004447888e) (w 0x12ae2558200898b 0x802257c4af0401 0x65410044a38946 0x14062808200832b)))) (q (q (q (w 0x802281c5030401 0x60c10045058a0a 0x5f60be82008307 0x8020cbc1970401) (w 0x154410041938326 0x15262a482008aa3 0x8022a5c54b0401 0x153c100454d8a9a)) (q (w 0x66e29b819a8403 0x148a268c53709a1 0x14dc0ce45238a6e 0x66629b8198833b) (w 0x132a269c53709a5 0x304471344cb8a6e 0x153e18088dc8a6f 0x375a106c05f0419))) (q (q (w 0x190c4f74675840e 0x1d8600b88ac8e7f 0x27ea425c50914dd 0x604231486d86d6) (w 0x98e0a4826288c7 0x11f206ac42501a9 0x191470c447d8c8e 0x127e323849e8c8b)) (q (w 0x21f626281950aa1 0x2216289850307f9 0x128625088998cde 0x38fa456c5a70c99) (w 0x1c6a457c427084a 0x190e3218427084a 0x193a38dc4c70c9d 0x9ec56948cb895a)))))) (q (q (q (q (q (w 0x152c042854891bb 0x143428083fc810b 0x18c042c08511cf 0x19ec33b815f04f6) (w 0x2314251845d0936 0x23ae473847e84f7 0x23b621484231561 0x2842477c4a11182)) (q (w 0x2a7c478c5a30aba 0x15c02885cf0bb6 0xfbc1f683e700b2 0x22443c684a11182) (w 0x193a492cc5b0302 0x23b445c497d8972 0x23b645884a11182 0x276c0cb807b0401))) (q (q (w 0x94c12c82770cfa 0x178c13f87f103c2 0x108c30a8c6d0b9e 0x22e425088c10852) (w 0x22e447689251022 0x11341c588ea84ef 0x2e7c4488491079a 0x109c212842304ee)) (q (w 0x22ac31f89251022 0x9ec476897d117a 0x214a13bc8c51172 0xa6c3f887cf0c86) (w 0x185463685cf0bc6 0x10a4211827710ca 0x22e413d88ed1156 0x1f3a13bc4a11182)))) (q (q (q (w 0x324014882f17e6 0xef4321849707a2 0x12ec25b87851122 0x25f445e863f04ee) (w 0x108c13d88ab11da 0x224213bc427084a 0x108c1c583a5079a 0x1244455427b884a)) (q (w 0x2d4242844d08ba 0x108c2a084eb0f56 0x9ec13b8427084a 0x9de65b827684f7) (w 0xc7c417844d0ed1 0x358c3c28c1d0922 0x13ac48c87ab1156 0x2304213842504ee))) (q (q (w 0x6cc1d2855d0942 0x604448878d147e 0x22c213bc27b1022 0x9de45c827711de) (w 0x204441783af19f1 0x14413b803f0c82 0xfb41f3805900ae 0x2be445e427787de)) (q (w 0x24d445e427b84ee 0x1ecc3e7442784ee 0x230421284230b5e 0x224413b88bd0942) (w 0x1934213878504f6 0x193a13bc277117a 0x23043eb8785106e 0x9ee13b88a70942))))) (q (q (q (q (w 0x9dc4538c230ff1 0x19342d688ec884f 0x124413d88908923 0x124444884270f9e) (w 0x9ec45788bc84f7 0xff213dc277114e 0x12642bc84610746 0x143c30a84ab0b9e)) (q (w 0x230421484231172 0x9dc45385a30942 0xfb413d87670776 0x14402c805707ce) (w 0x77c5c1405187de 0x204413b855d0b4a 0x15e02888910302 0xe2c3f885cf0b95))) (q (q (w 0x108c1e68a2318b6 0x204425088c1084a 0x15c3e788b90302 0x23b42ae80511122) (w 0xd410d40518f1a 0x29a46c58b31134a 0x15e16381d103ea 0x16622481970401)) (q (w 0x19f20c0c18300c5 0x86e1bc82ab15a6 0x9de30182850c39 0x1faa13dc1df1311) (w 0x1e5a142c777000e 0x8bc03143e79136 0xfbe18d877c87db 0xf9c0578007029a)))) (q (q (q (w 0xf9e0578285000e 0xfb6604808307d9 0xff420e8aad027a 0x75463e8c090246) (w 0x444211c55f029a 0x1412212c55f0596 0x109420983fd04f2 0x21dc2ed886f04ca)) (q (w 0x173c3e481d51136 0x104c1fe442590e6 0x176c43782650846 0x754439889b10ee) (w 0x38dc12b44138b9e 0x99209ac13509c6 0x19cc43b4265927a 0x4d4132886f19d2))) (q (q (w 0x1094435844f0826 0xb2c0ea80990b9e 0x9641f682568827 0x139c31d4257825e) (w 0xb041998abc87db 0x109642288290847 0x58403181ff1bb1 0xfb409e8045084a)) (q (w 0x36cc09a856104ae 0x38c16080c90bee 0x2bc3bf8bdd1052 0xfe43e482cb03aa) (w 0x534422889b0912 0x18c11782b681c7 0x4d6097817d031a 0x390416080c905e1)))))))) (q (q (q (q (q (q (q (w 0x6c40f28bdd1052 0x4d41f6813d0492 0x99443b8ad70a0a 0x113c071855f1b5e) (w 0x2bc3bf80990912 0x53442282cb03aa 0x21ac165811081c7 0x13a42fb89f48223)) (q (w 0x754088855f035e 0x21ac282846107f2 0x21da088c5050cde 0x44444d8135936e) (w 0x38c209814d108a 0x26b4519899481c7 0x634031822f04a2 0x44609781d502fa))) (q (q (w 0x211412b8beb0269 0x104c0ea8111029a 0x2ccc025411181c6 0x1454433412f88ca) (w 0x3024091813c826b 0xff4208854c8247 0x31f40238122835f 0x4d40d7814d07fa)) (q (w 0x21dc5a5811101c6 0x268c04c84131136 0x38e057828507ce 0x2dfa088c44907b9) (w 0x9c4a2412380c2 0x6be0ca854a826b 0x2a8a0ffc05112a1 0x144566425180a2)))) (q (q (q (w 0x9960288ad884af 0x72a15bc05116e1 0x14434841cb80a2 0xfe6028870e87bb) (w 0x1a8a208c051172d 0x14402d441380a2 0x109602886a480b7 0x1ab2213c0510d51)) (q (w 0x14438a442980a2 0x1286028870c8923 0x28ba273c0510d1d 0x1441fa450f80a2) (w 0x15e60288c3087eb 0x1c422d7c0511859 0x1444bb45cb80a2 0x9b6028826c8bef))) (q (q (w 0x242321c05115a1 0x144617409180a2 0x1a4602886ae8d1f 0x2f52351c0511a39) (w 0x1446c646a580a2 0xa8602882a08d53 0x1b12356c05114c5 0x1441ff46af80a2)) (q (w 0x1b1602889c287ff 0x165a386c05118a1 0x14460a459780a2 0x191602886448e1f) (w 0x1b9a388c051124d 0x1443db46e780a2 0x98e02882628e2b 0x305a38ec0510e39))))) (q (q (q (q (w 0x14449d476780a2 0x1e1602888a88ed3 0x2a0a102c0510409 0x144292478d80a2) (w 0x1a602880688a4b 0x10f23d5c051184d 0x19c321405180a2 0x1ece2fe8598887b)) (q (w 0x1b3a293c52710d1 0x268c40346cf8ac2 0x1f3e05989ce8f6f 0xfe23c3c787005d) (w 0x1fc61cd87d78dfe 0x3682383c7070e59 0x24423fcc50d0a02 0x41a408c45f0a02))) (q (q (w 0x14446b1482f8166 0x14dc3374837874a 0x87e01a821e8a6f 0x95a432c18f06f9) (w 0x2ea40db8281051e 0x28aa448c1eb15ce 0x195446a48a78bd2 0x534427831b1153)) (q (w 0x22be4ff867a9157 0x22c60c1819700c5 0x2cea45cc5030cdd 0x2b4c33b48bd8776) (w 0x2adc4ed83789183 0x662462c183032e 0x112c66b40838106 0xc0a475c8d50333)))) (q (q (q (w 0x187c69d80090796 0x6e414882170ae2 0x60c4d243038bbe 0xe02476c37906f6) (w 0xd5c4ed89a5032e 0x10dc00484cc91df 0x5dc16285710872 0xc0c30f8617042e)) (q (w 0x21fc14881b90bbe 0x1ebc19388a8899b 0x244622587f51153 0x249622583210fe9) (w 0x21a44928a0b109d 0x23ae47588d71222 0x24460f283b10b3d 0x293a3edc2c70fb5))) (q (q (w 0x167a492c1b9051a 0x62408649278aa6 0x24f6275854c9277 0x18a475cd3711d5) (w 0x24ac07a4951831a 0x25de1d9858a9257 0x26262ed8d131245 0x24ea46dc4a111b5)) (q (w 0x176c6ab493b815e 0x26666f4866e932b 0x268630e823d0c29 0x313c6068aa90af1) (w 0x1c422bcc453013a 0x1a942a18bb90a5a 0x15e4351869302ce 0x27463c457983ce)))))) (q (q (q (q (q (w 0x82c30b8ccb01ea 0xfac60785d10412 0x374c208857907e6 0xfae01188388417) (w 0x15e612b8d270849 0x20e62d0855d0b35 0x24224d6c1bf177d 0x26de0f382110512)) (q (w 0x13d405285db1691 0x27041cb87109387 0x175c33486290ad6 0x1094348870e93cb) (w 0xf3a387c88f0ee2 0x84c144800f128a 0x11fa4fac01d18f6 0x235c22e84a30ff2))) (q (q (w 0xf3c52d838b0726 0x3144fa81e701aa 0x324472801d0182 0xe4e303861881ab) (w 0x26d21e7c28904ad 0xf3a23fc1bb0142 0x52438743cf911e 0x223c13e871507e2)) (q (w 0x3d407b800b03d6 0x2e0c70384908293 0x16342a985590afe 0x23ec1e984350c22) (w 0xf3c21481bf001e 0xa2414d8149018a 0x2b9c5d483eb0366 0x223c3b881eb0b76)))) (q (q (q (w 0x22940148649040e 0x52406a88a48293 0x223c144829d04ae 0x217a06ac8431526) (w 0x198418f8e3b0082 0x52603386908083 0x216a1e7c1fd1b2d 0x276c1a682b11af2)) (q (w 0x1e8221ac38106f6 0x1c3e40386199b82 0x10f6079843d01e9 0xa9238ac2990ec5) (w 0x1502119c2150466 0x15742bd406f80de 0x1be0378542854b 0x113c237897508f9))) (q (q (w 0xaac2ca476380de 0x1e6c23a87d28557 0x15024bac7c70ff3 0x27d671f89e9078a) (w 0x1e92350c6a10f11 0x324644427984f2 0x1bc357854293f7 0x115c0678492940b)) (q (w 0x1ffc33588589423 0x264c4f4466b8f72 0x250a517c391151a 0x268c3cd4943898a) (w 0x1de418f879694c7 0x2a0e25d854a94df 0x2a7628985031919 0x2a7e2b081f7073d))))) (q (q (q (q (w 0x2a8e468896d0f71 0x1ffa556c8dd0cf5 0xc5c42c87b9029a 0x8062248200959b) (w 0xc8c5664ad18326 0x64c4df8062959b 0x25624f0c9e1137f 0x2040864ad38946)) (q (w 0x7e256cc4871b3e 0x24a40c88b31059e 0xc416785b88323 0x7e46c5808e83f3) (w 0xc643fb41f991ca 0x7d461b81f910a2 0x23940c8886b059e 0x2146694854283f3))) (q (q (w 0x2e4a0fcc8cf03f1 0xbf2467c825166a 0x35c167808f186e 0x233c01889a9104a) (w 0xbd64d48b9305ea 0xc64467c44b1009 0xbe43ed835b10be 0x1f21adc0d7058e)) (q (w 0x39145f3407d858e 0xb1c16f80ff05f6 0x3fc41f8c6e81ff 0x22943278a7b11ca) (w 0x3fe65d88fb1556 0x119426580db17cd 0x40a16fc8570786 0x84c031801b0326)))) (q (q (q (w 0x132e17d81e50406 0x139c393866709f9 0x132c05e8c8909ae 0x11bc2b7840b0aae) (w 0x12bc54688e5089e 0x215c44782c705be 0xe440d98a850132 0x96c69242df921a)) (q (w 0x8343df80631276 0x9c2058557021a 0x4ac237856f0036 0x2f42278a8d1912) (w 0xb7c497807d11ca 0xb1c1c88a850132 0x6cc486888f0ee2 0x1c0c2d7890880fb))) (q (q (w 0x266c2db888f076e 0x3224594852b0762 0x4ac472801b0c7e 0x158c23280bd01b6) (w 0xd6c03e88a50366 0xb7e3f180ff121a 0x42c057820d0339 0x6c09541098212)) (q (w 0x1f8c1ad836b0212 0xd3c17b410985be 0x58c10680630406 0x6c49d87be833b) (w 0x4263f181090256 0x14ac05e865f07f1 0x303c0ce86250206 0x27cc31f82c70536))))))) (q (q (q (q (q (w 0x6760d9888f1212 0x194c080820305f5 0x1314163883f033a 0x40645284b311ca) (w 0x128420985bf188d 0x67601686990d2e 0x67457489551441 0x3224095852f0a56)) (q (w 0x28ac4e0883b017a 0x18fc4f981010aaa 0x42426284b311ca 0x3a40d9807d114a) (w 0x223c3b8835b058e 0x1f607f890d0fc6 0x33629780cd1911 0x44408583b111c1))) (q (q (w 0x3fe03186530326 0x23ea03ec07d17b9 0x26ca03ec07d1976 0x1f443841018716) (w 0xef42cf407d858e 0x42e281854c8213 0xb3c0fa89d30b71 0x1f7c48682cf0b52)) (q (w 0x4ae18e885a8223 0xb3c48681f5186d 0x20040c8887515aa 0x13a2088c1110fbe) (w 0x269458e419387da 0x21d20cec3511662 0x4443ca8c130086 0x4460cb837e8087)))) (q (q (q (w 0x446088818106fd 0x60604a80c908b5 0x2002101c4c3155d 0x27f4334420d972a) (w 0x1ddc49a880085bf 0xd463278800869f 0x1fd421087ef0992 0x1ddc3ff8803069e)) (q (w 0x1934400434f9002 0x1684371880487db 0x20041a787fb07da 0xd3c38d8800869f) (w 0x145c337434f8eee 0x19bc66a8e468817 0x1fd21a7c34f08b7 0xd3c074828512fa))) (q (q (w 0x12e434344cb9002 0x12241e18d351302 0xe0413f8bae89d3 0x11cc04c879d031e) (w 0x13f64bc87e5089e 0x1fdc265834f0052 0x12e43fa89ab095a 0x1fec40084c30fde)) (q (w 0x1fbc5488b948b53 0x200425c87f50986 0x1fec2ed85a90f82 0x200461185a98ffe) (w 0x34d424e87e68b6f 0x259c2db87c1093b 0x130c3fb87ef0b52 0x2004265834f095a))))) (q (q (q (q (w 0x34622d4c8010c9e 0x16de2d488031172 0x1fbc2db8a910ff5 0xd4425c87f50986) (w 0x200c33685cf1002 0x26ac27e45a98b52 0x80c3f780290ff6 0x16a410687c1069e)) (q (w 0x1fd425687f70996 0x259c40083510972 0x2f72106c8010b52 0x142c68c43518aee) (w 0x2012265c66d0cde 0x20044b384fd977a 0x141c3f9457799ae 0x1fd4283c66f19aa))) (q (q (w 0x15dc1a780e9050a 0x1fd457c87ee8aef 0x39f41a78801000e 0xd3c5a888050f82) (w 0x259c40045a9841a 0x25fc24e87f68b6f 0xd3c2d487eb1002 0x28dc354449d8b6e)) (q (w 0x176c6ac8d49181e 0x1d5c3fd8b390b6f 0x81c10685771006 0x165a2dcc34f0fca) (w 0xe345648d5b0ba6 0x13d405287ed0eae 0x1f942dc849d0fea 0xd3c2bb8803041a)))) (q (q (w 0x1fd405284f508ee 0x200c3f285b9093a 0x12761a7820d0aee 0x165e3fa8dcd0f39) (w 0x26457645b9893a 0xa454b820c8c4b 0x34dc4d5465f869e 0x127432f83c30b72)) (w 0x30e46c4879c893b 0x1fac24e87c1100a 0x49d8b52 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1823994134176776196),(3,5704785945),(8,9335115397541893799956),(9,92366560567303),(21,9740061028098951421956),(22,9740205143287027277828),(23,9740205152083120300036),(28,119989614136321549866778630),(29,8560190063046580011160),(31,974901),(32,17046675509),(33,136351723749416),(37,66498742336049359281397801),(40,10967104634790616774166574908685041670),(43,905329640255955113),(44,972888033383817312),(45,1823983139865886726),(46,4462657539038467159283364202258580),(49,11678236816),(52,17115859147380751025003334500870045700),(55,53332622934033),(58,112161729912969),(59,8117486221324723634324),(62,9371770247693338878017),(65,6530872568505076744289),(66,118761551175776),(70,5598247143644374288597482616332310),(71,824253850907295880),(72,14610105065593773359110),(85,25389877290222879466635268),(86,508962286250303526),(92,995412627181248556),(95,9408979014204228296861),(97,1134999469436543016),(102,4464548962836026744851),(105,10256777031044749778962),(106,5152227270353827853257725316374551),(110,66497819985342022083092628),(111,138555109081153),(113,7084364962158684577836),(120,4353850486194417844246),(125,100066363891861),(127,35893233135848152057040551067469406293),(128,108308808376356),(132,8781668110262699606118),(133,1139531116207931488),(136,869299193499730016),(138,53332488216599),(143,1135012669414613016),(144,119859318243501),(145,97318323159199),(146,83566776385560),(148,8154023897059201384501),(149,102262634881069),(150,136352327729205),(151,3772924373035575396911426730008596),(152,435807185773673309542933856309),(153,454914145604149284),(154,252565762612883706233334513673),(155,7379557909382296707220),(159,436889300727308305),(162,46733808017427),(164,158475367750217101873711751174),(166,12550774941),(170,119859250995355),(172,33854018603800831694340102),(173,138550948823105),(174,50583239565331),(178,34636696854536),(181,104465887043750),(187,61026049794084),(190,88521357631584),(192,119989208389033215431745559),(193,106113677910112),(196,88521223381088),(198,88521223315552),(199,106113677893728),(200,106115154387097),(201,1017934476763349170),(202,106113677860960),(203,106113677795424),(204,16980410549),(205,864779649611399265),(206,70125113998065867097972902),(207,1139472834641862704),(213,8560320698775278100647),(215,990910678230573152),(228,98967590502465),(229,170159296342070068353503568759165995237380),(247,1324087980348211239),(248,1324114368627277863),(249,1324114369164197927),(251,11342766182),(252,100616656592982),(253,96218610196582),(254,100616656707686),(255,21762362033678585266511876),(256,972888031169224800),(257,136902687375456),(258,2454426607009606097556889946890246),(261,153824413319315171358536629051427806904326),(262,94566053838892),(269,1148524020603625575),(271,70125113921492577663877265),(272,7416352317238737576038),(274,8560194570494699405465),(275,105565599989916),(276,247607957051759258752778289156),(277,427876053152079903),(278,4501537032622733451283),(281,752701396169850846315779588104),(290,1193490186344906756),(293,4501537032622934736915),(294,106115422822557),(296,20105912221374242466389778872070619140),(299,19949305372668817731354628),(305,2324496937013815148550),(306,31133492715769044853112836),(310,2393487760056462351299445629517828),(311,869299193566781591),(312,34636696854548),(313,16980353181),(314,99516809453721),(315,508963388110790701),(316,1135012665723715625),(317,815244452360388652),(318,531454995149824019),(322,864785696656367660),(323,12752183461),(329,436884902143959057),(336,158471136067117589551607054342),(337,463906499706937385),(338,1062977070777532518),(339,97318390276254),(341,869292046204280985),(347,34154478955102280763031558),(354,58830650449961),(367,65289853238766848218857541),(373,34088551759894),(377,4353679326865300561939),(378,6752319071829623316532),(382,102266662387777),(383,1148520721598955670),(385,4169419077002918731817),(388,138551351525429),(389,1135006073418686504),(390,139104060178496),(407,864793391425650733),(418,1121495270107447348),(420,968384433085423718),(421,454892702174330888),(423,94566053412888),(424,1139538814198800565),(428,220702223016165384),(429,824258248282677313),(435,138551351525548),(436,8781668110260619231334),(457,906206264896276632062570922030),(461,11953868503918762827780),(462,11953940561512800755716),(463,8560307181928007909478),(468,116561655931021),(469,125357748953229),(470,104466155454629),(471,117110270763165),(474,179226167279687),(475,179227241021511),(476,179227241136199),(477,118210990497894),(478,14362935495),(479,13423403111),(480,76169041809067450147610660),(487,869297544702009446),(493,139650930237609),(494,1783450743219552262),(495,92363339210797),(496,7121127828318616723480),(497,140200685936800),(498,99517413531796),(499,58035117770003944061804588),(501,508929300431577105),(502,127554892529708),(503,837753101963763736),(504,463904850170945558),(506,1824016129241743426),(507,140203706032315),(508,1783483732595408962),(509,106115691405456),(510,1786060),(511,15089873537195483340806),(517,16979828832),(518,138550546104385),(519,9187541524126652276905),(520,163424709428498565612926271492),(521,1751925545827958790),(523,837761898056785960),(525,14094393446),(526,1031448573240443021),(527,1031427131153162388),(528,4612194980717128228937),(529,860235361543446553),(530,1765436344710070278),(531,1805968741356404742),(532,1841997538375368710),(533,8412580083309285474341),(534,12752183446),(535,125351842652205),(537,563003284903239712),(538,9408708771286738772088),(542,237703832053142423362898919430),(544,12396644407632368042000),(545,12396716465226405969936),(546,114912724066400),(547,114912723607648),(548,114912455172192),(549,1482925),(556,2292179711394543328832672076382214),(557,16979951660),(561,30528955996465790372315142),(564,4501537039771236974642),(565,454910297178931221),(570,117110539198621),(573,8449568168489692463253),(574,252568180981081323446043262992),(575,247727119315181573),(577,13540234422471194910724),(583,117655663714311),(584,1837526928123854914),(590,774685114189291564),(591,20106642474785449706552222263325802500),(592,1769972933713297474),(593,119311441764448),(597,119311441666144),(598,136903762042976),(599,119311441272928),(600,16711868617),(603,119311307448416),(604,136903762026592),(605,119311307055200),(609,136903761928288),(610,119310501748832),(611,136903761535072),(613,1139536611350126636),(614,4169419070403902808105),(615,130307430506668),(616,9150562459340244189281),(617,9150562458240732561505),(627,1806001730732261442),(628,616563354109459029875696672793),(638,106114415648812),(640,121510733455456),(641,139103053766752),(642,121510732996704),(643,139102516510764),(646,121510330736736),(647,1751958535203815490),(648,121510330343520),(649,139103053652064),(650,121509793472608),(651,139103053258848),(656,17114316911),(657,8154442781860312612961),(658,2535581004224924668349536939442182),(659,139101106503744),(660,508966138030923824),(664,1576312652513886238),(665,139652205051969),(666,1576312102422495262),(667,16979329108),(676,120960776274016),(677,120960775880800),(678,120960239009888),(679,138550545973307),(680,990910679237263456),(685,1787987333028282467),(686,15369789542),(688,1859686),(690,14499555219834226778118),(699,139099764621356),(700,14124386230435880235085572218363625476),(702,8707894634869326946406),(706,1148557000784347184),(707,1121501872479477824),(713,563009333827960868),(714,106114550341785),(715,99517345726508),(716,1071984269831225446),(717,1071984269830963302),(718,1044959371652808806),(719,1071980969417031782),(720,136904835899494),(721,128108474212454),(722,128108473950310),(723,136904835670118),(724,774685114189226028),(725,128106594902118),(727,118781131196211020866011172),(730,1117020815994978407),(731,20771479596517730233115709727635087366),(733,1117020814115668071),(740,17114800357),(741,32040076413534074370097218),(747,68726658211932),(754,837762449692139585),(757,4612194978517299175441),(763,262470491963644309505084358662),(764,475420963065122413234861973529),(768,100617461989524),(770,1648379043718709294),(771,1648378493627318318),(772,140203772993638),(773,20106338184167196392756935082348060688),(774,138550008307765),(775,66800973817955370804969525),(780,106115087376438),(784,1139536613565079654),(785,25389877290223979179589636),(786,1482773),(787,4169459609948582846505),(801,29016581061176261829853190),(802,255035597656455968619560566788),(805,100617461932185),(808,136904768659609),(809,905319193217540233),(810,139102449279060),(817,990910129817329860),(821,8117436684474580942892),(826,815244451823951916),(832,247607956756593339174915981316),(833,140200283398247),(834,1769950938648330244),(836,1787965337157812228),(837,531486885618180166),(838,19949194593122984313012228),(839,2292167330481849344730538000384004),(840,19345137664821423367127046),(841,1842008532686258180),(842,117110270763161),(845,3252489),(846,3318025),(847,3350793),(848,6899897525270081077272),(849,163424709428498568361369796612),(850,15053020599040051159106),(851,59380809375812),(852,32040260867454665727557638),(853,15168323765),(854,2292182186669716159834600509743110),(855,19344510362924130062434310),(856,3252501),(859,3252503),(861,3350807),(862,3219739),(865,486444291267928132),(866,1764733062343260568157081175195652),(868,14610109554898071912464),(869,3350817),(871,118211795656806),(872,3252517),(873,163423802844818829279664062468),(875,3252519),(877,3350823),(878,486444291267928137),(880,563012082607030308),(881,2089063),(883,2048763558447101491265794411118596),(887,3350845),(888,140200686084272),(891,9408303396187145691161),(892,423386199433338905),(894,3219805),(895,3252549),(898,3252551),(899,2875719),(901,64877494984711),(902,30529029805961730265759748),(903,106115086336052),(904,32039854976030797620887556),(905,3219821),(906,3800322043399268081672),(908,1044959369504800839),(909,16711360608),(910,2292174755704602402217194485432326),(912,14295466108),(913,34088551882774),(919,1026913084486623269),(921,990909029164671124),(923,64382015229984645896634504),(924,900805694293991495),(925,122105640140007374858846224),(927,463922444504809545),(930,1026913082406707240),(933,4501537037571811065906),(934,140200283398314),(935,4353868498392762802198),(938,105565666148406),(944,19949268479188917723217924),(945,2393576902318830855521470134018094),(947,14610330273066020192322),(948,14794797680813739851782),(949,16711630906),(962,2535563674273780202578320971317252),(963,207996898847158481117142654980),(966,153824413177316021212194034775603890225158),(968,104466155495602),(981,2048768509300564448245748093591558),(982,14631403676),(985,1044959371652358246),(987,100066899968052),(998,138550545719361),(999,117110136479897),(1000,119860459012136),(1003,1463728159052103746),(1004,19607877717934596599143690807701348358),(1016,262470492258837264976979705860),(1017,119860459044908),(1020,842272647395573800),(1022,4612217497064990793783),(1032,8449595192838920413280),(1033,14499438109751106387972),(1036,4353854987593880887321),(1038,7416487432919978786868),(1046,12752216247),(1047,7969952806079697199254),(1048,508935897971236902),(1050,567044850345175619681226358848),(1051,8449568162991060492384),(1052,1121527164468248678),(1061,8080633273821294731412),(1062,495452588020785193),(1064,46246947290089196949848156),(1065,1062975417752035430),(1069,12483231802),(1074,869299193499590752),(1075,119860459208768),(1078,477897147441575260404673323061),(1086,8117504251668567629920),(1087,4169428086949006385193),(1088,16913006645),(1090,16980353120),(1091,15301369892),(1096,255037713424214244062587461655),(1097,125908712857797),(1099,10847144907794593128457),(1100,2072672),(1101,2072733),(1102,7969961774242463146025),(1107,563006585048506404),(1108,116553870221357),(1109,954858239295127617),(1110,16711753830),(1111,17114292368),(1112,106114550341728),(1113,14094319715),(1114,16980336797),(1115,98966516015163),(1116,16980336736),(1117,688330328327437770552456183826),(1118,8154447287659701805158),(1119,136354073247864),(1120,17114185831),(1121,486444288650321940),(1122,1148524019462709344),(1123,869299193499590809),(1125,16711868512),(1127,17047134252),(1129,8375812721243422630089),(1132,9335119974268372779052),(1133,33854018603825024037568558),(1134,16040583271),(1139,14832803936),(1140,1044959371652284455),(1141,14228562004),(1142,106115624149088),(1143,1148524020670734432),(1144,1062975420436652134),(1145,1076422440597069897),(1147,53332622581777),(1150,102262970974261),(1151,125908377215145),(1152,106115422879897),(1153,136902687793254),(1160,1071980962973802535),(1161,436896996973273119),(1162,508963389318815791),(1163,153825576393764435997749855806019287957508),(1164,1031445275377049801),(1165,4353823461296977666073),(1166,391858252256043033),(1167,436896994691325960),(1168,1148480032755671088),(1169,563012082607079492),(1170,3800484178484351311913),(1171,1071965574106234979),(1173,6678523085578161012744),(1174,8117553798961385881752),(1176,64987511328574877718732850),(1177,982954919705794484848919207942),(1178,16711852185),(1179,12953542812),(1180,4612194980716322562053),(1182,114359947493469),(1183,8560320698775345209508),(1184,563006585048506409),(1185,7416352313939464454240),(1186,3763523139640452431888),(1187,837768498012233768),(1188,121504424476780),(1189,495452587550883862),(1190,959366238378950813),(1191,855786745484271773),(1192,783714856452989024),(1193,1062975417483559014),(1195,17114341559),(1196,118761685950662),(1197,864796144097034298),(1198,4353927053985890885673),(1199,2072685),(1200,117661972979867),(1201,7969961829223346954392),(1202,1071982616738316390),(1203,16711983206),(1204,4353854987594686259231),(1205,2089023),(1206,16980287645),(1207,15369650354),(1208,117110203187254),(1209,117660026577048),(1210,815243897168412712),(1211,4353927053985891147849),(1212,3726625148993387438105),(1213,50779016958413228938289205),(1214,16711852128),(1215,16711868629),(1217,1031424931324297318),(1218,1031444174590025892),(1219,3800484190580992770121),(1220,563012082607030340),(1221,139103590645933),(1222,69218419556783805007446152),(1223,16980418733),(1224,9408708765239223386156),(1225,16979435613),(1226,4612194980716322783252),(1227,47834460618772),(1228,17047724128),(1230,990912329042010260),(1231,17114341563),(1232,62129789599789),(1233,1482921),(1234,106114751733918),(1235,99517749076116),(1236,12282306710),(1238,454886104903131141),(1239,34088551882790),(1240,140203706032311),(1242,30240126828564),(1243,1143944545076322340),(1244,1031441426146468004),(1245,563017030879158357),(1246,7933059333877948137574),(1247,95668317397088),(1248,454917444138770437),(1249,37783101282034714451288089),(1250,124258908332213),(1251,109406776270916),(1252,9408663733092046110873),(1253,1044959371652800614),(1254,1139536611417333862),(1255,12148121748),(1256,1062977070777794662),(1258,55531578957860),(1259,1031445275444158612),(1260,119989614221898740825997318),(1261,140200686117008),(1262,140200685969568),(1263,102266124640309),(1264,4381431328000730463103216819560498),(1265,1022438076189417620),(1266,20771378184468201444822499143341719558),(1267,7121222428107295891601),(1268,50583374045252),(1269,140200283398294),(1270,2072669),(1271,4353895523839958990921),(1272,106115624198313),(1273,454911396825112612),(1274,36573585135081780534747209),(1275,1076429038002413616),(1276,16980213917),(1277,4464535452037144829977),(1279,140200551866512),(1280,869297544366342288),(1281,125906632220841),(1282,240188780772613882345525805062),(1283,138550947881005),(1284,16711753897),(1285,140200686084277),(1286,968389382095683686),(1287,16980344941),(1288,531476438915145747),(1289,102816619421853),(1290,414377898519330841),(1291,12752216237),(1292,7933005282983690838118),(1293,508942495712141344),(1294,1139536614101721245),(1295,531476438915391510),(1296,35738288791561),(1297,563012081197359145),(1298,508966138030718993),(1299,508966138030858257),(1300,869299193298362528),(1301,59380540940324),(1302,1139466235625775145),(1303,9334507412693858197540),(1304,1139541012685062184),(1305,131403519107230),(1306,1648378493828644910),(1307,68726725288027),(1308,3006729),(1309,124259244089522),(1310,454892702778204165),(1311,1031441426146426982),(1312,1139531116543770772),(1313,88255274428408691668852740),(1314,1148524019999244346),(1315,4161200135),(1316,508967234253758473),(1317,14832803964),(1318,463901000940683272),(1319,463901001410486308),(1320,64874877435911),(1321,1031421083033845862),(1322,463904850171019305),(1323,1031442525658071142),(1324,125906632220845),(1325,508960089106333704),(1326,67627213692964),(1327,328785314464317460),(1328,25994561772653000066646020),(1329,12147982376),(1330,31132976175407585912995844),(1331,125908377247917),(1332,12752183465),(1333,4169419070954866581545),(1334,106115624075313),(1335,1135006072344895512),(1336,990910129816936596),(1337,14462634679850527547410),(1338,16980410413),(1339,328785314934104084),(1340,106115422855328),(1341,16711868569),(1342,274854729019007262602865721348),(1343,4353931535042644164655),(1344,454911396825079828),(1345,990909026748538976),(1346,454910296172298260),(1347,508963389520060452),(1348,508966138030661649),(1349,2072794),(1350,486444290798067748),(1351,3579096243393221804052),(1352,486445391383535689),(1353,139650191532151),(1354,508960090381426720),(1355,508960089106317320),(1356,9335169524312118607992),(1357,1328622920084013102),(1358,139103052890208),(1359,1044953324540207206),(1360,50583374045204),(1361,16979460180),(1362,855784546461098086),(1363,869297543762411673),(1364,436879402505281556),(1365,16711753881),(1366,17114718311),(1367,136903694819430),(1368,563012083211083856),(1369,117110136520857),(1370,8781695138458540515430),(1371,106114751766686),(1372,486445391383642117),(1373,7121298984344769314824),(1374,391847256133091353),(1375,117660026478744),(1376,968391031967523014),(1377,91812442480648),(1378,653654103178505948025053118473),(1379,247727119315140613),(1380,414377898519330836),(1381,454893802491289620),(1382,7516725301),(1383,138550545711169),(1384,972888030699462752),(1385,118211795796064),(1387,563003285440184340),(1388,544758907139080848615339663508),(1389,495452590638030889),(1390,842272647463247916),(1391,12147916837),(1392,382835107532316680),(1393,8449581680389965389972),(1394,10256772556582583205911),(1395,3800358072196287201305),(1396,22542538801169),(1397,116010624819348),(1398,1482900),(1399,2081021),(1400,837768495126552628),(1401,102815948415078),(1402,65289927142860925175013524),(1403,30240126844950),(1404,16711852233),(1405,391847256133115929),(1406,454892702644117512),(1407,102816485245076),(1408,138550948757569),(1409,1139528917520195737),(1410,106115624181929),(1411,2072787),(1412,14094319718),(1413,563017031214735452),(1414,247711724743057416),(1415,774687862700204076),(1416,17114292383),(1417,391843405828882440),(1418,680108418610380838),(1419,1751936540138848260),(1420,8117346601489669456017),(1421,531478088451285062),(1423,15168323771),(1424,68725584338964),(1425,17114292407),(1426,70126146655397089462788144),(1427,125352715067437),(1428,531472590490353686),(1429,67626139820100),(1430,62870636635070971071570060),(1431,17114341520),(1435,1148518520494489624),(1436,1026915284315185189),(1438,106113610735753),(1439,454910295165779973),(1440,1031432078418583654),(1441,436899745752399889),(1442,36876591420795475506798642),(1443,4169419077551936512045),(1445,563009333559468052),(1446,414379000178581529),(1448,92916786143257),(1449,102266662002753),(1451,106114684551231),(1452,1062975419631042662),(1453,1031432078150107238),(1455,995415926924337330),(1456,140203705983159),(1457,463904850171043881),(1458,869299743993724972),(1459,1139531116745236628),(1460,1148524020670668953),(1461,102265051390005),(1462,118479084213250051027828758),(1463,508967237542289425),(1465,139102986543277),(1466,990912328638914717),(1467,117659959255191),(1468,19607857388478132929523068392725069828),(1469,139101979648157),(1470,454889953663721480),(1472,139100771688605),(1474,102265050898477),(1475,102266125385793),(1476,102816485113893),(1477,508966136890007597),(1478,508963389520060457),(1479,508966136889843753),(1480,1148465737426681881),(1482,16711491686),(1484,4169401049959085973529),(1486,136903493492838),(1487,1031441426146566246),(1488,12147990681),(1489,139646366228581),(1490,14295670937),(1491,2292174757820739162940200003551238),(1492,328789163828887577),(1493,4169401049958951755801),(1494,4169419070954866581540),(1496,85766269444137),(1497,774654873324322857),(1498,959366236700909633),(1500,508960089911697440),(1501,16980287612),(1502,17114341479),(1505,328789163828871193),(1506,436871705521192977),(1507,3323194893363826760661510446543267181711573010),(1508,1031433177661751398),(1509,382835108740366361),(1510,531481387657117734),(1511,2760969),(1512,125906229469332),(1513,1148522366168301616),(1515,8449509598604322603110),(1517,4169419077551936348201),(1519,990910679572963476),(1520,508967237542551600),(1521,436884902143983641),(1522,963875881360351296),(1524,508967238280519721),(1525,9335119974268373672000),(1526,486444291670253609),(1527,119860459110452),(1528,9335083946572611223604),(1529,1031433178601300070),(1530,4353927053985890951215),(1531,64684246666843662741479449),(1532,100059450884140),(1533,1121522214451314790),(1534,454899299512557576),(1535,3984951630217771065385),(1536,7516717114),(1537,119860459159610),(1538,17113669695),(1539,100617462063273),(1541,486445391383273517),(1542,53332421550100),(1543,62129588445220),(1544,16980353237),(1548,138551351410741),(1549,1135006622973657132),(1551,106115422855321),(1552,12953510000),(1553,16711983273),(1554,140200686051488),(1556,108311895253074),(1557,963870937719316632),(1561,941321049180839977),(1562,819722210310119483),(1563,1148520721599053990),(1566,14499523684189595672582),(1568,139093925724180),(1569,140204444524737),(1570,124258908332215),(1572,97309530832932),(1573,5704802324),(1574,824254399589310608),(1577,62129789313061),(1579,508960090515742797),(1582,3210062261837581459476),(1583,508942496181854240),(1585,136347831435329),(1586,1819515279467397166),(1589,414377897445457925),(1591,12282405012),(1593,328785315336847385),(1594,508963389520125997),(1595,1139532214243139642),(1596,18777597010780121137229795922674761732),(1597,26391030841349),(1598,8707845087027290022045),(1600,864785694038827049),(1601,819754096349077556),(1603,12550840357),(1604,544987237797502998),(1606,14631403632),(1608,104466155495605),(1609,202684525636100104),(1610,119860996178004),(1611,100063477383175),(1612,99516875636776),(1613,138553096503420),(1616,85770296467501),(1617,53332622319625),(1618,328801260268757017),(1619,53332622811168),(1621,382823562593116179),(1622,6174711875),(1623,4353697344013394501654),(1625,11953940565911115702281),(1628,64878568857667),(1629,15369429173),(1630,106114214789265),(1631,106114214764689),(1632,563017031214661709),(1633,563017031214604365),(1635,4169428084752130842692),(1636,508936997617082376),(1637,436879402505281544),(1638,97314363261036),(1639,33853834064318994309169168),(1640,76770700660638330011238416),(1641,1049464070926041191),(1642,2072781),(1643,16980410540),(1644,68725584339012),(1645,220690126978818056),(1647,508967237810782253),(1649,9335119972063175688236),(1650,1017916332271026332),(1653,454910294360227845),(1654,508967237810921517),(1656,495452589698629654),(1657,7248584771),(1658,19042611016973841802141704),(1661,990910679707459780),(1662,531476438915391558),(1663,8412553066102185599013),(1665,531457195313979417),(1666,238717171549937672),(1667,4169459609950059102241),(1669,531457195314110505),(1670,508960090515644448),(1672,99517748903973),(1673,68726725304412),(1674,463918595744276488),(1675,1031426580322664492),(1676,9335119980317432447020),(1679,454892702644117542),(1680,237708971094869580593655521284),(1681,563009333827960900),(1682,2150175607069896720337866078683142),(1687,391851654649405465),(1688,4353823453049633685526),(1689,130307430383661),(1690,3800421132487614603289),(1691,1876149),(1692,436871705521209361),(1693,62129654865929),(1694,79793273545154528748314628),(1695,1148465737426706457),(1696,3209981194294838632456),(1697,486445391383207977),(1698,1031426580591648813),(1699,106114550341789),(1700,486444289657053225),(1701,8560081976655388672039),(1702,140203706032303),(1704,25390246441303524050518020),(1705,35666890761363059643064389),(1706,59380406312996),(1707,486444290798026772),(1708,454892702174224403),(1709,563009333223923732),(1711,8560320664682497744916),(1714,3578997148809330630676),(1715,436889300727177233),(1716,563012082741321764),(1717,8744788135111843749940),(1718,12953510044),(1719,117269937010192386619605008),(1720,8449599696438547783828),(1721,12148088980),(1722,563017030409297997),(1723,106115422937257),(1726,138550546104379),(1727,139104865722488),(1729,8389525569),(1730,121509256028245),(1731,973056536625236998775969464324),(1732,140200685994141),(1733,100617260679327),(1735,463926292795432998),(1736,436899746289295377),(1737,106115624149149),(1738,1076422439858675760),(1739,106115422937254),(1742,101553938307238249435103248),(1746,508960089106333764),(1747,8449581680390569533588),(1748,117110136479901),(1749,1947311891209171793375510361325572),(1750,508942494772543524),(1751,1139536614504374429),(1753,463901001544704022),(1754,463901001746030614),(1755,119988322805682997972582406),(1756,986392784549593245),(1758,125906229543060),(1759,486444290798067732),(1763,12147007509),(1764,6678284364016685645909),(1765,6678284364016685686869),(1767,99515734786088),(1768,50583239335955),(1769,454910294360268805),(1770,486444288650280980),(1773,12550840468),(1776,1148480033896603696),(1777,563012082606833700),(1779,139104864895072),(1781,810740300292562984),(1783,64878099054599),(1785,918838790139076765),(1786,125908377297069),(1787,54429986775078),(1788,76169705891856856027668516),(1792,1135012671294603304),(1793,959369537115160733),(1800,119861063262405),(1802,810740296265924657),(1803,2072789),(1805,3984951630217435586597),(1806,7971289067271619719199809886797828),(1808,684615867199488024),(1809,1135009371953569832),(1812,17047724189),(1813,16980115520),(1816,105563586273333),(1817,138551351279669),(1830,105784588312519601408966686),(1831,1837520880809984030),(1832,1135028615890567264),(1836,4169459583008668721190),(1838,508960090381090833),(1839,2080892),(1840,972894623742074901),(1848,743134073912107033),(1850,4169401049958616137759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fbc40085b307d9 0xb043f445b3893a 0x3244028a0b1b66 0x3a44b945b9869e) (w 0x1f9a32fc7e5069e 0xfb42d3865f0b72 0xd3c40089c30fca 0x1fbc2d487eb041a)) (q (w 0x200c2d987c1093a 0x1fd2106c7f70aee 0x1fbc400820d15f2 0x12c4400420d893a) (w 0x836106849d0fde 0x8343fd85ad07d9 0x1ffc24e87ef1002 0xd3e28d87f2841b))) (q (q (w 0xfb6142864b0f39 0x1f9224ec4c515a1 0x30dc40243ed87da 0x15de2d58a9e8963) (w 0xfb43fa83af0f39 0x176c3ff43ed8fca 0x1fac4ef83ec8b53 0x16e60f284b08b67)) (q (w 0x7d42d982cd0961 0x9a40f744b18f82 0x33ea2d9c58b0b1e 0x16e468f464b8946) (w 0xc5c3f482cd1902 0x1ffc3f584b107da 0x1fec05f88048963 0x1fac0e484b105fa)))) (q (q (q (w 0x255c1f68c1905a6 0x102420283d28393 0x7f42d5819c87db 0x7260e48804833b) (w 0x432137c26f06f1 0x17c01980ff1852 0x92a019c44f098a 0xfc16c8db70ab6)) (q (w 0x156e2f087fe8963 0x11dc0e5c00f0395 0x1d5c4da86671ba2 0x16e60e487e70fda) (w 0x1f042dc89a30fc9 0x3041748bc68b73 0x17dc2f583eb087a 0xb0432d8d031a16))) (q (q (w 0xfd436f80070eae 0x19043f684e70d82 0x197e10681c90fce 0x1fa4074899f0509) (w 0x16e4402855b0cbe 0x156e5878b210ffe 0x18cc16189d908e5 0x92e161824a8b73)) (q (w 0x1e7232fc64112b9 0x9ee13d868784ea 0x199c23b815d0395 0x2c8413d87e5136a) (w 0x1f9c3f68757040e 0x176c2ad87770392 0x36da0e5c7ff0ba6 0x9ee4da866702ba))))) (q (q (q (q (w 0x1f9423bc1d90d0d 0x1f0459083f904f6 0x174c2f087fb0396 0x156c3bb87ff0bb6) (w 0x7243f387ed0eae 0x357c1e185ba8397 0x1bfc1258145073a 0x158c1fc84b10e22)) (q (w 0x157c20e424b8576 0x50409d811d0fe6 0x22ec06882f084f7 0x1ad414e8209084a) (w 0x18d4226841a883b 0x1f9c32085ff0b8a 0xada258c20d0392 0x82417682f1029e))) (q (q (w 0x1d5c12584b10c2e 0xaec32086490fda 0x26d40dd81b30fd2 0x1f0410681c90fce) (w 0x11dc3f2831f0cca 0x72c6ad84f91642 0x303c0d982748497 0x43c05e809688ef)) (q (w 0x1c442dc813b020e 0x1314057847707f2 0x230c3f784670fca 0x1fec6df8939132a) (w 0x1fb43ab81890496 0x13d427c84eb1642 0x1f9c3e08d5b0f3a 0x2012087c1cb0392)))) (q (q (q (w 0xa140c7812f133e 0x356c27a879d021e 0x1ffc10687c10396 0xd9c56e840c821f) (w 0x43c33082850fd6 0x276c65f879c825f 0x43c097880511da 0xbca087c1cb1696)) (q (w 0x2c109412f8586 0x19641fc41cb800a 0x1894087424b8cae 0xc944cf87ea821f) (w 0x43c3f2831f0fd2 0x2c43ce410f900a 0x181a23bca7105e7 0x12c62b586a70aaa))) (q (q (w 0x15d42b987b30c29 0x2b642a8455b8b9e 0x2c6c06786a88ae7 0x121c3c284bb092a) (w 0x248c345838b072a 0x1d3a2bac5550766 0xac34b841301a2 0x9841e88d3b041e)) (q (w 0xbba2dcc4390c2a 0x124c47b863304c6 0x1f9c32087571a1a 0x38722e2c20d0392) (w 0x14bc69284250cae 0x1f9415d86348c4b 0x1b42a382e30cca 0x1fb43ab848b0c4a)))))) (q (q (q (q (q (w 0x8340e487e70c82 0xdcc06886ae8917 0x122c68688f70b8a 0x1d5c2b681b30b72) (w 0x10e430a852904c2 0x8340e487e70c82 0x3461c783950bb6 0x181c1fac3f50e8d)) (q (w 0x28dc1c780d10aae 0x18543f6852904c2 0xfd2068c5db0872 0x262425886a709ee) (w 0x185413080d10bb6 0x1fb421c8529146e 0xbcc2ba85db01d2 0x1fdc3ff866f1006))) (q (q (w 0x1f9c106864108ee 0x2782068c7570392 0x16642cf85bd03f6 0x7243f386410c92) (w 0xfd625d89e3041a 0x201430489bf0aa1 0xfd42fe86150862 0x121c1c589230c62)) (q (w 0x176c2ba80d10976 0xef43fb87570ff6 0x200c17983c308ee 0x1f9c32087ff0cde) (w 0x275a068c20d0392 0x9ea1fac0d105e6 0x1e741a68187075a 0x1f946be8c190fd2)))) (q (q (q (w 0x19bc17987331b7a 0x1cda13dc80501a2 0x1fac3ce818716ea 0x18ec16887e90636) (w 0xf4c1d9801b0aba 0xe2c23c8893079a 0xfd425d843904f6 0x19bc40182f301a2)) (q (w 0x72423b87f70ffe 0xec46d287fe81a3 0xf0c32484d1125a 0xe2c0e4820d01a2) (w 0x7245c887e684f7 0x1ddc2af863b0572 0x128c3fb845f01a2 0x9ee4ce827b133a))) (q (q (w 0xb2c05b896d1af9 0x157c31d82d10fd2 0x201422f80d104f6 0x26d43f240b79126) (w 0x7243f381b303b2 0x72469f87e684f7 0x1f9405a8dbc85e7 0xbcc40243f58c72)) (q (w 0x106a179c3f50fee 0x1ddc3fb82f30dee 0x20140e487e701a2 0xfd62af8b1e85e7) (w 0xbce3ce82f308ba 0x11de05a87331b79 0x35f205bc0b70f3a 0xbcc3f480b70a0e))))) (q (q (q (q (w 0xbce12b80f2816f 0x152a23cc16f144e 0x1e7460c84a3031e 0x2f4a245c7e50cde) (w 0xccc402886504fe 0x1e7424587f715f6 0x1f943ff85db1832 0x3443bb80b70ff6)) (q (w 0x19bc40181c90fce 0x124c0a985308917 0x324316862b157a 0x14c42e586688a63) (w 0x14c632084a10e52 0x196422a80f10cd1 0xae41e3892a81e3 0x1b4a2bac635092a))) (q (q (w 0x115c242809914be 0x14c432b8575089a 0x192c3fb80c901e2 0x6cc1c58395071e) (w 0x1fb43ab856d0ad6 0x190405b87fb08ca 0x1f9c10680d10eee 0xb4c33788030392)) (q (w 0x1b5c1ee45758916 0x101c1e98025112e 0x14c4133840313aa 0x3c4178849302a6) (w 0xf4e32080c9157a 0x344c1e986cf0fed 0x18c431785550aae 0x11943f687570aea)))) (q (q (q (w 0x3443bb80b70ff6 0x200c0e487e7041a 0x1fec2d4848b0cde 0xf4e3378803016e) (w 0x1f0459c85b70ffd 0x122e3fd88030eae 0x175c33485e70921 0x15d623a87e88a63)) (q (w 0x1fd42d4c4750fc9 0x16e63f4879d021e 0x14a430a82610541 0x81c3ff85db0872) (w 0x19843ab85b90916 0x5bc0b3816d0ac6 0x1fbc05c80d08b73 0xe8403a45c5897e))) (q (q (w 0x34424381390fde 0x7245bb80b90162 0x2c42e28107021a 0xf5c5604075830e) (w 0x43406884870fde 0x11740c380b10b8a 0x9b203ac0b900ea 0xddc19983fb00ca)) (q (w 0x2f0c245827f031e 0x1fd403a877708fe 0xaec32087ed021e 0x7243f3831f0fd2) (w 0x200c1038b39041a 0xe8423a805c81a3 0x2d428884870902 0x63c08787f5096e))))))) (q (q (q (q (q (q (w 0x14ec046448b8fca 0x125c35985310c5e 0x109c2148b1b123a 0x76469c87fb0c16) (w 0x1f943f687571932 0xbbc19f8d030cb6 0x83432080c90582 0x200c1e181c90fce)) (q (w 0x1ddc25287f712da 0xb8c3fa84b700ea 0x15d43fa87e5016a 0x378a046c7f50fca) (w 0x196c3ff85db05be 0x1fec0d985a90fd2 0x1fd43f280b515c6 0x1dc0aa805c85bf))) (q (q (w 0x19cc2438481082a 0xb7c401851d16ce 0x1fd42d487e5016a 0x15b4203870c80bb) (w 0x176c6f180f10b26 0x19043ab81d30ff6 0x6cc10681c90fce 0xe9439983ac80ef)) (q (w 0xccc169807703c6 0xc7c3f480c915f6 0xd3c0e487e70eee 0xc7c3f487ff1096) (w 0x69451d40779006 0x26c03b87f7034e 0x1de3bb80990142 0x119403b808d00b9)))) (q (q (q (w 0x22c069407780ea 0x14fc29e876308e2 0x28d430e40a195ca 0x1adc05087ff0c3e) (w 0xa8c1ff83dd0e92 0x5a40b88d0b05de 0xa1433a87c10816 0x19043ab87f5000e)) (q (w 0xcd4160820d06d6 0x2e1c28381c90fce 0xcd4180837505fa 0x7243f3831b1006) (w 0x22c18b80a88143 0x2b942378471001a 0x4541ee86b10d6e 0x1f02054c0071686))) (q (q (w 0xc5c3f286751766 0x2841b587f5050a 0x2c043ce896d0f3a 0x2cc24340a18602) (w 0x3400480f881e3 0x2b1410a41558736 0x69e0b88e5c834b 0xbba0f1c6850849)) (q (w 0x37da142c115067a 0xb7e48a81ed0676 0x1a142b28c6b1369 0x17f466642fd82ba) (w 0xd3e692847c867f 0xa2c30f853d093d 0xe5c1cc834f1436 0xdd21d6c44f144e))))) (q (q (q (q (w 0x29fa23ec169067a 0x171c23445318676 0x15d656889fe88d3 0x10322d4c4b71021) (w 0x2843f4879d08ea 0x116c401810f0fea 0x117425184808143 0x11d64cf87e8881b)) (q (w 0x25322e2c8b10a95 0x1f94165846500ba 0x13140ca810c80bb 0x19ec02c89da8bcf) (w 0x35f43f440598956 0x17416982d112da 0x35f45b287e88c17 0x2843f5805d05a6))) (q (q (w 0x258c18846258f3a 0x1fa422e860b0c4a 0x1d402e82d31afa 0x1e740e480a10fd6) (w 0x2a9a305c79d12da 0x22f2155c9010556 0x19bc3368d1909fa 0x13f605087eb19ae)) (q (w 0x18961dd8b070931 0x13f431cc10f1005 0x1e7227ec60b0fea 0x2843f5831f0916) (w 0x43c22d88028917 0x13f627e84a50fea 0x13ac2838aa10fe9 0x182e27e87f70cde)))) (q (q (q (w 0x182a0d7c4c5035d 0x127a305caed0132 0x28ac38686758a56 0xb5c04f83970ada) (w 0x1fec59f8aa113d2 0x173c275879d0996 0x1fb43ab866d0cde 0x182c3f282bb0786)) (q (w 0x13f43fb81c90fce 0x83628387f5041a 0x11143f944cb9172 0x1ddc26281950aa2) (w 0xaec27e87f71722 0x7243f3860b0fca 0x83405087eb100a 0x145c3ce44cb8996))) (q (q (w 0x18e4106c20d0996 0x200c24584748997 0x201405087eb041a 0x132c47f87f488eb) (w 0x28fc03b827a8917 0x32424587c11b6a 0x1f943ce80750eee 0x1fd405087eb041a)) (q (w 0x1f9c27e87f70996 0x13dc38640778392 0xb5c04d85930ada 0x3cc0a480f484f7) (w 0x176c51b827b1552 0x99c03b87fb147a 0x1ddc57d80c915ee 0xaec3ce87ff00ea)))))) (q (q (q (q (q (w 0x1fac3ab87e51afa 0x1f9c26587f50142 0x11d427e87f70392 0x17203bc20d1006) (w 0x2843f5879d011a 0x1dc16984cb0fea 0x1174251849a80bb 0x1f94087859680ef)) (q (w 0x1fd428883d2811b 0x1743f78803021e 0x9415041498f3a 0x9ec1308aa901f2) (w 0x16e42948a370c2a 0x1fec0688a3d0bb6 0x1fac03a87770eae 0x183415d879d0142))) (q (q (w 0x1fd40e487e7011a 0x52421c8803021e 0x1fd203ac05d0fde 0x1743f7810f016e) (w 0x1d43ff405d9006 0x1e7405c805c80eb 0x200c08787f500ea 0x2946df405d88b6)) (q (w 0x7444a640758d5a 0x15c2046c0b50e66 0xcfc1be40a18382 0x2e64b68654816f) (w 0x2892068cd430f85 0x5f44a8410f852e 0x1d0429684a08293 0x162c134860502b2)))) (q (q (q (w 0x7262aa8def179a 0x1c42106c26b17e9 0x9ee237845308a2 0x1f4a14bc7b70f89) (w 0x1f543ba879b1606 0x13b423743d38fc2 0x15bc120856a88b7 0x5444f744758aaa)) (q (w 0x1b6422b805b092a 0x9a46f785b30ec2 0x54631e83b30b16 0x28aa245c45708d1) (w 0x109224dc23d0476 0x1d8448982e90526 0x1cfc24b84570d0a 0x1a22149c3b30c7a))) (q (q (w 0xdd439282e70916 0x7bc6c8817109fe 0xb9e13486d5084a 0x364423482c302a1) (w 0x1bf434284ff08ae 0x126c149852f05ce 0x363c13488db072a 0xe3c1d9858b1636)) (q (w 0x37bc23a83830722 0xb1431e8b470aaa 0xe3c1c18b4711b6 0x162c1348b1b08ea) (w 0x18f46c785550766 0x328c0394151864e 0x25423442938876 0xf142d988131b0e))))) (q (q (q (q (w 0x54c2148e4e812b 0x1502173c54306ea 0x1cc436b8535012a 0xdbc0b483ff07ba) (w 0x1a1427f8d9105ce 0x2561c18def0dfa 0xb9e0b481710849 0xcf42a283c50b65)) (q (w 0x14d414942e982a6 0xb9c1ba82e9084a 0x8fc04a86d50e52 0x15546f785d91456) (w 0xe3c193849b072a 0x11d41c881510c7a 0x11d41c1838f11b6 0x135c2a24095968e))) (q (q (w 0x10ee6c8843b0527 0xba2245c7430c09 0x1b5c0ac863d0aaa 0xfcc2aa8def0916) (w 0xdd2245c63d0876 0x11d45a3848b0936 0x5a40b881588917 0x37bc04a83f30916)) (q (w 0x2565a3863d0aaa 0x7242a2816902b1 0x2df42c480270796 0x6e4162828d0422) (w 0x18f46f78b47012a 0x11d41c783830aaa 0x137c26d8540812b 0x7be40981ee8393)))) (q (q (q (w 0xf2e26e84d90a81 0x15040b483ff1c9d 0x128432b84ff0a8e 0x28aa0e4c6fd0392) (w 0x8e62ec85cd0472 0x7bc31a83cb0942 0xf1c5fe858d072a 0x2542c583c50392)) (q (w 0xe0c1c8838f02a2 0x18f42aa8def08ea 0x8e62aa823883df 0xf72149c2930a8d) (w 0x1244149816902e2 0x7bc36b86db0472 0xe441c18def0392 0x162c1e28151071e))) (q (q (w 0x18f423a8555012a 0x1cc17484248393 0x28ac24d823f06ea 0x13fc39384e70bb2) (w 0xb9c2a38293064e 0xf1c5fe81c90daa 0x37bc04a858b078a 0xe441c185550c7a)) (q (w 0x232039c475071e 0x1e243bc87730a3a 0x204c539408d8f2e 0x7b417582ed0126) (w 0xc8c04681f9052e 0xe0c6f7832707a6 0xdd40b78055072a 0x1cc1418555041a)))))))) (q (q (q (q (q (q (q (w 0x11d41c5839102a2 0x7a4108408d8c7a 0x1cc141808d0372 0x23623484a080e7) (w 0x2563c484a30f15 0x125c22a80c70bed 0xf6a0a8c3b30e7e 0x2da41c041c992ae)) (q (w 0xc7402e82ad160a 0x7a61038a630f3e 0x1d4c03a8e170f5d 0x1a6469e41ef8f4e) (w 0x2b8407980c10d0a 0x1e9c3568a3d03de 0x87a0f7c0a50ea6 0x1940f286450b56))) (q (q (w 0xdf419989db05da 0x7bc03a81630f52 0x385c3d78bcb0366 0xc7451e805d055a) (w 0xb0432087a70ea6 0x1e843df81e90ee6 0x1e7a0f4c2071ada 0x1ed40f481ef9346)) (q (w 0x836225805c83d3 0x1ef42a7821f8642 0x2ef43df41e983d2 0x7a43dd8239972a) (w 0x8fe50487a883d3 0xf8c2ca835513e1 0x374451b89e48507 0x1c141ee42e989ea)))) (q (q (q (w 0xf162ba867a872b 0x20921e5c35f061d 0xf4e4128aad0cee 0x2aba1edc4b10c2d) (w 0x15421e9c80f07a6 0x140c5f744558862 0x208c33788230a26 0x207c70a8de088eb)) (q (w 0x126e00387788917 0x129c25a84cb902a 0x12f4245880e89bb 0x2d4440a864f0972) (w 0x122e324880b000e 0x26c440381eb1751 0x2b0c41c44e78916 0x207c6ca802909ce))) (q (q (w 0x13f64ab880689cf 0x208a283c5db0a51 0x10e4283c5070b0a 0x139e273881b103e) (w 0x1f0c61185071035 0x139e40f843909ce 0x252a283cbbd0915 0x362228ec1eb04ae)) (q (w 0x122c3cf84e704fe 0x139c283834489cf 0x308c27487c2868b 0x27427c870c89cf) (w 0x336449180a309d3 0xe442278a8108de 0x1d64273881b08ea 0x203c25c8815103e))))) (q (q (q (q (w 0xd1425688170986 0xd16327848b09fa 0x11ba23ac9dd00b9 0x113c245c82313da) (w 0x203c40b84210722 0x193c38d84c9096a 0x24d440a881f1036 0x12b662183450ef2)) (q (w 0xf4e40784c907a5 0x206c21083910915 0x205c40a844f12ce 0x193c26e84c1098e) (w 0x12b4405881f0dc6 0x20941a2877907a6 0xf4e0fe8bd6868b 0x33ec4ac83d50a91))) (q (q (w 0x13dc660448b9822 0x274138843c895b 0x374c6ba84f10e22 0x12d6193880a887b) (w 0x131e26284b70995 0xdfa265c52f12d1 0xb3c55244dd832a 0x13f65d3861489cf)) (q (w 0x1eb2283c5e30c2d 0x394228bcc9b0a2e 0x1dfa289c5170a26 0x77402e45178b0e) (w 0x152618f82b68a5b 0x95c14486030c2d 0x7ac4d683eb0bb6 0x1e2c00388c88adf)))) (q (q (q (w 0x1616003878e8aeb 0xff22c3c43f0849 0x369c6b8845f0832 0x16260eb805c8833) (w 0x144a2cbcddb10b5 0x30f45b645b98a0a 0xc9c02e46058192 0xf4465983cc8c17)) (q (w 0x16c40ee822487a3 0x89617a880683bb 0x98630f82610c29 0x17217ac98b00b9) (w 0x1dcc18c860d9b52 0x19164e7805c8c73 0xc641f346558632 0x18e43c486558caa))) (q (q (w 0x187a31cc77306d6 0x106c22684710a7e 0x5a41398a0f08b2 0x1e043c9829506ea) (w 0x30341b583e70ea2 0x106e05a87890132 0xf9c20d83270f2d 0xf9e1b580b50f12)) (q (w 0x106e1cb8b2b1ae9 0x18e43be83e71bb5 0x78402e43e78ee6 0x173c2f18581089b) (w 0x6760ce84e688b3 0x1952273c8ef11d9 0x1dcc1d7878906d6 0x18e65bd8df2875f)))))) (q (q (q (q (q (w 0x2fb432ac3bb124d 0x3842fe8783171a 0xbfc30b85290f1e 0x9cc0d48a0f017e) (w 0x1d34509863900ba 0xf9c19983af0efa 0xa6c3cc88990ee6 0x2fe4d187750f26)) (q (w 0x1de2070ca1700b9 0x1dca17fc0bf062e 0xd74191805d0c72 0x2fc3bc82ff0efa) (w 0x2fe3cc8b370f32 0x2bf217fc5df171d 0x1a64016842506b2 0xebe0538cea86b3))) (q (q (w 0x1721f3c29119bd 0x33542914639931e 0x2ef43cc46878cde 0x1aa41658b088d53) (w 0x1aa6545866f09c6 0x2982356c29100b9 0x11c41e181cb025e 0x1e043c484d309ea)) (q (w 0xb2c6de44d38ea2 0x134c3b980b50d63 0x1e3c3248489113a 0x7ac2c8862f15b6) (w 0x1aa43cb86410cbe 0x13ac23b877289a7 0x16042e78d1288ef 0x154c1d281d908ee)))) (q (q (q (w 0x72c34486c888ef 0x13d4238854300de 0x12343c184770f12 0x134c3c58205019e) (w 0x1e3c1b587510f02 0x53c2c8862f15b6 0x18c452a81eb05e2 0x190435487970cbe)) (q (w 0xe742048d1288ef 0x72c09786930e02 0x1d443c0847108de 0x10261e186410c5e) (w 0x33c3888a6d18f5 0x1dcc381818f076a 0x102427884f90942 0xbc43a887810786))) (q (q (w 0x17da204c6410c62 0x8540e6825f051e 0x22c23983c7149a 0x1ad436688bb0002) (w 0x13c427c84a10a1e 0x29540f582f1029e 0x2de2000c3b30c82 0x423881cb025e)) (q (w 0x632081eb0766 0x1e0400084090f05 0x156431782d30ea2 0x18c452a81eb0666) (w 0x1104214871e8003 0x185c201807104be 0x1e4c22c8d130c2a 0x154c3a883c3074a))))) (q (q (q (q (w 0x1e2c04a889c8807 0x1e2420187830766 0x16440a784770002 0x197c3188a5505e2) (w 0x1aa43cb8adb0f1e 0x1df2000c1eb0c82 0x7ac1518dad190e 0x6000877f0f26)) (q (w 0x20a04ac31d0c71 0xdec1bc889b1622 0xccc3bf87991132 0x2543be82bb14aa) (w 0x43bc8adb0f1e 0x1745c087728107 0x2543be80830646 0x43bc8adb0f1e))) (q (q (w 0x72c09780aa8107 0x47c53783e08157 0x20c00087970ef2 0x33d412f82568003) (w 0x20e07680eb0396 0x3ae5d48c7b14c1 0x23ea076cadb11e9 0x197c3188a5512d6)) (q (w 0x31ec28e411f95b6 0x7ac16f8cb907d6 0x72c5e243e18536 0x1c0c38486850852) (w 0x31414483948807 0x252c00c80eb076a 0x190413e8cb90b22 0x190a1cac1eb07d6)))) (q (q (q (w 0x2ea404180f90512 0xe5400a80c50052 0x252c65c884d07d6 0xe560f5864107c2) (w 0x7321f0c05b0e75 0x72c58b86cd05ae 0x29da204c06d14ee 0x102404183e106e2)) (q (w 0x540f58ae71122 0x336a1f0c25f018a 0x1a14214801d0396 0xf841da87030e12) (w 0x54075825f018a 0x164442683e183d6 0x190413e894b1972 0xe5408f856303d6))) (q (q (w 0x3244a543958002 0x3c28e445983d6 0x158c1f08409152e 0x22445738029023e) (w 0x3ac12f8403076a 0x9f400a80c5109a 0x32e422c83950b22 0x7ac4a580010c82)) (q (w 0x5fc5198d4c8003 0x3ae1bd83790b2a 0x19bc66a8b5f07f9 0x21bc19a88550592) (w 0xccc56d800101d6 0x3ae56d88fb109a 0x6942f687130d31 0x185c30e806b080a))))))) (q (q (q (q (q (q (w 0x1ed208fcbe1042a 0xccc13f837d030e 0x3a447a8831023e 0x7ac32f85590002) (w 0x3ac40d8661109a 0xa6c08f439595b6 0xe54437832311ea 0x3a433080eb1036)) (q (w 0x15640f58adb0002 0x19420940eb8cbe 0x4640e680630d9a 0x1741088c7b0462) (w 0xdb4188830f0f6a 0xc9440d82c9064e 0x5418d833b10aa 0xccc0f5894b029e))) (q (q (w 0x2b6c07588f9109a 0x231c0d98c48839b 0x206c3da839584ea 0xf86437833303d6) (w 0x1bd41f0831f0685 0x53c00a8001084e 0x23e442681eb1296 0x7360e68adb01d6)) (q (w 0x2ce41f0c14d0f69 0x2b5c4664403840e 0xb8c55980990813 0x6cc201881b0592) (w 0x97c685821110aa 0x2cc20444038c82 0x2152204c2e30132 0x206c18f8b3907c2)))) (q (q (q (w 0x73457481b30812 0x7ac00082070806 0x23e4426865f0c5e 0x185a075cadb01d6) (w 0x7362e785f10d5a 0x3ac411881f0cda 0x10721f0c0eb1a6e 0x47e320811f04be)) (q (w 0x3002201c98f120d 0xe5440f44098602 0x2164201831f0f72 0xccc0f588730812) (w 0x13bc270440380ba 0x12b424682650226 0x1ad408f88bb063e 0x3a46db86850d7e))) (q (q (w 0x164456d8cb90002 0x252c0a780150c82 0x18a4318884d03d6 0x6ec32f85590c5e) (w 0x1c2434f81a48227 0x2f8430e83b5087e 0x18541f685ec823f 0x1c2439e83b50872)) (q (w 0xa7410784290a92 0x44c067811f04be 0x164456d800101d2 0x252c0a780150c82) (w 0x197c2ac884d03d6 0x18542e7857a8227 0xed41e184390b76 0x97c14e84290e12))))) (q (q (q (q (w 0x47e1038649023e 0xcc2107c6af0a89 0x184c5d38a37158e 0x1bac34481cb041e) (w 0x97c14e876907ba 0x31ec0898228841f 0x33c246820f0422 0x40748403023e)) (q (w 0x19042c88adb1972 0x7ac4a5814f002a 0x197c2ac8553109a 0x3ac02e81d701d6) (w 0x207c1488e588227 0x34dc0f58113036a 0xc741f040eb81d6 0x53c00a86910642))) (q (q (w 0x97c57481131296 0x21340f580eb0422 0x44e726854481d7 0x9c08987070769) (w 0x85208fc71500d6 0x44c1da83c906da 0x109c214872d0e12 0x540f5836f023e)) (q (w 0x19042c8833b029e 0x213407581eb1296 0x1a2465183dc823f 0x35ba0ebcc7b042a) (w 0xa6c14c83710826 0x814067848d03ae 0x53c075833b023e 0x32e42c8884d002a)))) (q (q (q (w 0x3ae0f586411296 0x17208fc69b07b9 0x23ac40a41d7930a 0x8a61d98590841f) (w 0x3ac132ca9d0cdd 0xaa42e24299920e 0x1745b1833306fa 0xc9443981290652)) (q (w 0xcc62f98c8c8553 0x3ac44f88370f71 0x7ac1148adb11ea 0x23421b8c0010c82) (w 0x21cc0ca83710552 0x444f8325098a 0x19040f5822901d6 0x1ee2154c29911be))) (q (q (w 0x2f40838371815e 0x131432f863105e2 0x7ac114889f103e 0x407581950c82) (w 0x107a1f0c8df0552 0x2164193805d06e2 0x440f88730636 0x3b41f082a90532)) (q (w 0xf2408f81a481db 0xa6c30e821500d6 0x20d208fc0190676 0x265c43483a50b52) (w 0x72c00481e10533 0x24418f86891016 0x78614e8c81056e 0x31ec2f0806b1b55)))))) (q (q (q (q (q (w 0x218c0f086170c3a 0x72c007829883c3 0x320415b80910d12 0x84c10a81b3053a) (w 0x8a4067886303c2 0x2b6c075886b10de 0x6432f85531972 0x16444a5814f023e)) (q (w 0x3a4076884d0c82 0x208fc1eb0002 0x47c19980eb09ba 0x7ac10a884d04fe) (w 0x8a614e8a4883c3 0xf242208bcf0349 0x8a430b861d0bc2 0x9fc0ca8b568533))) (q (q (w 0x407480eb0532 0x21340f586410b22 0x47e076811f03c2 0x7864718ce30cd9) (w 0x65413f8b571099 0x21ba14cc00101d6 0x17414c8877131e 0x47c076829b0522)) (q (w 0x2f3c6ce42a995b6 0x8a430e83c9034a 0x7ac32082a90b22 0x3b4075800101d2) (w 0x202c3e788688553 0x72c00789970532 0x10741ee8db70d0a 0x18c400c814f019e)))) (q (q (q (w 0x32e432f85911296 0x213400080e90c82 0x174144829d0426 0x854148829b03c2) (w 0x2b6c07681eb0552 0x140c5f540ed823e 0x44208fc66d0cde 0x44603083570246)) (q (w 0x3ac07684af1139 0xcd443c40018002 0xe5418f882481d7 0x7ac07580ed8f7e) (w 0x7861608a550666 0x114457286bb0921 0xccc33e81e08533 0x42fe82c114aa))) (q (q (w 0x1dcc06487b083c3 0xccc29089088553 0x33440418b20856f 0x17fc0f5879907d6) (w 0xadc661867d0002 0x342c00085fd03c2 0xd0419981eb05e2 0x196c61a82c114aa)) (q (w 0x2952041c64105ca 0x22920f0c2c1180a 0x23ec48c80d51752 0xb9428889090ade) (w 0x1efc06488e503d6 0x40f0879911ae 0x30d416081eb05e2 0x20c32082e50cb6))))) (q (q (q (q (w 0xf64040803c81ab 0x2c42a88487020a 0x1e7a040c4bb0a22 0x65425d8081105e) (w 0x62404041e1841e 0xc7c0f088690f4a 0xb0417880bd040e 0x7ac151808301aa)) (q (w 0x148400040818c82 0x20e1608a550666 0x20433e8999121d 0x295419980010bfa) (w 0x31ec12b40818582 0xfac2a280d58c22 0x23dc67a41e183d6 0xe242c742b78046))) (q (q (w 0xa4119433b870a 0x104c37287170886 0x329c15b81e100b6 0x7ac19d83410a8a) (w 0x19c036821483c3 0xcec06a406d8d5e 0x31f206ac1eb07d6 0x26b447d85f11b5e)) (q (w 0x36dc02e882504ae 0x854109827f0522 0x1cb406a811301de 0x24241f58091084e) (w 0xb9464b8d0b0002 0x1efc19d8a550682 0xb0417880c904fa 0x7ac04187990c82)))) (q (q (q (w 0x3bc55d40918102 0x232119c1eb02c6 0x1ca427b84f50302 0x44c2a382930e56) (w 0x1c467a408d8192 0x19a42df81590046 0x784046853901aa 0x244487865b0466)) (q (w 0x4041879901d6 0x325c1788d0b0546 0x29541a0833305ca 0x7ac19d80810582) (w 0xccc07640718c82 0x2954075807103d6 0x2ac565408d8582 0x190446b8a1d11f6))) (q (q (w 0x2424418805d01d2 0x151c17e85868123 0x155447d898b09d6 0x2ee414c83070c6a) (w 0x20c42ff805d0122 0xe5403688251212 0xbc468582a30002 0xd0419982e5192e)) (q (w 0x3a4320833b0102 0xb0452a80eb00e2 0x1b60f5808d121e 0x109c395853500dd) (w 0x11c457286b90d6e 0x1efa038caa1181a 0x172036c08300da 0x1cd42f64083829a))))))))) (q (q (q (q (q (q (q (q (w 0x307c02e408d8a1e 0x2ae0a9822a8123 0x356134826b135d 0x2bd2075c23100b9) (w 0x21ca030c06102fe 0x268c40f40ed9842 0x2b346b9881e829b 0x5fe566881e82b3)) (q (w 0xca4483418190e6 0x8ae436805c83c3 0x8c643982831211 0x2b34118415982b2) (w 0x5660ac80af103e 0x1c46880b507c9 0x2b3440f81590f26 0xc6402e423190e6))) (q (q (w 0x8c643988590462 0x207c11881d11c05 0x1e4c00388d1159a 0x364a0e8c87302b2) (w 0x8c64398d4706aa 0x746118836b03a1 0x25b448383211321 0x8c412688588463)) (q (w 0x21cc566814c8463 0xf8c439414d8462 0x1e4c0a688d1000e 0x1ee448481d102b2) (w 0x27604e8b0c829b 0x1f7447a8b2717fd 0x5941ee4159829a 0xfc414782810d12)))) (q (q (q (w 0x2b9c4488ba9036e 0xd0a0e8c1eb0052 0x163c1da86f902a6 0x1c0c00386310582) (w 0x142118c26b0de6 0xbc40628257051e 0x6dc342826b0462 0xed2028c1eb04fa)) (q (w 0x37dc175858f0192 0x6dc342870300a2 0x8c2028c1eb04fa 0x95c1f882f11026) (w 0x84c5748177003a 0x9f400081d100a2 0x3b200ec64103d6 0x8c6494051800e))) (q (q (w 0x9b42178d54818b 0x23d44448dd30666 0x14441e8641018a 0x333a076c14d0fba) (w 0x340c1288643181a 0x3b418788591a16 0xb145428397018a 0xb6c02e81b30346)) (q (w 0x22243b682cb0896 0x20f43208dd3000e 0x1f7446888f500a2 0x34dc5768099029a) (w 0x2e84343826480a3 0x1443c98d37099e 0x832076c66d0896 0x23d427a8dc9164e))))) (q (q (q (q (w 0x30920dbc9071a6e 0x182433e41d1832a 0x237c01980ff13b6 0x15c402c84c50716) (w 0x2c9c0dc8941113e 0x20f402e864102b2 0x6540e889dd0222 0x24240a687dd11ea)) (q (w 0x1e4c0db89071a6e 0xcc6c188728067 0x234402880ed120e 0x146225860a8067) (w 0x291202cc90710e6 0x3b6225805d0642 0x2424483803300b2 0x3fe158805c80b3))) (q (q (w 0x172088c1db00b9 0x75402e4159855e 0x73e0e7805c836f 0x1720e8c5f100b9) (w 0x94c02e41d584b2 0x84e2fa805c83b7 0x172118c5f300b9 0x95402e4047808e)) (q (w 0x8d611b82348467 0x122126c2370569 0xab402e4049846e 0x91e123805c84a3) (w 0x172129c2370bf5 0x93c02e42438486 0x8be117805c849f 0x172124c24900b9)))) (q (q (q (w 0x263402e4045808a 0x96658c805c84ab 0x172132c9e700b9 0x2adc02e41318262) (w 0xa3e514805c8503 0x172149c2371901 0x37402e429994ce 0xab611b8c1881bb)) (q (w 0x172157cc0700b9 0x273402e42b194b2 0xade6fa805c856b 0xd9a175c2370855) (w 0x23c02e4307846e 0xcee11b85f8811f 0x1721a1c40f00b9 0x2bcc02e436794f2))) (q (q (w 0xe5623d805c86e3 0x1721e4c57d00b9 0x214c02e43d99682 0xa9e153805c87c3) (w 0x48a090c12100b9 0x1f3c02e4123846e 0xf96455805c87c7 0x35f21f5cb7300b9)) (q (w 0x231402e43ed846e 0x8de11b84ce8807 0x172204cd6b00b9 0xcc402e41dd83ba) (w 0x17608f805c8663 0x19b429185c9046d 0x1e9208fc66f19aa 0xeec43540e381c6)))))) (q (q (q (q (q (w 0x10762c2886e881f 0x2a1220fc5db1519 0x9ea051c3990146 0x15c454285dd0dce) (w 0x1074466442b981e 0xb0408a8cae883b 0x11060a687dc885f 0x110e3c180071129)) (q (w 0x112e3cb800711a9 0xc7c190820d0689 0x11ce281851288b3 0x210c3f18d351149) (w 0x75e2c481d688ef 0x246194809116d5 0x1e8a23dc70d0d01 0x1c6c3b9448d926e))) (q (q (w 0x8e43d2864916a2 0x29ec4c387b0899f 0x1ebc11f87b90872 0x133c3248b510ee6) (w 0x308c3da82390f4a 0x2d4449a8772847f 0x192411c87a5047e 0x39843344239972a)) (q (w 0x2daa11fc2d91a92 0x1a8a267c7bd133e 0x296c14e83b9123e 0x1a4c384802915fa) (w 0x1ef214ec47f1ab2 0x2c8c113447f864e 0x11ce239866e89a7 0x2fda26ec3250f79)))) (q (q (q (w 0x1dcc11c879b12ae 0x3e40b1843489c3 0x13844bf87af014a 0x19342d687a90052) (w 0x259c16986490f7e 0x38c411c879b0ee6 0x2460488e30886b 0xa741a54435886a)) (q (w 0x1ebc4be897f17ee 0x1e9c3a9802912f2 0x8e43cd87730f72 0x22b43d4429d8f42) (w 0x10d43da8091053a 0x293c13f86f08123 0x1cbc3d0809116d6 0x198421a8e330f7e))) (q (q (w 0x1efc4ab82390f36 0x1e8a048c6611c66 0xc9c19087a51416 0x2441a2820d0f7e) (w 0x2440cc87bc8123 0x255c269434b92ce 0x24d45ce87a9053a 0xd2c1a289670f6a)) (q (w 0x28b41a2429d8f7e 0x1ebc3d483910696 0x19343da829d0b4e 0x1ef411c879b12ce) (w 0x1e82048c6e30122 0x2443df423992ae 0x1c4409784708123 0x1eb4532839709aa))))) (q (q (q (q (w 0x84c2758a910ad6 0x2704336866f0b9e 0x7ac000887f0bfe 0x1e9c3a98d6d0f42) (w 0x155404887bb0c7a 0xfdc3df412f8f6a 0xd3410d429d8bfa 0x7a43cd87bf0f46)) (q (w 0x1e82097c12f0f36 0x86e199834716c6 0x2f2a097c12f0f71 0xaac3b9829d18a6) (w 0xaec09787b90c72 0x280c3cf8d770f42 0xb343d0429d825e 0x1eb44188b5f03d6))) (q (q (w 0x18e43378cd50f72 0xa743cd812f0436 0x2d7c1a687be8437 0xb243378cd50f5a) (w 0x298a10dc21b0f3e 0x1eec6b687a100da 0xa7610d87a30122 0xa743cf8095025d)) (q (w 0x153a04ac21b0f46 0x4be246809505a6 0xc843d1834d06f5 0x2543de819508ea) (w 0x1e8c20183668437 0x1e9c3a98081003a 0x2443dd821b0ee6 0x74273879a803b)))) (q (q (q (w 0x8343cf401d8472 0x376a10dc12f0103 0x196c6ad87a30132 0x13d4097879f1376) (w 0x1efc00e80950f7a 0x2543de821b1942 0xcac3778490803b 0xccc33f87be812b)) (q (w 0x86e23987bc825f 0x1eec00085fd025d 0x81406940018122 0x28840a38175005a) (w 0xb0c1f8800706ea 0x204c36386b50d32 0x7ac63d821514aa 0x1e9c3a980011762))) (q (q (w 0x1eec00e87a50f36 0x83411340018122 0x1efa097c7a5170a 0x1e8400e812f0d06) (w 0x22bc3df40018002 0x5d402f88c082eb 0x268c113405f8f7e 0x600e800100be)) (q (w 0x1ed200ec36b025d 0x73421282090b5e 0xbb4685842f0c2e 0x19042e787a70ea6) (w 0x17e16080910f76 0x7a431c831d03dd 0x1e842fe805f0f36 0x1944ab86770666))))))) (q (q (q (q (q (q (w 0x148c26a8b2f0cf6 0x33543dc84eb110a 0x1efc232866d0cde 0x763d1801d0f4a) (w 0x310202fc65d0e95 0x6cc0008b5b0716 0x3cc033802e825f 0x1a6c01c80c1013a)) (q (w 0x2cfc03a832d0dd2 0x1d4c09787b50382 0x1e6c18086610f4e 0xaec3b980a505b2) (w 0x1ee400e8a630f3e 0x1e6c00e87a50556 0x1d626283c480cf 0x2761458d071435))) (q (q (w 0xc8c00083710039 0x19c3cd89a30f3e 0xc8c4cf87a480cf 0x335427187ac8183) (w 0x3043cf89c50cde 0x306000855d003a 0x18e2097c05b18c9 0x1aba060c7b50182)) (q (w 0x1efa0bac9451732 0xeec49840c18182 0x2a8423887b10c66 0xccc1238aff0132) (w 0x13945af87a9062a 0x148c36e823709c6 0x257c66a821b09d6 0x1194164866f0cda)))) (q (q (q (w 0x190400e86610002 0x3042b180910f76 0xeec259849883d3 0x43a984630f52) (w 0x2b2c0528773037a 0x816257862483df 0xe44546899308dd 0x2c1c0f782050f52)) (q (w 0x1dcc0de846b0002 0x19c0608acb014a 0x1c420f7c1e90f3e 0x1ea403a82058cea) (w 0x1ec43df89f3145e 0x43d3875303de 0x27c15d8b3f003a 0x2943b981bd181e))) (q (q (w 0x1eec03380c11596 0x60f4879f0122 0x1ee2033c1150d45 0x2c8c3df40018002) (w 0x600087a1003a 0x29446186671591 0x1d600084dc803b 0x133a060c99f0f45)) (q (w 0x1d603a87a50002 0x7a632b85d31375 0x36fa03ac0750f7d 0x3020f7ca8d1b8e) (w 0x1e9400087bd0642 0x43de87bf064e 0x403a80808003 0x1d60ca84748003))))) (q (q (q (q (w 0x26f2040c25103b9 0x68c67240c188ba 0x2e1416482db0ac2 0x1eba0d1c20d0f4a) (w 0x11e20eec0010e42 0x38ca104c16f1436 0x43d783251776 0x68e3d281a30f3e)) (q (w 0x42a10dc6391c65 0x17fc21884d5174e 0x185c30f87ad0c06 0x1e9c3a985cf0bde) (w 0x89e19187a48217 0x1e9423f80010a6d 0x89c0ec879e846f 0x89c3cf82c705c2))) (q (q (w 0x160408587b88473 0x1ef413887a9074a 0xa341938be31aca 0x157c0cd80990346) (w 0x2cc3b987a503b2 0x89c3cf80010f5e 0x26a43cd410b846e 0x5bc07980bd0216)) (q (w 0x8e404c80b30ee6 0x1e7c11b80010f5e 0x95a0cdc7a5044e 0x7c01287b905be) (w 0x26e407c80f30f52 0x1dcc0ec879b02de 0x1e9c04c80b30216 0x8dc0d180010f5e)))) (q (q (q (w 0x1e843d282270f3e 0xb245c2401f8336 0x842012c1df05c2 0xa8c0f587a31712) (w 0x89c3cf81a3051a 0x7c0cd87a10f4a 0x3cc012879a81e7 0x1e94113879f003e)) (q (w 0xbd2012c645003f 0x43d787bd1496 0x1e94012879f064a 0x7c10d4025803e) (w 0xb1c1ca863a81e7 0xadc622410b889a 0x42c3cf83170f46 0x1e942af80010f5e))) (q (q (w 0x25ba085c025003e 0x43d783950596 0x1b43cd852d116e 0x1e84012801f0346) (w 0x2443dd87a50216 0x3cc158879e804b 0x7e00f80250f46 0x1e943cf832503b9)) (q (w 0x1b610487b8804b 0x482012c20d0049 0x70c6a840f388be 0x1ee2085c56d0ad6) (w 0x24c08581218bbe 0x1d4c3d889ef0926 0x135c1f480250002 0x2443dd863d0c6a)))))) (q (q (q (q (q (w 0x68c00f87b50aaa 0x92049c4d909b6 0xefa085c7a5064e 0x66e56984a30916) (w 0x1cc3d484a511a5 0x24c22e863b0336 0x155431e86350572 0x136426d84d509d6)) (q (w 0x68c04887bb004a 0x1ebc00f87b50f4a 0x24e08587bd0002 0x180424381b30201) (w 0x4843da41018166 0x30aa085c025003e 0xc9c27f41018202 0x101c1cd86ff0e4a))) (q (q (w 0x15b42b581c30243 0x15543d2800100e6 0x1eec00f87b50346 0x8b20cdc0250122) (w 0x1a242d985c708ae 0x1c9439c89770dae 0x172c27d83c30f62 0xe2c20381210c96)) (q (w 0x1d4c6a1856b1572 0x1e9400087af0f4e 0x1ed40d185550c7a 0x9404887bb003e) (w 0x24c085819b09d6 0x48611b80248127 0x264059806d0ee5 0x43d787a7090e)))) (q (q (q (w 0x15ac1c5856d0386 0x484605879f0aaa 0x9400f87b50346 0x1ac3c3406d8f4a) (w 0x5bc07b85470802 0x1b425f87730552 0x350c04980010f5e 0x15542b681c30ad6)) (q (w 0x1ed40d180730f52 0x4843d28025003e 0x2afa036c0910f76 0x1b43d08101097e) (w 0x350c3cd80010f5e 0x1cc3d48c0b0f3e 0x7c3da81a30242 0x1e9404887bb004a))) (q (q (w 0x9403987a90cc6 0x15ac1c580010f5e 0x68c2aa87a50242 0x2443dd801f0f6a) (w 0x1e9401283271496 0x24dc08580010f5e 0x7e19087a30003 0x43d1820d0a9d)) (q (w 0x60ee801f0cc2 0x7e1c589c70ab5 0x185c12e825f135d 0x2a6c0f9402581aa) (w 0x6e40568177058a 0xa44515861700db 0x1daa039c1b90bbe 0xb6c0d08d9708b2))))) (q (q (q (q (w 0x2e840004091858e 0x4062d388a48127 0x19bc45284eb0265 0x165c22c8e5e8217) (w 0x35a40804121921a 0x1934577890f0842 0x48405a88d71212 0x469b88fb0372)) (q (w 0x243410689a30fc6 0x235c53588a48203 0x2424327897d0986 0x243410689a30fc6) (w 0x24448741218202 0x2394261847706a2 0x232c327864d12ce 0x14ca048c9a310f2))) (q (q (w 0x48447d809112fa 0x24648680e90202 0x24604880930f31 0x4063f184cd1211) (w 0x1ca090c60d0001 0x11944848121099a 0x120a099c9a30fc6 0x15c469d86070732)) (q (w 0x6e400385df19da 0x85c0f38909058a 0x210c1e18211149e 0x235c003879900fa) (w 0x1f8c14681b90266 0x1f646788fb1346 0x2099cb0b1211 0x1f8c025819b831e)))) (q (q (q (w 0x20d0c0911346 0xba40d081a38106 0x1dc43cc89090bb6 0x235c4d187e3111e) (w 0x2410584828343 0xb142b8843f0c0e 0x79c17f83e7042e 0x177c43f82910422)) (q (w 0x1dc405c89090816 0x1f8c42181b9111e 0x2cf408341d99346 0x2bc0eec4c50bce) (w 0x95c21e418f831e 0x3144db813304da 0xe644dd818f0f32 0x2a4c43c888f0ee2))) (q (q (w 0x6e42b882c51086 0x17a45f686290c62 0x233c1e181d9121e 0x2464d187e30122) (w 0x244080c9a30201 0x1f447d88cf1086 0xb94039890880fb 0x233c4d187e300fa)) (q (w 0x1ca03ec00111f6 0x268c3f189090202 0x1194039c8fb041a 0x4062f48bfe8123) (w 0x13ac0d982750341 0xe4436e85710002 0x1f445288d711f6 0x24446b81011746)))))))) (q (q (q (q (q (q (w 0x243c03e88a511f6 0x21e2048c9a30fc6 0x246487809100a2 0x244039807d0215) (w 0x268c3f188fb0372 0x14a2039cd37119e 0x246148807d8bc6 0x20947148041121d)) (q (w 0x3132020c00100e6 0x26fc08681070062 0x1ce2b480248063 0x289a05cc0b90001) (w 0xac0b8843b0ece 0x51401c86850d32 0xae1c88463152e 0x17442ee86a504f5))) (q (q (w 0x51421586931c36 0x7c2080c2bb167e 0x26bc35283b50d16 0x1b5419e82851226) (w 0x1a4c34283dd0e12 0xe615d803f0072 0x1d0c1ee860716dd 0x5b469d8ae0820f)) (q (w 0x3d60ff80f48217 0x2099c1470e45 0x57c07340b18162 0x20a2cb770626) (w 0x1c6c3ba41478312 0x1f820afc7df000e 0x83469b821f14ea 0x11943fc864910b6)))) (q (q (q (w 0x1924076804082e3 0x62628187d081db 0x47e08f88b50fa1 0x1f8466a866f0312) (w 0x5c4106804101da 0x83466a811e81db 0x1f24324804102be 0x30c0b887d301da)) (q (w 0x30e10680ed0f92 0x1f2205ac0b50001 0x108443140ed84f2 0x320a08fc32510e6) (w 0x12d4411415f807e 0x626457804082e3 0x1020c7c6790081 0x24443941a18cf6))) (q (q (w 0xa34149887283b3 0x218c0ec887683d7 0x208c68287e083b3 0x202c307887683e7) (w 0xe4403980388413 0xca440540398732 0x82e1a2882080e7 0x1f4a10dc44310c5)) (q (w 0x2e210fc7c9000e 0x15b2113cd551796 0x392116c5570bb2 0x3960ab80fb081a) (w 0x3ee46480c91065 0x1020abc44b10ed 0x1824020423792d6 0x91e28480008473))))) (q (q (q (q (w 0x60212ec5b90001 0x142c000425f8066 0x9e6190885a84eb 0x1020a0c1410001) (w 0x1d4020427b86ba 0xa4e6dc800080eb 0x117c25d85010901 0xa8e18c8854853b)) (q (w 0x102154c3f70081 0xa0c02042ab933e 0x100420285708507 0x1d240aa84b08563) (w 0x10dc20984290df6 0x185c2948339066e 0x5bc14d8be30c3e 0xf9400042b9944e))) (q (q (w 0xb6e33b80408587 0x7d44e48d8b054d 0xf2a16fc1cf059e 0x5541ed431581d6) (w 0x104c02d86fb0e8e 0xb0e45482c28633 0x68a192cb230081 0x208a19bcb53064e)) (q (w 0x253a19cc3371136 0x21a2c06313fe 0x16fc30f43398672 0xd1e29f86a50c3a) (w 0x2a21a5c92118bd 0x7e2054c3ff068e 0x35404e43479652 0x45c0678096813b)))) (q (q (q (w 0x114c04f84ed0a6a 0x1a2435e82fd0e5a 0xaec1ee8425084e 0x11b42b489b4812f) (w 0x27404b81a7144e 0xaec0558101167e 0xbd40418854812f 0xbf404e842481ab)) (q (w 0x25c06a84eb034e 0x25e16180ab0002 0x27618a82590689 0x211c168809909d6) (w 0x25c3c08c4b195a 0xc8c5fc82bb192e 0x4003836b04be 0xce40208317007e))) (q (q (w 0x13ac06e40978586 0x312c65688470132 0x45e14d834a81bb 0x185212cc92106e9) (w 0x1e342e882bf08d2 0x964145829f1a4a 0x1f1c0fc844f0a5e 0x14e406a8083022e)) (q (w 0x13ac27684f30a76 0x10400380bf01ba 0x45e1618001007e 0x9a468f82df128d) (w 0x116c16a8b4484b3 0x17dc2288c0d09be 0x16fc2ee8b6104b2 0xdcc30e861f0bfa)))))) (q (q (q (w 0x406e854702d2 0x27aa12cc03f034e 0x317c3ea894701b6 0x2fc297815303f2) (w 0xb0c0038041012e 0xa2c4b5837481b7 0x37459f80db03c6 0x96429e815d034e)) (q (w 0x1c05f8001022e 0xce418b8041012e 0xb5423840db8586 0x45c16180db0c66) (w 0x36e19c8317012e 0x36c06a8b2318ed 0x40208097062e 0xd1c00940db8672))) (q (q (w 0x36a00cc0150032 0x2fc01f80190646 0xb0c0038339012e 0x20a04bc36b04be) (w 0x25c42e80db8646 0xce40008337062e 0x4041815a812f 0x78e19c8323022f)) (w 0x28aa041c0830f8d 0x132c1db83750c26 0x34342a2844f19fa 0x25982d2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,156),(1,1823994134176776196),(3,5704785945),(8,9335115397541893799956),(9,92366560567303),(12,55314001482542724007075847),(14,37782658488095159175381017),(15,71637304308223793420697673),(18,508966135212187695),(21,1260129593911829901103618046695334852694163460),(22,9740205143287027277828),(23,9740205152083120300036),(24,65288746551240207293907040),(25,116560380239984),(28,84565865540204220159682155511769882209236987534245894),(29,8560190063046580011160),(31,974901),(32,254),(33,136351723749416),(34,86321394720812),(35,112710479093804),(36,112159850864685),(37,66498742336049359281397801),(40,12147728449),(43,905329640255955113),(44,138552693661808),(45,1823983139865886726),(46,1139516265283977260),(47,4353913542086423437362),(48,65289927228429318027944084),(49,11678236816),(51,16118755594000350341136228266096590852),(52,17115859147380751025003334500870045700),(54,34156250040720328659148841),(55,53332622934033),(56,1967621538212811443480300559171590),(57,864790092890767405),(58,106113140523052),(59,118211795402848),(62,4612194978516494057517),(64,8449514115398290841644),(65,756691052953698344),(66,118761551175776),(70,307042076882518959892279607340),(71,824251651145662508),(72,4612194978516494032937),(73,1482905),(74,262470491963644319402568351788),(75,7822230201712740393025),(78,631415917855506755426138095660),(80,486444289657053229),(81,454910294024724485),(84,1260124147399731786820109665838707745134665734),(85,52230493741087),(86,508962286250303526),(88,14295441557),(90,14295670933),(91,8818412966425591160940),(92,2072660),(95,139100503080984),(96,968391031363125350),(97,136901345738792),(98,202684525636165649),(102,4464548962836026744851),(104,54407860475112470654386221),(105,10256777031044749778962),(106,9335043379533428768812),(109,102814873821237),(110,55314149214105906270650412),(111,138555109081153),(112,12752216108),(113,7084364957756342927404),(114,66498779211523657947078752),(117,102816082649132),(118,1135012670488715328),(120,8117540287062857916569),(121,959382731657461804),(122,1460447394036899638902293786656772),(125,7896161326729886113815),(127,106114751537196),(128,2292162378420161783149919365144582),(131,8032114009535237776278403963666438),(132,8781668110262699606118),(133,34156139337729092104691729),(135,508966138030694417),(136,99517145063468),(137,12913157748044910034974),(138,53332488216599),(139,138550545227820),(143,60453375093461248471900213),(144,14295670828),(145,97318054649901),(146,83566776385560),(148,8154023897059201384501),(149,102262634881069),(150,136352327729205),(151,33551602663442038795665414),(152,435803255473469442647319289900),(153,279253417023774751),(154,252565762612883706233334513673),(155,7379557909382296707220),(159,436889300727308305),(160,120957017686156),(162,963873136809689239),(163,10805780576),(164,95668317429856),(166,1384560),(168,1315888263552598450917190089326914755518136326),(170,97926090784102505085403161),(171,1135023667216056444),(172,97318121644076),(173,138550948823105),(174,50583239565331),(175,100067638714487),(178,34636696854536),(181,104465887043750),(184,1135012671293653037),(186,1260130955041317867266470387924059368051572742),(187,61026049794084),(190,88521357631584),(191,12080513089),(192,12886376560),(193,106113677910112),(196,1532048),(198,88521223315552),(199,1949886),(200,106115154387097),(201,1017934476763349170),(202,106113677860960),(203,106113677795424),(204,16980410549),(205,12953329760),(206,905329640255856742),(207,1139472834641862704),(208,190),(209,1531948),(210,79791760641907464358526992),(211,508960090381361169),(213,8560320698775278100647),(215,990902431893364832),(219,12148056108),(228,12953510057),(229,22542538678277),(230,9335119980310385508393),(231,11342749740),(232,139104127590444),(234,1062946280089681964),(235,125908712718380),(236,76169706198095580891553833),(237,1062946280492531756),(238,7416460400330521346144),(240,138545981726765),(241,16912908353),(244,563012083009724501),(245,105556404969513),(247,815210912960651337),(248,1324114368627277863),(249,76168968220261083785830408),(251,11342766182),(252,100616656592982),(253,96218610196582),(254,100616656707686),(255,21762362033678585266511876),(256,972888031169224800),(257,136902687375456),(258,11053788210661799799913761435122181814600528347140),(260,76170481051470903827701824),(261,12080578612),(262,1482796),(263,14227767348),(265,139104127393836),(269,954873085051469896),(271,954868685393428505),(272,7416352317238737576038),(274,6641589058989466239028),(275,9334538945585683398681),(276,508967233783996425),(277,477895938183556624260329283628),(278,58830650449956),(279,11745452076),(280,130307497500716),(281,1062946280492335148),(282,102266259726381),(283,63),(284,16040452198),(287,35893476348960192417998018930744303652),(289,97318255829036),(290,1193490186344906756),(291,14832853205),(292,130303604662316),(293,1783494180170465346),(294,797232802831663149),(295,130304007315500),(296,106114751733804),(297,138554371571757),(298,69218419556781605782618156),(299,19949305372668817731354628),(300,443747814870003962285859729367249971347487),(302,14832074848),(303,116561118437488),(304,62129655382063),(305,2324496937013815148550),(306,7121204412058646487084),(310,2393487760056462351299445629517828),(311,106115624132759),(312,34636696854548),(313,16980353181),(314,16980353243),(315,508963388110790701),(316,102262970974253),(317,12819325111),(318,531454995149824019),(320,106114751643692),(321,12953395353),(322,35666890761348763844231199),(323,12752183461),(327,869299193029853228),(329,120409275457714),(331,100059182432296),(332,125908377247788),(334,986405426651365472),(336,158471136067117589551607054342),(337,1026922976333275181),(338,1062977070777532518),(339,97318121750572),(340,15973490875),(341,1581243),(342,138551350435885),(343,100617462030380),(344,55530773651492),(346,1139536611148349484),(347,125908377296940),(348,18777536190792338571290302114036916230),(353,14227767361),(354,58830650449961),(365,238),(367,1148518521636069420),(371,14462684238689358585862),(372,2535568626033900441594725897805830),(373,8412580081103282741285),(377,163424709612934481152428867588),(378,139103590645804),(382,118780356360889134874009606),(383,508962288599146537),(385,4169419077002918731817),(387,138551351525421),(388,138551351525429),(389,1135006073418686504),(390,139104060178496),(394,1148520721263484972),(396,10323059691378257185119455667705430155999022546950),(402,1532087),(407,864793391425650733),(408,1067479020398837804),(412,12080128052),(413,475403129933503033113273770009),(415,131403518713964),(417,9187541524126652244012),(420,968384433085423718),(423,1182078346846480990967247469579196805022875654),(428,533579534295943020773369267594930157568004),(429,824258248282677313),(436,8781668110260619231334),(457,906206264896276632062570922030),(458,8449568168489088360492),(462,11953940561512800755716),(463,8560307181928007909478),(468,116561655931021),(469,125357748953229),(470,741812408284137754495781549230641761375462123767396229126),(471,454910295165706245),(474,179226167279687),(475,179227241021511),(476,179227241136199),(477,118210990497894),(478,14362935495),(480,76169041809067450147610660),(484,8707894634869057962028),(487,869297544702009446),(488,97926681115946059326627910),(489,8449509606301105324134),(492,1031432078149599276),(493,110620881945343517501292590),(495,92363339210797),(496,1062975417483051052),(497,117110136315948),(499,508967237810757673),(501,139102986543148),(502,138550545178669),(503,837753101963763736),(506,15369650363),(508,1783483732595408962),(509,106115691405456),(510,1786060),(516,8744788135111842758700),(518,990910129816895584),(519,7416487439517048553536),(520,163424709428498565612926271492),(521,1751925545827958790),(523,837761898056785960),(524,8744788134014546944148),(525,563005484933226573),(526,1026937276159164516),(527,4612194980716322824228),(528,4612194980717128228937),(529,860235361543446553),(530,1765436344710070278),(532,1841997538375368710),(534,12752183446),(535,4353868501140803870751),(537,563003284903239712),(542,766339071354793332332696715372218309903676114895290679302),(544,917544),(545,954873082366459969),(546,114912724066400),(547,114912723607648),(548,114912455172192),(549,1135023664531472449),(550,125906229436460),(554,990910676015513681),(557,436899197338927172),(561,30528955996465790372315142),(564,531485786106380338),(565,454910297178931221),(573,16451022052889497448417853603343024132),(574,436884901674221599),(583,117655663714311),(584,1837526928123854914),(589,810731501515186228),(590,110511187435616),(591,20106642474785449706552222263325802500),(592,1769972933713297474),(593,119311441764448),(597,119311441666144),(598,563017031214702669),(599,119311441272928),(603,119311307448416),(604,136903762026592),(605,119311307055200),(609,136903761928288),(610,119310501748832),(611,8006792250477536354356),(613,4353868498393568370719),(614,4169419070403902808105),(616,9150562459340244189281),(628,20771236202649517957442891528949252100),(638,18777576772945426987448546528529203206),(640,121510733455456),(642,121510732996704),(643,563012083210649645),(646,121510330736736),(647,1751958535203815490),(650,121509793472608),(651,1121501872478748696),(658,2535581004224924668349536939442182),(659,139101106503744),(664,4353931536691911606319),(666,1576312102422495262),(677,120960775880800),(678,120960239009888),(680,990910679237263456),(686,15369789542),(688,1859686),(690,14499555219834226778118),(697,544758907139040294227990970464),(698,963886878691082305),(699,118210990252134),(700,14124386230435880235085572218363625476),(708,15369281580),(713,563009333827960868),(714,106114550341785),(716,1071984269831225446),(717,1071984269830963302),(718,1044959371652808806),(719,1071980969417031782),(720,136904835899494),(721,128108474212454),(722,128108473950310),(723,136904835670118),(725,128106594902118),(727,118781131196211020866011172),(730,1117020815994978407),(731,20771479596517730233115709727635087366),(747,68726658211932),(754,837762449692139585),(757,4612194978517299175441),(763,262470491963644309505084358662),(768,100617461989524),(770,19608181959034340761665789889005920262),(771,1648378493627318318),(780,106115087376438),(784,1139536613565079654),(785,25389877290223979179589636),(787,4169459609948582846505),(801,29016581061176261829853190),(802,12147916844),(808,136904768659609),(809,905319193217540233),(810,8781618563517690724451),(821,8117436684474580942892),(834,1769950938648330244),(836,1787965337157812228),(837,531486885618180166),(838,19949194593122984313012228),(839,2292167330481849344730538000384004),(840,19345137664821423367127046),(842,117110270763161),(845,3252489),(846,3318025),(847,3350793),(848,6899897525270081077272),(850,15053020599040051159106),(851,59380809375812),(853,15168323765),(856,15369412756),(865,486444291267928132),(866,1764733062343260568157081175195652),(869,3350817),(872,3252517),(873,163423802844818829279664062468),(880,563012082607030308),(883,2048763558447101491265794411118596),(887,3350845),(895,3252549),(898,3252551),(899,2875719),(901,64877494984711),(903,106115086336052),(904,32039854976030797620887556),(908,1044959369504800839),(909,16711360608),(910,2292174755704602402217194485432326),(913,34088551882774),(921,990909029164671124),(930,1026913082406707240),(938,105565666148406),(944,19949268479188917723217924),(947,14610330273066020192322),(963,207996898847158481117142654980),(968,104466155495602),(981,2048768509300564448245748093591558),(998,138550545719361),(1000,119860459012136),(1003,1463728159052103746),(1004,19607877717934596599143690807701348358),(1016,262470492258837264976979705860),(1022,4612217497064990793783),(1033,14499438109751106387972),(1036,4353854987593880887321),(1038,7416487432919978786868),(1046,12752216247),(1048,508935897971236902),(1064,46246947290089196949848156),(1069,12483231802),(1075,119860459208768),(1086,8117504251668567629920),(1087,4169428086949006385193),(1088,16913006645),(1090,16980353120),(1091,15301369892),(1097,125908712857797),(1100,2072672),(1107,563006585048506404),(1113,14094319715),(1117,688330328327437770552456183826),(1119,136354073247864),(1121,486444288650321940),(1132,9335119974268372779052),(1134,16040583271),(1139,14832803936),(1140,1044959371652284455),(1141,14228562004),(1144,1062975420436652134),(1145,1076422440597069897),(1150,102262970974261),(1151,125908377215145),(1153,136902687793254),(1160,1071980962973802535),(1162,508963389318815791),(1163,153825576393764435997749855806019287957508),(1165,4353823461296977666073),(1166,391858252256043033),(1170,3800484178484351311913),(1177,982954919705794484848919207942),(1178,16711852185),(1180,4612194980716322562053),(1182,114359947493469),(1183,8560320698775345209508),(1184,563006585048506409),(1185,7416352313939464454240),(1186,3763523139640452431888),(1188,121504424476780),(1193,1062975417483559014),(1195,17114341559),(1197,864796144097034298),(1199,2072685),(1200,117661972979867),(1202,1071982616738316390),(1203,16711983206),(1208,117110203187254),(1210,815243897168412712),(1213,50779016958413228938289205),(1214,16711852128),(1217,1031424931324297318),(1226,4612194980716322783252),(1227,47834460618772),(1230,990912329042010260),(1232,62129789599789),(1233,1482921),(1234,106114751733918),(1235,99517749076116),(1239,34088551882790),(1242,30240126828564),(1245,563017030879158357),(1253,1044959371652800614),(1256,1062977070777794662),(1258,55531578957860),(1268,50583374045252),(1269,140200283398294),(1274,36573585135081780534747209),(1275,1076429038002413616),(1276,16980213917),(1277,4464535452037144829977),(1280,869297544366342288),(1282,240188780772613882345525805062),(1283,138550947881005),(1286,968389382095683686),(1288,531476438915145747),(1290,414377898519330841),(1292,7933005282983690838118),(1293,508942495712141344),(1295,531476438915391510),(1297,563012081197359145),(1299,508966138030858257),(1301,59380540940324),(1302,1139466235625775145),(1304,1139541012685062184),(1305,131403519107230),(1307,68726725288027),(1308,3006729),(1310,454892702778204165),(1311,1031441426146426982),(1312,1139531116543770772),(1313,88255274428408691668852740),(1315,4161200135),(1319,463901001410486308),(1320,64874877435911),(1321,1031421083033845862),(1323,1031442525658071142),(1325,508960089106333704),(1326,67627213692964),(1332,12752183465),(1338,16980410413),(1342,274854729019007262602865721348),(1345,990909026748538976),(1346,454910296172298260),(1347,508963389520060452),(1348,508966138030661649),(1350,486444290798067748),(1351,3579096243393221804052),(1352,486445391383535689),(1354,508960090381426720),(1355,508960089106317320),(1356,9335169524312118607992),(1360,50583374045204),(1361,16979460180),(1363,869297543762411673),(1364,436879402505281556),(1365,16711753881),(1368,563012083211083856),(1370,8781695138458540515430),(1372,486445391383642117),(1374,391847256133091353),(1380,414377898519330836),(1381,454893802491289620),(1383,138550545711169),(1385,118211795796064),(1391,12147916837),(1394,10256772556582583205911),(1397,116010624819348),(1400,837768495126552628),(1402,65289927142860925175013524),(1403,30240126844950),(1406,454892702644117512),(1417,391843405828882440),(1418,680108418610380838),(1419,1751936540138848260),(1421,531478088451285062),(1426,70126146655397089462788144),(1428,531472590490353686),(1429,67626139820100),(1430,62870636635070971071570060),(1439,454910295165779973),(1443,4169419077551936512045),(1446,414379000178581529),(1449,102266662002753),(1452,1062975419631042662),(1453,1031432078150107238),(1467,117659959255191),(1477,508966136890007597),(1478,508963389520060457),(1482,16711491686),(1484,4169401049959085973529),(1486,136903493492838),(1487,1031441426146566246),(1490,14295670937),(1493,4169401049958951755801),(1494,4169419070954866581540),(1498,959366236700909633),(1505,328789163828871193),(1508,1031433177661751398),(1509,382835108740366361),(1510,531481387657117734),(1512,125906229469332),(1517,4169419077551936348201),(1519,990910679572963476),(1520,508967237542551600),(1522,963875881360351296),(1524,508967238280519721),(1526,486444291670253609),(1527,119860459110452),(1528,9335083946572611223604),(1529,1031433178601300070),(1532,100059450884140),(1533,1121522214451314790),(1535,3984951630217771065385),(1537,119860459159610),(1542,53332421550100),(1543,62129588445220),(1544,16980353237),(1549,1135006622973657132),(1561,941321049180839977),(1562,819722210310119483),(1566,14499523684189595672582),(1570,124258908332215),(1573,5704802324),(1577,62129789313061),(1579,508960090515742797),(1582,3210062261837581459476),(1583,508942496181854240),(1585,136347831435329),(1591,12282405012),(1593,328785315336847385),(1594,508963389520125997),(1596,18777597010780121137229795922674761732),(1604,544987237797502998),(1608,104466155495605),(1610,119860996178004),(1611,100063477383175),(1613,138553096503420),(1617,53332622319625),(1618,328801260268757017),(1619,53332622811168),(1621,382823562593116179),(1622,6174711875),(1629,15369429173),(1630,106114214789265),(1633,563017031214604365),(1635,4169428084752130842692),(1636,508936997617082376),(1637,436879402505281544),(1641,1049464070926041191),(1642,2072781),(1644,68725584339012),(1654,508967237810921517),(1656,495452589698629654),(1657,7248584771),(1662,531476438915391558),(1663,8412553066102185599013),(1665,531457195313979417),(1669,531457195314110505),(1670,508960090515644448),(1672,99517748903973),(1674,463918595744276488),(1675,1031426580322664492),(1680,237708971094869580593655521284),(1681,563009333827960900),(1682,2150175607069896720337866078683142),(1687,391851654649405465),(1688,4353823453049633685526),(1689,130307430383661),(1691,1876149),(1692,436871705521209361),(1693,62129654865929),(1696,3209981194294838632456),(1698,1031426580591648813),(1701,8560081976655388672039),(1704,25390246441303524050518020),(1705,35666890761363059643064389),(1706,59380406312996),(1707,486444290798026772),(1708,454892702174224403),(1709,563009333223923732),(1715,436889300727177233),(1720,8449599696438547783828),(1721,12148088980),(1723,106115422937257),(1727,139104865722488),(1730,121509256028245),(1731,973056536625236998775969464324),(1759,486444290798067732),(1765,6678284364016685686869),(1767,99515734786088),(1768,50583239335955),(1769,454910294360268805),(1770,486444288650280980),(1773,12550840468),(1777,563012082606833700),(1779,139104864895072),(1781,810740300292562984),(1783,64878099054599),(1788,76169705891856856027668516),(1792,1135012671294603304),(1800,119861063262405),(1803,2072789),(1808,684615867199488024),(1809,1135009371953569832),(1813,16980115520),(1848,743134073912107033),(1850,4169401049958616137759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6c57e83af0059 0x1a6412c81f90106 0x221c06a85af0e06 0x13400380bf062e) (w 0x97c68682f509da 0xc8c000854309d6 0x5a4161803f06d6 0x3540de8082809b)) (q (w 0x18442c683b684b3 0x1d8423d83750e06 0x33f406684cb0d0a 0x6f40e281f9089e) (w 0xc5c06e80d504b2 0x13b412f8d0d009a 0x150c653854509d6 0xdac029805502d2))) (q (q (w 0x2fc172803f0002 0x13619182c3000e 0x1c02082df017d 0x2029c3230586) (w 0x9ce0f180cd84e6 0x14c139831704b1 0x78c19c80010646 0x1a942b28c0c80a7)) (q (w 0xb41ac869f0b5e 0xa6c57e8ca3075e 0xfe212ccc0f000e 0x303416c8a851266) (w 0x27c373885084e7 0xdc1398099014e 0x322405e89eb1092 0x118c12c808303f2)))) (q (q (q (w 0x97c62b8019181e 0x374026836b01aa 0x10400380bf062e 0xb0c000803f0646) (w 0x85c122802c809b 0x1c00c84390536 0x29c16f87d104be 0x1bc2a0815d1592)) (q (w 0x134275851f0a16 0xc8c029831701ba 0x4003836b017e 0x78c0208097007e) (w 0x97a00cc2c30672 0x13ac23680d50202 0x136161800106d6 0x34c0f689f5093d))) (q (q (w 0x1c8c17e86b505ce 0x150c142836f135e 0xaec01f8007009a 0x136161809f014e) (w 0x13ac3c082d10139 0x2640268cad108e 0x2fe415d89b5192e 0x400383170646)) (q (w 0x78c0208097007e 0x13600c82c30672 0x14e16182d71895 0x185c037c4690bed) (w 0x7c2041c36d067a 0x1b6423483b50b16 0x10a402d85f70e12 0x20c4d787230196))))) (q (q (q (q (w 0x289c01280391422 0x4042b4856708ce 0x6f40e28c970056 0xc5c5fc80d50576) (w 0x13ac27684f304be 0x401f800706d6 0x6402680530586 0xae19c809703c6)) (q (w 0x1c8c57282fd0d69 0x1c16b836f08e2 0x150c0b482bb192e 0xc5c5fc4039807e) (w 0x25c029802b0072 0x13400c82c30672 0x5c57b875a8033 0xc8c00c4015802a))) (q (q (w 0xc8c10540178672 0xae194890a8033 0xbe201cc9570081 0x136163816b04de) (w 0xc22029c2d116a5 0x16e000836b01b6 0x18c041c3150081 0x226400b8794812f)) (q (w 0x27e204ec2c3000e 0x32e000866d0426 0xfaa02dc05b0646 0x140464d40d38a32) (w 0x36e2fe818e81ab 0x143406a40dd8c2e 0x4060a4800081ab 0x185c21c85e31145)))) (q (q (q (w 0x12241de41498c3a 0x3c20b4c1f917e6 0x2e7c08440f18976 0xb0c43441098aba) (w 0x3ce16480f282d7 0x1e1a0e2c14d12f5 0x177c05040098012 0x7b6228845a8143)) (q (w 0xcea0fcc3830fe1 0x5a41e9424580b6 0x9be27c841a84b3 0x2ae2142ca471b0d) (w 0x191c3ec428b8aaa 0x1a60de8068853f 0x542161c6470c09 0x6f411f41518e16))) (q (q (w 0x5d60ba8642847f 0x10216ac3530081 0xd9402042d7869a 0xbe61b1804085bf) (w 0x10218ac3550081 0xd84020433786ae 0x1061af80408673 0x2093c1270001)) (q (w 0x46c00041198232 0x47608e80008237 0x219dc51f0001 0x11c000433d8a36) (w 0x2be0578000808f 0x20c3c1870001 0x62c0004185830a 0x11602280008317)))))) (q (q (q (q (q (w 0x20bdc17b0001 0x1414000417982f2 0xd1e28a8000868b 0x20c6c18d0001) (w 0x4ec000417d82fa 0x4e609c80008277 0xb6a000c13d0001 0x4640b0413d8bfa)) (q (w 0xd2e546886282c3 0xec41dd891b10d5 0xb6c46e81a0869b 0x834715825286a3) (w 0x16841528bfb082a 0x1d7c174435386a2 0x21da174c5df10c2 0x83443982e914ea))) (q (q (w 0x218c101886f0a2e 0x21bc17585df151a 0x83443987c906a6 0x80e1a88b9506a2) (w 0x177c32685a70695 0x6cc1a8820d10e6 0x259c43742038406 0x80e1a8820305d3)) (q (w 0xd422480450111 0x2261a88b94806b 0x211202ec05d10ed 0x202c15e82bb0eaa) (w 0x2940de82d90406 0x80c40580890f92 0x80c440880a8697 0x2cfc03443539132)))) (q (q (q (w 0x202c3af88290576 0xe44516887680d3 0x80c4058863023e 0x2aac1a980890f92) (w 0x63a08fc34b0efe 0xc42101c5fd0666 0xba21a5c63b12c2 0x149c08fc351023e)) (q (w 0x36e06d861485d3 0x1d7c34584ad1a49 0xba443b84b910c2 0x218c1d9887317ca) (w 0x5ac253886b097a 0x125424b862b023e 0x21ac1d98d6717ca 0x1dfc25e8863094e))) (q (q (w 0x47c0b584b90982 0xd4c3018cf086a7 0x12f443183b310e6 0x47c0b584a710d6) (w 0x9842e7834286a7 0x2e641c587c904ee 0x10e4260877f198e 0x218c1d988730972)) (q (w 0x5ac253886b097a 0x180c558886f023e 0x12e421c82e910ee 0x5ac25e886310e6) (w 0x34940a84277823e 0xe3c2ff83b31ace 0x15542ed856b0c2a 0x10cc1e841518872))))) (q (q (q (q (w 0x345421480ef0e02 0x31c13b81511ace 0x1dfc430875f06a6 0x10e417488770982) (w 0xecc4398be50972 0x129c43584bd10c6 0x1f22063c11f02d6 0x6ac2ce40ef972a)) (q (w 0xef406385a10aba 0x47c0b584a7097a 0x1d7c0de85b682a3 0x21dc0a8886f0972) (w 0x12f4431887305d2 0x47c0b584c10efe 0x82c0ec820c82a3 0x12e425e864902a2))) (q (q (w 0x3bc174811f02d6 0x121a063c64f018e 0x2672077c0b111ce 0x90c189411f848e) (w 0x11400041518002 0x1eac0f7880a8357 0x26541378cd90ad6 0x21bc1c885db0ebe)) (q (w 0x35c07e808e83b3 0x202c18e895a811f 0xbea07eca690166 0xb3c0fa80fd011e) (w 0x3f619d8670811f 0x19c20fac1870701 0x9e4485424384ea 0x40c25780e684ef)))) (q (q (q (w 0xc5403140e7821a 0x66c1c04279866e 0x23e45ff88a2859f 0xeac0a042e98fc2) (w 0x7e620081f885f7 0x210217dc2fb01dd 0xaf415d885d079e 0x7dc0e98220857b)) (q (w 0xc5602d88768443 0x2ca219dc1f70fc1 0x67442080c90e32 0x1e5c47f88d502ae) (w 0x16c41cf88e30c7e 0x8842ae87e11146 0x1f8445188f90676 0x88660d82e2833b))) (q (q (w 0xf9a19dc239031d 0x94c152434380da 0x208c1688af0854b 0x30440b5435380b6) (w 0x19bc1b58353000e 0x209a1a9c2cb06a6 0xb8a1aac8410642 0x20643bc4357815e)) (q (w 0x1140314359900e 0xd7e08c831086bb 0x1072066c0cd0cdd 0xd7a1b0c0af016a) (w 0x9ec648435f8672 0xdac1b0864486c7 0xd9416482a286cb 0x194c17c82868547))))))) (q (q (q (q (q (q (w 0xd8416e410d821a 0x1e42143c2a306d6 0xc8442a42a384f6 0x28cc0c7436185ae) (w 0xd841bc837b0246 0x66447c820d1346 0x32f2091c28710de 0x18a143c279032e)) (q (w 0xb5402643618316 0xd9605a8dda809b 0xd9e500811900c5 0x17dc2128c3d1819) (w 0x5021b6c1e90bd6 0x18a19ec33d008e 0xb24041436f8676 0x7760ca81dc86e3))) (q (q (w 0x5d201ec07f0079 0xe342a0816d1a4a 0x1fe5d58439152a 0x3f612180fd07f9) (w 0x29415d8c5d053d 0x66c14083808487 0xe3e148891686e7 0x27ea1cdc2d506f5)) (q (w 0x2940648b4d151e 0xfec1248312873f 0x6ae08e81ab0002 0x926091805b1035) (w 0x92612482ab10dd 0x23e4091831f1035 0x239c2a54123819a 0x48c42a43b38972)))) (q (q (q (w 0x2c417d41238492 0x542124c8e70976 0xf542a841518232 0xed616b830e85f7) (w 0xefe0cd82d706f5 0xf16096805b018d 0x83438d832710e9 0x22021e2c3c50416)) (q (w 0x196c04a43cb8cc2 0x19a42eb83970cb2 0x2bc32240959a46 0xf2e1e5880b079f) (w 0x13ac262845505fd 0x21cc0ec86e110c6 0x20a21e8c123028e 0xca4266880b18de))) (q (q (w 0xf440b580b110e6 0x48c3e483cb05d6 0x20c1ae81408797 0x33fc029835d86be) (w 0x2a3418d809909d6 0x203c1c889950d86 0xf4609185db00b6 0xdc61b8835f00c5)) (q (w 0x114165841f1092 0x1b8427581410636 0x48c1e880af15be 0x13ac22a861e87a3) (w 0xf4e2ed829b0dc2 0xf2c08bc661022d 0x2bc56f83d287ab 0x97c1e884c507aa))))) (q (q (q (q (w 0x48c23283cb028e 0x1b340e343c5878a 0x1a9c00587ab0a1e 0xe446df85710ad6) (w 0x18a44a48140838f 0xb241b8856d008a 0x2b7c05786611c46 0x1d140a38deb015e)) (q (w 0xf161e58123078a 0xf140b5812107a9 0x21d21e2c3cb064e 0x16c10540c7818e) (w 0x1721e8c20d0797 0x34821e9c3c500b6 0xe6410b861f1a76 0xf5614d8571072e))) (q (q (w 0x208c1eec0af0441 0xf4e1e983c51132 0xba21f2c8990fc1 0xf521f4c1230bbe) (w 0x6e407483e90786 0x241c18181230bbe 0x48c1e983c510ee 0xf161e283e51132)) (q (w 0x5aa1e9c3d1018d 0x23a463943d58242 0x12dc6a883bd0b7a 0x18c411f8a3d0946) (w 0x15b44ea816b0aa6 0x19946ac801d1bc6 0x19240de86e11456 0x109200ec1230bb6)))) (q (q (q (w 0x32ac031802304b6 0x58c0be818d01f2 0x1bbc19583010096 0x16bc23684910e22) (w 0x374c2328de3181e 0x25427884eb04de 0x38c17140238bb6 0x21843af80230366)) (q (w 0x202c1ea880b0efe 0x48c1e98873003a 0x21dc1e2877f0ebe 0x38840ab401d9132) (w 0x8e23280071132 0x12e18d81a31011 0x7404ac20d022d 0x3e644c879681c7))) (q (q (w 0x16c0b581211045 0x8c0b58e1701c6 0xc9c00ec3c5003a 0x25f44854023818e) (w 0x31c44c80230896 0x104421e4023878a 0x8440bb82c504da 0x1b46e98641018a)) (q (w 0x28ac3708a5d1aaa 0x3160dc85070bd2 0x1d7c0f588730606 0x48c011801d10c2) (w 0x21da011c3c50efe 0x8e01180e39132 0x5ac70b8303120d 0x7419380f9000e)))))) (q (q (q (q (q (w 0x7601183c50246 0x8e05a835305b9 0x45e02d87c3043e 0x743e483c50eea) (w 0x442e788c2803b 0x1ac1c94011837a 0x1a643a0802d009e 0x8e416f806280d7)) (q (w 0x5f616d81a1093a 0x2112101c2030c2d 0x87e405831f0346 0x8fe0a380af1285) (w 0x96e00e89a3043d 0x1b0c66c84f9038d 0xb241b842db8722 0x2bac473848085bf))) (q (q (w 0x172181c4bb0166 0x764439405d84b6 0x218c11f807283b3 0x38c00e805d03b2) (w 0xc0c00e407382d6 0x1cc0a3824883b3 0x51c17d80ee847f 0x21ac56984bb11ce)) (q (w 0x154212dc23f00e6 0x2ddc09c804900f6 0x2c407781050742 0xdc25d88e7028e) (w 0x17411f825b0912 0x68203dc073003a 0x1ec047803105f2 0xc600e80730976)))) (q (q (q (w 0x1b0c2b581c309d1 0x17a466c8a8d1b7e 0x1ce3af80e30722 0xcba03dc18d0401) (w 0x1ee255807b0312 0x634224893d0cd1 0xce455e80630c5a 0x21140d083330082)) (q (w 0x1ec43585e90642 0x5ac039886310ee 0x174018877f1052 0x1c42018c8990246) (w 0x175c33483990cb2 0x9bc2f48dd10d86 0xc1c16489a68083 0x74194880b016a))) (q (q (w 0x385c02e88770062 0xa8c18340318062 0x174194880b058e 0xc644c88770062) (w 0x18c02284491659 0x51c1af8083054e 0xb6c407805300bb 0xc6c02d87591012)) (q (w 0x1ce2ed820719e6 0x25a03dc11106ad 0x1cc0a6408386be 0x1ec567407380f6) (w 0xd2039c16b00e6 0x110c16f818d02b2 0xc6c16d87790efa 0x1e0410385db00b6))))) (q (q (q (q (w 0x53400380f90ea2 0x74018807302d6 0xc8c0b840738246 0x7404bc9a3011f) (w 0x1ce44c80730062 0xb72071c05b0061 0x17412440ef816a 0x2c44738bdf0bca)) (q (w 0x12ec018801d028e 0x38c411410580e6 0x23e018808f020a 0x892082c1d900e5) (w 0x414047413980b6 0x119435083ee811f 0x7407187790222 0xc4047879700e6))) (q (q (w 0x23c3cb8031064e 0xc41938094803b 0xd4c0778072811f 0x7402d808f1046) (w 0x2d46b9401d8062 0x1cc70b801c8063 0x1ce15588fc803b 0x68400e833706e5)) (q (w 0x1ce039820a811f 0x239c00e819b1505 0x741df812a812b 0x37e2071c20b011e) (w 0x177c42d84c30642 0x1641df81b90c9e 0x39a082c8eb0186 0x7741bd8137007a)))) (q (q (q (w 0xf60cd80af059e 0x38c08282ab04ed 0x38e047801d0246 0xac00e819b0766) (w 0xb82015c08f0416 0x121439986371396 0x39e2de83bd0756 0x154422484450091)) (q (w 0x25040734105896e 0x25f43ef890b020a 0xac05a840d0282 0x66c04780e311ce) (w 0x2102015c01d0246 0x3942a540e38072 0x44625180e580ee 0x3761be827f01b9))) (q (q (w 0x12ec06ac0d50a95 0xc84404413791aa 0xb5c19482e5007a 0xc843be4159803a) (w 0x56600e82d702b2 0x1b842758c3310f9 0x2ffc407881f0372 0x17a400e8329041e)) (q (w 0xb9401e80950246 0x24e40354095803a 0x13c42d78217058a 0x1e4c0dc85e90dc2) (w 0x2ffc1be827f149e 0x66c0dc85e90f12 0x293c073406b8f02 0x10340a0827f020a)))))))) (q (q (q (q (q (q (q (w 0xca43bc80b506fa 0x56404a806b11ce 0xac324801d0336 0x1ae091808f0372) (w 0x1dd401e83290f85 0x23c172801d00d6 0x6bc1748136807b 0x740ca85df04ba)) (q (w 0x23c07c89070246 0x1d400e403d807a 0x1e4c4fb818e80d7 0x66c1be407584fe) (w 0x1dec16a8075012b 0xf400e812300d6 0xa0406b842c80d7 0x21040ca82d506fe))) (q (q (w 0xf400e806b01f2 0xb5c16a835480d7 0x1d6035803d003a 0x1d400e819506f5) (w 0xca4026877880eb 0xf400e80750ef6 0x7401e80e300d6 0x1ae019881e807b)) (q (w 0x1d7441380c50999 0xdac16b82d5108e 0x17f40c783210522 0x128c042407587ce) (w 0x2af440f88df0066 0x17a46aa883d0652 0xccc16a82790372 0x7409181a100ea)))) (q (q (q (w 0x1d6047803d0056 0x7419082ab0f8d 0x235203ac08f00ea 0x6fc05180bd00ee) (w 0x2af4471826d05de 0x9e442e80650582 0x1904446833305ae 0x48c00e88410342)) (q (w 0xf401580750fc2 0x28ca015c01d0072 0xf61bd83790306 0x1d6251850d01c9) (w 0x25203bc31d10b9 0xa1c015408584a2 0x502015c1a1003a 0xf40c7408f8176))) (q (q (w 0x335469980fe807b 0x9e40cb866d0702 0x76015801d007a 0xae00e805b01d9) (w 0xac01ec1e31015 0x55c55588a28147 0x83402c8bdb064e 0x54c62f40bb8186)) (q (w 0x9a42fb82e70a86 0x92c250869b034a 0x26ec51b81a70c2e 0x9bc0098cad0bae) (w 0xa6c27a84210bb6 0x342c05482ee818b 0x317c0d1885d0582 0x1904446876f0536))))) (q (q (q (q (w 0x2a6420823702d6 0x8b45138177025d 0x177c67681b9124a 0x2104485847d0152) (w 0x5ac14d80c50ede 0x388a054c0ed0176 0x2a43f083270346 0x48c00e80a301da)) (q (w 0x240a051c0a300b2 0x228c0ab884110fe 0x83402c8bdb018a 0x72054c16b0186) (w 0x31402c40bb81da 0x2bc0868600818b 0x1645ed88a30992 0x3140ab890b06b6))) (q (q (w 0x48c015820b041a 0x28c05d816b003a 0x31606280168057 0x35e00b83dd02ad) (w 0x79417b827b140d 0xf7414681b90422 0x5c16380c502ae 0x5ac00e81230056)) (q (w 0xc2a015c0a30176 0xd8c20b40e38186 0x1f840718043002e 0x28c05d801d0056) (w 0x17f41f380588057 0xc9c06283d08087 0x48c0b5801d0147 0x8dc62f40c58176)))) (q (q (q (w 0x2a4485816304be 0x7405d80c503c6 0x20a054c02b0246 0x28c0b540c5830a) (w 0x228c54389028147 0x242c0dc805917b6 0xccc41640e3841a 0x35c1468375140e)) (q (w 0x28c0ab81e301c6 0xac0b1801d0246 0x312051c0a90176 0xc9c18d87c70592) (w 0x1dd43e487e11c02 0x2ea015c02b0146 0x14405d40a38f9a 0x133448340518146))) (q (q (w 0x48c420846507c6 0x1e5c56780b318de 0x14605d802b00a2 0x1dd45da80bb0616) (w 0xac05d80510fc2 0x155c3eb81548057 0x164c2b8856d09ee 0x7e46914051946e)) (q (w 0x28e51b85470bae 0x5bc14d820318bd 0x176c0bf40a982fe 0xd4c09180ef0152) (w 0x2ec003816b003a 0x8c0ab40a98056 0x21dc02d882301d2 0x1f22011c0a90056)))))) (q (q (q (q (q (w 0x8e0158023022e 0x79c217810710e5 0x1bb410288bb065a 0xc34485570d6a) (w 0xfc430856d05fa 0xe5c15d846300d2 0x27c373846b08de 0x1d7c0de88291596)) (q (w 0xae063880b075e 0xc32034c0c506b9 0x198401580a98b9e 0x2c6c1a4886a8057) (w 0x15943888703076e 0xe5c2368557013e 0x28ac2b8856d1186 0x118c431803f10c2))) (q (q (w 0x202c1d7875f037a 0xae015877f12be 0xac01fce1702d5 0x8c00e8123079e) (w 0xe3c439402b8efe 0x27c05488610ebe 0x202c1d788291596 0x202c18e8845064a)) (q (w 0x103c2cf40a98172 0x79c21f85fd069e 0x2b417f83e703ca 0x218c16288610ebe) (w 0x2fb415885530c5e 0x177c17f8b8d175a 0x20a443980ad899a 0xbac05480af18de)))) (q (q (q (w 0x8c00e81230056 0x5c1e5402b8efe 0x83400e802b08ca 0x8c53a8023007e) (w 0x14c4607812e8057 0x1b43208a5108fa 0x28ac676828d1aaa 0x2a62ef8a270372)) (q (w 0x31c02d81990415 0x13cc13940af8046 0x6f450a80a5181e 0x19b413a88d88177) (w 0x35e01180c58cde 0xae45f782931011 0x48460886730b9e 0xccc009835300b6))) (q (q (w 0x48c0b780d318be 0x35c003816b003a 0x5fa009c0230056 0x4e0098873041a) (w 0x177c30b80ad00d9 0x6e414880a9171a 0x4605280108153 0x2a44398007007d)) (q (w 0x48c01580af0026 0x19ba009c023003a 0x4c011866d1462 0x268c10f88768027) (w 0x2f7c03440238026 0x268c0f1402b8162 0x18a011c0130046 0x287a01fc18502f2))))) (q (q (q (q (w 0x202a034c1150a5e 0x38ac01140a99346 0x5e408d813a815b 0x82c02d80ac815f) (w 0x13cc0e340d7841a 0x38e1c881ed0d86 0x1c1427589e90771 0x38c2e787670ce6)) (q (w 0xe4421c81ed079a 0x3962308a0c81c7 0x355c2b8800b0da5 0x113c067805f075a) (w 0x84c1fe80e50aea 0x5c169816b0b9e 0xb0419a82ef017a 0x38c3c180fd0c82))) (q (q (w 0x1e043a881a30efa 0x5ac06b801700f6 0x4c103801d0246 0x8c70b8023015a) (w 0x264179400b86a2 0x15b41c5800f1482 0x286c22f88b30ad6 0x19cc2e78a2707fa)) (q (w 0x3bc60880d3101a 0x1c1a9816f02d6 0x8c091800b00b6 0x4e2005c0ad003a) (w 0x385c04e400f80f6 0xb4c157829680bf 0x81c044800f00be 0x2c05680230026)))) (q (q (q (w 0x3e21c80da8017 0x2e009800b0299 0x2a2011c9a30025 0x4c04b88770652) (w 0x13d4020405f8016 0x31c00c800a8083 0x384200cc0131346 0x121c05884bf023e)) (q (w 0xc8c5a3880f097e 0x5c60880b10882 0x2c00982070246 0x268c00c801d00be) (w 0x27c102407b8026 0xcfc2cd4089936a 0x22441481fd0446 0xe642a98a1910d6))) (q (q (w 0x15b42d5838b072e 0xdc63a80a1181e 0x21cc2ef8bad10c6 0x1d7c00c801d02d6) (w 0x202c0e0801310c2 0x385c091800b00f6 0x1ee00989a300be 0x2261ed8a39005d)) (q (w 0x5941388009000a 0xdd4676826b0632 0x2e2c21c843f086e 0xa543bc875902de) (w 0x119422085df0646 0x2c0098207002e 0x6400e807b0246 0x89a009c0131346))))))) (q (q (q (q (q (q (w 0x48c0e088730bbe 0x4c3bf805f0016 0x2aa407a400b80f6 0x10940178cca8033) (w 0x1a3c00c8c3d0d32 0x7fc2bc4019922a 0x2c011880a805f 0x4e141800b8026)) (q (w 0x17a411e83c10fc1 0x2a8a011c1c11456 0xe6c41e8023038a 0x61c0098123103e) (w 0x31d406840238016 0x4c09180230bbe 0x8e2fe82a88027 0x28aa02fc32112e9))) (q (q (w 0x1f7a03dc3570366 0x1ec09140978186 0x110409185df0026 0x2e3445389068027) (w 0x29d4009807b8372 0xaac09540138246 0x1102050c00b0416 0x2a4400c40a998ea)) (q (w 0x43c1458e17041e 0x72440384410bbe 0x1d6440687790f86 0x4c00e85550152) (w 0x1e4a054c00b0246 0x2b60918c750026 0x48c05680110171 0x445c6881e8023)))) (q (q (q (w 0x782008c1230152 0x108400c40a998ea 0x13dc00440198aaa 0x1092051c0a301ee) (w 0x2f32056c691050a 0xf0c1e385b51a96 0x332c4d280a30036 0x64056814302ce)) (q (w 0x2c1b589150d1e 0x15ac00e863d0c92 0x28e22081230aaa 0x11040878d77100e) (w 0x6e40e188090f86 0x17a445383210366 0x1d6440687791046 0x48c05080110152))) (q (q (w 0x46009800b003a 0x193432784bd19a5 0x62c13c40a9920a 0xdea061c3790702) (w 0x2694063c27902f6 0x25e04b80c30566 0x1862054c0a900b1 0x81c054804d10fe)) (q (w 0x2c0088a75012e 0x2aa4017404d8246 0x228c02b8297122a 0x26405a88d503de) (w 0x6cc0e182e3021e 0x1e5c44687e11456 0x177c16985550ede 0x372c0188788805f))))) (q (q (q (q (w 0x28c4ba40578eea 0x33cc2aa8def0032 0x74220863d00ae 0x35dc42740198246) (w 0xb8c6e5870f016a 0x372c4ba405785a6 0x70c087801900ae 0xbc45383210366)) (q (w 0x4453a84410bbe 0x134091800b0026 0x48c53a807b003a 0x1f84553885c8023) (w 0x61c53a832907da 0x7c457b40138016 0x9400182570db2 0x28f408788410136))) (q (q (w 0xaf442e8d771baa 0x22343f0879707da 0x110419485df0ede 0x704008800b003a) (w 0xe0098a750246 0x1334053809f071d 0x241c2ef8343136a 0x22343b781c101d2)) (q (w 0x2ec26640138652 0x4c3cb89070686 0xc194876f111a 0x29d40918011003a) (w 0x202416b80dc8007 0x4e2f481870642 0xdf400cc17b06c1 0xcec2fe850704fe)))) (q (q (q (w 0x142017c2d70552 0x314c026c5930a7e 0x109202bc5e90c2a 0x12b4250816704c2) (w 0x29741168051009a 0x1042f4810f146e 0x332c0048088809b 0x187c21b8257015a)) (q (w 0x9a413e8c788013 0x187c21b800900aa 0x15c02681c30476 0x17a40878a370642) (w 0x201c0af800f0082 0xc8440482d71aee 0x1d641b580130ef2 0x207c3e185e9101a))) (q (q (w 0x29d441181230016 0x2600e80a10006 0x13d45f484cd00d9 0x4e0dc85e90dc2) (w 0x29d44118009103e 0xc008801d0246 0x32406088168007 0x268c0014009817a)) (q (w 0x17a46e5805e8083 0x48c53a80410fc2 0x162020c003003a 0xc53a8905126a) (w 0x14653a8906809b 0xa4061827f042d 0x241402c8b9d113e 0x1343c980510cc2)))))) (q (q (q (q (q (w 0x6e400180110016 0x2162026c1230082 0x14401983650642 0xa019c003009a) (w 0x19542b6404d8126 0xa7c0f2804311c6 0x1e5c4208d550422 0x6e43b7888d11aa)) (q (w 0x10e1e182910bbe 0x29d402182e50685 0x48c0208011009a 0x228a021c0030066) (w 0x48c0218a7517b6 0x10e00e80330082 0x2d42668c6f12e1 0xc091804308ca))) (q (q (w 0xcc00980330082 0x44091801d0082 0x3fc06382808007 0xc00580118186) (w 0x2e12881f48007 0x26bc391806500cd 0x684009c33304f2 0x26bc0f28264803b)) (q (w 0xa3c420833304f2 0xce0c388230322 0x382020c6230e45 0x165405b404385ae) (w 0x13616b833b0552 0x373a028c1270625 0x268c3ef4055816a 0x18c075831280af)))) (q (q (q (w 0x17e0a8828080b3 0x19615f809f05b1 0x8ca033c2470909 0xfec03180eb00a2) (w 0x1460bd818b0502 0x1f0a036c5630005 0x10e400f407b92ea 0x1f0c40783e107b2)) (q (w 0x2d435840898006 0x2241d283d88127 0x15600180550f86 0xc4408e81d3127d) (w 0xc440482d705a2 0x154190807b0b4a 0xc6001855d08ca 0xdec40b84231011))) (q (q (w 0x66c38780930556 0xc07488e70222 0x1ee155880880ab 0xc6220803100a9) (w 0x77c2bf83a70549 0x156001855d0b4a 0x12442fe83050b99 0x1a44214859b095a)) (q (w 0x99c0f2862b0c5e 0x34bc69884950a5e 0x28dc1d8881d06b2 0x242e789cb1a72) (w 0x15744788a3f0b46 0x57c403875901d2 0x1cac08940098006 0xee44a2870502da))))) (q (q (q (q (w 0x26408f81d6812f 0x25c2448b1309a2 0x10e4665838b1992 0x2440148bab1732) (w 0x201c0748009101e 0xc8400840098006 0x207c00483bf1012 0x24c001400986d6)) (q (w 0x2601880090127 0x4240d882390469 0x24c105403183ca 0xadc31d40098012) (w 0x1574405817106a6 0x376c18340938006 0x2404980b50242 0x8841ca86aa8013))) (q (q (w 0xc411855d089a 0x17f448882148127 0x228c0a480291732 0x26e00182910aba) (w 0x77c51f81f70075 0x26a01dc0030b4a 0x64a04dc003173e 0xbc204fc50108be)) (q (w 0x1d447180c90062 0x3a4320809f1936 0x1574155885d0582 0x39c416580031082) (w 0xa4404d8b9f1146 0x24c01d87e1120e 0xc6001882301d2 0x228c5e180b51a21)))) (q (q (q (w 0x1543f0828d173e 0xc443b83530242 0xc00488231216 0x2c447385728013) (w 0x28fa018c1950976 0xff201dc0030b12 0x61c19e863b08be 0x156001855d0162)) (q (w 0xa0400f81ad03b5 0x2c412380af0e66 0x61c19e8bef0006 0x207c01d880f0162) (w 0x207c21c80550b12 0xc4001803b101e 0x7ec52940558076 0x61c0308af5134a))) (q (q (w 0x18600184a90162 0x178c190804d1011 0x602026c055103e 0x189a02ac2070112) (w 0x1543e18181027a 0x5c401d880f1016 0x2024473802a80ab 0x5c402a84bb0636)) (q (w 0x243bc804d1016 0xb24079863a8057 0x15669b8002809b 0x83419082ab0ef9) (w 0x1d60158009174a 0x1dfc2ae804d07dd 0x2263bf83270006 0x24e00180b317a1))))))))) (q (q (q (q (q (q (q (w 0xa04dc20d0055 0x376c422409f973e 0x28605983270642 0xa74473889301e1) (w 0x26a051c0030166 0xac03a80890142 0x34dc41140098012 0x3112004c0090006)) (q (w 0xe4004402b88be 0xac14c8bee80eb 0x202c0ad80030aba 0x202c193800900ea) (w 0xa015c82300ea 0x160c00140758746 0x26e2bd80028113 0xa050c3a70005))) (q (q (w 0x1b41ce40a98462 0x2d60e98002815b 0xa05bc57f0005 0x1b452140bb84aa) (w 0x30e59280028183 0xa063cd170005 0x2a6400140c99a8a 0x3465f88002819f)) (q (w 0xa069c2b70005 0x168400140d796b6 0x37652b800281b7 0xa070cd710005) (w 0x2f2400140e38b46 0x3ae5ac800281cf 0xa077c9d10005 0x259400140f192a6)))) (q (q (q (w 0x3d62d2800281e7 0xa07cc9670005 0x260c00140fd8c42 0x416478800281ff) (w 0xa084c3f50005 0x964001410d8812 0x44e1ec80028223 0xa08ac2f50005)) (q (w 0x162400141178832 0x236036808c823f 0xa090c3310005 0xf24001412387c2) (w 0x4ae15a8002824f 0xa097c1d10005 0x2040014137839a 0x4e665d80028103))) (q (q (w 0xa09dc8ff0005 0x5a4001401f803e 0x1b6036819c8007 0xaa09ecc6310e9) (w 0x94a004c0090272 0x3e4004402b8142 0x19e22f80668013 0x286078801f016d)) (q (w 0x2c447380e10061 0xac05b40318976 0xae07a856101e2 0xca400480111101) (w 0x422070c6610012 0x2474423888308ba 0xe241c383850ffa 0x222c41586410f02))))) (q (q (q (q (w 0x2eac40f40e181c2 0x3c63e18779101e 0x28607a85610141 0x38402d801110ed) (w 0xc74155885c8213 0x2402d88770212 0x10e4050410981c2 0x42670b81088287)) (q (w 0x3840848e171119 0x24440803901c3 0x4b601c812c8213 0x21ec0888ca50f95) (w 0x5261c18385013e 0x203402d803910c1 0x4243c080e10292 0x1802070c0f91c2e))) (q (q (w 0x22059c0b3036e 0x38434a8109901a 0x211c32d8c348293 0x20ac446804d0c82) (w 0x158400481091116 0x31c11781da809b 0x2bc022828100c6 0xcf460182470282)) (q (w 0x31e07080b1030e 0x2c400f80671805 0x212421c80c701c2 0x61c19e81a310b2) (w 0xec070831f0162 0x13444080e10062 0x1340218314803f 0x9e41b74031803e)))) (q (q (q (w 0x91c0578141008a 0x326c07081870162 0x21dc0588187067a 0x384018885d062e) (w 0x326a00fc04d003e 0x2e9408440318152 0x864015403b81c2 0x1841bb83bd01ce)) (q (w 0xae070813b030e 0xee00f83290075 0x38425f81170209 0x1a441318e748087) (w 0x10402188a3004e 0x79c10b8099000a 0x6d44188291136a 0xc0416b802b0fc2))) (q (q (w 0xdac07080e908ca 0x223400489070ede 0x2234420800900ee 0x2222002c01f0076) (w 0x24c1ef887b00fa 0x4244468861013e 0x1415680e10012 0x28c0844005803e)) (q (w 0x352004c00501c2 0x3840ca84bb0652 0x160028009003e 0x220200fc1fb01e5) (w 0xe4002c009000a 0xb34069863a8013 0x2cc08483090ac2 0x26004800501c2)))))) (q (q (q (q (q (w 0x12013c1490009 0xca403b4005864a 0x2e40048027000a 0x7dc073400588ca) (w 0x1406d86508013 0x272c075400581c2 0x9e2b080e30776 0x207a015c3a903a9)) (q (w 0x1de440787c31732 0x5ec1fd80588077 0x10608e81ab0316 0x73c128802b024d) (w 0x4d41e6402b800a 0x2021c439152e 0x12602480630236 0x2c52026c5770055))) (q (q (w 0x16606e80e503ca 0xc7c30a8023109d 0x325402c88950872 0x1402685cf0152) (w 0x8e194814d0576 0x14f42e782a10c35 0x3dc40c812702da 0xec41eb85fd1a82)) (q (w 0x2ec07383690036 0x3ec17881e504ce 0x2043c4814d157a 0x1d94103836b0ac2) (w 0x6e12880051192 0x16642e788f30299 0x6c44a83bd0056 0xca407a80050ac2)))) (q (q (q (w 0x205415d815f0046 0x6e00288d5000a 0x26ec072862d1629 0x79409185cf021a) (w 0x50c0a6402381ba 0x73c4118023101e 0x6600c822a8047 0xf0c55a823900da)) (q (w 0x13607a82070ac2 0x61c0528a950f05 0x13d41158d5b02c6 0x187c55482a080b3) (w 0x10e4052810b004a 0x164019806d0f2e 0x173c0a6820706d6 0x8c00a804d0056))) (q (q (w 0x178c007402382be 0xc8440482d7029a 0x2f2a007c823101e 0x582026c2bb0482) (w 0xb5c1bb89a501b2 0x1343cb8077030e 0x53c18e8690809b 0x3cc0f282ed05e2)) (q (w 0x9408786150bfa 0x10e402680258576 0x540a6832900da 0x57c1b58577001e) (w 0x2b2011c023040e 0x44a026c6ff001a 0x205c27a89e90716 0x8e400f40599046))))) (q (q (q (q (w 0xcc1cf8796803f 0x7c02c801911c6 0x5140d683668067 0xdc1bb81030566) (w 0x2641618779030e 0xf0c0648aa105ae 0x2034007881709ea 0x57c247801f1046)) (q (w 0x166103806c801f 0x17f40a684391341 0x1641e183bd0b32 0x1584019800f0652) (w 0x3e00d802301ea 0x210440383290031 0x1400f800f1066 0x340c661836c801f))) (q (q (w 0x68c404865b1a16 0x1a3200cc759101a 0xbc4038808b0396 0x20241608d0b085e) (w 0x6e3ac880d0346 0x37440f81e50032 0x205427a87c302be 0x332403f4019800a)) (q (w 0x3c401d8779078e 0x1d644068005102a 0x8e407881f0f86 0x1f0c0af81e50035) (w 0x204c13582ec8037 0x79c14486c717c2 0x4fc010817502e6 0x13c0b9402194b6)))) (q (q (q (w 0x1c2438286cb020e 0x3a4019c0210772 0x7a42a0814b0046 0x644078a950872) (w 0x20340af836b0912 0x20543e184f50eb2 0x166a00cc81f000a 0xb0c07185610036)) (q (w 0x20343ac8aa10786 0x1bb200dc005102a 0xa2419581a50d3a 0x8e02781e71a16) (w 0x1bfc27e85e10159 0x8c50281070a56 0x1a40f4801b0bfa 0xf0c161800d02be))) (q (q (w 0x1d643e184f51542 0x27a40028815101a 0x6e002881509ea 0x5dc13580c10d89) (w 0x1b445f08607009e 0x12841fc871d0e82 0x6c4078d53071a 0x2a844f48069001a)) (q (w 0x207c00c81e9102e 0x1d64406815f06d6 0x1440a87c309ea 0x134237400d9046) (w 0x28dc21b862b07f2 0x7a451189bb1ab6 0x3440f85e30122 0x208c40687c309ea))))))) (q (q (q (q (q (q (w 0x18a006c005102a 0x68c4274019815e 0x341948005063e 0x332404b401b801e) (w 0x10e40148b991996 0x14402081208047 0x4a442c866b0262 0x17c098402986d6)) (q (w 0x68c3e3403b830e 0x11c0578c028083 0x4c40a0828100be 0x2940098125030e) (w 0x1042928099014e 0xa40ae836b0252 0x13d418f80150652 0x3400d84f5195a))) (q (q (w 0x1d40444013801e 0x2f4072803107fa 0x37408f81e515ee 0x6464d401581c6) (w 0x11413c818f0472 0x660c38141008e 0x2ac2e78a890825 0x2b424f80890df6)) (q (w 0x265c0d981bb0716 0x342c00c8099136a 0x13ac27981a310ba 0x90c3cb80e30786) (w 0x1446a890711c6 0x2a2200cc88d0ede 0xbf404484250b9e 0x68c42e8d0b023e)))) (q (q (q (w 0x644f480690716 0x241c00a88e301c6 0x1dbc3f0800511aa 0x8a40164015911a) (w 0x2c5c2cd86970bfa 0x2f2c0f981e5014e 0xa444188065136a 0x38c4838015036a)) (q (w 0xaec0af85610786 0x1dbc00288d5001a 0x343200ac7e1111a 0x6605583410266) (w 0x6e544806f0c29 0x2342e085c30c69 0x10c233801b8036 0x68c42e8d0b0032))) (q (q (w 0x10e4446876f0576 0x235427984ed120e 0x6400d4029800a 0x113c0d1885d1a16) (w 0xaec27684f30052 0x1446a888d0ede 0x14d200cc9070872 0x841f983b90e0e)) (q (w 0x7200dc0230066 0x2ac00d8aa1014e 0x640ae8a950a82 0x2354446876f06d6) (w 0x664838439000a 0x79c00dc5d514f9 0x10e4418838f1342 0x26d45e580a7120e))))) (q (q (q (q (w 0x228c00c81b500ca 0x1dbc44687e1002a 0x3415d801311aa 0x36007800502be) (w 0x29416b803b0ef5 0x20f418f8525104e 0x201c3e281290652 0x20cc3ad882b1082)) (q (w 0xdac002800f001a 0xe2c05a80d6801b 0x17f409b400f93d2 0x38c2b08ab5004e) (w 0x36066800c8027 0x173c27a8b2b1375 0x5605b809b0716 0x52006c0550019))) (q (q (w 0x3b419480f5039e 0x202c0b5856110ee 0x560068005002e 0x140b5834d0011) (w 0x7dc03c821c8013 0x3d408e8001016a 0x7618e88448033 0x13ac43380490032)) (q (w 0x21ac007803f0256 0x5ac004877f0aee 0x57c07e8829000a 0x7c00280171016) (w 0x30c11e80248013 0x24431825f0872 0x20a40af812b01ea 0x1400b880b0ebe)))) (q (q (q (w 0x4546c280ee8013 0x1754083400f825e 0x1a2424f838f0156 0x26d403281e7014e) (w 0x90c00781b51062 0xf0c071801310d6 0x1d7c430882902d6 0x3e3e4800504be)) (q (w 0x187c0f380a70035 0x20c44d089b500ca 0x10e406281b503d6 0x1f2412f800f10c6) (w 0x2184414816b0012 0x1400b880b0ebe 0x2602a800d002a 0x36004890b00e6))) (q (q (w 0x3e004820700ae 0xd2c009c1a901b9 0x142b082d7076a 0x3410682cb04ee) (w 0x24448240158012 0x3410680151142 0x24485800f0fbe 0x36004890b027a)) (q (w 0x340048d7f0ce5 0x33c13a866e801f 0x26004800d001e 0x944042803504f1) (w 0xf0c02c82ab0192 0x36004801f0202 0xc6c40482d100b9 0x5c441180070ef2)))))) (q (q (q (q (q (w 0x1e002816b1016 0xc2400382ad0345 0x1e004800d000e 0x41d4824f024d) (w 0x1409882a70232 0xff41a2808e8003 0xac13c80a9008a 0x7c080800506f6)) (q (w 0xc8403d400d8012 0xaac064400f9046 0x34007c00f00ee 0x2a006c2ab000e) (w 0x2e155800d001e 0x2006c49b1015 0x40402d80018412 0x5ac0068157003e))) (q (q (w 0x5ac0068309000a 0x2400682ad000a 0x14005816b000e 0x2cb421880a0801b) (w 0xd7c04182a7008a 0xc6c404825f00a6 0x5c4411880f039e 0x1400f81011016)) (q (w 0x14000816a801f 0x3c00f810100b6 0x3c18a800f0612 0x2c006800f055a) (w 0x2022000c009000e 0x440358321005e 0x5c40254007800a 0x1e41180071016)))) (q (q (q (w 0xcec0a080790499 0xb5c04a825d0132 0x6d41f6885d136a 0x4419488410fc2) (w 0x1c00080090336 0x33402a80071102 0x1e1a388be8003 0x68413c8447117d)) (q (w 0x2e2a680090002 0x2a006c3450a95 0x21c167400b8012 0xd140d0854d04f2) (w 0x66c005400f8336 0x3c0038009001e 0x21d2003c0010012 0x379c000800701be))) (q (q (w 0xe4000c0090002 0xc01b80fe800f 0x1c440803c8007 0x4c187400980aa) (w 0x1584166827b0696 0x32c005c01d000a 0x1f22007c0090002 0x97c06282450222)) (q (w 0x2fc002800f0436 0x1c40580010012 0x3e0028009013a 0x342008c0cb0011) (w 0x131c0a38885001a 0x2a006c80b002e 0x340088001002e 0x14004800f000e))))) (q (q (w 0x2e000800f02fa 0x1f2443181eb033d 0x1c12f8011002e 0xc0058009000a) (w 0x2444c8001001e 0x82a001c0010272 0x1540008003025a 0x35101f2)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  intro h14 h28 h30 h44 h52 h58 h63 h64 h66 h81 h92 h111 h117 h120 h122 h123 h125 h128 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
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
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u81 Z958 81),(R u37 Z1906 37),Z2810⟩,⟨⟨(R u71 Z367 71),Z4085,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1183,(R Z2166 u122 122),Z3317⟩,⟨⟨Z581,Z4160,Z581,Z581⟩,Z1447,Z2356,Z3641⟩,⟨Z791,(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z2592 u122 122),Z3946⟩⟩,⟨⟨⟨Z157,Z4031,Z157,Z157⟩,(R Z1020 u92 92),Z1958,(R u57 Z2919 57)⟩,⟨⟨Z454,Z4111,Z454,Z454⟩,Z1203,(R (R Z2222 u111 111) u123 123),Z3373⟩,⟨(R (R Z647 u69 69) u73 73),(R u30 Z1509 30),Z2376,Z3701⟩,⟨(R u81 (R u65 Z840 65) 81),Z1749,Z2675,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z247,Z4048,Z247,Z247⟩,(R u30 Z1094 30),Z2033,(R u57 Z3003 57)⟩,⟨⟨Z496,Z4128,Z496,Z496⟩,(R u57 Z1248 57),Z2265,Z3446⟩,⟨(R Z704 u94 94),Z1565,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3820⟩,⟨Z882,(R (R Z1817 u67 67) u97 97),(R u37 Z2706 37),Z3980⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4065,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),(R u121 Z2102 121),Z3158⟩,⟨⟨(R (R Z541 u67 67) u73 73),Z4144,(R (R Z541 u67 67) u73 73),(R (R Z541 u67 67) u73 73)⟩,(R (R Z1339 u94 94) u122 122),(R Z2299 u173 173),Z3525⟩,⟨(R Z754 u111 111),Z1595,(R u121 (R u81 Z2529 81) 121),Z3917⟩,⟨Z908,Z1868,Z2767,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u37 Z1911 37),Z2850⟩,⟨⟨Z386,(R Z4095 u120 120),Z386,Z386⟩,Z1189,Z2170,Z3321⟩,⟨⟨(R Z596 u92 92),(R (R Z4164 u63 63) u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1473 u157 157),Z2362,Z3651⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),Z2613,Z3951⟩⟩,⟨⟨⟨Z161,Z4035,Z161,Z161⟩,Z1032,(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨⟨(R Z461 u14 14),Z4115,(R Z461 u14 14),(R Z461 u14 14)⟩,Z1210,Z2253,Z3386⟩,⟨Z682,(R u30 Z1518 30),Z2381,Z3752⟩,⟨(R u81 (R u65 Z849 65) 81),(R (R Z1760 u66 66) u97 97),Z2682,(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4053,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1112,Z2055,Z3052⟩,⟨⟨Z503,Z4132,Z503,Z503⟩,(R u121 Z1268 121),Z2269,Z3471⟩,⟨(R u7 Z713 7),Z1581,(R (R Z2482 u111 111) u128 128),Z3825⟩,⟨(R Z886 u17 17),Z1825,(R u37 Z2716 37),Z3984⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4070,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),Z2124,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,Z1358,(R (R Z2325 u111 111) u125 125),Z3601⟩,⟨Z768,Z1604,Z2560,Z3925⟩,⟨Z924,(R u37 Z1875 37),Z2771,Z4001⟩⟩⟩,⟨⟨⟨⟨(R Z61 u130 130),Z4023,(R Z61 u130 130),(R Z61 u130 130)⟩,(R (R (R Z992 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2869⟩,⟨⟨(R u1 Z398 1),Z4103,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1195,(R (R Z2191 u44 44) u171 171),Z3325⟩,⟨Z618,(R (R Z1496 u94 94) u125 125),Z2368,Z3666⟩,⟨Z801,Z1726,(R (R Z2619 u52 52) u179 179),Z3955⟩⟩,⟨⟨⟨Z184,Z4040,Z184,Z184⟩,Z1051,Z2011,(R u57 Z2927 57)⟩,⟨⟨Z479,Z4120,Z479,Z479⟩,Z1222,Z2257,Z3415⟩,⟨Z691,(R u30 (R Z1526 u14 14) 30),(R Z2406 u63 63),Z3757⟩,⟨(R u81 Z859 81),Z1765,Z2689,(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4057,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1123 u94 94),(R u57 Z2070 57),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z512,(R Z4136 u120 120),Z512,Z512⟩,(R u121 (R u81 Z1279 81) 121),Z2274,Z3491⟩,⟨(R u7 Z723 7),Z1585,(R Z2487 u128 128),Z3895⟩,⟨(R u81 Z892 81),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2754,Z3989⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4074,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1163 71),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z557,(R Z4152 u63 63),Z557,Z557⟩,(R (R Z1365 u28 28) u155 155),Z2335,Z3606⟩,⟨Z778,Z1614,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3937 u63 63)⟩,⟨(R Z940 u17 17),(R u37 Z1883 37),Z2797,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4027,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z997,(R u101 Z1939 101),(R (R Z2882 u52 52) u184 184)⟩,⟨⟨Z440,Z4107,Z440,Z440⟩,Z1199,(R (R Z2217 u111 111) u123 123),Z3352⟩,⟨Z628,(R u30 Z1502 30),Z2372,Z3690⟩,⟨Z806,Z1732,(R Z2641 u123 123),(R Z3959 u63 63)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4044,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R u30 Z1081 30),Z2028,(R u121 Z2944 121)⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4124 u120 120),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1235,Z2261,Z3427⟩,⟨Z700,Z1556,Z2437,Z3813⟩,⟨Z877,Z1791,(R Z2696 u120 120),(R (R Z3976 u14 14) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4061 u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1128 u94 94),(R u57 Z2083 57),(R u57 Z3111 57)⟩,⟨⟨Z526,Z4140,Z526,Z526⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2281 37),Z3505⟩,⟨(R u71 Z739 71),Z1590,(R u57 Z2499 57),Z3903⟩,⟨(R u81 Z899 81),Z1857,Z2760,Z3993⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4078 u63 63),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1172 71),Z2145,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4156,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1390 u92 92) u123 123),Z2346,Z3613⟩,⟨Z785,(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z2588 u122 122),Z3942⟩,⟨Z948,(R u101 Z1891 101),(R (R Z2802 u117 117) u120 120),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z4015,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z961,(R u37 Z1907 37),Z2813⟩,⟨⟨(R u71 Z368 71),Z4087,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1184,(R Z2167 u122 122),Z3318⟩,⟨⟨(R Z593 u92 92),(R Z4161 u63 63),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 Z1448 30),Z2358,Z3644⟩,⟨Z794,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3948⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,(R Z1021 u92 92),(R u37 (R u7 Z1962 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z455,Z4112,Z455,Z455⟩,Z1205,Z2250,Z3382⟩,⟨(R (R Z651 u69 69) u73 73),(R u30 Z1511 30),Z2377,Z3743⟩,⟨(R u81 (R u65 Z843 65) 81),Z1750,Z2676,(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z4049 u63 63),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1105,Z2034,(R u57 Z3013 57)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,(R u57 Z1251 57),Z2266,Z3449⟩,⟨Z705,(R Z1577 u63 63),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3821⟩,⟨Z883,Z1818,(R u37 Z2708 37),Z3981⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4067,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u7 Z1141 7),(R (R Z2112 u73 73) u97 97),(R u30 Z3167 30)⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4145,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u101 Z2307 101),Z3545⟩,⟨Z758,Z1597,Z2541,Z3918⟩,⟨(R Z916 u66 66),Z1869,Z2768,(R Z3998 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,Z973,(R u37 Z1913 37),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u1 Z389 1),Z4097,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1191,Z2181,Z3322⟩,⟨⟨(R Z597 u92 92),Z4165,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1487,Z2365,Z3661⟩,⟨Z798,Z1712,(R (R Z2615 u52 52) u179 179),Z3952⟩⟩,⟨⟨⟨Z162,Z4036,Z162,Z162⟩,(R (R Z1044 u5 5) u17 17),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨⟨(R Z462 u14 14),Z4116,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1213,Z2254,Z3388⟩,⟨Z683,(R u30 (R Z1521 u14 14) 30),Z2383,Z3753⟩,⟨(R u81 (R u65 Z851 65) 81),(R (R Z1761 u66 66) u97 97),Z2683,(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4054,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1114,(R Z2060 u120 120),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z505,Z4133,Z505,Z505⟩,(R u121 (R u81 Z1270 81) 121),Z2270,Z3475⟩,⟨(R u7 Z714 7),Z1582,(R (R Z2484 u111 111) u128 128),Z3854⟩,⟨(R Z887 u17 17),Z1831,(R u37 Z2719 37),Z3985⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4071,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),Z2126,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z547,(R Z4149 u120 120),Z547,Z547⟩,(R (R Z1362 u28 28) u155 155),Z2329,Z3602⟩,⟨Z775,Z1606,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3927⟩,⟨Z926,(R u37 Z1876 37),Z2776,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4024,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z994 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2875⟩,⟨⟨(R u1 Z401 1),Z4104,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1196,(R (R Z2193 u44 44) u171 171),Z3327⟩,⟨(R (R Z620 u5 5) u14 14),(R (R Z1497 u94 94) u125 125),Z2369,Z3668⟩,⟨Z802,Z1727,Z2626,(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z185,Z4041,Z185,Z185⟩,(R u81 Z1054 81),Z2022,(R u57 Z2928 57)⟩,⟨⟨Z482,Z4121,Z482,Z482⟩,Z1225,Z2258,Z3417⟩,⟨Z693,Z1553,(R Z2407 u63 63),Z3769⟩,⟨Z864,Z1773,Z2693,(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u7 Z311 7),Z4058,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1124 u94 94),(R u57 Z2074 57),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z515,Z4137,Z515,Z515⟩,Z1288,Z2275,Z3495⟩,⟨(R u7 Z725 7),Z1586,Z2488,(R Z3897 u14 14)⟩,⟨(R u81 Z894 81),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2755,Z3990⟩⟩,⟨⟨⟨(R Z360 u136 136),(R Z4075 u120 120),(R Z360 u136 136),(R Z360 u136 136)⟩,(R u71 Z1165 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4153,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R (R Z1366 u28 28) u155 155),Z2340,Z3608⟩,⟨(R Z779 u14 14),(R u30 Z1620 30),Z2573,(R Z3939 u14 14)⟩,⟨(R Z943 u17 17),(R u37 Z1885 37),Z2798,Z4007⟩⟩⟩,⟨⟨⟨⟨Z141,Z4028,Z141,Z141⟩,(R Z1017 u92 92),(R u101 Z1940 101),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z443,Z4108,Z443,Z443⟩,Z1200,(R (R Z2219 u111 111) u123 123),Z3353⟩,⟨Z629,(R u30 Z1504 30),Z2373,Z3691⟩,⟨Z807,Z1734,(R Z2642 u123 123),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4045,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u30 Z1087 30),Z2029,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R (R Z490 u66 66) u73 73),(R Z4125 u120 120),(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R u57 Z1239 57),Z2262,Z3430⟩,⟨(R Z701 u94 94),Z1558,Z2439,Z3816⟩,⟨Z878,Z1799,(R Z2698 u120 120),(R Z3977 u14 14)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4062,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1129,Z2086,(R u57 Z3112 57)⟩,⟨⟨Z529,Z4141,Z529,Z529⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),(R u37 Z2284 37),Z3506⟩,⟨(R u71 Z742 71),Z1591,(R Z2511 u17 17),Z3905⟩,⟨Z901,Z1865,Z2764,Z3994⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4079,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),Z2152,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z573,(R Z4157 u63 63),Z573,Z573⟩,(R (R Z1391 u92 92) u123 123),(R Z2351 u14 14),Z3632⟩,⟨Z787,(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z2589 u122 122),Z3943⟩,⟨Z950,(R u101 Z1895 101),(R (R Z2803 u117 117) u120 120),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z37 1),(R Z4016 u63 63),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z968 u67 67),(R u37 Z1908 37),(R Z2830 u63 63)⟩,⟨⟨(R u71 Z369 71),Z4089,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1186,(R Z2168 u122 122),Z3319⟩,⟨⟨Z594,(R Z4162 u120 120),Z594,Z594⟩,(R u30 Z1449 30),Z2359,Z3645⟩,⟨Z795,(R u37 (R u1 Z1672 1) 37),Z2594,Z3949⟩⟩,⟨⟨⟨Z159,(R Z4033 u63 63),Z159,Z159⟩,(R Z1022 u92 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z456,(R Z4113 u63 63),Z456,Z456⟩,Z1206,Z2251,Z3384⟩,⟨Z679,(R u30 Z1513 30),Z2378,Z3745⟩,⟨(R u81 (R u65 Z845 65) 81),Z1752,Z2677,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,Z1106,Z2048,(R u57 Z3014 57)⟩,⟨⟨Z499,(R Z4130 u63 63),Z499,Z499⟩,(R u57 Z1254 57),Z2267,Z3469⟩,⟨(R u7 Z707 7),(R Z1578 u63 63),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3823⟩,⟨Z884,Z1819,(R u37 Z2712 37),Z3982⟩⟩,⟨⟨⟨Z334,Z4068,Z334,Z334⟩,(R u7 Z1145 7),Z2117,(R u30 Z3168 30)⟩,⟨⟨(R Z544 u67 67),(R Z4146 u63 63),(R Z544 u67 67),(R Z544 u67 67)⟩,Z1341,(R u101 Z2311 101),Z3550⟩,⟨Z764,Z1598,Z2547,Z3921⟩,⟨Z917,Z1870,Z2769,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,Z976,(R u101 Z1932 101),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u1 Z395 1),Z4099,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1193,Z2188,Z3323⟩,⟨⟨(R Z598 u92 92),(R Z4166 u63 63),(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1494 u94 94),Z2366,Z3663⟩,⟨Z799,Z1723,(R (R Z2616 u52 52) u179 179),Z3953⟩⟩,⟨⟨⟨Z163,Z4038,Z163,Z163⟩,(R (R Z1046 u5 5) u17 17),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨⟨(R Z465 u14 14),Z4117,(R Z465 u14 14),(R Z465 u14 14)⟩,Z1219,Z2255,Z3390⟩,⟨Z685,(R u30 (R Z1524 u14 14) 30),Z2386,Z3754⟩,⟨(R u81 (R u65 Z854 65) 81),(R (R Z1762 u66 66) u97 97),Z2687,(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4055,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1115,Z2064,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z506,Z4134,Z506,Z506⟩,(R u121 Z1274 121),Z2271,Z3488⟩,⟨(R u7 Z716 7),Z1583,(R (R Z2485 u111 111) u128 128),Z3866⟩,⟨(R Z889 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2722 u181 181),Z3987⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4072,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1158 71),Z2135,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,(R (R Z1363 u28 28) u155 155),Z2330,Z3603⟩,⟨Z776,(R u30 Z1608 30),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z3931 u120 120)⟩,⟨Z935,(R u37 Z1879 37),Z2778,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4025,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z995 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z402 1),Z4105,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1197,(R (R Z2194 u44 44) u171 171),Z3328⟩,⟨(R (R Z621 u5 5) u14 14),(R (R Z1498 u94 94) u125 125),Z2370,Z3670⟩,⟨Z803,Z1728,Z2627,Z3957⟩⟩,⟨⟨⟨Z186,Z4042,Z186,Z186⟩,(R (R Z1073 u69 69) u117 117),Z2023,(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z485,Z4122,Z485,Z485⟩,(R Z1231 u120 120),Z2259,Z3424⟩,⟨Z696,Z1554,(R Z2408 u63 63),Z3810⟩,⟨Z875,Z1787,(R Z2694 u120 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4059,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1126 u94 94),(R u57 Z2076 57),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,(R u30 Z1294 30),Z2276,Z3500⟩,⟨(R u71 Z733 71),Z1588,(R u57 Z2490 57),Z3899⟩,⟨(R u81 Z895 81),Z1845,Z2757,Z3991⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4076,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1169 71),(R (R Z2142 u58 58) u170 170),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4154 u120 120),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1384,Z2341,Z3610⟩,⟨(R Z780 u14 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2579,Z3940⟩,⟨(R u81 Z945 81),(R u37 (R Z1888 u5 5) 37),Z2799,Z4008⟩⟩⟩,⟨⟨⟨⟨Z155,Z4029,Z155,Z155⟩,(R Z1018 u92 92),(R u101 Z1941 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z444,Z4109,Z444,Z444⟩,Z1201,(R Z2220 u123 123),Z3357⟩,⟨Z635,(R u30 Z1505 30),Z2374,Z3692⟩,⟨Z808,Z1735,(R Z2644 u123 123),(R Z3961 u14 14)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4046 u120 120),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u30 Z1091 30),Z2030,(R u57 Z3001 57)⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,(R u57 Z1242 57),Z2263,Z3443⟩,⟨(R Z702 u94 94),Z1559,Z2444,Z3817⟩,⟨Z879,(R (R Z1813 u67 67) u97 97),(R Z2699 u120 120),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4063,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),(R u121 Z2093 121),(R u57 Z3123 57)⟩,⟨⟨Z538,Z4142,Z538,Z538⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R u37 Z2287 37),Z3521⟩,⟨(R u71 Z745 71),Z1592,(R u121 Z2516 121),Z3907⟩,⟨Z903,Z1866,Z2765,(R Z3995 u120 120)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4081,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1177,Z2156,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z574,(R Z4158 u120 120),Z574,Z574⟩,(R (R Z1392 u92 92) u123 123),(R Z2353 u14 14),Z3633⟩,⟨Z788,(R (R Z1656 u94 94) u128 128),Z2590,Z3944⟩,⟨Z952,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z4017,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u37 Z1910 37),(R Z2832 u63 63)⟩,⟨⟨(R u71 Z370 71),Z4091,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1187,(R Z2169 u122 122),Z3320⟩,⟨⟨(R Z595 u92 92),(R Z4163 u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u30 Z1451 30),Z2361,Z3647⟩,⟨Z796,(R u37 (R u1 Z1677 1) 37),Z2607,Z3950⟩⟩,⟨⟨⟨Z160,Z4034,Z160,Z160⟩,Z1023,(R u37 (R u7 Z1973 7) 37),(R u57 Z2922 57)⟩,⟨⟨Z460,Z4114,Z460,Z460⟩,Z1209,Z2252,Z3385⟩,⟨Z680,(R u30 Z1515 30),Z2380,Z3746⟩,⟨(R u81 (R u65 Z847 65) 81),Z1755,Z2681,(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z293,Z4051,Z293,Z293⟩,Z1109,Z2052,(R u57 Z3015 57)⟩,⟨⟨Z500,(R Z4131 u63 63),Z500,Z500⟩,(R u121 Z1265 121),Z2268,Z3470⟩,⟨(R u7 Z710 7),Z1580,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3824⟩,⟨(R Z885 u17 17),Z1822,(R u37 Z2714 37),Z3983⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4069,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),Z2122,(R u30 Z3178 30)⟩,⟨⟨(R (R Z545 u67 67) u73 73),Z4147,(R (R Z545 u67 67) u73 73),(R (R Z545 u67 67) u73 73)⟩,Z1352,(R u101 Z2320 101),Z3598⟩,⟨Z765,Z1600,Z2551,Z3923⟩,⟨Z922,(R u37 Z1873 37),Z2770,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4022,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u101 Z1933 101),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u1 Z396 1),(R Z4101 u63 63),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1194,Z2189,Z3324⟩,⟨⟨Z599,(R Z4167 u63 63),Z599,Z599⟩,(R (R Z1495 u94 94) u125 125),Z2367,Z3665⟩,⟨Z800,Z1724,(R (R Z2618 u52 52) u179 179),Z3954⟩⟩,⟨⟨⟨Z164,Z4039,Z164,Z164⟩,(R u81 Z1050 81),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57)⟩,⟨⟨Z478,Z4118,Z478,Z478⟩,Z1220,Z2256,Z3412⟩,⟨Z689,(R u30 (R Z1525 u14 14) 30),Z2389,Z3756⟩,⟨(R u81 (R u65 Z856 65) 81),(R (R Z1763 u66 66) u97 97),Z2688,(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4056,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1118,(R u57 Z2067 57),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z509,Z4135,Z509,Z509⟩,(R u121 (R u81 Z1276 81) 121),Z2273,Z3489⟩,⟨(R u7 Z722 7),Z1584,(R (R Z2486 u111 111) u128 128),Z3868⟩,⟨(R u81 Z891 81),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2753,Z3988⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4073,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1161 71),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z551,Z4151,Z551,Z551⟩,(R (R Z1364 u28 28) u155 155),Z2332,Z3604⟩,⟨Z777,(R u30 Z1609 30),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3935⟩,⟨(R Z938 u17 17),(R u37 Z1880 37),Z2796,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4026,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z996 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z410 u137 137),Z4106,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1198,(R (R Z2195 u44 44) u171 171),Z3351⟩,⟨(R (R Z623 u5 5) u14 14),(R u30 Z1501 30),Z2371,Z3689⟩,⟨Z804,Z1729,Z2639,Z3958⟩⟩,⟨⟨⟨Z187,Z4043,Z187,Z187⟩,Z1076,Z2025,(R u121 Z2942 121)⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4123,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,(R Z1233 u120 120),Z2260,Z3425⟩,⟨(R Z699 u94 94),Z1555,Z2435,Z3811⟩,⟨Z876,Z1788,(R Z2695 u120 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4060,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1127 u94 94),(R u57 Z2080 57),(R u57 Z3110 57)⟩,⟨⟨Z525,(R Z4139 u63 63),Z525,Z525⟩,(R u30 Z1305 30),(R u37 Z2278 37),Z3501⟩,⟨(R u71 Z736 71),Z1589,(R u57 Z2493 57),Z3901⟩,⟨(R u81 Z897 81),Z1848,Z2758,Z3992⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4077,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1171 71),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4155,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1389 u92 92) u123 123),Z2343,Z3611⟩,⟨(R Z782 u14 14),(R (R Z1653 u92 92) u94 94),Z2580,Z3941⟩,⟨(R u81 Z947 81),(R u101 Z1889 101),(R (R Z2800 u117 117) u120 120),Z4009⟩⟩⟩,⟨⟨⟨⟨Z156,(R Z4030 u120 120),Z156,Z156⟩,Z1019,Z1957,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z450,(R Z4110 u120 120),Z450,Z450⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3359⟩,⟨(R (R Z646 u69 69) u73 73),(R u30 Z1507 30),Z2375,Z3696⟩,⟨Z810,Z1737,(R Z2646 u123 123),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4047,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R u30 Z1093 30),Z2031,(R u57 Z3002 57)⟩,⟨⟨Z494,Z4127,Z494,Z494⟩,(R u57 Z1245 57),Z2264,Z3445⟩,⟨(R Z703 u94 94),Z1564,Z2450,Z3818⟩,⟨Z880,(R (R Z1814 u67 67) u97 97),(R u37 Z2703 37),(R (R Z3979 u14 14) u63 63)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4064 u63 63),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),(R u121 Z2096 121),(R u57 Z3124 57)⟩,⟨⟨(R (R Z540 u67 67) u73 73),(R Z4143 u120 120),(R (R Z540 u67 67) u73 73),(R (R Z540 u67 67) u73 73)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2290 37),Z3524⟩,⟨(R u71 Z748 71),Z1594,(R u121 (R u81 Z2523 81) 121),Z3909⟩,⟨Z905,Z1867,Z2766,Z3996⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4082,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1182,(R Z2164 u122 122),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z576,Z4159,Z576,Z576⟩,(R Z1393 u123 123),(R Z2354 u14 14),Z3635⟩,⟨Z790,(R (R Z1657 u92 92) u128 128),(R Z2591 u122 122),Z3945⟩,⟨(R u81 Z956 81),Z1905,Z2807,(R Z4013 u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
