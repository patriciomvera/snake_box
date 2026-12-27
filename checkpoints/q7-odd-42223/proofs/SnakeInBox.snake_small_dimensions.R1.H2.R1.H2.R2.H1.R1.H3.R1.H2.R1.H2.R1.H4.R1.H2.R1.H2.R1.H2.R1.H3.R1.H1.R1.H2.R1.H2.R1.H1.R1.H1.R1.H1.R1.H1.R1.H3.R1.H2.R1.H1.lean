import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3342703) (lf 141839281831940) (lf 141839281831940)) (lf 26940786663461) (lf 14027432133) (lf 69826572574827)) (node (node (lf 82814444134824463330082835) (lf 2064508) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 1540278906820018198) (lf 16846119099)) (node (lf 7969714099905612644488) (lf 105015642742935) (lf 9298154428528259072156) (lf 3457297)) (node (lf 35736342700049) (lf 105015911309487) (lf 13208364209366475784230) (lf 3547567))) (node (node (node (lf 1677860873) (lf 3219847) (lf 1677860873) (lf 1677860873)) (lf 828759099802173576) (lf 7584096337) (lf 140203773452463)) (node (lf 10268876947) (lf 35737416572945) (lf 1794139) (lf 140204578824383)) (node (lf 120409073868947) (lf 106115288604825) (lf 123710025162911) (lf 3277083)) (node (lf 7084274890716363292816) (lf 12953575609) (lf 1925227) (lf 3277139))) (node (node (node (lf 112160656195725) (lf 1245208) (lf 112160656195725) (lf 112160656195725)) (lf 1053944578930204834) (lf 5839151123) (lf 9445818464107209818288)) (node (lf 47832447049751) (lf 132503030800529) (lf 1810525) (lf 141303419248833)) (node (lf 10805813403) (lf 2072763) (lf 123710025179297) (lf 3424553)) (node (lf 55528088969251) (lf 46734412128261) (lf 62129722712109) (lf 3244383))) (node (node (node (lf 82209907429036952849055752) (lf 117660629778496) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1433647) (lf 1531274456545656852) (lf 8389615723)) (node (lf 1253401) (lf 12282388627) (lf 105180088500219139439820828) (lf 3424517)) (node (lf 12819095707) (lf 69823350956087) (lf 13134568226422340206660) (lf 3408183)) (node (lf 10846928735012546469922) (lf 1477237857080344584) (lf 132507057873069) (lf 3506533)))) (node (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (lf 57727112241161) (lf 15906480325) (lf 69826572574767)) (node (lf 14161207443) (lf 8781505959783715651750) (lf 999917878962176150) (lf 208915598884972)) (node (lf 7969822190145161560200) (lf 828762948696850582) (lf 69825498701911) (lf 3211543)) (node (lf 87046200935750735069642768) (lf 140200551833775) (lf 15503769766) (lf 3408201))) (node (node (node (lf 10201727113) (lf 3441021) (lf 10201727113) (lf 10201727113)) (lf 32438613270563) (lf 12396716473473078755344) (lf 62129856946257)) (node (lf 10537345173) (lf 91882494582086001678942224) (lf 6376087579) (lf 1153061709118554302)) (node (lf 981886983952621714) (lf 11585104751532957909018) (lf 1008928926708973726) (lf 3440925)) (node (lf 1335331) (lf 141300197744817) (lf 7449960491) (lf 3473749))) (node (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 14295916691) (lf 1007699)) (node (lf 100615582834835) (lf 1466419) (lf 68725718605909) (lf 3162371)) (node (lf 4228128799) (lf 2072769) (lf 8302034753247350751392) (lf 3195179)) (node (lf 55528088969221) (lf 14228750533) (lf 68727060930661) (lf 3342687))) (node (node (node (lf 11879456905) (lf 138551351017536) (lf 11879456905) (lf 11879456905)) (lf 7449485359) (lf 119311307415701) (lf 8523833435)) (node (lf 1261025489527685140) (lf 1466517) (lf 139103053766869) (lf 3522821)) (node (lf 14966841503) (lf 34638576148511) (lf 13134568226422339960868) (lf 3522871)) (node (lf 127004935774371) (lf 181426532859980) (lf 132507057823949) (lf 3424615)))) (node (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 89464347790445215167578120) (lf 15906480269) (lf 13503521126143666995246)) (node (lf 46730922074131) (lf 35737416622121) (lf 123709622509781) (lf 1153060609606910172)) (node (lf 50031738724379) (lf 12416639145) (lf 69825364418591) (lf 3375385)) (node (lf 123708011454623) (lf 1581121) (lf 57731273498665) (lf 3539273))) (node (node (node (lf 24740152582149) (lf 3359103) (lf 24740152582149) (lf 24740152582149)) (lf 10994736881380318601250) (lf 132506252353681) (lf 13577312605488242360368)) (node (lf 954848893111279762) (lf 132503030849705) (lf 14832853203) (lf 141304359002353)) (node (lf 51129237069845) (lf 12819325099) (lf 12986944728738600452128) (lf 3178789)) (node (lf 6644097059) (lf 9445602264933327044768) (lf 16846266603) (lf 3408215))) (node (node (node (lf 1140957193) (lf 123156577386536) (lf 1140957193) (lf 1140957193)) (lf 59926672416781) (lf 981902380739747986) (lf 679987)) (node (lf 118209782161559) (lf 3959840803) (lf 53332555767837) (lf 3252619)) (node (lf 6375596059) (lf 1135012671697289372) (lf 9445746396616225063072) (lf 3375405)) (node (lf 1368103) (lf 179227241136199) (lf 68727060930605) (lf 3473761))) (node (node (node (lf 14027202705) (lf 139652339056726) (lf 14027202705) (lf 14027202705)) (lf 4228243495) (lf 972894631594852500) (lf 17114833147)) (node (lf 88520954929301) (lf 34638307581975) (lf 123709890928797) (lf 3244301)) (node (lf 35736342749209) (lf 69823216672815) (lf 1876164) (lf 3522875)) (node (lf 100617059360931) (lf 15705260236) (lf 139104127590605) (lf 3359083)))) (node (node (node (node (lf 22541666164741) (lf 3539315) (lf 22541666164741) (lf 22541666164741)) (lf 828759099802173576) (lf 7583965261) (lf 140203907735783)) (node (lf 46730922074117) (lf 62125695672361) (lf 123159866687700) (lf 1720444884832075838)) (node (lf 87421711769747) (lf 101717107875993) (lf 123710025195735) (lf 3490073)) (node (lf 106113677861009) (lf 175926223028256) (lf 7584161893) (lf 3342667))) (node (node (node (lf 42334217805837) (lf 3473791) (lf 42334217805837) (lf 42334217805837)) (lf 129205167022243) (lf 5839167571) (lf 132507192107185)) (node (lf 30238650343447) (lf 132503030833321) (lf 14967070875) (lf 141304358904001)) (node (lf 10478164982626875818004) (lf 1581243) (lf 123710025212121) (lf 3309863)) (node (lf 11476983971) (lf 6778691653) (lf 1126030764565946538) (lf 3539287))) (node (node (node (lf 5435957257) (lf 102266795671606) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786292748) (lf 1531274456545771588) (lf 1728691)) (node (lf 819742003801809042) (lf 1466531) (lf 68725718556749) (lf 3326211)) (node (lf 10805829783) (lf 35738356244511) (lf 7181492323) (lf 3522861)) (node (lf 56628003282983) (lf 4765294601) (lf 59930162339885) (lf 3375461))) (node (node (node (lf 1812111379) (lf 1867876) (lf 1812111379) (lf 1812111379)) (lf 12819243183) (lf 52232641470487) (lf 17114816747)) (node (lf 88520954929289) (lf 1396149973036613654) (lf 121510330736797) (lf 3260687)) (node (lf 53328528777241) (lf 106115691372703) (lf 13208364209916567371846) (lf 3440961)) (node (lf 1035923583082487970) (lf 5167947789) (lf 9298240007368015970476) (lf 3211631))))) (node (node (node (node (node (lf 1335443) (lf 3375473) (lf 1335443) (lf 1335443)) (lf 57727112241189) (lf 14832771277) (lf 62129856929839)) (node (node (lf 10134659219) (lf 2080894) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1540282755446259734) (lf 9372081034554964132026)) (node (lf 7969822190145161576596) (lf 7010591510958326464662) (lf 1826911) (lf 3490065)) (node (lf 53328528744465) (lf 140200551866551) (lf 15973802182) (lf 3227975))) (node (node (node (lf 2751602697) (lf 3375485) (lf 2751602697) (lf 2751602697)) (lf 101166882300040) (lf 6510223377) (lf 1080995317913796782)) (node (lf 117108257235091) (lf 62126769446953) (lf 6376104027) (lf 140204578693311)) (node (lf 837756402579759250) (lf 1531963) (lf 140202833862815) (lf 3326235)) (node (lf 8264866511433774596240) (lf 12953575601) (lf 7449976939) (lf 3375445))) (node (node (node (lf 112161730035853) (lf 138548666662936) (lf 112161730035853) (lf 112161730035853)) (lf 1417261) (lf 12470404365078758055954) (lf 1153054011731607728)) (node (lf 10256632915856673923090) (lf 132504104607889) (lf 53332555817045) (lf 1157564759124345024)) (node (lf 8117288054694580748428) (lf 12550774941) (lf 123710025113761) (lf 3457321)) (node (lf 55528357404707) (lf 55530505150469) (lf 68726792478821) (lf 3277151))) (node (node (node (lf 9731940489) (lf 123158187999296) (lf 9731940489) (lf 9731940489)) (lf 3288719403) (lf 119311307530437) (lf 8389615707)) (node (lf 18143619768341) (lf 12550824099) (lf 123709890978005) (lf 3449251)) (node (lf 14966579355) (lf 69823350956079) (lf 13134568226422340206628) (lf 3424567)) (node (lf 10847144907794660253730) (lf 1477237857751449608) (lf 139104127639781) (lf 3539301)))) (node (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (lf 57727649128457) (lf 13758931085) (lf 69826438324327)) (node (lf 7748434236364146507923) (lf 1450033) (lf 972895731106496662) (lf 208915598884956)) (node (lf 1269787) (lf 855785096552431766) (lf 53332690001951) (lf 3227927)) (node (lf 123705863954589) (lf 140200551833759) (lf 130857387475110) (lf 3424585))) (node (node (node (lf 11275468937) (lf 3473789) (lf 11275468937) (lf 11275468937)) (lf 58827831877675) (lf 132506252353741) (lf 13577312605488510992464)) (node (lf 117108525703317) (lf 97318524526761) (lf 6107586587) (lf 1153061709118423230)) (node (lf 1286173) (lf 11585104751532957843482) (lf 1144037465621479582) (lf 3522845)) (node (lf 2617548835) (lf 12953526433) (lf 7181459499) (lf 3490133))) (node (node (node (lf 1433759) (lf 1277980) (lf 1433759) (lf 1433759)) (lf 24741897609229) (lf 14698602707) (lf 1007667)) (node (lf 118207768879251) (lf 3959873587) (lf 51133398294557) (lf 3187075)) (node (lf 6375612447) (lf 1417373) (lf 9445746397716005191840) (lf 3244331)) (node (lf 55528357404677) (lf 15302492357) (lf 62129722662989) (lf 3375457))) (node (node (node (lf 14026940553) (lf 1736788) (lf 14026940553) (lf 14026940553)) (lf 3154468903) (lf 121510330671253) (lf 8523833403)) (node (lf 1261021641035644936) (lf 12349489300) (lf 121510733455517) (lf 3547567)) (node (lf 1318945) (lf 69823216705591) (lf 15839568068) (lf 3359035)) (node (lf 100617059377319) (lf 1794253) (lf 132507057823917) (lf 3457383)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 13503584177088541573166)) (node (lf 46731190509587) (lf 62126769446959) (lf 119311441764505) (lf 2089087)) (node (lf 50031738707987) (lf 12416639129) (lf 12913153249393756520478) (lf 3408153)) (node (lf 88521223381137) (lf 35738356162593) (lf 7584161895) (lf 3195211))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 24740957921293) (lf 24740957921293)) (lf 96218878664867) (lf 123159329734800) (lf 13577312604388730732592)) (node (lf 1237015) (lf 132504104607919) (lf 16846135515) (lf 141304359002337)) (node (lf 18143888187405) (lf 12819325083) (lf 1585320401457348640) (lf 3309861)) (node (lf 3422904355) (lf 1613893) (lf 15906726059) (lf 3424599))) (node (node (node (lf 5435957261) (lf 1376296) (lf 5435957261) (lf 5435957261)) (lf 59926403915789) (lf 1744981) (lf 1666398938913718322)) (node (lf 100615985488019) (lf 3959840787) (lf 68725987057741) (lf 3260675)) (node (lf 4228112407) (lf 1564735) (lf 6913040483) (lf 3391789)) (node (lf 30239321546787) (lf 1753287) (lf 62129722466349) (lf 3490145))) (node (node (node (lf 7674638256168252833928) (lf 125359358771296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7449468967) (lf 990909030104334484) (lf 16980599019)) (node (lf 84122774184073) (lf 1396149973036711974) (lf 139103322218701) (lf 3162383)) (node (lf 53330676293663) (lf 69823216672799) (lf 15839568068) (lf 3350935)) (node (lf 127005338427555) (lf 1679437) (lf 139104127590573) (lf 3457387)))) (node (node (node (node (lf 1677795333) (lf 3252619) (lf 1677795333) (lf 1677795333)) (lf 101166882300070) (lf 5436448785) (lf 132507192058031)) (node (lf 46731190509573) (lf 35737416605713) (lf 119311374647448) (lf 1720444884831944766)) (node (lf 120407194837147) (lf 12953526441) (lf 140202833862875) (lf 3522841)) (node (lf 123705863905425) (lf 1441187619047604256) (lf 62129454227497) (lf 3457357))) (node (node (node (lf 9887797112474236461060) (lf 3506559) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 837765199746654370) (lf 6107603027) (lf 132507057660081)) (node (lf 47830836387863) (lf 132503030833297) (lf 14698569883) (lf 141304358772929)) (node (lf 10478164982626875817996) (lf 12953542813) (lf 123710025212113) (lf 3326247)) (node (lf 12013854883) (lf 5704818693) (lf 1941613) (lf 3359067))) (node (node (node (lf 3288604689) (lf 123157516910646) (lf 3288604689) (lf 3288604689)) (lf 11068532857727317475340) (lf 1531274456545771540) (lf 16778936498)) (node (lf 963857191877664914) (lf 1466515) (lf 51132995575837) (lf 3350935)) (node (lf 12819112095) (lf 69823350956091) (lf 6913024035) (lf 3359023)) (node (lf 56628540153895) (lf 7047012361) (lf 68726792233005) (lf 3391845))) (node (node (node (lf 5570207763) (lf 1884262) (lf 5570207763) (lf 5570207763)) (lf 16040468655) (lf 52232641372183) (lf 17114816731)) (node (lf 119307280507017) (lf 11437260579116744491030) (lf 139103053717661) (lf 3293455)) (node (lf 35736342732817) (lf 140200686117047) (lf 13208364209916567371814) (lf 3473729)) (node (lf 1035927981531660455) (lf 7315628109) (lf 9298226494919463764140) (lf 3244399))))) (node (node (node (node (node (lf 1327250) (lf 3408241) (lf 1327250) (lf 1327250)) (lf 26940786663433) (lf 15906513101) (lf 69826572574823)) (node (lf 10403111059) (lf 16040452263) (lf 12617996332616565440534) (lf 2072701)) (node (lf 7969822186296669536392) (lf 855785096552530086) (lf 53332690034775) (lf 3522835)) (node (lf 53330676293657) (lf 140200551866543) (lf 15973802150) (lf 3342663))) (node (node (node (lf 2751668233) (lf 3391869) (lf 2751668233) (lf 2751668233)) (lf 1400875) (lf 7583965201) (lf 1144045712696983726)) (node (lf 10537312403) (lf 62125695639569) (lf 6241869907) (lf 140203773386943)) (node (lf 981871590655615122) (lf 11584834533905444192282) (lf 140202699612375) (lf 3375389)) (node (lf 8265006124671624773784) (lf 12953575585) (lf 7315742763) (lf 3391829))) (node (node (node (lf 148437157003280) (lf 94568469331996) (lf 148437157003280) (lf 148437157003280)) (lf 26941055131685) (lf 14430150867) (lf 1153054011597390000)) (node (lf 10256777031044749778962) (lf 8855234388183685070992) (lf 68725987057755) (lf 1157564759124213952)) (node (lf 2214846491) (lf 1581229) (lf 123709890961617) (lf 3506473)) (node (lf 24741763391493) (lf 55531042021381) (lf 59930565189677) (lf 3293535))) (node (node (node (lf 10805715085) (lf 131954281152576) (lf 10805715085) (lf 10805715085)) (lf 3288719399) (lf 121510330785989) (lf 8389615675)) (node (lf 10330320810210796666888) (lf 12550824083) (lf 139103322218715) (lf 3482023)) (node (lf 12819095703) (lf 69823350956063) (lf 13134550210374361710628) (lf 3473719)) (node (lf 10847144912193109418018) (lf 1477237857751433224) (lf 130307900350637) (lf 3359079)))) (node (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (lf 10920688686960707141640) (lf 15906611405) (lf 69826438324271)) (node (lf 1220629) (lf 26941189365801) (lf 999917878962077846) (lf 1711436586065690716)) (node (lf 32437673631771) (lf 855784546461073558) (lf 69825498701855) (lf 3277079)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 62129454243941) (lf 3457353))) (node (node (node (lf 11275534473) (lf 3506557) (lf 11275534473) (lf 11275534473)) (lf 58827831894059) (lf 123709085556881) (lf 13577312605488510992432)) (node (lf 14295441557) (lf 132503030849709) (lf 104576584825608357357961242) (lf 1153061708313116862)) (node (lf 18143888236565) (lf 11585104749883086422042) (lf 1843297) (lf 3178785)) (node (lf 2885984291) (lf 17248559289) (lf 109412288176133265261609002) (lf 3539285))) (node (node (node (lf 11678236816) (lf 94569274638376) (lf 11678236816) (lf 11678236816)) (lf 59926403964965) (lf 14430134419) (lf 811091)) (node (lf 100615985504407) (lf 3691405347) (lf 68725718605853) (lf 3195139)) (node (lf 2080595991) (lf 2072749) (lf 9445746397716005126304) (lf 3309867)) (node (lf 10773096719422698307588) (lf 1630279) (lf 62129722662957) (lf 3408225))) (node (node (node (lf 11879587985) (lf 1753174) (lf 11879587985) (lf 11879587985)) (lf 4228243499) (lf 990910679573217476) (lf 8255266875)) (node (lf 1261025489527685128) (lf 1499191) (lf 123709890928845) (lf 3178765)) (node (lf 18144022470681) (lf 69823216705583) (lf 1933541) (lf 3391803)) (node (lf 127005338443943) (lf 1925325) (lf 139104396091597) (lf 3506535)))) (node (node (node (node (lf 1122313) (lf 3424627) (lf 1122313) (lf 1122313)) (lf 10920940892388331929608) (lf 1712209) (lf 132507192090855)) (node (lf 15944596496389) (lf 35737416605737) (lf 123709622509721) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 106115288719529) (lf 12913288357932669026334) (lf 3424537)) (node (lf 123705863938201) (lf 1441187619047604256) (lf 62129454243881) (lf 3244363))) (node (node (node (lf 42333143965709) (lf 3408255) (lf 42333143965709) (lf 42333143965709)) (lf 129204227498147) (lf 131955422757008) (lf 141303419363565)) (node (lf 30238247673875) (lf 106114751766697) (lf 14967070931) (lf 141304359002305)) (node (lf 51129505521685) (lf 12550758555) (lf 1585320401457250336) (lf 3211559)) (node (lf 6644129827) (lf 5704884293) (lf 16040943787) (lf 3473751))) (node (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (lf 11068262641749675245580) (lf 46734814781461) (lf 2056403)) (node (lf 118209782145171) (lf 1499315) (lf 53332555702301) (lf 3285391)) (node (lf 6375596055) (lf 35738356244535) (lf 7181475939) (lf 3440941)) (node (lf 56627600613411) (lf 1884359) (lf 68726792429645) (lf 3514795))) (node (node (node (lf 1204243) (lf 1835104) (lf 1204243) (lf 1204243)) (lf 91277957943850287122169894) (lf 990910679573102740) (lf 16980599003)) (node (lf 101715094462613) (lf 1396149973036711958) (lf 123709890863261) (lf 3211535)) (node (lf 18143888220177) (lf 140200686117051) (lf 1892455) (lf 3375425)) (node (lf 127005875298467) (lf 6241787981) (lf 130307497500845) (lf 3506539)))) (node (node (node (node (lf 2751537157) (lf 3449251) (lf 2751537157) (lf 2751537157)) (lf 96768366002312) (lf 62128917192781) (lf 140203907735727)) (node (lf 10182728842672787832836) (lf 62126769446957) (lf 123159866687640) (lf 1720444884026638398)) (node (lf 120407060603027) (lf 12953526425) (lf 123710025195679) (lf 3195163)) (node (lf 123708011454617) (lf 1441187619047604256) (lf 7047258153) (lf 3490125))) (node (node (node (lf 9887797121270329483268) (lf 3539327) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 5704933395) (lf 1153054011731837136)) (node (lf 47832447000599) (lf 106114751733905) (lf 16846119067) (lf 141304224686305)) (node (lf 10478164980977407000588) (lf 1532077) (lf 123710025212065) (lf 3375401)) (node (lf 97867944738979) (lf 6778560517) (lf 62129722712165) (lf 3277149))) (node (node (node (lf 5436088337) (lf 1490998) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786243596) (lf 1531270608053633044) (lf 2056315)) (node (lf 963870386419859607) (lf 12550856883) (lf 68725718556701) (lf 3391749)) (node (lf 14966595743) (lf 35738356211759) (lf 1876069) (lf 3178801)) (node (lf 56628540137507) (lf 5436383241) (lf 132507057873125) (lf 3424613))) (node (node (node (lf 1812127763) (lf 1966192) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 1540282755446358086) (lf 17114816699)) (node (lf 88520954912905) (lf 105015777091735) (lf 8265136760400524181660) (lf 3326223)) (node (lf 53328528777233) (lf 140200686117039) (lf 13208337187768711561254) (lf 3506497)) (node (lf 1035927981531652258) (lf 7315496973) (lf 1957999) (lf 3285391))))) (node (node (node (node (node (lf 872488965) (lf 3441009) (lf 872488965) (lf 872488965)) (lf 57727649128487) (lf 14832738501) (lf 62129856897071)) (node (lf 12013723795) (lf 16040583343) (lf 999917878962176198) (lf 1711436586065690716)) (node (lf 7969822190145161576584) (lf 855785096552530070) (lf 69825498701915) (lf 3195157)) (node (lf 53330676293649) (lf 140200551866527) (lf 130857387475110) (lf 3375433))) (node (node (node (lf 92919001391241) (lf 3416479) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 62128917192721) (lf 1974385)) (node (lf 14295408787) (lf 62126769446929) (lf 6241869851) (lf 1153061709118554334)) (node (lf 981886983952629915) (lf 11585104751532957909034) (lf 140202699579551) (lf 3391773)) (node (lf 8265006124671490523280) (lf 17248559295) (lf 7449960547) (lf 3424597))) (node (node (node (lf 1302673) (lf 100066027552796) (lf 1302673) (lf 1302673)) (lf 26941055131661) (lf 14698586323) (lf 1007715)) (node (lf 10256777044239291965458) (lf 8855301943827497320592) (lf 53332555816989) (lf 1157563658807279808)) (node (lf 2214846487) (lf 1581213) (lf 9445746397716005191888) (lf 3522857)) (node (lf 55528357437477) (lf 125908377247941) (lf 68726792478765) (lf 3318163))) (node (node (node (lf 10805715081) (lf 1572928) (lf 10805715081) (lf 10805715081)) (lf 4228259887) (lf 117112149942421) (lf 8523833451)) (node (lf 10330320810210796666888) (lf 1515699) (lf 123709890977949) (lf 3514795)) (node (lf 14966579351) (lf 34638576148527) (lf 13134568224772871192612) (lf 3506487)) (node (lf 100616656707747) (lf 876635) (lf 139104396091621) (lf 3408231)))) (node (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 10920940892388331929636) (lf 14832738445) (lf 69826438291503)) (node (lf 15944596496403) (lf 35737416622125) (lf 999917328870719638) (lf 208915598770268)) (node (lf 32437539397651) (lf 12953526455) (lf 69825364451415) (lf 3326231)) (node (lf 123705863954585) (lf 9371810785588751483038) (lf 7047274597) (lf 3490121))) (node (node (node (lf 1155085) (lf 3539325) (lf 1155085) (lf 1155085)) (lf 10994736874783114616866) (lf 132505178579089) (lf 111225344864161882050265136)) (node (lf 14295474325) (lf 106114751783081) (lf 14967087323) (lf 1148555359906676926)) (node (lf 15944730714125) (lf 94905178124557991190806554) (lf 1585320401457348688) (lf 3359011)) (node (lf 2886000675) (lf 17248559265) (lf 16040960235) (lf 3359063))) (node (node (node (lf 1187857) (lf 102265856147496) (lf 1187857) (lf 1187857)) (lf 59926672416805) (lf 14698569875) (lf 811059)) (node (lf 118208171548823) (lf 3691405331) (lf 68725987057749) (lf 3227907)) (node (lf 4228112411) (lf 2072733) (lf 9445746397715736690848) (lf 3326251)) (node (lf 10773348923200854310916) (lf 6912925767) (lf 68727060930637) (lf 3440993))) (node (node (node (lf 14027071633) (lf 138552827412566) (lf 14027071633) (lf 14027071633)) (lf 7449468971) (lf 990910679573217428) (lf 8255135803)) (node (lf 1261025489527668744) (lf 34638307680295) (lf 139103322218709) (lf 3195149)) (node (lf 35736342749213) (lf 69823216705567) (lf 15839568068) (lf 3440955)) (node (lf 127005875314855) (lf 1925339) (lf 132507057627309) (lf 3539303)))) (node (node (node (node (lf 1140924421) (lf 3506547) (lf 1140924421) (lf 1140924421)) (lf 10920940892388331913224) (lf 6510223437) (lf 140203907735787)) (node (lf 46731190542357) (lf 26941055115281) (lf 123709622493337) (lf 1720444884832075870)) (node (lf 10404369013426501148690) (lf 106115288719513) (lf 12913288357382577635358) (lf 3473689)) (node (lf 123705863938193) (lf 175926223028272) (lf 7047274537) (lf 3260747))) (node (node (node (lf 24740957888517) (lf 3441023) (lf 24740957888517) (lf 24740957888517)) (lf 129204361715875) (lf 1728595) (lf 132507192107217)) (node (lf 47830433718291) (lf 97318390276241) (lf 16846151899) (lf 141304358904033)) (node (lf 51129237020685) (lf 9224227823600260169882) (lf 1585320401323032608) (lf 3227943)) (node (lf 87650737709102135901454371) (lf 6778626117) (lf 16846250155) (lf 3490135))) (node (node (node (lf 3288473609) (lf 1409068) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786292772) (lf 51132995510293) (lf 2056371)) (node (lf 118209782210711) (lf 1532083) (lf 68725987057693) (lf 3293443)) (node (lf 6375858207) (lf 35738356244527) (lf 6778806307) (lf 3457325)) (node (lf 30239724216359) (lf 5436399685) (lf 68726792429613) (lf 3539297))) (node (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 11879702695) (lf 1761367) (lf 16980598971)) (node (lf 119307280507029) (lf 1396146124410372118) (lf 139103053717709) (lf 3244303)) (node (lf 35736342732825) (lf 106115691372719) (lf 61029808136231) (lf 3408193)) (node (lf 819750800968704162) (lf 6241755205) (lf 8855504637150434525356) (lf 3539307)))) (node (node (node (node (lf 22541666230281) (lf 3187075) (lf 22541666230281) (lf 22541666230281)) (lf 101166412513416) (lf 53331750395921) (lf 140203773485287)) (node (lf 86321931657363) (lf 62125695672337) (lf 123159866671256) (lf 140204578824415)) (node (lf 120407194820755) (lf 12416524441) (lf 140202833862871) (lf 3244315)) (node (lf 123708011454609) (lf 175926222913568) (lf 7584161833) (lf 3178833))) (node (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (lf 1053944579064430763) (lf 6107619411) (lf 1153054011731837104)) (node (lf 47832446984211) (lf 132504104607913) (lf 9224371956933029675162) (lf 141304224686273)) (node (lf 10478164982626875768844) (lf 1532061) (lf 123710025179345) (lf 3408169)) (node (lf 24741763391523) (lf 55531042086981) (lf 68727060930667) (lf 3211615))) (node (node (node (lf 5436219409) (lf 1523770) (lf 5436219409) (lf 5436219409)) (lf 1062946280693907596) (lf 12544200348022960848916) (lf 8523849851)) (node (lf 963870386419851410) (lf 12282388643) (lf 68725718491165) (lf 3416479)) (node (lf 10671579287) (lf 35738356211743) (lf 59930162274341) (lf 3359031)) (node (lf 56628540203047) (lf 1477237857751449668) (lf 139104396091627) (lf 3457381))) (node (node (node (lf 3422740499) (lf 138554572243056) (lf 3422740499) (lf 3422740499)) (lf 12819226795) (lf 1540282755446358038) (lf 16846250171)) (node (lf 6789122479188201341064) (lf 105015642841239) (lf 9298167940976811278492) (lf 3440913)) (node (lf 53330676293661) (lf 140200686117023) (lf 13208364209916567142438) (lf 3522881)) (node (lf 1384489) (lf 100344827939109294114897932) (lf 62129856929895) (lf 3309935))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x221626385050a65 0x221e23f865105e9 0x2226060850b06be 0x222e0ef86070af5) (w 0x15ec446c64f05e5 0x7bc110488f83b6 0x65c0c5804c8443 0x1bcc40f875c8317)) (q (w 0x1a220cbc0450552 0x1b6c36c42a98cca 0x16ec2b646d98002 0x224627786908ebb) (w 0xfa4367881b0f29 0x1241c648938002 0x179c2b64895808e 0x226641387a4912f))) (q (q (w 0x2cc17a489b8eee 0x1dfe375877e913b 0x1b3a44fc80b0fbd 0x1b4600086cf8da2) (w 0x4e401e810f0de2 0x208437a46f1827e 0x228600080450d9a 0x4e401b810f021a)) (q (w 0x20743bc48a3827e 0x229e18982ea914b 0x1dd4454c8330ebd 0x76c1ca82f31157) (w 0x20cc3f248ad852a 0x196a457c7d90fcb 0x9c11148b185aa 0x22d605682ea9167)))) (q (q (q (w 0x153245bc2d50626 0x2a417548b98862 0x22f641388249177 0x230634588bf8eee) (w 0x209c3bb48c38732 0x231e45f8398918b 0x1912461c1851185 0x232e1ca88c98516)) (q (w 0xe62373c6e70f55 0x17ac2b648cd830a 0x226e44d845a919f 0xc9c3448249072d) (w 0x234e2dd868c91a3 0x1bf246ac4d70a65 0x1e1437ec0450db6 0x235e260868e8f0b))) (q (q (w 0x236621c84dd08b5 0x1a2a46dc8110ca5 0x112423748dd89ba 0x20cc41140a38146) (w 0x194c345881111bf 0x238641387129023 0x1dd2471c445090d 0x1d7431648e59066)) (q (w 0x23a6223865a91cf 0x20dc475c81d0f65 0x23be0f7858891db 0x20dc3b1c81d0ec5) (w 0x23ce0bb839e91e3 0x36247ac5090a65 0x196a47bc15f010a 0x207441b46778cee))))) (q (q (q (q (w 0x20cc41848f98fd2 0x13440bf853291f7 0x1da6375876891fb 0x1fa247fc65905d5) (w 0x239441847e9903a 0x1a62472c39d1063 0x23ec40149019062 0x241645e88049207)) (q (w 0x1f32483c4450915 0x14cc412c825104e 0x1f4e3ea87d29213 0x2436299890b8efa) (w 0x11ba487c8bf073d 0x17942b6491189e2 0xe6445582f49227 0x118e2318570922b))) (q (q (w 0xc14184816501b5 0x24664108792922f 0x246e02283e90dea 0x1d7e3af88330e21) (w 0x196a48ec36b0d35 0x22a439e491f8ce6 0x248e47d87ca9243 0xe5a456c3551159)) (q (w 0xc7c42949019202 0x1f7640e87dc924b 0x112404547558eaa 0x1d264108748924f) (w 0x249a462c8c50fb5 0x209c3a94927814e 0x1c76410871c8ea7 0x147c24449298e12)))) (q (q (q (w 0x24b621c845c9257 0x11ba371c6e30f9d 0x1d542b4492f888e 0x1f6a3aac5d704ba) (w 0x24c640287db904e 0x1d5a499c2af0099 0x1caa3abc82b1016 0x56c026472b8dd6)) (q (w 0x20b213cc279126b 0xb7c18149378faa 0xddc185430383ce 0x202c3d4493983d6) (w 0xb7c184493b8fbe 0x202c415493d83ce 0x9743ab8688927f 0x1e9c40e87288eaf))) (q (q (w 0x250e324868a9283 0x1a224a2c6650d15 0x252632f89478bae 0x22d24a5c3550729) (w 0x1864354494d863e 0x25463388690929f 0x1a424a9c1ef043d 0xc1a4aac409080e)) (q (w 0x5740d049578716 0x1c9a4acc5470aa2 0x17cc2b64727904e 0x256e0f5804c8be7) (w 0x1a6c4aec8fb1045 0x19cc33a83f092bf 0x258e05782ea92c3 0x1a6a4b2c383060d)))))) (q (q (q (q (q (w 0x1b6c3cc49678a12 0x13ec222846e8db7 0x147c35544fb8156 0x1324b5c6b312d3) (w 0x11724b6c385070e 0xca236fc6df0f4a 0xfa24b7c2cb06aa 0x181431549718f26)) (q (w 0x25d6325868a92e7 0x1e9a4bbc36b05e9 0x25e641487a7903a 0xd5434588bf0735) (w 0x192c34d497b8cca 0x25fe335832692fb 0x1661f0805907bd 0x15824c0c43908fd))) (q (q (w 0x69a4c1c5a30b4e 0x48a0d2c1a5008e 0x197c34441a782c2 0x261e2138632930b) (w 0x22824c4c8210d99 0xbcc05f81df03ba 0x9ec026498b85ea 0xacc026498d80da)) (q (w 0x19c44a7498f8586 0x26460f78584929f 0x208a158c2b10099 0x237c3b549939152) (w 0x26561b0839691bf 0x160a4cbc0cd0099 0x177c31e49998c2a 0xf1c236499b8c2e)))) (q (q (q (w 0x1cb40128188933b 0x9c402286f30d96 0x17602e820f042e 0x66415e83210761) (w 0x1ebe41987ae8d97 0x267e0c2890f0d11 0x26860ed85970425 0x83a480c64b1201)) (q (w 0x1a224d1c59103b6 0xf224d2c5630c8e 0x22fc1cb446788ce 0xd544d4c689134f) (w 0x257c34449ab8cca 0xa742e889aa935b 0x26c60ed82f2935f 0x26ce2cf842107c5))) (q (q (w 0xf7c2fe83cd0b15 0x191c2b149b58c62 0x229438a49b78d1a 0x26ee07483951373) (w 0xc2418280b306a6 0x26fe3ea8718937b 0x1e5a4e0c15f0251 0x1ef436ac3e90daa)) (q (w 0x1ef60f383048f2f 0x8624e1c5f10ad9 0xafc32240f981f2 0x271e01280ee938b) (w 0x34418349c982f2 0x27361dc84609397 0x11724e7c3b91259 0x27324e8c5650c9a))))) (q (q (q (q (w 0x2144e049d389a2 0x27560c280e89383 0x275e1dc85990ad1 0x11624ecc5530ac1) (w 0x1f6c39f49db8872 0x1e924efc56913bb 0x202c38b47a591c2 0x85c07787178e86)) (q (w 0xe62470c2a3004a 0x1e541f449e182ee 0x278e06a83088f2b 0x220a4f2c4210a6d) (w 0x22943a049e78ce2 0x14da4f4c39d114b 0x270c4b049eb9216 0x270e04b89c892c3))) (q (q (w 0x1d024f6c40b0ae5 0x229410b4741903a 0x27be0f78304914b 0x22b24dec1ef1379) (w 0x1b943a148ad8596 0x1de43b189b08dcb 0x4a60b181288e87 0x1120b1c65705d5)) (q (w 0x1bac38d46f58dea 0x1c5640e87148dd7 0x1c6238dc5c90d11 0x24fc3ef4719926e) (w 0x15c249fc6870fbf 0x5e429b49f188d2 0x27d63ef856093e7 0xbd24fbc3cf0af9)))) (q (q (q (w 0x79c48b49f9817a 0x27f6482863293f7 0x25e422d49ff8d12 0x116a501c68d1403) (w 0xee44ec4a058ca2 0x2e405a88a093b3 0x2826324845a940f 0xb2c1ca88ab13f1)) (q (w 0x133c22d4a0b86aa 0x15642ad8892941b 0x117449d8560941f 0x158a508c4390772) (w 0x192c327868d0fbe 0x28344bc868a9427 0xc1c1418934942b 0x108c1f149358612))) (q (q (w 0x286627484be942f 0x16444d189dd0ac5 0x26e41cf4a1b8aa6 0x22ac1cc4a1d81da) (w 0x1e641f44a1f93f2 0x288626b868a8f33 0x111424e4a238cca 0xa2512c47308ea)) (q (w 0x14aa07ec06701fa 0x289e245848d0896 0x1eca49cc3151271 0x160a371c5330dc6) (w 0x2d407547b38c32 0x28ae05e80ea9453 0x1b2640f86c90001 0x11f2516c65f0d35))))))) (q (q (q (q (q (q (w 0x8f2517c43f0a0a 0x140c2444a318b6a 0x2cc2444a338166 0x28de30c8584946b) (w 0x120251cc4210c65 0x192422c4a3b8872 0x1a3a51fc68b147b 0x1323d5c7ab126e)) (q (w 0x24ca49bc3890716 0xddc0264933857a 0x7ac1824a4186f2 0xc14066895a9487) (w 0x10e422d495b860e 0x291e0658488948b 0x115632684550ac9 0x1402524c3b30add))) (q (q (w 0x17bc32045018256 0x1be63fe86f89497 0x1a2a526c1d105e5 0x14842464a4f8cbe) (w 0x187c3544a51819e 0x1bcc40f872c94a7 0x14bc1eb847c8e5b 0x1cb6396804487af)) (q (w 0x246a52ac45508b1 0xc9a52bc5110a1e 0x296641982250ed6 0x190252dc1bb0cb5) (w 0x1aa252ec403081a 0x3442464a5f8c2e 0x298e500868a94c3 0xc1a532c51f0d5d)))) (q (q (q (w 0x1b6c3a74a6781ae 0x1fe236dc22f07d2 0xfa430887931042 0x4367871e8f27) (w 0x8d40de46cf822a 0xaec156804c846b 0x1c7e41988da855b 0x9e246dc0d5060d)) (q (w 0x20cc3b5427980da 0x1dc63c087708ed7 0x2534c1db0425 0x24643df46cd8d9a) (w 0xa221f4c51307d2 0x2624384428983da 0x1be402249198002 0x10e405e847e8df3))) (q (q (w 0x29ae504868a9313 0x28c2536c5530af5 0xb2c4bb4a318502 0x266e358899a92ef) (w 0x238250cc4471431 0xc644ad48e18b3e 0x1b4e369800092b7 0x4a000c6d70001)) (q (w 0x1b8400946d78dba 0x4e37480128dbb 0x112370c6f70089 0x1bec02246e98de6) (w 0x1bce3818060808b 0x18237bc70100c1 0x1c1404040618dfe 0x6de39781b68103))))) (q (q (q (q (w 0xffa13ac75b04e9 0x1e6c1ff46fb8f3a 0x110e3d0844287ff 0x16b2256c7bb0959) (w 0x1fdc2d646ff8fe6 0x1c0e3f885ac8e03 0x194a2d6c7f50b59 0x205432947059026)) (q (w 0x1d6e40c86528e5f 0x6da329c8170ca5 0x20cc13a41b79066 0x12b641984ac84eb) (w 0x1e32381c8330e05 0x202c3f5478d9016 0x1e7640588088f37 0xffa37bc80b0ded))) (q (q (w 0x202c37f43ff9016 0x1e3e3ea878e8dff 0x1bca3d0c7d50f6d 0x1f5437d46f38faa) (w 0x1db6413876c8df7 0x1c1236bc8270dad 0x20743c54705904e 0x1b7640e86dc8f17)) (q (w 0x1d62397c81d0e5d 0x1e043a347598f02 0x4e3c080128e8f 0x1ba2040c7810101) (w 0x208437746e9903e 0x1c1e41087068ddf 0x25c2366c8210d99 0x206c3c147819042)))) (q (q (q (w 0x1c2e40d870a8f07 0x1b4a39bc81b0e6d 0x1f1c3e246d38ffa 0x63e380008f6f) (w 0x1c3a022c7c70089 0x1dcc391470f8ee6 0x1cee3b9873a8e47 0x28623a7c7730e9d)) (q (w 0x52402e47738cea 0x1eee2848a2c80bb 0x11c23e2c1210009 0x155c38f47c78caa) (w 0x1e6436a84430db2 0x11ca3eac5070a12 0x123f5c40d0812 0x1f22172c2e505c6))) (q (q (w 0x1adc32247f18dfa 0x16fc48d47f38862 0x1adc2a847f58526 0x195423747f78862) (w 0xb2c0eb82f28ffb 0x202e0e382169013 0x1bce01984230de5 0x271a409c0470589)) (q (w 0xf2240ac7790e2a 0x205e2b8856d0812 0xf4240cc29d0c65 0x6fc10947858f0a) (w 0xa64319481b83a6 0x207e1dd8460903b 0x2086075875f12ed 0x219c413c3491101)))))) (q (q (q (q (q (w 0x25c60e98a069067 0x202250cc2271141 0x75c4b8480986ce 0x740e286d692e3) (w 0x1b5e04d80370776 0x26ca537c3dd08c1 0x25c417949b3804a 0x5dc40a89e094e3)) (q (w 0x44436d4815812e 0x29c44bb46db83a6 0xe5a538c36b0596 0xb6432d4a73852a) (w 0xf9422b853694eb 0x942cf8421138e 0x29de2fe858488af 0x8ba22bc18508ad))) (q (q (w 0x246a53cc0010e9a 0x1ffc308441d883a 0x275a53dc5a9008a 0x29400249d78b9a) (w 0x29f621e845a814b 0x29fe14b803304b9 0x2a06114855b036d 0x85a541c44b0cb5)) (q (w 0x246a542c0250b3e 0x15f2543c5070a1a 0x2a2e0ed8a898aa6 0x2a22546c78b100d) (w 0x1a62544c1db0b22 0x105c5434a8f8c0a 0x20c45474a878846 0x19ac1ad8a91872e)))) (q (q (q (w 0x2a561dc85649527 0x11f254bc27b0c45 0x115a54cc69711da 0x1f4c3bc878b0e2a) (w 0x2a3a22bc39f0efa 0x19ac4b34a9b8cd6 0x226044865a953b 0x2a7e04b84d108b5)) (q (w 0x18b2406c7d31019 0xa8c22b49319262 0x1ebc3884457830a 0x6140bb88489543) (w 0x2a9604180da9547 0x2a9e182830902ca 0x3aa554c5af0c45 0xbac184808d0166))) (q (q (w 0x2aae16a821503a2 0x259a556c1c70ac5 0x2732557c66b06b6 0x1592558c7131132) (w 0x1f6c3c44ab38fc6 0x134455889c2956b 0xd9437049c3812e 0x17f42c14ab186c6)) (q (w 0x744059830c956f 0x2aee087832c9573 0x18b255ec35b13c1 0xd3c42549039206) (w 0x20561ad8814957f 0x116a560c36f0d35 0x28e2561c43b0986 0xd6c54d4ac58b3e))))) (q (q (q (q (w 0xdb43048698958f 0x115438f4ac98cd6 0x2b02565c1c10aae 0x1a6a566c66b0a1a) (w 0x2b02567c1490296 0x31a560c66b02aa 0x141c25649199232 0xe5a261c43b0986)) (q (w 0xe62568c29106ae 0x1172569c17106b2 0x1e041fbc45b07ee 0x2b5e1ad8a7295ab) (w 0x1b4437a86030f29 0x2410a46038d9a 0x5fc1cc4009841e 0x2b6e0d581e495b3))) (q (q (w 0x2b7600f818101dd 0x1bd256fc1c10ac5 0x3ba1b8c37306e2 0x1532570c01f02ea) (w 0xa5c10b4ae38856 0x2b9e2f3869095cb 0x1172574c5030d35 0x1e6436c843d0122)) (q (w 0x157e2e585bd0abe 0x8522dec36905e9 0x79410a4aeb9572 0x2bbe2d4822e95db) (w 0x2bc610b81ab0429 0x3b2579c2d10e3d 0x6043704af595d6 0x73e39881ce95ef)))) (q (q (q (w 0x1cc6179897105e9 0x25c60df81d3041d 0x2b7a57cc02101dd 0xdac1794adf8aae) (w 0x13642e7868695f7 0x2bfe052884895fb 0xc1a580c14d0651 0x1e5c2704b0386f6)) (q (w 0x1e5e300869889c3 0x2126424834b10a9 0x21561508181073d 0x1a62582c43b08b1) (w 0xb2c4d84b0786d6 0x2c2e04684609613 0x22641e281c913a1 0xb640024b0d8fb6))) (q (q (w 0xd8c1cb4b0f85b6 0x6141cf4b118522 0x123a58ac2951627 0x1b4258bc0b3079a) (w 0x1a9a58cc7950aae 0x73a58dc6170cf2 0x19342be41cf8d92 0xb2c05c85bc8d93)) (q (w 0x2c760a380ea8b7b 0x23720a2c1450651 0x22f44a24b1f8cca 0xb442ab87049643) (w 0x1fe63fc86108e0b 0x5161ac81450731 0x2c8e0a381550a65 0x2ab2592c5031459)))))))) (q (q (q (q (q (q (q (w 0xecc2b84b278aaa 0x267e14a899e9653 0x2cae41487a708b1 0x2cb641487a708c1) (w 0x196a261c1110985 0x1b82227c44f05b6 0x230a1b4c36906ce 0x1e2c41448c3899e)) (q (w 0x4340b68138965f 0x23ce15188f282db 0x1a1a598c2d505d5 0x1e843b34b33965a) (w 0x174414c89fe966b 0x1324595868a966f 0x5dc4e34b398876 0x1c8c3cc4b3b812e))) (q (q (w 0xca42d281150e47 0x2cf6194807d064e 0x2cfe2b0864d08b1 0x2ab25a0c3b90b3a) (w 0xa5c5034b438bae 0xbdc10a81c5168b 0x165c0ed89a11036 0x2cb458f49a1804a)) (q (w 0x1b62596c09709ba 0x11543cc8acb0392 0x17542e18651087a 0x27345a08b3908b2) (w 0x1e9c41183b90b3a 0x133c34588290fba 0x2b0c1da891a88ab 0x24143154ac388c2)))) (q (q (q (w 0x142434b462b8d12 0x227c41586888d2f 0x2d1e5a185d71597 0x165c1e78a4907c1) (w 0x2d26482862c9493 0x243c3474b4b930a 0x1adc1c18a5e969b 0x147c4714a5f8cfe)) (q (w 0xaec2178a4a969f 0x2d460e38a1a9497 0x2d4e16682cf0d99 0x2d5605d80b71141) (w 0x2d5e16f82e10009 0x224a5acc2390379 0xc225adc43f0882 0x2c9a5aec2d50626))) (q (q (w 0x192c34c4b278b8a 0x6404a80ee96bf 0x1f1c20387fc96c3 0x21e04380de96c7) (w 0x2d96276842b0aa1 0x1d925b3c3cb08d9 0x56406c4b698f36 0xf437786f496d7)) (q (w 0x2db609c813f029e 0x15825b7c0bd01d1 0x18a41ef49319262 0x1ea43f2878d0af2) (w 0xf3c508892d0f46 0x22825b8c3b90aa6 0xb041584b738036 0x8f60dc823c8563))))) (q (q (q (q (w 0x26264fc8b351311 0x1aa211ec27d0479 0x1a2259ac283050a 0x280458f4b75917e) (w 0x1dea500c09709ba 0x5cc1cc4b778f3a 0x2dee397882896f3 0xe7a5bec9e715cd)) (q (w 0x2c3c17548a5914a 0x2e064aa83ca96ff 0x2e0e23784070795 0x1f42542c2a31509) (w 0x203431947d18f1a 0x1c5c076480d8a6e 0x1c5e2ce8025042e 0x27ea5c2c7a10fd9))) (q (q (w 0x196a4fdc2d90622 0x2a840744b87888a 0x5fc4064aa188fe 0x2652406c4d10842) (w 0x2e2615183610e86 0x3a25c5c2a31329 0x1e960bb845b0f4a 0x2e362b0893b08b1)) (q (w 0x1d9a5a8c29516a1 0x22643d84b8f8dce 0x2e4621c845b08fa 0x2e4e17b875f01d5) (w 0x20dc23e86490d2d 0x15e43f687e90f42 0x2e560c2839c8fd3 0x18c25cbc89908b5)))) (q (q (q (w 0xe72318c4210b3e 0xf3c2bc4b999216 0x2e7659a838c9737 0x23ec23f864912cd) (w 0x2e7e46687750f5e 0x191431e827b0c49 0x2e8e32685669743 0x11ba20ec4270839)) (q (w 0x19342bc4ba589d2 0x2ea6334891a974f 0x2ea25d5c44508d9 0x1bb401d4ba98cce) (w 0x5a45334bad8dd2 0x12342458a270cb2 0x2a3c3238578944f 0x2ec604180d8975f))) (q (q (w 0x2ece16f81f50619 0x2ed64c28361118d 0xe3a5dbc0ad16fd 0x20942974bb98506) (w 0x1dc061452f8d0e 0x2ef647c857e9777 0x27fa412c8250d1d 0x1f325dfc5c90b32)) (q (w 0x5e446a4b97972e 0x10842c989729783 0xe644dc80ec92e7 0x2f1647d8a2c9787) (w 0x2852484c9090d15 0x246a50ac439099e 0x1a225e3c6090c02 0x1fd448d8bc98cc2)))))) (q (q (q (q (q (w 0x16fc5e447f58526 0x135c4fe868e9793 0x2f2e3cd87a893fb 0x141628585051235) (w 0x2e2430282a31201 0x61c1cf490186c2 0x13143ca4b898542 0x2f36345868907f6)) (q (w 0xf7a5e7c6630d15 0x1cfa55ac561156a 0x2d4c17b4bd1917a 0x2f5604786d097a7) (w 0x2a363198a8d07c9 0x1b325ebc4c91235 0x3ac5ecc0910132 0x24c62e4893097b7))) (q (q (w 0x2442481c9030d31 0xf3c51d4911815e 0xbe25efc0bd17bb 0x224a5f0c69911e2) (w 0x14ca5f1c5c30382 0x1202491c69b1246 0xa0c0fb4be58ca2 0x2fa6267853297cf)) (q (w 0x1e6c17b864f0af9 0x2fae3dc87b50ed2 0x193417b8b690af9 0x2fac2408bed8ca2) (w 0x22825f7c0bd079e 0x14525f8c1d703a6 0x182c48d4bf38f7e 0x2fde024802897eb)))) (q (q (q (w 0x2832592c8fb1649 0x22f444c84cf1286 0x19842e386889287 0x2fee4ae869897f3) (w 0x1a325fec4c10d19 0x226422c8bff8c92 0x10543214c01917a 0x3016364847c9807)) (q (w 0x186435381690d51 0x147c35b86a6980f 0x302e30a85849813 0x303615f831b0435) (w 0x15ea4a7c6b1129d 0x121a607c26904ca 0xc644a94c118a3e 0x2f3e2668bce92a7))) (q (q (w 0x241e0688493120d 0x134609c0cd0615 0xabe15e82af1482 0x14ca58cc5551631) (w 0x1582263c4c70a0e 0x305e22e8c158c9a 0x306633085c30d11 0x27b260dca090d0d)) (q (w 0x19ec54144118822 0x9fc14181bc93db 0x17b42ef83f09507 0x178c2f883f0983b) (w 0x12442778b66983f 0x193454c4b67888a 0xf3c28487e90c8e 0x23ec52b869a8fd3))))) (q (q (q (q (w 0x2efc4118419084a 0x240c30086090d12 0x2a6632f85c90b32 0x27424a9c0fb12a5) (w 0x278a4e8c8990fb6 0x197c51049e385c2 0x308626b89089443 0x1a610d8069043d)) (q (w 0x308e16f81f50611 0xb2c4d889930d15 0x146c33d86aa9327 0x1e5411686e0984b) (w 0x309e0af80da845b 0x219a614c185138d 0xd041a4885f06b6 0xb2c1b582fa9857))) (q (q (w 0x30be38c80e6985b 0xdac61688f112cd 0x2e5c2994c31817a 0x154c2c68562972f) (w 0x29c0024c338b92 0x2a6a61bc46f186b 0x13745314c3986d6 0x1eac22d4c3b812e)) (q (w 0x2a723d5c09709ba 0x13445cb4a9d86d6 0x10243224b9782fe 0xd8c3078698987b) (w 0x2160428c26987f 0xc22613c5d11309 0x19945014c4183de 0x1b2636484809887)))) (q (q (q (w 0x30ca3dec2df0f79 0x1202619c5c91596 0x191c324857d170a 0x7ac1c48304988b) (w 0x86c03482c6988f 0x20964128536858f 0x11c2624c17909ae 0x1f7c3474b839706)) (q (w 0x226445e8a3e9897 0x135c0bf8824947f 0x133c62589d8904b 0x313627384be9897) (w 0x20a43d387dd167d 0x10846244b3f8d1a 0x313e3d087e09893 0x280a628c4510cb5))) (q (q (w 0x314e21c84dd012e 0x1204329c7a10ca5 0x1ae035822298ab 0xc1262bc2850435) (w 0x3082184c30902ca 0xa410f4c598cbe 0xedc1de8892843f 0x31763ae898498b7)) (q (w 0x30645e64c5f917a 0x163c2a989f698c3 0x108c0c3853693ef 0x113406a848e98c7) (w 0x87e034821e81ab 0x8ac3814c6583ce 0x319e45e868e8e07 0x274a4aec95d1535))))))) (q (q (q (q (q (q (w 0xe041824c69812e 0x1321c0c2dd03d6 0x12635ca4114ce 0x1202636c3d501aa) (w 0x2e9e3d787e5174e 0x158a637c593079e 0x21b2638c5530b1e 0x10d2639c86b088a)) (q (w 0x165c5f74c758802 0x414033802a98ef 0x37c083402b8206 0x31da63cc047004e) (w 0x17446244c7783b6 0x19941aa899298f7 0x10842c983de9327 0x31fe2ee856c98fb))) (q (q (w 0x1172640c0a10009 0xf3c1dc857d1796 0x1e925e5c5530872 0x1da43ad47a589ba) (w 0xcba641c9f90eb7 0x15aa197c6650452 0xb8c5ac4c858bce 0x27662c789d885c7)) (q (w 0x130a540c2d11501 0x198c59c44c38cde 0xcbe168832e9673 0x2dc20bec17d0de5) (w 0xc4fd46f38b26 0x2d663358c3093f7 0x2e7a5b8c58f1895 0xa9c3fa4b9f8a12)))) (q (q (q (w 0x20b43e983d68feb 0x142441487a708b2 0x1a2c41187af0872 0x1e92618c4cf0cbe) (w 0x9c07f47a5812e 0x13a43484c4b8642 0x16cc19b4c8793ce 0x74453b45b38cfe)) (q (w 0x202e2ce880a94ef 0x217a644c97d1361 0xd543558c8b8cfa 0x1d7c17a4c8d86a6) (w 0x62639681888ebf 0xe3a396c317060d 0xc2418281bd04fe 0x137421c8a62991f))) (q (q (w 0x5fc28489229923 0x131448d4c9389ae 0x30644c2868b0baa 0x2f143ba4c958cbe) (w 0x1c340634bc5919a 0x1dc0634c978df2 0x291e2268a469933 0x306e44c88bd1835)) (q (w 0x175c59fc3b9167d 0x60c00f80ec9937 0x175c0e387568307 0x327e1ea848e993b) (w 0x101431f4ca18caa 0x24453e4ca38c86 0x2c3604c8b0c94fb 0x202c2eb8c010e7d))))) (q (q (q (q (w 0x8c50b4ca58772 0x21d435b887c942f 0x17242b44ca79106 0x17942fa83f09953) (w 0x21f42e488808bcb 0x2f42894cab90f2 0x2ecc07a8304995b 0x22fc4a440f583ea)) (q (w 0x133c5a64bb3872e 0xc9c3b68760995f 0x265445f89849963 0x5fc26b8b4c9967) (w 0x32de0bb8a0a996b 0xbda65cc29b1235 0x24fc4ec4cbb80ee 0x32fe059848e997b))) (q (q (w 0x2bea660c49311c5 0x76c17c4afb8596 0x229e16a88a69987 0x120a662c2d51175) (w 0x6e40fb4cc78166 0x11644bc86868373 0x33261dc85c912f3 0x2d2a665c33910bd)) (q (w 0x165414c8ccd8ba2 0x17443444ccf8c0a 0xfd61fa891a99a3 0x1a3a669c5bb04bd) (w 0xe5a66ac5cf09be 0x19946684cd78546 0x33660d582f699a3 0x11f266dc5cf0d1d)))) (q (q (q (w 0xa746664cdd879e 0x162e0f7858a999b 0x73600087330399 0xe7a06cc0d9091d) (w 0x31f2399c187054e 0x1c2c0634c7d879e 0x45449480c699bf 0x12dc32d411580fa)) (q (w 0x24a644f8560896f 0xfc25c0cb8108d9 0xfc2670c4e909ee 0xf1c32d867f0d02) (w 0x33962ea84e099c7 0x6f2673c1bd0009 0x11942b945b78b6e 0x33a614e8b1288cb))) (q (q (w 0x33ae0e883530615 0x54c0764ced8166 0x33c630e804c99df 0x24dc35586a90a4e) (w 0x33d622383f099e7 0x196a67bc6b115cd 0x245a67cc67d05ba 0xb744b2491783ea)) (q (w 0x33ee30c8c0892cb 0x15ba67ec61707e1 0x254267fc3c70bea 0xf1c1f845f18be2) (w 0x340e22288b09a03 0x196a2f8c4f30be1 0x34042b84d05889a 0xc32684c67b1a0f)))))) (q (q (q (q (q (w 0xfc2685c38305ba 0x53408a4d0d8bd2 0x19c435986a6822b 0x344661283f09a1f) (w 0x12689c1ef043d 0x293a68acb5711b6 0x34042b54d179656 0x2ae055884a9a33)) (q (w 0x346e26084d708de 0x1a22318c2a30c61 0x140c3564b499692 0x24dc4ad4d1d8bfa) (w 0x13449b8a6692b7 0x34860fa85889a3f 0xfc2691c3d30f65 0x1c431f4d2589da))) (q (q (w 0xd7414983969a4f 0x33c013804c9a53 0x10ca695c1030212 0x18fc4aa807180e2) (w 0x1a9a696cc850c7a 0xfc2697c67b0a4a 0xfc2698c5e90bba 0x34ce42b85ef0bc2)) (q (w 0x6360cc818d0099 0x34d633d85250d5d 0xfc2529c67914a5 0x3344ab4d379946) (w 0x34b62f38d2c92af 0x323a48bc003122d 0x34e618881ef05aa 0x2aba580cb011679)))) (q (q (q (w 0xd6c59ecad91062 0x34f63ef85689a77 0x3162649c65f1925 0x331269fc50902fe) (w 0x2e644f24cc58626 0x219c0bf887d0546 0xbaa6a0c87509a2 0x35160fa8d439902)) (q (w 0x114c24c80d116ba 0x2aba24cc31305aa 0x215c42f829511ca 0x2396615834d0682) (w 0x14244728c591101 0x1264435849310da 0x212c0bf888310a6 0x126643a8867198a))) (q (q (w 0x12640f7895316b9 0x254e1e48c848933 0x273262cc1730a65 0xee43ed889914aa) (w 0x102e20583ca94ab 0xe72203c40712a5 0x254e3708ab10522 0x24c04d81c10da1)) (q (w 0x134444c89d314aa 0x5bc0bd86e0998b 0x35260bf8c209a8f 0x228a02ac0550311) (w 0x1c9c3e98c3f18c6 0x1dd43bb877d11f6 0x23442b82950736 0x7e417581a9069a))))) (q (q (q (q (w 0x217c14183530cd6 0x3441a08b5d060e 0x21ec18982d510da 0x23941a7884b02fe) (w 0xd3c425817f09a2 0x2345614d4b8932 0x318c175850d0c16 0x1f4c61f8a2d0d32)) (q (w 0x20a441688fb0f4e 0xc1c1a98a4f1046 0x21b432f84cf01a2 0xb5424c887b1102) (w 0x2202561cd4b0626 0x352c5618d4d9862 0x21b4249886a9587 0x23960bf88e49a97))) (q (q (w 0xd3c6a58d4f9096 0x352e5618d4a9aa3 0x5cc48d84d3149d 0x1e841cd8a17145e) (w 0x20ec3bf88bd0f1e 0x2abc14a883d106a 0xd2c42f885706b6 0x35244254a17867e)) (q (w 0xf3c305860f142e 0x220432f85970fd2 0x35446a5850910f6 0x21d442984991586) (w 0x123a24cc88310ce 0x285e21b864915d2 0x64e013819301fd 0x15f2561c3cf07c1)))) (q (q (q (w 0x1924326869b19d6 0x33ae3d787e508fa 0xb5418c893d1a85 0xb5418c82ea9a87) (w 0x352e1a78d4c9a93 0x35226a1cd430931 0x3de24c8d4301ee 0x13224cc8fb19d5)) (q (w 0x864155c2ab056e 0x6ae0d5857c99d7 0x24d26a1c72f0edd 0x19e082810300ce) (w 0x23944364d4981a2 0xd3c6a488e59096 0xc4c07b885305aa 0x3546618886c9a9b))) (q (q (w 0x35246a84d539102 0x3534435888105aa 0x289a6a6c31301ee 0x289e2ba80d107aa) (w 0x10e40548b971095 0x21ac513886d0a12 0x3534046831301ee 0x154c2c88b42944f)) (q (w 0x289c0568b30972f 0x289e43a88670626 0x21b26a6c5fd0d39 0xb540548d4b1a92) (w 0x308c6404d4b8626 0xc4c16a80d11a92 0xd4c3dd88809aa3 0x2cc42f83070682))))))))) (q (q (q (q (q (q (q (q (w 0x1ebc47d847f155e 0x134421c85330f96 0x21ac6a5884b02fe 0x21b4284831305aa) (w 0xb5418988b51aa2 0x22d651380f710f6 0x6f2513c15308fd 0x22d44334d4b844a)) (q (w 0xa8c54948b590ea 0x1ebc66384989527 0x331e2a98b468933 0x41605080c90209) (w 0x1ef464783310379 0xb5418c800503ce 0x3dc45a8319020a 0x24f407982ea820b))) (q (q (w 0x41416a8319000a 0x24d408140f3916a 0x3dc07980a10192 0x41401382d50632) (w 0x22079c883116a 0x216207bc6f90542 0x4161b0835b067e 0x216645488fb1911)) (q (w 0xbca45ac3c50ac9 0x81600e820516a6 0x19ac53984cf1181 0xd2c42f888110ae) (w 0x2306435833f069e 0x17f449ac1d10b0d 0x1ea432389289913 0x1c3407b86cc9253)))) (q (q (q (w 0x55430780c50e12 0x330c44782cd059e 0xd840ed89b110b2 0x19da07bc7e51152) (w 0x165c43d467785ae 0x355e3bf8a729aab 0x41607981051181 0x20ba460c85310ce)) (q (w 0x205c4394d579aae 0x21dc42482951766 0x21444318361069e 0x4ac07988c110b6) (w 0x19d468084729093 0x216e249886c90a3 0x218e4678b8b10f9 0x20244ca82a11929))) (q (q (w 0x21de19e885e90e7 0x215c431887910e6 0x22f43d08a731112 0x20d441d877f0ed2) (w 0x22043ddc7bb107a 0x214c42e836110b6 0x219c42480f3069e 0x3cc42e484990ea)) (q (w 0x218e51e869890b7 0x2952439c33d10ad 0x225c43c859d038e 0x215a444c86b09a2) (w 0x75c13a48c1919e 0x1e542d185a50522 0x16746628b410dc2 0x105c44488c110f2))))) (q (q (q (q (w 0x23f429b8c630a1a 0x22643ed87d3098e 0x2b643ba87770efa 0x5fc43584d106c2) (w 0x21ac42d83611a82 0x293a13ac8491096 0xd840bf8a3d918e 0x2174440884b09a2)) (q (w 0x2124079827510d6 0xe7213ac86710a6 0x21d25c5c2a102f6 0x4c422c427584ea) (w 0x124c42488e49ab3 0x324c44048e584ea 0x21741b088e510da 0x212413a84931096))) (q (q (w 0x21d4433885301e6 0x196451a82f484eb 0x72445a42c98592 0x2d4c2be88af1093) (w 0x3142468709079a 0x26c466182cf0166 0x154c2c881db08ee 0x22d614d839c915f)) (q (w 0x416425810510a5 0x215a472c8bf1441 0x35022f9ca730be6 0xd8451e88811112) (w 0x21ac0bf84d10eee 0x28d61a688569113 0x22042f988899112 0x21ac268817f147a)))) (q (q (q (w 0x17ce082885b06c2 0x1e4a649c50911f9 0x226434e8459077e 0x199c33488fb10b2) (w 0x248c3e587cd0c92 0x13441b0817f11fa 0x1d8234ec2a30522 0x22be2c888af198a)) (q (w 0x1d843c4820507c1 0x1e142ce8cc50772 0x14344a986f5115e 0xe74148869d0a06) (w 0x21ac1b0817f1716 0x28f4440888910da 0x21ac268836102fe 0x41413a885b01c2))) (q (q (w 0x2e62102c5f310f2 0x8142848c930d3a 0xd8443585f310f2 0x416082817f10b6) (w 0x214a102cb5f05e5 0x76c57d4105820a 0x41608288668be7 0x1a6a34ec1db14d9)) (q (w 0x1e163358afb11e2 0x312067c0cf0919 0x22f45104889859e 0x23964728398915f) (w 0x23c621c843d0189 0x29b65e38ba90d31 0x2e6656c88311535 0x217a5d4c4e91a01)))))) (q (q (q (q (q (w 0x33164568c938682 0x22a447d8ae90591 0x217c3358ad90eea 0x11bc670891f0cee) (w 0x21744258361015a 0x9d407984fb088a 0x1c431f42c9820a 0x13ee0bf88e480e3)) (q (w 0xd2c5278d5710ad 0x13ec4258d1b06c2 0x111442e888106c2 0xbd45198a2c8cef) (w 0x19da472c8a911f6 0xb24082827501e6 0xd3c6a7410590a6 0x9d6429810510da))) (q (q (w 0x220443683610f75 0x41413a885310ba 0x18445fd410581e6 0x197c1b089930d16) (w 0x25dc519869a84eb 0x41443342c98cd6 0x165c1e78c04820b 0x20e43d0879b0cef)) (q (w 0x41443a47a19076 0xa8c2e48cb2820b 0x247e145821c8f77 0x274139800f10c5) (w 0x1c2438687070df2 0x1be204ec077018a 0x23c434c870d04e6 0x27604e845b0c92)))) (q (q (q (w 0x14da383c22b150d 0x218e0c3839d00be 0xbd24c9c50d18b1 0x1bda04ec2f3013a) (w 0xe420f80170536 0x1c343c086cd0df2 0x8a411580c50e12 0x25fc566810f044e)) (q (w 0x23ec26189770652 0x1dd43bd88a90ed6 0x19ac1658b3d15b2 0x212c42f885702fe) (w 0x3841a78341069a 0x21ac433885b06c2 0x17342108818883f 0x2e8c22c48198b32))) (q (q (w 0x116242dc7dd0f4e 0x19445a98a0d001e 0x218c134809d0dea 0x20bc3bf88a9132a) (w 0x197c41188fb0d32 0x264c41487a706c2 0x133c527882d0fa6 0x216e42d8828813b)) (q (w 0xd8427d8c310139 0x219c070888110ba 0x276435841f01e6 0x2e92079c3cb1755) (w 0xc7c5db441f888e 0x21d4082809d10c7 0xb6c05082ea813b 0x1f9447d8bae9327))))) (q (q (q (q (w 0x2d4c4c54a0d8c0a 0xf0404d845e9317 0x28ce22288e48783 0x220a566c5d71769) (w 0x141c34d409d813a 0x14344be46698cd2 0x2cf62868bc695d3 0x32125d1c3bf08c1)) (q (w 0x3ba203cae7080e 0x5410e40198032 0x2ebe26e8a3c974b 0x1a6a5fdcbf91971) (w 0x210259ec699167a 0x1ddc1cb4c05813a 0x32e620a863c98b3 0x202a68dc90b0731))) (q (q (w 0x167452a4d41852a 0x353e0038bac94ab 0x3ba398cb530e61 0x1de444c871514de) (w 0xe72537c5370eee 0x109e153842713d6 0x1df43e9818514dd 0x30ac268809715b2)) (q (w 0x21d4602834f1096 0x144c3db873893d7 0x141c57e8b3c8f6f 0x248c21388fb117a) (w 0x197c26787750eee 0x6141518881172a 0x16ec65c442790a6 0x1a6434385370bfa)))) (q (q (q (w 0x220443e865f099e 0x1df447d88bd0fa6 0x61446687750eee 0x197c4614427884e) (w 0x1b14213884094df 0x1a1a213c09d13d6 0x217a362c3b910b6 0xd6c42dc84b067e)) (q (w 0x250c3898b3a95fb 0x2bf657e80971102 0x2bf4426833d109d 0x243c527484d86b6) (w 0x61414a8881099e 0x109c420884d10a6 0x215a213c09d13d6 0x29bc440484d90ee))) (q (q (w 0x7bc636484f9082 0xb5418883050f7a 0x242442e8d530a06 0x614440865f099e) (w 0x213c1a983611082 0x109e04e89eb084e 0x62427c7bd1a29 0x9a45f040198132)) (q (w 0xe4421349eb84ca 0xd0c42544278d26 0x29be052884a8687 0x217a57ec3411101) (w 0x2c044bb4b3d8596 0x2e563ba88a90ed6 0x2f863bc87151675 0x23ec57d8a770d31))))))) (q (q (q (q (q (q (w 0x60437a4a779152 0x2f865f08394980b 0x1a22213c42710e9 0x1db445e897f0492) (w 0x2b7c11842498cbe 0x10f408b4cb9964e 0x16445564d538956 0x2e142bf4d578aa6)) (q (w 0x2d2a5c2c3cf1476 0x2f2a6adc5d10c0a 0x13243454bcb8b1e 0x357e21c8cdc9abb) (w 0x215c6b0c34b1095 0x1f744ec88789ac7 0x29826b2c6891052 0xd2c42b4d67892a))) (q (q (w 0xb5445d884a9ad3 0x35ae2cb88529177 0x239a6b6c50f10d9 0x200e1e78a0d1006) (w 0x181414a849510da 0x181414a880291cf 0xc1c2908bb89007 0x3441a08a6116ba)) (q (w 0xe44473880310da 0x15d41ea84270d26 0xd3442b88531ad6 0x1e2c030480385aa) (w 0x106c1da802300b2 0x1e0437c8d47006a 0x182c384870d0e16 0x30fc28785110186)))) (q (q (q (w 0x23ec24c84810d32 0xf3c21c82ed0f5e 0x18644b887c806b 0x23ec61f40c39006) (w 0x2f2c0d487a303c2 0xbac0468c81139e 0x24f4640441b90f2 0xb5424a80d11a92)) (q (w 0x239e3358c929007 0x116245ac17b1169 0x32a2506c4db077e 0x2b2e1dc85c91596) (w 0x2cae26e8b2b11b9 0x2340548c911095 0x2f2e24a8d509773 0xb544368bb905d5))) (q (q (w 0x109c43d8bcb0cbe 0x7d41a08c8e9773 0x220417582d51902 0x1a4c1c88bb910f6) (w 0x136452b4bb985aa 0x2eec36f87889797 0x1e0452b870900b2 0x166288850f0872)) (q (w 0xf241f6842b1741 0x21f435e85e7190a 0x21ec2c7859310f2 0x1b7e01381088793) (w 0x175c41487dd13b1 0x9342b24ba19292 0x305422f424d93b2 0x19346ac83289777))))) (q (q (q (q (w 0x30562b08c170c9e 0x2f1a647c65f1655 0x4440a884250832 0x1e74194869b0c66) (w 0x1dd43bd876b11f6 0x1162481c66b1206 0x13cc3484d51826e 0x35be60e83f11ab3)) (q (w 0x1db43ed824d064d 0x305a126c3b90aa6 0x1a2441487a70fba 0x2b2a6b8c5c90772) (w 0x4640454acb8b32 0x2ca423040d381a6 0x237426e88290f4e 0x87c0f380a51096))) (q (q (w 0xb54175808d01c2 0x6c0098ab2814b 0x2a42009c0370396 0x22fc46e41198546) (w 0x2112559c8f31523 0x2eba422c33d067e 0x8450e4b2982ee 0x1c640744d738302)) (q (w 0x2a2c23d80f68e33 0x13241f440f79986 0x2f405c860b09b2 0x22f466186990d16) (w 0x1ddc45488fb10b2 0x298a1f4c65f0eea 0x208c4548cc301c6 0x38e264843b0d16)))) (q (q (q (w 0x22a442c8cad1985 0x1e6c2cb888e90b3 0x1a6441e88390ed2 0x1a2c26c891b0b46) (w 0x38c42c8823130a 0x21540b886fd0f92 0x14b41f48b110732 0x38e1b0865f084e)) (q (w 0x6221f4c0250429 0xe64304814b054e 0x1dfc34c8a2d072e 0x197c411882f11f6) (w 0x20bc3a383e890b3 0x32b60d781e29517 0x8042b44d75864e 0x20a445487dd15f6))) (q (q (w 0x197c34489ab1046 0x28b425487928403 0x23ec40483290d32 0xb2c32f88a90ed6) (w 0x18442d385669aef 0x1a6440083c50392 0x1f7437e86f50e62 0x60414888a911f6)) (q (w 0x32cc411882902e2 0xd8432f8689176a 0x1c543a08aaa8acf 0x2a144e8873e8e63) (w 0x2bb24e8c59b0772 0x5c457b4aab95e2 0x25c38c88dc95db 0x30641fa471982ee)))))) (q (q (q (q (q (w 0x2b4c58883e5149e 0x1dd43c3882310aa 0x2bde6bb83f5804a 0x2bc437a8b5517b5) (w 0x1dfc375874710aa 0x35e62dd898497b7 0x28b26bdc2730f25 0x1e4441e83e108f6)) (q (w 0xcac1378aee88f7 0x1d2e36886cf0e96 0x2f2a23fca5708fd 0x1a6461f805b0b46) (w 0xe644c28a4f145a 0x1dfc45e8837072e 0x2f7c3dc87b111d6 0x78a02dc3610cbe))) (q (q (w 0x1cdc4fc82f9059a 0x208c166c6e11152 0x2ecc4a489eb0536 0x23ae05e83610cbe) (w 0x224a577c181032d 0x167c48186d70ba6 0x19ac34c86010eee 0x202a2e9c77511f6)) (q (w 0x1cdc0f046d793be 0x2f2e0b88c0483c3 0x175c47581711769 0xe644f58aee91d7) (w 0x27ae1b0865f132a 0x1a6460c84d91af5 0x23ec45e8a3f05f2 0x27ac3ba87771152)))) (q (q (q (w 0x26ea4f5c3610cbe 0x1a1a4ddc177012e 0x217a51fc4d90baa 0x333442b833d1526) (w 0x21f442986050b2a 0x2f5c5274a939102 0x35141824aef90aa 0x217c42e82d70626)) (q (w 0x2f5e1a9835b06c2 0x23745efcc271ac5 0x197c1cb8777117a 0xa8c420887b17ae) (w 0x7925ebc8531526 0x1d1c545802515e2 0x2ac439b859f105e 0x309c417877f10aa))) (q (q (w 0xd6c1b08363109a 0x309c6b441e58546 0x7941cb8777117a 0x197c55982a31096) (w 0x2ac655c80ec83cb 0x214c5eb8a9303c9 0x9620f2c88110fa 0x4cc3688757035a)) (q (w 0x323c531800f0126 0x1d646a384dd0cbe 0x174426e882f169a 0x215c425829d184e) (w 0x21b421c833d067e 0x217c42e83111006 0xd841ad84271082 0x2ee2007c1e506c6))))) (q (q (q (q (w 0x6c44084757863e 0x2bec16588f103c6 0x217419e885f12ee 0x1b8438587370eae) (w 0x182414e884110ae 0x1dfc5478699072e 0x5ec0b788a911f6 0x237451e8823105e)) (q (w 0x6c632f81ff09ba 0x2f7a401c33f1095 0x269c613485990b2 0x6c442c49a7853a) (w 0x794213852d001e 0xe7c14e8872801f 0x5dc46e882f0efe 0xd6c32f885f1006))) (q (q (w 0x269c6b141b1801e 0x21f400781b11652 0x3a20d8c881001f 0xe7a0f2c177012e) (w 0x28f6153885982f6 0x132549cc2b0361 0xd040d84ab981ae 0x2f5e326845e9653)) (q (w 0x6e25efc59f10a5 0x1acc2f841b984fa 0x17c624a8a5084fb 0x3d2528c1991895) (w 0xb8406940f585be 0x245e16f891681a7 0x353a34ec5910d39 0xdac3c24c0580a2)))) (q (q (q (w 0x309e18f8b7e8f0b 0x932009c3bd0025 0x254009424d8b1e 0x312e3138b288027) (w 0x46442083131771 0x2ca442f866b1526 0x28d208cc8530c4e 0x2a4c1cb8c8f853a)) (q (w 0x1d5a666c6270362 0x1dd447d885f158e 0x189c5948119199a 0x172c5dd41199082) (w 0x75c10245cb877e 0x81647d88a90c12 0x28d40e982cb0ba5 0x25dc03e8afb0362))) (q (q (w 0x1dac19481111152 0xa8c1cb87750596 0x217c33586271526 0x174e08c885d1896) (w 0xdc26d809b027d 0x1b343c08d47045e 0x78c39a87370e92 0x6bc03e85a90222)) (q (w 0xca45648ac70d32 0x1c9c57d8977064e 0x1ddc454876b11f6 0x19ac2e98ccd0eea) (w 0x2a4c42e885f0596 0x46662581190c4e 0xb2c3358d7515f5 0x8be32582f483c7)))))))) (q (q (q (q (q (q (q (w 0x4643138abf0361 0x6c631381b08233 0x117460b843b0abd 0x7040e488990fb6) (w 0xee459d89d10e26 0x2bb20e0c0970b36 0xbb457a8aab0e6e 0x217c40a81188393)) (q (w 0x940e4455f9896 0x6c42af8abe8393 0x174e1ad8c928abf 0x21ea304ca9b1925) (w 0x1dd447d8609137a 0xb540bb8097073a 0xd3442b829d0622 0x6c42af88530ba6))) (q (q (w 0x6c41a7884b0232 0x23ec5af89f8873b 0x79455f45d39152 0x18142e987110c13) (w 0x46405e836110f6 0x21b40d8839d10ba 0x1c4428882cc8c0b 0x79455082a70526)) (q (w 0xd840bb80971376 0x2afc08c80bd0872 0x6c443686050aea 0xa4e1ce885d0abe) (w 0x2782153c75f03c9 0x312c42f8ac71062 0x21ec42e83610232 0xb360d88abf073a)))) (q (q (q (w 0x1a6c08887b703c5 0x23ec2de83291592 0x27843ba88a90ed6 0x312c42f82cb0cd6) (w 0x14b41b081190abe 0x11dc1ce885d084e 0x2afc16685750526 0xc4418341198362)) (q (w 0xa4e1888c408363 0x325a166c31113dd 0x21e21cec14d00fa 0x2cac1dc855f902e) (w 0x21b4302c43908a6 0xd4c16b83131396 0x210461588810cbe 0xd6c42f836110ba))) (q (q (w 0x1d261ad885f1006 0x359c46e850312bd 0x352405483d51096 0xc4c16a8427092a) (w 0x197c30247578cbe 0x200c420875710da 0x15d45dc475f8e92 0x2104189875f0f6f)) (q (w 0x17542b0475f95fa 0x210418988ba9063 0x217c33588810c0a 0x157e5d0855e8c0b) (w 0x21b2302c75f0c09 0x21043a486050eae 0xc4c3db46059102 0xd4169824c8eaf))))) (q (q (q (q (w 0xc4c0618d6b10f2 0xa54436866b1082 0x214c53987770eea 0x351c39b841a806b) (w 0x30e1cb8399051e 0x11641fd85c500b1 0x1f6c60a8a3b187e 0x1dac3d788fb1132)) (q (w 0x210406187750eee 0xee41e784390cd6 0x23b46af405990f2 0x225c1e480590d36) (w 0x114c436803503fe 0x46443e84270d26 0x210418982d505da 0x17c201ac87b0cd6))) (q (q (w 0x2d74141838f07aa 0x28d401a80d11396 0x217c3ab8605157e 0xe4416a83130ebe) (w 0x210421387490d26 0x262c1e08a56806b 0x330a02cc6f50872 0x65a061c9b11112)) (q (w 0x1c2c02c80c30abe 0x30fc4ca860b1a8e 0x1dfc3d386990d36 0x20bc41488a911f6) (w 0x23740b7817b1046 0x4642298baf09ba 0x21ec40180598cbe 0x117c006813c8187)))) (q (q (q (w 0xb3c5a981170136 0x169c28984391022 0x1c843ff861107ce 0x1be402286f50f86) (w 0x1a6434d899504d2 0x23ec3bf872b0f4e 0x5ec411882f1052 0x2ebc26e88dd02de)) (q (w 0x197c213852d0232 0xc8c06185751006 0x30e01a885d0e92 0x1646b184530abd) (w 0x16601a885d0e92 0x1a644ca826514f5 0x23ec3bf8afb12fe 0x208c41788a90ed6))) (q (q (w 0x2ebc46e816f02f6 0x4f6165865f0232 0x6243bb876b0289 0xa6c14782491046) (w 0x175c5d98949176a 0x4f46b1881710f2 0x14b43a4845300b2 0x2174165865f084e)) (q (w 0x166061885f006a 0x1f644ec824f0ac9 0x351c38588f10e3e 0xe5c4bb8c3f159e) (w 0x1ddc3b088350732 0x154c126858f0772 0x212c473889710f2 0xb2c1a68857069e)))))) (q (q (q (q (q (w 0x46443e834110be 0x26c0bd813e8187 0x136c01c86d10dfa 0x18443c987fb1002) (w 0x74c2d4810f0222 0xca434c869b02aa 0x25dc57d880912fe 0x22a43b588fb0e4e)) (q (w 0x46456b87750eee 0x1cec400413d8596 0x9cc2d481e30c22 0x23ec57d897f0d32) (w 0x51616588a90ed6 0x144c4bf84391a85 0x18441f385a90b4e 0x78a0bdc6990d36))) (q (q (w 0x5ec41e87690ee2 0x1143e488010e72 0xe5c0b7828f0dfa 0x5143ba88b50732) (w 0x212c473852d027a 0xb2c1a68857069e 0x109c08c834110be 0x217402c88810186)) (q (w 0x1b7201ac749006a 0xdc0e583c5002e 0x1ce436680450136 0x1de445481e30e6a) (w 0x25fc11482270eea 0x2bc59840178596 0x30e2c88cc680b3 0x41634984970209)))) (q (q (q (w 0xbac09ec6591705 0x62614a8bb282f7 0x25320e9c0ad02f5 0x2edc435413d827a) (w 0x926420803503c7 0x9a60568c2710a5 0x173453988c50ad1 0x151a1e0c59b038e)) (q (w 0x1a3c31984c1082a 0xc9c36d83288793 0xcf442f82cb15f6 0xf242e785d110ae) (w 0x28b434c85030c02 0x23ec10288bd0f3a 0x1ddc3bd88a90ed6 0xa8c1b089950eea))) (q (q (w 0x1a4c34286c30cbe 0x152a102c3910c4e 0x6542788775164a 0x1b0c102884b072e) (w 0xe4404e83610d0a 0x167c15186270d26 0x18a40e889b4840b 0x1e7448182f30d32)) (q (w 0x19ac45488fb0f16 0x1dd43bc877b0596 0xd3c4ca885f1096 0x13bc23a83b30682) (w 0x21ec2cf82051102 0xd8405682a31202 0x1a4c1c8885d013a 0x154c3ad89b0840b))))) (q (q (q (q (w 0x246c26682748793 0x1143ff85d50b86 0x22a4446871e84eb 0x1a241008823040e) (w 0xcf442f82cb04ea 0x11bc23a84370766 0x62442b865f015a 0x5bc5888b8b132a)) (q (w 0x3da100c3610732 0x28b434c86110b22 0x22a43f288fb0e8e 0xfc4411882f0b42) (w 0x130427184ed149e 0x5bc02287ff0402 0xd841cc8b8b1622 0x814349885d013a))) (q (q (w 0x24941c8831f020a 0xd443588410626 0x35da07bc65f0492 0xcf442f82cb0792) (w 0x13041fd846f086e 0x22f460c868b0d12 0x2b407b87750eee 0xe4418f8105040a)) (q (w 0x62442b865f10d6 0x2494189885d06c2 0x3de01a82491082 0x3582100c0a30009) (w 0x24940c4885701ee 0x2104189885d06c2 0x1ff444840f78492 0x107c27786bd183a)))) (q (q (q (w 0x16e414281fa84eb 0x340211cc23905c6 0x11bc23a844718fe 0x35b21f3c86b015a) (w 0x26c40eb87931466 0x1a3c4ba85db05e6 0x23ec45e8a2d0d32 0x29cc3ba87771152)) (q (w 0x1684460865f06c2 0x130427184ed07e2 0x21f413a888107ce 0x1a4c42e809d040a) (w 0x21ac0568391020a 0x9d444080f710f2 0x41404e820510fa 0x2b4189831f124a))) (q (q (w 0xd4124886b1082 0x1e5201ac6930722 0x2ef434c409d83c2 0x416680846c81ef) (w 0x78632a867f0d02 0x3072102c6950af1 0x1af45734249888e 0xf9e2718d2484eb)) (q (w 0x22a42e98c8905f1 0x175c4cf441b817a 0x128c21f847c883f 0x14d43e883e289b7) (w 0x28bc26286e28a6b 0x169e5f289f88abf 0x22922e7c7af19b9 0x22a416445d3852a))))))) (q (q (q (q (q (q (w 0x17bc32242c991f6 0x18062248b828be3 0x2f445487af0b4d 0x15662ac85788b4f) (w 0x1fa420b842317e9 0xf3c2cb855f0a6a 0x17a42b544238a12 0x157e4f882ea8a6b)) (q (w 0x10a20f0c1e1170d 0x3582214c6e90f3e 0x181642b856b82ee 0x1dfc05b8c5b08f5) (w 0x942ce83991786 0xf8459786888c23 0x202a314c3b70baa 0xe4c302894917a2))) (q (q (w 0x21ca1c9c035004a 0x71c2e946058312 0x1674440839310e6 0xd4429802510f2) (w 0x214c43c88810c0a 0x1f9410284988727 0xcf442b89491046 0x163c2a98311079e)) (q (w 0xb741a982cd10f6 0x814427886c840b 0x816188888106a6 0x15840e183b70139) (w 0x30fc4fb8c710c16 0x21ea04ec5530b1e 0x143c2fe809d0b16 0x23ec3ee8a2d0d32)))) (q (q (q (w 0x252441188290fca 0xf4c19e88570bae 0x7fc440865f10da 0x1a455c409d85da) (w 0x1266188829303de 0x126443d8ba110e5 0xe06188838105ba 0xbac0538c650009)) (q (w 0x2741c0886b0b17 0xd40708311040a 0xe4c43c82dd1102 0x8160bb8802813b) (w 0x21e44398035159a 0xe0604e885d1102 0x1dfc23d81550a25 0x1efc5e583991786))) (q (q (w 0x28b42ea85c30f02 0x167432f8d65187e 0x5561dc8b39004a 0xe645e1877f08f5) (w 0x260c577439386b6 0x1dfc3ed88bd1622 0x10541f287910f12 0x13641c9816b0a92)) (q (w 0x345c28185110982 0x126c21c8a2d0d32 0xd6c32f80e110da 0xfd447d8453004a) (w 0x22042ce83b91672 0xb444494393806a 0xca451f8c1900fe 0x1ddc08a88bd161a))))) (q (q (q (q (w 0x1b5203fc3991786 0x1be41e8860d0c52 0x144c3e087c30f06 0x60432f8a2d0d32) (w 0xe4c23b807f02e2 0xfd43b588fb02aa 0x197c40a83b91672 0xd4012859d0a5a)) (q (w 0x217c1ad88791102 0x1c14308407f8702 0x306452784a308f2 0x1ddc47d88bd145a) (w 0x197c1cc8bc30eea 0xd4436802506b6 0xfb4341865a82ab 0x12445d583cb07d6))) (q (q (w 0x293c2608155088a 0x15ac1cc8777117a 0x1a4c16a807f10d6 0x220401a818910ae) (w 0xe0442f835b10f2 0x170c57b407f85da 0x38c2b38b390baa 0x1eec2ce835b0772)) (q (w 0x215c2b5815481c7 0xd443c835b0312 0x22041c0885f10a6 0x1dd455e884a8313) (w 0x124447283939222 0x38c4358189088a 0x214c03f885d0596 0xd6c43c8881006a)))) (q (q (q (w 0x1d2a03fc38110be 0x252428880910132 0x1c145168699125a 0x1dac47d8899117a) (w 0x10e432f87750eee 0x183c13280f681c7 0x163c5d083cf032e 0x50a07bc1190cbe)) (q (w 0x214553802900c6 0x21ec14981ef0442 0x5ac0c0828b01ee 0x38c5698399072e) (w 0x21b421c8d170982 0x2ce40ff835b01c2 0xd41dc8b2d1096 0x18e16a83111102))) (q (q (w 0x1ddc45e89491ad1 0x30fc47c8c0e81ef 0x154c2c78ba1032e 0x8820c4c1190cbe) (w 0x62443d849917ee 0xe641cb81810516 0xd6c07080f715a6 0xee4596884b03fe)) (q (w 0xb541888881006a 0x2b4c4f5406380c6 0x2f402d80e311d6 0x2ce4596811906b6) (w 0x17545ca40e38772 0xd6c32f8bb50732 0x144c3c240f78596 0x65c36a82650f86)))))) (q (q (q (q (q (w 0x208c4a48a3f1832 0xd6c32f8189028a 0x30fc0a241898232 0x170c3ba891b11f6) (w 0x62465989950baa 0x38c07b81710302 0x2cb459c806310ba 0x197c01a81190772)) (q (w 0x18e0ff888106b6 0x11c1c78aa50605 0x8640de80290466 0xbac053800503ce) (w 0x2a6443e40e385aa 0x1a4c071828b0572 0x2fdc67540e390da 0x140f38309071e))) (q (q (w 0x24440538351109e 0xb5422284911662 0xb544b183508313 0x3841c8831101c6) (w 0x21ac440835b006a 0xe0442f807f00c6 0x622071c8790a5a 0x1a4c1c880e30622)) (q (w 0x14b4031886b01c2 0x21e41c0885f00fe 0x12a467240e3806a 0x26145278abd145a) (w 0x1dd441b83291832 0x22a43b1876d117a 0x6261ad865f0ec2 0x31cc24882c90725)))) (q (q (q (w 0xb2c0c489f910da 0x18c43580e310ba 0xe0442f835b00fe 0x21e444080350a5a) (w 0x21b469f834280c7 0x21d432f841f10ae 0xd4440887900c6 0x30a464c80ec80ff)) (q (w 0x3254385882f0dd6 0x940c28b8912a6 0x2bd2071c36306ca 0x1c543a08c950542) (w 0x38c3bb8779117a 0xbb4012859d030a 0x214c1b1836506a6 0x38e23b82dd006a))) (q (q (w 0x212c32f841f1ad1 0x1fc071803509f6 0x21e4031887510a6 0x2ba4063407f9102) (w 0x131403b80e39602 0x293c614870b0baa 0x22f438a8c61130a 0x1ddc3bc876b11f6)) (q (w 0x23345e184770eea 0x217c1ad815509f6 0x21e432f82ed00fe 0x18c43a81851102) (w 0x1fe01a8853004a 0x21741b084fb1ac1 0x214c20f885700fe 0x220443c865f006a))))) (q (q (q (q (w 0x213a03fc06310ea 0x230c01a41558622 0xc4402c41898cbe 0x21ac27d884b00b3) (w 0x27442f835b0312 0x1fc03188751102 0x3dc2838bc480ff 0x2b3427d887310be)) (q (w 0x61403f885d06c2 0xd443c806310ea 0x1fe40b80639102 0x276264843b14c5) (w 0x1bac3a38aeb01d5 0x8340d7825481ef 0x4dc3cc86d9037e 0x293c5fc8bcf0bb6))) (q (q (w 0x3bc5b08189930a 0x1d4c45e87150e82 0xe7c05b87770ef2 0x944408177143a) (w 0x88614a803510da 0x196a0f0c49103c1 0x7841f382338cfe 0xcfc4258221088a)) (q (w 0x18c19e885705ba 0x1a5c55b887a83c3 0x197c43683d30846 0x13046718a248443) (w 0x11dc2228c9718c6 0x30a404680770442 0x1df447d87150fa6 0x2c4c50e87750ef2)))) (q (q (q (w 0xa540f08875030a 0x2204070833d10ae 0xb7401a802505da 0x1fc031836306ca) (w 0x317c3bb407f90a6 0xc8c4268a7303c3 0x220403f806310a6 0x83449a8d5480ff)) (q (w 0x1e62110c1bf15e2 0x96212ac5db0b8e 0x137c09b87990b52 0x2dc36c82550d1e) (w 0x5dc5b08a1d01de 0x1dc0c44265852a 0x945b08bc301de 0x1ddc45e8753052a))) (q (q (w 0x29cc3bc87410e2a 0x62601a81771102 0x271c00c80910db1 0xd0e2c1887a8607) (w 0x1e041818bcb187e 0x17f41fd82550442 0x26145278bf90a1e 0x1c543a08a2d0d32)) (q (w 0x1ddc3bc88fb117a 0x9414a8ad70eea 0x1fc42f835b10a6 0x230401a88810cbe) (w 0x21f4031886d07a6 0xcba1b1c86b0232 0x945e18303022a 0x89c4be8326822b)))))))))) (q (q (w 0x4540b88bcb0a26 0x13243cc87810f7e 0x26145278bf907f6 0x1dac47d88bd0e2a) (w 0x2b5c3ba87770ef2 0x197c1ad88c3102a 0x21f41b184771182 0xbb4031886b0232)) (w 0x1fc42f803510a6 0x3039102 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,222653386473476),(4,10920940892388331929605),(7,9298239946887560601665),(9,31435797993660752312082437),(11,240229400484477347478007674445311615021357293784768530),(12,10330559509787811454981),(21,7969822194543208087700),(26,8523358232),(34,222654191878160),(42,29015916919841163728584713),(44,117110270664861),(45,314474552710770686071442694169),(46,49183545452349637686311109377847992348),(48,16980418672),(49,138553766961217),(51,65288783485265699161686164),(52,101166412513425),(53,941353489002733713),(56,77380144857966263905427660),(63,9298001286896521568321),(64,130869245464505973024653331),(66,117658147291287),(67,963870387829194903),(68,137450900086931),(78,563017029738209300),(81,990910679572750483),(82,567032155332675946888221597721),(85,117108257234972),(97,4612235514213554298921),(103,8191327264457341788313),(105,7748456757111532191891),(106,999917328065290387),(108,549710364954037452123745222802),(113,19184747925776923051559818709602274962649059334133490458484754),(121,8412706208291262996684),(122,8523251546599267180693),(123,71948319382823120852860101382138658824),(124,55617081717386495095152791),(126,10805747849),(130,70730610047153344981147858),(138,20540601902116840728627296301795118769689212801743071528321049),(140,69826572361793),(148,1004422576154566802),(158,8412688192240398573716),(162,8376949639954488399999990738903080),(170,118210252169385),(177,16845832340),(182,85837127659277656353087508),(189,1026939476591968404),(190,129660873038216801711955976),(193,10330613552982870114321),(196,76167012401484423892377629),(197,123706736386205),(198,106114550341785),(201,55616823408919120069165201),(203,33851730937318615227285520),(210,1008911880453062808),(211,860289793879400594),(213,108202698242201285109784611),(216,855784546461098134),(219,124825206662251983023669283),(220,100067035119783),(224,34155881029257868720971801),(228,3300891437206360697613675341399190738450063385),(230,1623493642814782324740),(231,3689546993468761587716),(233,1026939476591968409),(240,176486985228413),(241,12349284436),(242,10330559522981749661718),(256,990910679572824217),(258,102808699543577),(271,101166412513432),(272,732932441648339043889036156936),(278,119686976898087566174306320),(279,1396183508611162134),(281,129206710657202),(282,1058443780578132131),(284,619041354937053045945206636707),(286,128654404575399),(292,1139543212782428371),(294,8458066893225898679792726897475629),(298,1837537374759501869),(306,284377164837074913618037022991875627580379962007560200),(308,14295441448),(314,9335178533710396661980),(316,12819243169),(318,1148557008570163405),(324,71939609518613187676946601),(329,1040432131183288470),(339,210469454010727375066166927382),(340,208915598770235),(341,97318390276254),(342,132503030833310),(343,58337460022481032725184665),(344,132503030800542),(355,72542633555360055442088102),(356,1022603762377029074482115338295),(358,1040435979809603753),(369,129205166981283),(370,1532083),(385,9298113876887205830721),(388,828762948696850591),(417,15973531750),(436,1783460091014864912),(440,1765480877145907216),(462,3173083200348500451344),(480,34155880952696676465090601),(484,302088503152099495923960660009),(491,871613154393576503571420692549),(500,10920940892388331929625),(507,1531270608053706772),(511,128452353245149422426816524),(515,9445872513900143747284),(517,15302434957),(520,15369609357),(525,1022608295221289510076091392025),(526,34156065550755547924774942),(527,309521885785522502704942096409),(531,123153825833025),(532,33853465088905123471802384),(545,14757800630218742456338),(551,16779010195),(554,4612235513113774563369),(555,4169401056555820195865),(561,125908645748947),(562,1062975420973621459),(563,116012168552597),(575,6936898553258594094173236882489360),(598,124826092304153396034289690),(603,122610245058738),(609,124826276785104381853261853),(611,12987079838376621506589),(621,1540282205959020614),(624,32040076413534074370097180),(640,9298154428528259072029),(642,32040113316027771239383056),(663,37783433354953239219109968),(666,132506520756420),(684,13208364211565901963334),(687,1031443625975152818),(693,95112118149145),(709,7859141738348965863576),(723,15237402456538739040281),(726,129359564199774646644260906),(729,8744815141316914987162),(731,1130532711032996003),(734,1396148323769114649),(741,7221379652282700511306904238661652),(743,1860043277261791314),(754,130307497607341),(760,9445818447612454764717),(761,11437553339481406758953),(768,1026939476591673491),(769,2292187135104995111894308496736260),(772,10331316138716680101910),(789,37783433377478385121165392),(792,13577312605487772475433),(809,1544801748974714930),(820,1720444883154198590),(827,108211478892378172973981734),(846,13208364209366676987945),(866,37783433354955438108090404),(868,886468435123296013548869959702),(869,9445602264932320223377),(870,216056316706820),(871,27202085455049552476389380),(872,218255339962372),(873,220454363217924),(875,2190757759250437683544417194246152),(876,224852409729028),(879,65288783422205408773832849),(880,217706389553168),(882,3481897),(883,3514709),(884,213858098855952),(885,3547417),(887,3219725),(888,386576056485746841128533113405176614617092),(889,4169428086951154196500),(890,215507366297616),(891,128451320029296518781566984),(892,220455168622608),(893,129661279064764051601522700),(894,224853215133712),(895,128452869835063674763231274),(896,130568490019389275818967082),(897,1022575348745992497062811754541),(899,314466089934858442595176390699),(901,3252503),(903,3350807),(906,3449113),(907,30527148017367840857464854),(908,37783433251352851240919062),(909,1711436586065731685),(910,3219739),(911,1860053722890649650),(913,155588009607244),(915,3416349),(917,3547421),(918,7121298996998347890838),(919,1896082519909613618),(920,1042401130417969196137072238600),(921,1441214009675620369),(923,3252519),(928,3449129),(929,11843273600171703156777),(931,3547433),(935,3350827),(937,3416365),(938,309516445619203623138613297164),(940,3547437),(942,1876077),(945,3449143),(948,3547447),(949,3383611),(950,3416379),(952,3547451),(953,1139532766214004890),(959,3547457),(960,216061149134924),(965,3449161),(966,3481929),(967,3514697),(969,33854018603831622046941230),(970,217710416576588),(971,14093884496544566960190),(972,224307486343244),(973,3481959),(974,3481969),(976,14130669882906021011494),(978,37782068178780597851987990),(979,3449173),(981,4612172453921891262489),(983,3383639),(985,140203907670214),(990,855785096552456355),(994,120409073926299),(995,1130522268021588116),(1001,3514721),(1002,4605276767211846636697727248482646512569040900),(1005,3416421),(1006,3449189),(1007,3121509),(1010,3383655),(1013,1067470223769706644),(1016,192967377928208),(1017,9408924974859540627601),(1018,940872212958121492495670321182),(1019,77077913344507014825640081),(1020,14462751817976563679278),(1022,1130524467246309524),(1025,1531932),(1028,1396148323769245737),(1029,10920927381589718278152),(1030,279807093712985200343967465501),(1033,8855234388183685071007),(1034,38386531012023421044498457),(1035,1876180),(1036,13577312600539970150445),(1037,89464347821972611783745544),(1038,111225344855152482161369129),(1039,1531274456545263621),(1040,38385571736276898901295112),(1042,4612172460518827106333),(1043,1581180),(1048,107599010100150317097787460),(1049,1015872),(1058,12549718044),(1060,107598235323386772274356229),(1062,475180),(1063,968378385838825641),(1064,626473528607690908850982633620),(1066,1441187617638129681),(1068,1441187618107924497),(1069,475164),(1073,14295572633),(1081,1531948),(1083,1417274),(1090,12986944727088997072925),(1091,103374594981762692249214998),(1093,108203030288100962167349295),(1094,1396170314471628838),(1095,886458763938104537795170590761),(1097,3911115109376611991556),(1098,864796144299327633),(1099,16980517093),(1100,3416405),(1101,1445706063625732116),(1102,1396198901773951026),(1103,3481957),(1104,1697253593662491852804),(1105,47189459978138878384724701075998933008),(1106,31434469602905265302405128),(1107,12282175636),(1108,3383607),(1109,2629943),(1110,31132238197548901095252000),(1111,1878070871991263261),(1112,16778936503),(1113,828759099802067089),(1115,14295687321),(1116,77380144799411771899379857),(1118,3416445),(1119,3121473),(1120,16175112236),(1121,37783433305407044301864985),(1123,209461327675424),(1124,1153054011597389873),(1125,792359005287492319596255887392),(1126,1441205211435089945),(1127,16175112365),(1128,63144820948320800601846590331817443373),(1129,1711498158918287452),(1130,12987070831177568092189),(1131,208922041360492),(1132,12544348967910376710164),(1133,7932955736791659724947),(1134,1711436586065502237),(1135,3121467),(1136,34154552665510234506338324),(1137,999917878962200774),(1140,137453652058290),(1143,127006882062505),(1145,11806425149668885504025),(1146,12987079838376689066016),(1147,100065961246871),(1149,3383679),(1150,12986944728738130567197),(1151,14161477780),(1154,3121521),(1155,968391031162069145),(1156,4612235510914550038560),(1157,2892097),(1158,1445708813008863264),(1159,209461327560736),(1160,1013428677710069917),(1161,15772459181),(1162,2398355982999064150038),(1163,8523359633541422145688),(1164,25993897523213369436422148),(1165,3911115109377417396240),(1166,14093884496543291498551),(1167,92919873732657),(1168,2548009),(1169,38387896215219308503482400),(1170,12416393256),(1171,959364587500781715),(1172,12581233460404688822340),(1173,9408852906269715611798),(1175,990912329042010260),(1176,309519166034501308108228821040),(1177,106114751733918),(1179,140200551833744),(1180,869295345141883030),(1181,2924885),(1182,828762948092846230),(1183,1607853794636169308),(1184,2793757),(1185,1878069770600488980),(1186,208915598639163),(1187,1711436586065633325),(1188,1711437685778587693),(1189,11806208973589176516640),(1190,117109935120537),(1191,1148557009375518910),(1192,1153061709319864540),(1194,1153060609606656197),(1195,9408668240540568117401),(1196,5192853998051396058752934149816464),(1197,9408663734191557648528),(1198,14056991003448674074683),(1200,16980599013),(1202,1148520721666203798),(1203,14093884496543493054526),(1204,9445881521098324631742),(1205,9408979025751650787518),(1206,140200551866512),(1207,11585104753182225391642),(1208,89464347821974261319671843),(1209,13577375657532561612897),(1211,1396185707433091094),(1212,37783433354950489835978820),(1213,37782326356633139330547744),(1214,1720444882952634419),(1215,11585127269531094761514),(1216,1540282755446382614),(1218,208915733127276),(1219,111225344855152483302244369),(1220,28412966877252667945926681),(1222,131403519107230),(1223,132504104607902),(1224,130857387352233),(1225,12349284499),(1227,824254399589310608),(1228,132506923622598),(1229,1148557009375551696),(1230,8449599696438547857613),(1232,6288279868767143998676470635765785),(1233,89464311135655545251635236),(1234,114861087508179586827198500),(1235,4686036006802416975917),(1236,4612235516959917588528),(1237,4612172442925231693872),(1238,4686036011753105244222),(1239,4612194960923368546349),(1240,11437445230550093021225),(1241,12101573072442370629657),(1243,940942028867007175288410570788),(1244,2629913),(1247,3514649),(1248,119859250946199),(1249,3726679198785180246041),(1250,9445818463005819019433),(1251,1261030437799796756),(1252,10330613552983138574356),(1253,7932955736791659724953),(1254,1531279404817883156),(1255,1531279404482338836),(1257,12544240887016877957140),(1258,10330613566177009647636),(1259,13134590742770135441444),(1260,1603340847884836949),(1261,1531274456680013892),(1262,2924841),(1263,10957852425724612870180),(1264,1441187619047448601),(1265,968375087236694163),(1266,1585329197751697440),(1267,16980598910),(1268,1337604827618082848),(1270,140202431144114),(1273,12986944727638283100185),(1274,14056905430107817787460),(1276,11437373172956055093273),(1277,963870936913961112),(1278,309519165960714329613159235613),(1279,37783433377477285340905520),(1280,4612068869479650795545),(1281,37783433354950489835978772),(1282,1531274456545517588),(1283,16624427273292065200537604),(1284,1531291499445788692),(1285,26296534919090384597680153),(1286,12544240880419607257117),(1287,3800475185030400983044),(1288,32644834507279763577151508),(1289,37782916828106975730884644),(1290,4612235510914080219156),(1291,115460348764943979406581822),(1292,146090526637718666236546646020),(1293,32644797613767974040444964),(1294,2398292919958219440136),(1295,26296534932601183614009369),(1296,1711437685778554909),(1297,1711436584387567645),(1299,12617996332616565383199),(1300,10330424393002091962376),(1301,10330568524683177787400),(1302,1720444885033271358),(1304,131403183644834),(1306,2072620),(1307,140203907670182),(1308,13577312604388730871856),(1309,1540278907021344790),(1310,1441214007527841809),(1312,106115691372688),(1313,7010591510958326538409),(1314,1531274456680013844),(1315,999917878961709203),(1316,99140625102983328589750280),(1317,9445818464105129156753),(1318,1396207697866973234),(1319,208915733127260),(1320,7121204404911619604625),(1321,1153061708111863998),(1322,15385039471619369934884),(1324,15237780787494740516914),(1325,137453047701667),(1326,9445818464106203160752),(1327,9408924974309784903863),(1328,8191327264457341984921),(1329,4612235508165166907412),(1330,9408965508355698909374),(1331,7932955736791659724959),(1332,89464348038150891455676424),(1333,14021056788618216644628),(1334,7748194939520391748891875901423632),(1335,10872856604),(1336,767561209928672056132652630020),(1337,1441187619047579689),(1338,16778936483),(1339,124830113842996743147839543),(1340,32038231518424479794610180),(1342,1531274456545304595),(1343,90673421170501635002310673),(1344,124825391170226766032961571),(1345,105015307264163),(1346,10920981434130827083801),(1347,4685950429615417335854),(1348,13208332683067693391913),(1349,14056887384918955704345),(1350,34156139369251541724037128),(1351,14093884496544566927422),(1352,1445724208050642973),(1354,13134550210374361849892),(1355,1080995317913796785),(1357,14093884491596093177915),(1358,14093884482798926389303),(1359,12544222866021097381913),(1360,28412966863725374375903252),(1361,1008892082800304153),(1362,963857191877664917),(1364,1080995318115123374),(1365,6004321182859828938082193601011720),(1366,107598382910851810972770345),(1367,14093884482798926438459),(1368,693303852728554641983300378632),(1369,309521886228190317278174355481),(1370,32644834507279763107266628),(1372,968374536876777616),(1373,94905178111042243969392659),(1375,2072604),(1376,1720444880603570199),(1377,12101532543345400250376),(1378,13577312604388260708393),(1380,1720444884227678255),(1381,4612235519711112765476),(1384,1441187618846269481),(1386,118789506040538483139428372),(1387,11806488200064876781609),(1388,1441205211435089949),(1389,10847144912193109418021),(1390,10330469437794794242065),(1391,13134568226422339739683),(1392,10330361344806667583505),(1393,77380144799411771899748512),(1394,89464347776934416151093256),(1395,9445872513900143747292),(1398,1783461189653897241),(1400,10920940892388331905032),(1401,15237560097920202006563),(1404,1261025489527668753),(1405,1396185707433091110),(1406,1532028),(1407,1008895386972848156),(1409,9408708773487305965718),(1410,1531274456948449348),(1411,14093884496544365240375),(1412,11437445230550361497641),(1413,1531305793096949828),(1414,126034354072502717410123781),(1415,179),(1417,1441205211434975257),(1418,11806353092075116109849),(1419,999917328869679127),(1420,3726688208735562776580),(1421,1153061708514549982),(1422,10330325317109160247304),(1423,1711436583582261277),(1424,229256563753019),(1425,1585320401322631191),(1427,13134563722822712401961),(1430,4612068861783069401113),(1432,12349530260),(1433,37783433354950489835864084),(1434,1153061709118038183),(1435,37783433377475084706750505),(1436,68725584339012),(1437,10330559522982555000857),(1438,12482699315),(1439,37783433354957087979569237),(1440,107606942218116410311876649),(1441,107599010100150317097525289),(1442,1115653860228999157785186401443844),(1443,37783433336941040000933929),(1444,37783433377478385121165360),(1445,38388006967750141965828144),(1446,4612172457769041264672),(1447,9408852906269715636422),(1448,32644797613773472068378665),(1449,216057726263300),(1450,26295833830209098598187012),(1451,1499315),(1452,38386973832960382815485977),(1453,3911101602428839280644),(1454,100616455266454),(1456,10330361346456203501573),(1457,1130522268021661844),(1458,77380144799408472895103136),(1459,9335079445721561866444),(1460,2941239),(1461,819743653069250706),(1462,386576056485756745253679241136164585996292),(1463,10330568524683647590420),(1464,4612172463818771538005),(1465,13903901439286981683183625),(1466,176480005865580),(1467,3023169),(1468,1441205211435089951),(1469,1715938534814793778),(1470,9445872508951536042110),(1471,1507476),(1472,633901773896604304574244364498),(1473,1026939476592181396),(1474,33249297426088229970690070),(1475,137453383622834),(1476,1441205211434917905),(1478,267426484283635825972804730948),(1479,2793783),(1480,3468402264857574424596),(1481,16624574865259053319356424),(1483,13134644787066249257001),(1484,314470925933356867184874709021),(1485,13208364209916567371863),(1486,5192928283519811308399118393860254),(1487,38386973832963681820024854),(1489,12544240884268099280916),(1490,96768366002185),(1491,124825649627337670324174870),(1492,9335106469518751998149),(1493,990910679707459780),(1494,22971287808256118655918084),(1496,819742003801809045),(1499,14295695513),(1503,4612235519711112724528),(1504,12987070831177568067609),(1505,2398355970353002627080),(1507,38387564236874176417480720),(1508,208915598811243),(1509,1765446791144415257),(1510,14611532742964030554209),(1511,208915598630941),(1513,14500536988059312504836),(1514,14646867932857311076356),(1515,12544231877068844466196),(1516,1769961385082691605),(1517,4828252907403597640467268193899929325864550404),(1518,1540287703248707606),(1519,11275214953),(1520,210469454010695844921174368281),(1521,2535571101913720717392102952157188),(1523,860287595661549730),(1524,12987070831177568526368),(1525,103669226418631031535222806),(1526,31435871713096798380015638),(1527,3837386685925653004313),(1528,16624242828372074685399044),(1529,14462814860124271362078),(1531,11745296521),(1532,208915598762029),(1533,7707625161601091245357957453815838),(1534,1711489362825265260),(1535,1711436585126035539),(1536,15385147566806989971524),(1537,1153054011731345489),(1538,2804112281281264459785),(1539,9445881521099398504607),(1540,9408965510005838848215),(1541,132506923622566),(1542,132504104542374),(1543,13208337187768711389231),(1544,9408852906269715611846),(1545,7010591510957521100953),(1548,208915598762085),(1549,15385147566806989971476),(1550,139104396091610),(1551,139104127590618),(1552,4612235510914549547037),(1553,1040432681274597526),(1554,1153061707440677054),(1556,10330613566178083414036),(1557,16979583039),(1558,11437553315291882373142),(1559,14056563113100126093320),(1560,572025878663061589),(1561,4612235519711247114276),(1562,14295515285),(1563,990910679573217442),(1564,14093884491596093153335),(1565,4612235504316674449433),(1566,9445818447612454936752),(1567,14093884496543895527471),(1569,37782916774054983438393364),(1570,37178306339835773781852182),(1571,9408668240540568248489),(1572,4612194984565418467353),(1574,75566165760667020611002522),(1575,2924887),(1576,9224353939235515285650),(1577,37783433354947741056475161),(1578,36875853451942889156657174),(1579,1076461477823897769),(1580,228702781161520),(1581,3911164656671443402770),(1582,208922578247805),(1585,1585320401322909713),(1587,229256563884124),(1588,12544240887016877957145),(1589,64986884076261718724296848),(1590,1035949974515802274),(1591,15237519572122034954262),(1592,1603340847884836900),(1593,14160674900),(1594,131955422699664),(1595,463918594066292761),(1596,4381530368342878032642343640907921),(1597,4612194978514614853657),(1598,12101573075742717829188),(1599,16175161573),(1600,10872889493),(1601,302086991478316143573624832025),(1602,139104396026052),(1603,9445872506202085826686),(1605,17114816570),(1606,9445881505694423179319),(1607,139095804747825),(1608,4612235505416387403796),(1609,2072634),(1611,25993897577256564964868112),(1613,37783433336941039598608429),(1614,37783433323401100503883788),(1615,1035949974516023446),(1616,1130529965207117974),(1617,1153054011731583152),(1618,309515538592874080033625677832),(1619,141295700803680),(1620,107599010140684363212816420),(1621,138554573095021),(1622,10847144907794861588519),(1623,37782916796572980434305056),(1624,11474424287090700599338),(1626,4612172460517820334109),(1627,26296534919090384597655577),(1628,59156690237917128825461407159616364585),(1629,11437229051169768382483),(1630,37783433354956538223755349),(1631,999917328870719511),(1632,999917329072046233),(1633,11437445230550092947478),(1634,76468358412668694836879392),(1636,37783433377473436244942930),(1637,1581114),(1639,4686036006804966973481),(1640,1711436585461309485),(1641,792728653582663789),(1642,1711436585461456925),(1643,1441214007528112169),(1644,11437229051169701388310),(1645,1711436585461579853),(1646,1540287703718486098),(1647,14647102133782165250066),(1648,139103926198485),(1651,97867944738962),(1652,11806425167262682292249),(1653,6789181034780524003464),(1654,828762940978290711),(1655,10330460425648139870216),(1656,1148550412170936464),(1657,77380661420846271476195472),(1658,128657156366540),(1659,9408979025752724644060),(1660,140201826934967),(1661,9408965510005369086167),(1662,1148550412171428044),(1663,125908377247917),(1664,1053968221517553861),(1665,137453383622839),(1666,137453383336083),(1667,128658230165717),(1668,1148555909394112725),(1669,1148520721598955670),(1670,1085497818029531354),(1671,1148557009174143198),(1672,9445881512302231519422),(1673,1040432681274646680),(1674,968378385838825634),(1676,1062978170289602773),(1677,194068164886560),(1678,1153061705090981983),(1679,77076953929147253691629712),(1680,127006882062499),(1681,140203907670230),(1683,9445818464107209826449),(1684,1441214007528054831),(1685,534855083523274103454310801556),(1686,77380587633869978181869792),(1687,1153061708313092311),(1688,132507057823962),(1689,132507057733676),(1690,1148548761561784510),(1691,9445818464107075682480),(1692,76775312806084401725513891),(1693,4685909891719199416349),(1694,14056905430107817541668),(1696,10920927390935567114248),(1699,1783461189653897245),(1700,65289927187904619238072468),(1701,97867676278827),(1702,1720506457818644542),(1704,102761830983068565259853837),(1705,10404346509174138716187),(1707,13134568225872583958569),(1708,9445872513899808170189),(1709,38388006967746843094941741),(1710,1711436586065551445),(1712,1417244),(1713,360476),(1716,1286188),(1717,11275149415),(1719,77380587633869977913401562),(1720,37783433377475086116364308),(1721,292760365736050705),(1724,208923115118717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293c5fc83fb09c1 0x17f41108265130a 0x2abc51686990a1e 0x1d4c45e87150e82) (w 0x1dd43bb877911f6 0xd6c32f829515ae 0xca40d986d884cb 0x168c09887990656)) (q (w 0x197c4c28a4f07f6 0x1a645b080ef0a1e 0x23ec45e8715145a 0x1ddc3bc80b70ed6) (w 0x5dc4f08bc30eea 0xd41ad80250cbe 0xf4c13288571ac2 0xd4429802510da))) (q (q (w 0x114c440807f10be 0xd6c0c441b38606 0x62603f885f10a6 0x2f0c03b870b01c5) (w 0x6146148bcd098a 0x1304237849110ea 0x2fe44c28a4f07f6 0x11dc1ad80250cbe)) (q (w 0x1dd447d876b088a 0x1de438a8777117a 0xd456b884b015e 0x217c42982ed0312) (w 0xc0c0d9888100fe 0x18c62e888081c7 0x27840c4c777117a 0x215c6b0835b006a)))) (q (q (q (w 0x1fe03f885f01c6 0x197c44083110149 0x162a052c0351102 0x384071c31105aa) (w 0x1fc052886b006a 0x208c6bc407f80c6 0x16c43d841b0ada 0x16e01a888106c2)) (q (w 0x169c20d83cf10f5 0x15bc2508d00814b 0x5dc2dd85db09c2 0xe644c28a4f17f2) (w 0x31fc05287751046 0x2f45cf89a710fa 0x6ce435803506c2 0x2943ba856b0731))) (q (q (w 0xf4c02d81b310ae 0xd4440806310da 0x16e03f885d06c2 0x6ce44088cf001d) (w 0x99642584911221 0x2ce41f883b30a69 0x144c4d643038942 0x1be437e87c304aa)) (q (w 0xe5c0b88181051e 0x78432f88c30732 0xd41b08c7f0606 0x992007c881001e) (w 0x23341cc887502ee 0x23dc25f4171806a 0x7840b84265891e 0x11dc007886b18e6))))) (q (q (q (q (w 0xd84440806300b6 0x5c2007c07f10ba 0x21ac23b8c730312 0x16c00788570366) (w 0x1fc42e836100c6 0xa544f4880a801f 0x19cc33a810480b7 0x316c1ef40638caa)) (q (w 0xd04007407f950e 0x212c0bb805a820b 0x941a6834f10ae 0x21e4082885f06b6) (w 0x5c6007803510a6 0x273c3d6877f13c1 0x21ac1a7884b012e 0x3c43c803510da))) (q (q (w 0x626082885f06b6 0x8a4086807916e5 0x25fc19480ed01d2 0x1d8c3b3876f137e) (w 0x282c4fc828f0536 0x38c42e82cb017a 0xd3c42b884b02ee 0xd6c3358189069a)) (q (w 0x21b4070810510be 0x38e0078171006a 0x2aaa0b8ca8f10f5 0x19ac5478ac90b3e) (w 0x195433988508313 0x1ce40c4887d04ea 0x2dc04684ef0002 0x2f0c0778a0b10d6)))) (q (q (q (w 0xa5459d8b610442 0x38c43683d3004a 0x1de43a08715001e 0x1dd447d86990bfa) (w 0x19ac01a81770732 0x6082885f06b6 0x217443e88ef02e1 0x442980a5112e)) (q (w 0x21b41cc877511f6 0x19ac1ad80e307a6 0xd3442b810510be 0x3c1a7884b02ee) (w 0x34ec55f4001806a 0x21b4007800110ea 0xe72000c10510be 0x9345608017044e))) (q (q (w 0x194421e83270652 0x794077845d0042 0x21ac1dc8097102a 0x5dc335800108ee) (w 0x1dd447d876b10f2 0x1de438a87771132 0x217200bc03513c2 0x214c69c80a58592)) (q (w 0xe4454d83c110f6 0xd3442b80010d26 0xd44f0877511f6 0x212c1a0885f1856) (w 0x1902071c00f069e 0x151c03685031a9a 0x21f435e8b6512b2 0x10041d9840901c6)))))) (q (q (q (q (q (w 0x12445b38c3708da 0x23ec00b84ef088a 0xe4443c89e10eea 0x30ac000803501c2) (w 0xd3442b834110be 0x1b6007834f1096 0x1b4007811900c1 0x18c68180a481c7)) (q (w 0x21ac63984ef0922 0x1b44f0877501c6 0x30ac0008477006a 0xd3c425834110be) (w 0x9402d4063801e 0x217c615801680b7 0x212c1a688570682 0x1fa00bc00f069e))) (q (q (w 0x15dc30581dd016a 0x2bec4bb858f187e 0x1a6434d88a9028a 0x24f2036c66b11f6) (w 0x29c07480050166 0x1fe1888b31011a 0x206403f806d10b9 0x1e2c3ce87d3098e)) (q (w 0x1dec3be88530e2a 0x2b6402d87750ef2 0x21d40c28879002e 0x217c615803500c6) (w 0x212c1a688570682 0x21aa00bc00f069e 0x1b32036c063084e 0x89c384832705a2)))) (q (q (q (w 0xca2052cc97018e 0x19ac086850d12fa 0x23c53880a481c7 0x271c5b0817d143a) (w 0x19ac0c28025052a 0x1de438a88a90efa 0x1dd43b588fb01c6 0x2e64030410595b2)) (q (w 0x7442fe858510f6 0x1fc42e8afb0d32 0x23ec38a810510a6 0x2b643ba87791152) (w 0x212c335801700da 0xd341a7885f10ae 0x423b83411856 0x18c43a8185001e))) (q (q (w 0x197c38d4001806a 0x5e42a891a801f 0xd6115860b0dfd 0x281a030c29510a5) (w 0xbcc17a81df03ba 0xb5418989ca80c7 0x1fe2648b0480db 0x2c642b28be30ac1)) (q (w 0x8a44bf407f80fe 0x198c6ae410585a2 0x51626c8cda8233 0x5c656e89b910a9) (w 0x62604e83f71235 0x246c26c85d50d1d 0x2fa20d9c1191832 0x1e920f0c9430f9a))))) (q (q (q (q (w 0x2db2110c7190c92 0x4fc02b800707fa 0x1eb4375872b01de 0x25c46e868f1412) (w 0xfe45b6427589ba 0x4fc2308057000e 0x1bac39587a701de 0x25c13a882f1052)) (q (w 0x282446e427589ba 0xe7c3bb8899117a 0x137404b82750607 0xcbe2ed868e84eb) (w 0x220a1adc11917f6 0x25a443643618cfa 0x21b21b2cca706c7 0x1eaa1c0c87514ca))) (q (q (w 0x94437a871d1aa6 0x1cac09c813f029e 0x99c26e8097105e 0xd6c0a98220829f) (w 0x200c26e8323029e 0xc0c43982670536 0x53e40184dd012e 0x53a0a9c5b50479)) (q (w 0x2c01d414f840a 0x1162005c25904ae 0xcba01dc4d907f2 0x2504522420589b2) (w 0x25c26e83650272 0x8f2133c84b10ea 0x2f442e8d0b14be 0x10e419b87a50166)))) (q (q (q (w 0x21f413383650216 0x99e000884b10ea 0x8ac1148bd90311 0xec00541898cca) (w 0x2f2c377818904b2 0x1e9c41787590302 0xee33286891052 0xb54166859310f5)) (q (w 0x20ac3ce862d17be 0x17f42e8829d0d12 0x14b423b838106ca 0x126c2a8418190ae) (w 0xfc421584f50313 0x309430e86170316 0x14b4653887d0d52 0x1a2401d890e8607))) (q (q (w 0x10e418185d1053a 0x38442b818110da 0x4ac332800108a6 0x5c404e891a8077) (w 0x3dc04c8bda82e3 0xa8c344882f004a 0x217c1a5803a81ef 0x2cc5ee403b90ba)) (q (w 0xc440aa830710da 0x35a2181c87b05aa 0x18641818853162a 0x1abc3d7877f0d8e) (w 0x140c411882f0d56 0x61426789090d16 0x1a141c8803b10ea 0xee42e885f0cca))))))) (q (q (q (q (q (q (w 0xadc2d785b504bd 0xc446238d1f0c46 0x189c4798853059a 0x14b41b281810702) (w 0x1fc20c0c86d05aa 0x78429b851700a6 0xbc088818110ea 0x1f4c09f8139148a)) (q (w 0x20b43bf872b0f4e 0x2c7c26e882f1052 0xec4258177012e 0x217c332800110ba) (w 0x60604b8a148077 0xd641ab83530075 0xee0a7885f06aa 0x62c27a803f0285))) (q (q (w 0x21455287a51096 0xfe02680e10166 0xec042c0011105 0x1aa42918cf08077) (w 0x1fda0f0c6b70d56 0x2b6c02e42b78936 0x2d244ff8a8b0bfe 0x17641787470b7e)) (q (w 0x53c42f835510b9 0x1ef428f8c6c8607 0xb361888657059a 0x2804197ca6f05d5) (w 0xc0c166803a86b7 0x10e41ad42cd86a6 0x217c166831110da 0x195c18887bd029e)))) (q (q (q (w 0xb361a983030076 0x2bfc4a1871313a9 0xb3411082eb011a 0xc443de83070166) (w 0xec32b83530606 0xd6e28f8ca0859b 0xe060c584f51171 0x2ae41c082211095)) (q (w 0x186430e835b0166 0xfc443e8ca70d5a 0x14b400086790cf6 0x2f2400b42218a3e) (w 0x1d0445e87790232 0x17446b440178e7e 0x5c21c9cab31096 0x2a2c02e81d517b2))) (q (q (w 0x2acc1aa83590b2a 0xe7c57687371796 0xa8c344882f0efe 0x167c0e4405d86ae) (w 0x1bac02e82a30cae 0x14b41c98689105e 0xfc41f980170cba 0xd4c110867b0cf2)) (q (w 0xec18182cd10a6 0x53c42f835706b2 0x17614a8d68802f 0x13412a804f0df9) (w 0x1904156827710ae 0xfc421585230d3e 0x5c62dd867b0cf2 0x1ab42a6861d0315))))) (q (q (q (q (w 0x6260b581888393 0x384417877f073e 0x212c27a842b08a6 0xfc443684391402) (w 0x1a22110c67b0cf2 0x174110811902e2 0x217c500884b0cba 0x215a02ec86d0872)) (q (w 0xa5432081718bde 0x10440a142218516 0xe7c0d9816b10f2 0x1ec43bf88bd10aa) (w 0x2a9411089810f72 0x17418680b31382 0x72428185230d3e 0x10ac500884b09ea))) (q (q (w 0x214c43e8ca70872 0x19ec07083f110da 0x195c000885f0cf2 0x179442b405d8a5a) (w 0xe4c2cf80f68367 0x197432b886d10a6 0xc0c166801700ba 0xec42f835706b2)) (q (w 0x358200bc353029e 0x1dfc58a885704ea 0x614267868b105e 0xec32e887510a6) (w 0xb340a7885f06ae 0x9dc6514017802e 0x10ac24d85510316 0x21f422980e109ea)))) (q (q (q (w 0x1bac01280ec8077 0xc3405989810f72 0x724281869f0076 0xfc4215865709ea) (w 0x214c43e867b0cf2 0x13d40e4403b90da 0x1adc28f805d8856 0x53e24d854681ef)) (q (w 0x5e00080171105 0x7261f883f31235 0x9d62c083db0af5 0x21b442580f707e1) (w 0x3de33c867b10fa 0xaee21782bb0be1 0xb3642f801715f9 0x2202181c4d10271))) (q (q (w 0x115c4294017802e 0x10dc3d38a9e8727 0x6a4451865b0e52 0x130416a830d03f2) (w 0x75454043c1812e 0x1c9c45181d5837e 0x2cc0f287110e26 0x25c0aa88530782)) (q (w 0xd34260884b10ae 0x149460e8951069e 0x1aac43d804f0092 0x614358894f19e6) (w 0x25ac42e887510fa 0x18221e0c00113ce 0x6c616a81b10166 0x1aac28188fd157d)))))) (q (q (q (q (q (w 0x166c0e3820e87a3 0x1c540d8839287b7 0x21d46478b130ef2 0x217400089e712d6) (w 0xd4c1aa83570782 0x6c64368017059a 0xb360fc800318a1 0x217215bc4f5056d)) (q (w 0xd5464943c1817a 0x2a821f2c84707bf 0xf941f3c177012e 0x1acc355834f0a06) (w 0xd4c00089e70872 0x2a8404b884a87cb 0xd4c35886ab0a06 0x21f400089e70872))) (q (q (w 0xf961f2834f1546 0xf921efc3df10b9 0x12d422843c18782 0x7e41f2c0030cb6) (w 0x253c35583f5966a 0xc3443e83110d62 0xf9a1fbc2d5060e 0xd3c355884b0a06)) (q (w 0x44f384390d62 0xf041fb80b310fa 0x279c23b835308a6 0x70443c43c18002) (w 0x294c16641c184fa 0x114c61281c107e2 0x279c59a834f1096 0xf420e0c8530002)))) (q (q (q (w 0x44f38b131216 0xc3418881c084fb 0x36a0e0c2d5060e 0x21d429181c10112) (w 0x323c16a86ab04fa 0xd4c23b800113ce 0x9f61e083df01c2 0x2cc18383110725)) (q (w 0x9f4359887505aa 0x18241a983c107be 0x21d458987790e2a 0xf04647827d0d66) (w 0x53e31b814e84fb 0xa062da82810c45 0xb3635583f50619 0x5e0d8827d002d))) (q (q (w 0x4e409f80510739 0x5dc375872b03ca 0x25c37580ef012e 0x5dc04b81388363) (w 0xc3621b889a84fb 0x21d200bc0170109 0x2b8a1c9c8811286 0x185c1f8839d89ea)) (q (w 0x10342a643c18d4e 0xfc42258c4c87a3 0xe340c58161073a 0xf7e6048617050e) (w 0xe7421582790c81 0x1efc5ec8ad487cf 0x16ac0da83f58a2a 0xf020dac4a902a2))))) (q (q (q (q (w 0xe0427383f10cf2 0x6221c0c18b1172 0x13d4070845308ee 0x11dc01d41898856) (w 0xee33c83f10312 0x465380f706c5 0x5c33288c310ea 0xf0628f83de8313)) (q (w 0x93424787611139 0x21e451b887b07aa 0xf9c0c585e90506 0x19e435083f1073a) (w 0x6241e086550cf6 0x212c1c8886d0a3e 0x26bc653887d0596 0x230c43a800110ba))) (q (q (w 0x62600b885f0cca 0x8a4254815107e9 0x226419383290456 0x26244fc87610eda) (w 0xb2c46181890872 0xd2c42f88570cca 0x4425885d067e 0x231c3444189802e)) (q (w 0x6260c48880849b 0x26a21c0c6b70701 0xe0443e829d0ba2 0x212c436851f1a3e) (w 0x11dc4fd832e873b 0x214c1888c47073a 0xd2c42b82d501c2 0x217c33288c310ea)))) (q (q (q (w 0xcbe00b884b067e 0x22e4679893701ed 0x21f4653811502d6 0x1a2c3cc85d10982) (w 0x4645fc82050d12 0x1de43b588bd0e2a 0x147c53987750eee 0x21d4176800110da)) (q (w 0x3de00b86651186 0x7fc024803b03c1 0x21d435b8c250c4e 0x5c42f86651186) (w 0xb3401f83f08077 0x114c35486190c2e 0xfc201fc6b7184a 0x13401f8679056e))) (q (q (w 0x384291803b0316 0x10e423b81ff08a6 0xd2c42b832f01ee 0x21d435b8c2505aa) (w 0xcfc42f86651186 0x33f201dc0171096 0x309401d86ad00ba 0x199446188750d6e)) (q (w 0x5c425833f10be 0x114c07082b68077 0x230c43a84771096 0x8ea01fc0170cca) (w 0x196c2dc84510006 0x1304652405d8bba 0x38424d8551004a 0xfc402e887908a6)))))))) (q (q (q (q (q (q (q (w 0x146c35186a5007e 0x24dc0c583810862 0x114c35b803b0712 0x5c33288c310ea) (w 0xcbc07b8477052a 0xcfc42f834b10ae 0x29ca01dc2d51096 0xec43e85d116ea)) (q (w 0x217c42b8665065e 0x5c425833f0696 0xca201dc1891102 0x1db444c8327036a) (w 0xbd44c48c830ec2 0x199421c80bd0596 0x17668d89e4807f 0x3de4d88b691511))) (q (q (w 0x456010801b00c5 0xfc449b867903c1 0xb5418882ea8233 0xee55f803a8313) (w 0x10d20c5c15b0719 0x149413241b5880a 0x18dc0da42058896 0x147c44a8d0f0a9a)) (q (w 0xa1c1c641b592d6 0x147c0da815b1a1e 0x2a441cc415b92d6 0x123c05982a6836b) (w 0x99600b84370ca2 0x99215bc5bb0fe5 0x18a132c51f07aa 0xadc501864b006e)))) (q (q (q (w 0x116c3d188a9009e 0x9d215bc4dd012e 0xadc0cb81df111a 0x1cac1ca80ef027e) (w 0x22a43f2877f0dd6 0x116c05c87a30f5a 0xac402782650f4a 0xe1c4b685fd10f6)) (q (w 0x5c4b48c0919f6 0x137443e809702ee 0x1e920cbc67d03fe 0x9d64368439017a) (w 0x65e42e803b032e 0x1bac08ac11501dd 0x116c3d187ad1152 0x5c67d887b04ca))) (q (q (w 0x137443e809702ee 0x21b442e885f0596 0x18f413c83d0856f 0x10ac30c8ca30d5a) (w 0x1e940598c9e859b 0xfc41668265065f 0x217415b86550cf6 0x21b443e851f1636)) (q (w 0x40cb885f007e 0x2174296803b002e 0x82c077403f9102 0x1dfc375888f072a) (w 0x1e8c3d688a90fca 0x5dc00b826508b6 0x16020cbc87b012e 0x17f40cb420b96d2))))) (q (q (q (q (w 0x217433e8c0919f6 0x214c01d888109ba 0x116a0cbc87d007e 0x21ec13289b1171e) (w 0x2f82132c097002e 0x10ac13286190442 0x5c15b867b07e2 0x2c6c23b84dd02ee)) (q (w 0x217c165887d0a3e 0x220401d819710ba 0x220413a803f10a6 0x81201fc85d0076) (w 0x2c6c6b784e507aa 0xa9a0cbc51f19f6 0xd0405e885f0596 0x279c0cb820590da))) (q (q (w 0x38442e887d007e 0xfe01d80170002 0x65e45487e5111d 0x2542110c5ed1ab1) (w 0x1c8c08b415b82b6 0x9f40a280b9016a 0x22a439388bd05ea 0x192c33086630cca)) (q (w 0xe640da87750eee 0x5c42e888109ba 0x1c5408a40b982ee 0xe543ba87791152) (w 0x5c1a68857053a 0x21ec165809702ee 0xfc430f885d0172 0x217c0ad84f309ca)))) (q (q (q (w 0x147c68783910682 0xec01f80b913ce 0x81442e41158002 0x2e408a8117802e) (w 0x21e201fc03b007e 0x2e62dd85e9197a 0x11843d18a5904bd 0x2e420983b306a2)) (q (w 0xe4445c827900ca 0x137404b812b002e 0x10c467d887b0a3e 0xe0c42f866519e6) (w 0x8b2032c88112d2 0x116c53e843b19be 0xc9c0b681e51132 0x1de43b587270e2a))) (q (q (w 0x25c00b87750eee 0x232c08ac66509ba 0x5dc00b8065081a 0x13c23b803b05da) (w 0xe0c42f8cf30862 0xfcc440803f12d2 0xa3c00386f080cb 0x6c41ca80ef027e)) (q (w 0x1eb43bf86eb0e56 0x19432882d108b6 0x25c0bb801707e6 0xec44084dd05da) (w 0x217c679804f08ee 0x19601f89690706 0x12fc1ea80d50245 0x48e2258cfb0a3e)))))) (q (q (q (q (q (w 0x22f409f83fd0d19 0x5dc3bb81150e4e 0x45633284dd012e 0x1dac0d88263064d) (w 0x16ec3468823105e 0x5c08a83951192 0x11dc26e82ed02ee 0x220442f8665009e)) (q (w 0x514328832e828b 0xec03283f10896 0x33ec28f8b1b1102 0x33cc21889690706) (w 0x16940e44065807e 0xc9c0b6868d04c6 0x1dac39388bd072a 0x1c44389804f022a))) (q (q (w 0x79402686510876 0x2cc06b861d0f4a 0x5dc00b835b0d5a 0x11dc26e82ed012e) (w 0x19ec32e851f1636 0x23220a2c67d10be 0x10ac32e84dd0172 0x147c58d867b07e2)) (q (w 0x281205cc03b10f6 0xe543bb81151132 0x51449b804f0172 0xbb404b8177002e) (w 0x11dc01d888109ba 0xb3401f867d10be 0x147c58d867b07e2 0xaec0f0406580ca)))) (q (q (q (w 0x4ac1c182dd04ce 0x220401f852d02ee 0x1bc205cc87d0076 0x283c128871f05a2) (w 0x217c33281111406 0x2dc3d183f30172 0x15c13e84390f4a 0x1c00b877f072a)) (q (w 0x1cac09f86eb01de 0x25c4368a450f5a 0xec0bb888109ba 0x2e643d887d00ca) (w 0x45652f83831a21 0xff43788a0f15e5 0x19940888a0304a2 0x21ec05c811510be))) (q (q (w 0x1e9405b87a3007e 0xe5402b827d0872 0x3bc00380170efe 0x1eb4395813f0dd6) (w 0x21f4032886d148a 0x5dc44084dd012e 0x16ec50140b98076 0x217c21886650c82)) (q (w 0x18643548383126e 0xa2c21c803f0172 0x29143d6877f072a 0x25c43e806510da) (w 0xec0bb888109ba 0x98c37440b9802e 0xf416886ed064e 0x217c12883fd0de2))))) (q (q (q (q (w 0x2e432e867d1406 0x3bc09f8057000e 0x1dfc375872b072a 0x1e8c3d680bb0ed6) (w 0x21b421c8a450f4a 0x5c44084dd00ca 0x21f401d809702ee 0x35bc272812280af)) (q (w 0x147c4b58b1b0716 0x1a9a032c221022a 0x139428d8951029e 0x2e6032845301c2) (w 0xe543bb88991489 0x1304320828b022b 0x46434886170862 0x5dc00b8c1d1ade))) (q (q (w 0x1944368221012e 0x4ac01f800113ce 0x15c4f380b90076 0xec095800110fa) (w 0xb844f64057807e 0x2e616a829280cb 0x217c522838306c5 0x1ddc32e86651132)) (q (w 0x220426e8399036a 0x46604b8177002e 0xb541ca830d0cb5 0x13041a68857053a) (w 0xe2431185af0d22 0x5c28f896b0d4e 0x279c313809702ee 0xec01f80570232)))) (q (q (q (w 0x2cc0e041238002 0x5dc35585031542 0x15c08c89e7012e 0x10e4000803b007e) (w 0x21e20a2c12310da 0x25c28d8c1f0de6 0x2aa4353414f8076 0x279c3138951029e)) (q (w 0x401d80570232 0xe24091886d10f6 0x4520a2c03f028a 0x21b40a284c1191e) (w 0x25c0bb80170246 0xec01f80570232 0x2e459d88528247 0x1de438a81e50166))) (q (q (w 0x4640918c8f072a 0xec0bb803f00ae 0x1ddc56c403f802e 0x21d404b80170726) (w 0x69c08f838c80af 0x187425f86ab0666 0x3074697844b0a4a 0xb2c03140b992a2)) (q (w 0x5c1cc411990be 0x13440bb890d02ee 0xec01f850310ea 0x1441a08118823f) (w 0x1c5409f80ef000e 0x1ddc3bc88a90e4e 0x100c46483950eea 0x25c0bb80170bda))))))) (q (q (q (q (q (q (w 0x45c05c887509a2 0xfc02b800113ce 0x21741c8803b0256 0xd0402b400790f6) (w 0x327a028c03b007e 0xe44028838d02ca 0x279c353861d0d56 0x1c1f8844b0002)) (q (w 0x15c08b811f1636 0x214a003c03b007e 0x13f452e82b11386 0x301c6968d2f10f2) (w 0xe4405c80070c32 0x279c43a812b08a6 0xfc02b81170002 0x17443e40078076))) (q (q (w 0x13440bb8017000e 0x1e01d803f10ea 0x1aac1998065034d 0x30742258525097e) (w 0x18442b405192a2 0x2974352834d02aa 0x4ac229852509fa 0xfc02b887d000e)) (q (w 0x246a030c28b0076 0xa3c12882470b5a 0x341a68a0f10ae 0x28242308111021e) (w 0x2264181813f02da 0x3bc38989bf0e4e 0x100c2078073002a 0x134404b817707e6)))) (q (q (q (w 0x1222032c28b009e 0xbfc4f64117893e 0x1941f8844b022e 0xe4407081a508a6) (w 0x144679887b10ea 0x1a9c2fe8b1b0256 0x279c355838310be 0x401d803f00ae)) (q (w 0x21f40288061000e 0xfc02b89e7000e 0x146000803b0256 0x1bbc01e80a51925) (w 0xfe400680c70e12 0x11840f2814d00fa 0x1c54181813f1412 0x1de43b587271132))) (q (q (w 0x1441ca87750eee 0x5c23b8cf3009e 0x21d4268809702ee 0xec01f805713ce) (w 0x21f400382ed0002 0x1ea444f89d8807b 0x2df42dd8879148a 0x134404b800112a2)) (q (w 0xec01f805710ea 0xe2c0b383f680a3 0x18622984af0a52 0xfc416a84b10cb5) (w 0x24dc2fe885f00ca 0x2c6c35586a70706 0x4ac07081a500c2 0x15c4f388750722))))) (q (q (q (q (w 0x1c000803b007e 0x21ec01e886d00a2 0xf4436811510fa 0x134404b8177002e) (w 0xf601d803f10ea 0x1e9c3e78c030a61 0x114c203887918d2 0x292028c61909a2)) (q (w 0x79400c807d148a 0x1c54181816d1412 0x1de43b587271132 0x214c42b87750eee) (w 0xa2c15882ad072a 0x217c027850300a2 0x301c1c189370d4e 0x21f401e894f0c32))) (q (q (w 0x134404b8177002e 0xfc02b89e710ea 0x1c17680010076 0x5c43a84d100ba) (w 0x1e01d803f02ee 0xe4a00ccc47058d 0x279201ec6b10d6e 0x21ca01fc87509a2)) (q (w 0x2c7c347885f0ba2 0x22f4359888109ba 0xe643bb803d10fa 0x14604b801702ee) (w 0xfa02bc1ad064d 0xf43e9887d00a2 0x5c1cc87770efa 0x1c01d809702ee)))) (q (q (q (w 0x5e04b88d8800f 0x1c6a01dc9b90731 0x22a445e82f50c96 0x2d5201ec7750eee) (w 0xfe578821503b2 0x166450886471ae1 0x1c44140518b92 0x124449540078002)) (q (w 0x2cc05e886d18e6 0x1244237405d90d6 0x2bc4fc886d18e6 0x13c41cc87751152) (w 0x217443a83550596 0x1fca030c00710d6 0x78430b82c11a1a 0xfc2032c6a9184a))) (q (q (w 0x195433d856d0fd6 0x2962488b4e80fb 0x1db445e877511a1 0xbd433287611152) (w 0xb2c1aa800700ba 0x220442b833f10be 0x196a063c85d10ea 0x31fc03e8115961e)) (q (w 0xc437b407d815e 0x246c05a86d10042 0x16f417a841d0f2a 0xa7434784d3098a) (w 0x21ac03e887d0ba2 0x31cc3bb88bd0ef6 0x89c114822b000e 0x27e4332876b064e)))))) (q (q (q (q (q (w 0x6141cc87751152 0x21e2018c3550596 0x1ddc45e8031128e 0x217c1aa86650732) (w 0x21744408185067e 0x33da018c0c710ae 0xd3c018407d8ce2 0x1c02c886a8063)) (q (w 0x2e02018c8530062 0x2ddc40c4059893a 0x22f41178688818f 0xe643ba87771152) (w 0x46667a865a822f 0x47e16c856d0bd2 0xa2c10e8b3503f9 0x1dd40768395002a))) (q (q (w 0x21b41e785a70e22 0x21ac2ba83d5014a 0x296003885d00ba 0x48e3d98cfb07a5) (w 0x19408f83530149 0x21ac091887b18fe 0x193c2c04065800e 0x1ed43b4879b05ee)) (q (w 0x82c17b40a58f72 0x29424086510c9a 0x329c03240a583a2 0x31fc684869310ea) (w 0x196003886b10fa 0xcdc2b787c51a01 0x47c3578a310c6a 0x323416b8c7f1a12)))) (q (q (q (w 0xd5442f85330a06 0x1dfc3e98ad906a6 0x135c347882f105a 0x1c435887d00ca) (w 0x972032c17710ba 0x1bd45a986cd19b2 0x35cc00d808f026e 0x1dd44548a1d01d2)) (q (w 0x1de438a87770ea6 0xd741af8177073e 0x135c43a805d022e 0xe7c3bb88bd0d1e) (w 0x21740038065053a 0x22043ae885702ee 0x1452032c0311096 0x110462a8aa10cc6))) (q (q (w 0x1b843e186d1011e 0x3474241411f8df2 0x3b438887af174e 0xbbc0ee811f0042) (w 0xd7c1b283cf17de 0x329c0bb835306ba 0x1c43a805d0d26 0x31cc2488c10823f)) (q (w 0x247a091c86b10da 0x1dd40768395002a 0x7441e785a70e22 0x47a0a2c58f17de) (w 0x48c0a283551916 0x5dc2c783d50026 0x15d4003887500ba 0xfc208fc84b0aa6))))) (q (q (q (q (w 0x147c6978b1b059a 0x21ec69181458c32 0x1a4c43a8ca7023e 0x3b208fc87d10ba) (w 0x53e0e183dd140e 0x31c400988250ac2 0x2d34147829b0b1e 0x1f7441786eb02ee)) (q (w 0x175c26b868f1052 0x21e408f884b0aa6 0xc442b888100ca 0x140c5e0415590ba) (w 0x55443d86190d5e 0xd4c1aa885f0cfa 0x20b43bf87d315b2 0x47c26b868f105e))) (q (q (w 0xc4425885d10fa 0x19443c88570bae 0x70c118411f9102 0x1bf4019825d04b2) (w 0xf43a7835d06be 0x21d460c805d0f32 0x137c2668753117a 0xe7c5a6877709ae)) (q (w 0x5dc003829d135e 0x19443c811f0bae 0x215c42e884b1102 0xb5c32d40658062) (w 0x17e20aac67d023f 0xb2c48a415b881a 0x174649817706aa 0x596003885d10ea)))) (q (q (q (w 0x2c6c31f85270561 0x13a46708c1d0c2e 0x2e635886710172 0x1f603e8c7f19c1) (w 0x166348824900b1 0x30744cd861700e1 0x16427b84e919c2 0x2e403e86b10ce2)) (q (w 0x594296839101c2 0x1c435887d1096 0x21ac222811480b3 0x324a038c671000e) (w 0x2174038886d1416 0x212c02c829d02ee 0x166032803110ae 0x169c24185031919))) (q (q (w 0x214a032c0bd0f5e 0x33e41a8405980b2 0x5141ea4071888a 0x1c203ec4770246) (w 0x1c6003886b0722 0x21ac03886711a05 0xc60188059000e 0xbaa038cd010a69)) (q (w 0xc444fd80b9986a 0x1c43580e105aa 0xc602c88530062 0xd5451188bf15b1) (w 0x1640aa885e80b3 0x217403e88751ac2 0x45a03ec86b088a 0x147c64681158eba))))))))) (q (q (q (q (q (q (q (q (w 0x21da091c00700ba 0x1dfc56c814586aa 0x135c0bb89e50fae 0x35840bb812310ea) (w 0x147c64681168247 0x21da08bc00700ba 0x5dc08b887500b2 0x21f40918cab1ac2)) (q (w 0x220442e800700fa 0x19e42f28d1880fb 0x1f401841178cf6 0x7445d280ec80fb) (w 0x163c0328bef0e22 0x21ea032c0bd079e 0xf4c03281238f66 0x35840bb886d10ba))) (q (q (w 0x1f401888530572 0x19601888cf10f2 0x212c439806110bd 0xf408a887880c3) (w 0x212c0bb81450732 0x217443680bd0696 0x1f4032888110fa 0xf6018834d0062)) (q (w 0x33ac00a803b01c9 0x1ef418480b306a6 0x5dc00281e7127a 0xbac425808d014e) (w 0x21ac16a83110696 0x214c018803b800e 0x514018403d807a 0x6c53c406590ba)))) (q (q (q (w 0x43c0d7826b1792 0x19941658329064e 0x4c4345407d85f2 0xb2c03e832901ca) (w 0x111408f885f0cca 0x21da03ec85d0486 0x1f443689f90596 0x14b402e8ca700c2)) (q (w 0x22a442e82430d26 0x1ddc45e87750ed6 0x21ac1cc87790e2a 0xbc669405d800e) (w 0x212c26b813f0d1e 0xb2c19382250696 0x18608f885f0cca 0x16940d7826b14f1))) (q (q (w 0x135c04a868f05e6 0xc9c03c834b1096 0x217c33282cb0652 0x18203ec243067a) (w 0x2dbc4364061888a 0x1b1c15c807d00c2 0x22f438a805d10ea 0x1de4454876b0e4e)) (q (w 0xe441cc87750eee 0x2174440800710d6 0xf4429803100ca 0x1c6c02c8ca680bb) (w 0x22f408b884b10f2 0xd541cc87770696 0x17432e867d10be 0xc4349885d0ad6))))) (q (q (q (q (w 0x220401e800710d6 0xee42980310076 0xc601d834d0061 0xe5a01dc2e111b5) (w 0x29b201ec35d051e 0x33ba02ec419084a 0xc3c18240618292 0x56406d406585aa)) (q (w 0x4562238d0680fb 0xa540e385d70dad 0xd5458441178b3a 0x4c62eb89a4823f) (w 0xf6a0a2c59d1685 0x24ec4e741558532 0xfac1f785fa82cb 0x89c1468256834b))) (q (q (w 0x1cac3ac8a7f1146 0x175c332868d105e 0x1a620d3c17909ae 0x6b61b6832704de) (w 0x6be198827f0475 0x15620d8c17f073d 0x175c36241b58bfe 0xca40a8869a8383)) (q (w 0x7446a5415186de 0x1dc43b482f3064e 0xb6461b41c98596 0x29aa0f0c4450cb6) (w 0x1a3a0f2c899117a 0x27d434342058ba2 0x8565bd868c8417 0xfa210ec7df172d)))) (q (q (q (w 0x26440f42218b2e 0x8b6332871e8133 0x8be05984370915 0xb22118c66b160d) (w 0x7642bf423b86d6 0xc444141d98c0e 0x9741fc85688063 0x20c5b542478bb2)) (q (w 0x1fd442c40f181e2 0x2f245e78cd51236 0x2d6c62d88308493 0x24fa128c441087e) (w 0x9960a282638bae 0x25fc086810f1431 0x2e5a133c66b0652 0x135c102426384c6))) (q (q (w 0x4a625c812884df 0x9d60df81c51125 0x9e63ed88bd136d 0x9f62e485990ac1) (w 0x22f43ed81c70261 0xca446f86888263 0x38e1b780e28527 0x69a153c30f1661)) (q (w 0x43419441a7838e 0xae60ba813e856f 0x24720b2c16513ad 0x174440e42bb8cd6) (w 0xb2616d89268583 0x2062166c6b112a1 0x31c1cd42dd8f3a 0x1114249846e85df)))))) (q (q (q (q (q (w 0xc0e1518b1285ff 0x251204ec6630139 0x1374469430d899e 0xcc63ef871a865f) (w 0x29a219ecb771625 0x4d4076433f804a 0xd362ee863c8697 0x11621a7c0ad08e9)) (q (w 0x133c664835b9252 0x15d41ea43638772 0xdb62ba862486cb 0x21ea1b7c61910f5) (w 0x161443d43818b12 0xe762c3887a8727 0x188a0fec57503f9 0x15d40fc43c18aea))) (q (q (w 0x7ee2ba81fa83f3 0x21ea0f7c1ef10f5 0x187c43d43d18c2a 0xf6e310887a87ab) (w 0x21ea1eec61b10f5 0x7a443d41f583ea 0x7b60f6887a83d3 0x21ea0f9c1f310f5)) (q (w 0x301c43d42898512 0xf9e605887a87bf 0x21ea07ac0f510f5 0x344c43d43e99a42) (w 0xfd648b887a87e7 0x21ea1fbcc2310f5 0x15d411c43f99322 0xfee4cc887a8473)))) (q (q (q (w 0x2aa21feca7710f5 0x28dc43d44018aea 0xa062ba8280881f 0x82a209c575152d) (w 0x17241b186490c9a 0x82e26785990772 0xd8e32586511405 0x1b2213bc27703ed)) (q (w 0x276220dc7af0fca 0x10761e78a3b189e 0x24ca211c0ad05fd 0x109e19083a91826) (w 0xe62217ca410761 0x196a1ccc35902de 0x414133443f85be 0x11460f7821a8897))) (q (q (w 0x115e33983d10b71 0x79c034c06912b5 0x11e61b786a688bb 0x1cfa23dc1c713ad) (w 0x1f745a0448b8262 0x117a24cc8290f4e 0x1f74373882917fe 0xee42ce85690fc2)) (q (w 0x12a61b786a88947 0x131e2c983cf1889 0x1b7a264c2d71299 0xb2c11641998332) (w 0xb6418d82ea845b 0x13a60f48c0c89c3 0xbaa27ac1f90609 0xddc0fc44fb861e))))) (q (q (q (q (w 0x193413e437793c6 0x9f222fc3b908be 0x9f63d48647113e 0x6340f580f91271) (w 0x13f61b581c881f3 0x14da1fec36b07f9 0x1412286c41709a6 0x17e29b853300be)) (q (w 0x21d2282c6bb10e9 0x1af443a45118d66 0x13be27788748a27 0x21d224bc49710e9) (w 0x14e443a45158d82 0x6560ca88748a2f 0x21d2278c4f110e9 0x13cc43a45278d6e))) (q (q (w 0x13b6276887489e7 0x21d2215c42b10e9 0x146c43a451f8a3e 0x147628e88748a37) (w 0x21d2291c52310e9 0x14ec43a45218a42 0x14ce29e88748a63 0x21d229ac54310e9)) (q (w 0x10b443a44318862 0x14de2a28874885b 0x21d229cc53f10e9 0x124443a4495892a) (w 0x14ee2a088748923 0x21d20cec19d10e9 0x139443a44e389c6 0x139e273887489cb)))) (q (q (q (w 0x21d228cc51910e9 0x63c43a41918322 0x67e0cf8874831f 0x21d20cdc19b10e9) (w 0x151c43a453d8aa2 0x15062a588748a7f 0x21d22a1c54d10e9 0x153c43a45458a92)) (q (w 0x14a629685288a8f 0x10ca295c52d0a55 0x14b424e44338a5a 0x13fe29684fe893b) (w 0x127a0d1c52d0345 0xc840cc449f8a5a 0x7662ca81d88333 0x1c207cc32101f1))) (q (q (w 0x165c19f407187d6 0x5463358150867f 0xa4a0d6c66b0359 0xf7432142938cca) (w 0x67c296c04d131e 0x57629f853d02ba 0x14fa2a4c51f14c1 0x14fa2a5c54100de)) (q (w 0x40a2a6c42b09da 0x1254243454f833a 0x12f432d44878a3e 0x12d425b44bb8976) (w 0x12de0258812896b 0xd3225ec42b0a79 0x23c09c434d87a2 0x31fc6834551821e))))))) (q (q (q (q (q (q (w 0x67c0c8852c8ab3 0x12e4295452d8a2a 0x159e33282628acb 0x15ae056831d0205) (w 0xbca2bac2b10c85 0x76c165833f1242 0x7141468b4485e7 0x9419f82211036)) (q (w 0x10c42a3458183b6 0x16164b08ae68b07 0x161e0c8819f0099 0x19122c4c2ad0c81) (w 0x1d0c66b458b8862 0x2de22cac2cb06aa 0xdbc1c745a386b2 0xf4c1a1438f87ba))) (q (q (w 0x43c08888928b4b 0x16b620184348b57 0x16ac26686950959 0x5445e38bad04ce) (w 0x19340298ac9001a 0x91c2b48b4b0c9e 0x2d1c64e8b2715be 0x71c14c859b166e)) (q (w 0x23ec3b5865f0b9a 0x15042018546801b 0x18e027806280a7 0x151a123c2d512ad) (w 0xfc2133c1910a42 0x16d6272840389e6 0x16f615888b30099 0x11e2203c961080d)))) (q (q (q (w 0x13042a144798a36 0x47c4558a728b7f 0x13bc34845d386aa 0x179618f89928bab) (w 0x27c0c980d30099 0x125c5c1409f8192 0x64e16c82ea81a7 0x17be1aa82cb143d)) (q (w 0x31aa2f8c5d70d1d 0xb1a2ffca411486 0xc2413d82b10556 0x7bc1fc845116ae) (w 0xb1e039804c84f7 0x26c1e28bd71091 0xfe616d8d04878b 0x71c5cb89dd067d))) (q (q (w 0x8ac113891a88a3 0x125c27780a28c0b 0x14b629685428c0f 0x182614d828f0dc1) (w 0x24dc4b682870315 0x12306c6a70d56 0x63c026460f8892 0x9c21746118336)) (q (w 0x3e618c821901f2 0x14a20f2c4dd03c9 0x135c347442f895e 0xb5418c83068c2b) (w 0x3ec49982228c33 0x3ee18c8619019a 0x186e5318835142d 0x3ec52083a91165))))) (q (q (q (q (w 0x145443e40fb8632 0xc64213821a8753 0x6644cb8102884f 0x7ac640818d0632) (w 0x3ee07d842703ce 0x33418086cb0099 0xc6415780f88333 0x3ec0cc40f981f6)) (q (w 0x3e630c80f903d6 0x3e452083a31165 0x163c54a40f98632 0xf3c51d8c4f0aa6) (w 0x6661bc8c1281f7 0x2182157c4950a91 0xc0643880f90002 0x1172213c5e50009))) (q (q (w 0xc0418c842705be 0x199419885608603 0xcc62c685530b92 0x49a213c43100e5) (w 0x58425c856512ca 0x113404f808b01aa 0xc646a4849501a2 0x27e03683008117)) (q (w 0x34418c893d0009 0x28404540d58602 0x35417089e303d6 0x22e180809f0632) (w 0x22c1b281ef16b9 0xcaa045c30101a2 0xca204fc3250c96 0x246a050c64f0c8e)))) (q (q (q (w 0x228a06ac111021a 0x1a20b0c6d10136 0x212034c31905be 0x19a0f7c313048e) (w 0x3522033c31305aa 0x91e18982d5092a 0x150a180c3d30739 0x12192c51b09ca)) (q (w 0xc6618c832b9326 0x444181e700d1 0x214c18c80f910ce 0xc6625d84be80d3) (w 0xfca226c4dd1095 0xfce4298069062a 0x9ea0f0c49103c1 0x9ee42983f30622))) (q (q (w 0x214c18886270031 0x219c000888305aa 0xc4416a83090556 0x30d40c4401990a6) (w 0x21f21f9c1e70557 0xfcc18480190562 0x1c43582d50622 0x1a4420885310ce)) (q (w 0xc5416a83088033 0x1994629430990a6 0xce4153885f14de 0xd2443588810ba2) (w 0x21b418481e707e6 0x1a442082d514ce 0xde415a8857062a 0x6415f887d1266)))))) (q (q (q (q (q (w 0x57c25f401990a6 0x21ac0f380b882bf 0x219c18882d5000e 0x86c42980691082) (w 0x2e600c88530622 0xc260bc8c2f1441 0x86a188c5b70cb5 0x2e442983150032)) (q (w 0xde62eb8c528437 0xec21f9c95d19a1 0x12e628a845d8b0e 0x62222ec50508b9) (w 0xb545818069154a 0x213c05c8853062a 0x2e4429837b062a 0x19940c04189808e))) (q (q (w 0xd1c42f886b1096 0x347c43683390556 0xb540f380691082 0xc5410d81eb08ba) (w 0xdec1a488810032 0x660c480b910a6 0x212a0c0c3390171 0x21ac21c83471876)) (q (w 0xd24440865f0556 0x95401a41899106 0xed40d686fd1236 0x2cb404e86510c9a) (w 0x23ec395816d1876 0x208c417882b0ed6 0x212c04b84dd163e 0x21ac1a2834710ae)))) (q (q (q (w 0x13c441865f0556 0xc540c4886d0bfe 0x217c1a4888105aa 0x9ec03488410302) (w 0x214c10d801903ce 0x1dc44bf40198172 0xd6305822b0e02 0x1cbc41184a50d19)) (q (w 0x85204ec76f0ed6 0x27419484a70956 0x2e6165844a813b 0x153a019c0370066) (w 0x1f74006416d892e 0x208c41788290eb2 0x2ec5f9400d801e 0x136c2408cdd0f02))) (q (q (w 0x6144f2400f879e 0x606181877d0fa6 0x19f40c4c5270951 0x8562488baa83cf) (w 0xa9a10dc5770c61 0xb3c65d427b811a 0x10f4418807e8557 0x2cc528407f8c9a)) (q (w 0x117639b86e08607 0x2232252c35f05e9 0x22a444581df06ba 0x124423741df8fca) (w 0x1934128435d888a 0x129e18e8bb684a3 0x1272254c4d713e5 0x109431944ab888a))))) (q (q (q (q (w 0x12ee33583fc884b 0x11d226dc01910b9 0x261a255c4730956 0x7d41804549853e) (w 0x13f633584fc8a9f 0x11622b2cd270865 0x16aa21dc43b0996 0x132e3358329020a)) (q (w 0x1bd211dc4910475 0x34a2bbc173030e 0x238a069c445015a 0x71c0e045b78922) (w 0x17fe32f84cf0bcb 0x1dd230cc9370609 0x33220efcd2903be 0x10e41dc845904fa))) (q (q (w 0x2c3403f845884fb 0x16741dc88990fb6 0xdc45f88bd280ff 0xdac4bf437186e6) (w 0x51c44343738596 0x142c51341478296 0xb04482868e8297 0x1ac219450b8ba2)) (q (w 0x356a30fc6431946 0x167c43e46218532 0x76c0e8840f0c47 0x21f4698856c8c4b) (w 0x4419459f8b3e 0x18c631288830c53 0x1dac3ac803304b9 0xdac3478823105e)))) (q (q (q (w 0xca40a686fc8c67 0x1da43b8817d12ee 0x1e4c34c883d1076 0x18cc12a85c70bb6) (w 0xdac165865f09ae 0x18ce1a3884a829b 0x215c19c885f029a 0x81c10181d7119e)) (q (w 0x76c00088670412 0x220c318859f0942 0x15b20a6c6270c4a 0x2a4435884b065e) (w 0x113434641d7815a 0x21ac2b685bb068e 0x210418e81d702da 0x1a320b6c0b3017a))) (q (q (w 0x15b42dd86370b7e 0x14641c983dd0b0e 0x5b628a816d10da 0x443380330c65) (w 0x1d7412e41d786d6 0x1d843b681d783ae 0x233c42b816d12ee 0x81c10181d10ea2)) (q (w 0x167c0ed800110ce 0x220c0a686310cbe 0x5b443342098c4a 0x22a44bb865f0002) (w 0x167c0ed81d10412 0x1894441814d0c62 0x233c0eb885682db 0x208c417876b0eb2)))))))) (q (q (q (q (q (q (w 0x220c103820302da 0xb4163416d8c4a 0x14f42a184970a3a 0xf7431c86370b0e) (w 0xf4c19d839d0086 0x14541f582e5170e 0x15b440b84e30d02 0x220c00088670486)) (q (w 0x5340b688c110be 0x76c31281d103fe 0x1a320a6c6230b3e 0x30820b6c65f0bae) (w 0x75e32f81790a12 0x534101c59d10f1 0x16145d48406829b 0x13dc1664209990a))) (q (q (w 0xb962f58856858f 0x1092197ca4b10ad 0x441f429f853e 0xfae329847c8677) (w 0x4221a2c34510ad 0x1b42041c1070106 0x1e5a004cd470012 0x16b42a041078cce)) (q (w 0x2043dc8480880f 0xb4c087808f0882 0x110621a85468103 0x88a226c2870781) (w 0x24451444f78642 0x1b4403086e08123 0x7146618297051a 0xcfc2c082211036)))) (q (q (q (w 0x2b92030c1db004a 0x178442b401f803e 0xd4612183508a7b 0x215a120c2430481) (w 0x97c42b459f8bea 0x8fe121823e84bf 0x215a162c2430589 0x90c2fb42b5856a)) (q (w 0x16fe12185fa8b5b 0x10a2f0c2430bf1 0xab442b40438486 0x17ae1218a30855b) (w 0x215a11ec2430479 0x90c0a945f599fe 0x17de489885682a7 0x69211ac23510ad))) (q (q (w 0x90c0d741a58486 0x56e121815a835f 0x215a121c243096d 0x103423644b78b12) (w 0x6cc2b644098812 0x17e605e88208b13 0x10a605d83b70851 0x6022fdc0591099)) (q (w 0x27b42c4418189ae 0x10f4049845a8c4b 0x1ee03d84428127 0x13d600182e109e9) (w 0xfc2318c5971735 0xb1e3498c87058e 0x18fe17580a906a1 0x952060c0c10949))))) (q (q (q (q (w 0x8ac3c044a58dfa 0xd641ab86f50072 0xe5453f825d04ae 0x3a2324c77f0eb2) (w 0x9e2329c0b7011e 0x217232cc1c70bae 0x199e440805980b2 0x28e2335c2870c21)) (q (w 0x182339c77b0f3a 0x12da030c0250122 0x7d420740918856 0x19f605682a68ceb) (w 0x31e14c80c70361 0x142a33fc3b318f9 0x174456246838842 0x13c442546878532))) (q (q (w 0x11663d6845889e3 0x1a5e415879d12e5 0x31e234cc4dd0c65 0x212a041c0270106) (w 0x133c0e04195832a 0x1340f886188383 0x2a44e9884a8c33 0x434252469b811a)) (q (w 0xca434682270222 0x19943b78829064e 0x1a7e53a8004894b 0x106a350c1231105) (w 0x10142d6441b879e 0x2bc42544058a86 0x1ace00088668b5b 0x18f235bc1ed0725)))) (q (q (q (w 0xb342ef85130a62 0x219a31ec6170bbe 0x185c35346bb800e 0x18f633885130c7a) (w 0x19c4289860d0a85 0x22c235ec63d0b6a 0x225443586c1888e 0xccc3b946c38ce2)) (q (w 0x17b41f886c310d6 0x21aa361c6bd0c7a 0x18f428986c3058e 0x150c1928402858f) (w 0xb1c00388410336 0x219c35e85130c7a 0xb1e33885130d56 0x154c2c783b91569))) (q (q (w 0x1a9c31b82cc864b 0x19c428982c70a6e 0xb1c28b82cc858f 0x100c2f683f08807) (w 0xb1e31e82c70a36 0x13942a0854b0c19 0x19c42898c1d0a36 0x139416642c7858e)) (q (w 0x100e31e83f1058e 0xb1c20184f30599 0x8ac26542c78692 0xca411380d4859b) (w 0x17142b140d5864e 0x125469544038aaa 0xd7406e44e58c22 0x6f2078c15901e2)))))) (q (q (q (q (q (w 0x1acc441415983d2 0xc92163c349058e 0xc9643c886d079e 0x329a23cc67b08f1) (w 0x144e31385150d66 0xd4c1aa81e710bd 0x79e359888310ce 0x26720d5c55b0355)) (q (w 0x13ac425451789da 0xf442b2834c89d7 0x32142f38209078e 0x165c44086bf058e) (w 0x826311808510ce 0x217c27e883d0461 0x7dc0dd865b0d02 0xd3622381ff10ba))) (q (q (w 0xfa400280a709f5 0x34c4441834d16ae 0xd0c1ee85fd0702 0x95c01c8604869b) (w 0x7cc2c343d184ba 0x18dc61b85410726 0x1a3a0f9c52d0922 0x212c26b8179185e)) (q (w 0x122404680af0166 0x208c30a40af88de 0x21741a383fd1096 0x7cc057855f061e) (w 0x217c2118841004a 0x196c25a86810966 0x197c1a683d3161e 0x21443388830412)))) (q (q (q (w 0x34c422385bb0b2e 0x67c213434d8406 0xeb61d6855e87d3 0x108c4208025015d) (w 0x111c5c384b50966 0x18d458783ad0b4a 0x16ec698834d0a26 0x165c04288670412)) (q (w 0x188c101856d0406 0x2be18e8992810b 0x205a104cb0f19cd 0x17143814085810a) (w 0xeb6260816c869b 0x217a042c0850405 0x288c42f405980b2 0x2204054884b10e6))) (q (q (w 0x1a6c3d38829146a 0xff645380ad10d6 0xb4c088810d0c05 0xc9c04f83c50b96) (w 0x20a43b587a70fba 0xa8c38d8b491046 0x21f465582250b36 0x3d433a81bd06a6)) (q (w 0x6a4046806903ea 0x1574440866509ba 0x2914157886c80d3 0x20a43d3809f86ca) (w 0x2c7c056886b011a 0x7bc30c804f00d2 0xc4c35988671106 0x212c056886b09ba))))) (q (w 0x217c45380a91902 0xb5451a888110e6 0x21b2034c34507fa 0x2341fb80d11922) (w 0x2a442580ad10d6 0x2204439885f0cca 0xc4c4538c81146a 0x1eb))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1040449),(3,5704785945),(4,402911603716811825032272988491718301294610),(5,6085386449600359341903236829511696),(6,38388006967745190874685481),(7,56827052665889635387660608912348512281),(9,31435797993660752312082437),(11,12544348967910376710169),(12,1499176),(15,89464347776934416151158801),(21,7969822194543208087700),(24,69273594953753),(25,777464730353653584870536093709),(26,21103969154484576037927155391711821869),(29,968378385838825619),(30,1441187618577834029),(31,402911604487639949898563575517626958413828),(33,112160656171053),(34,222654191878160),(40,4612194980716457140244),(41,9445732883617581105248),(42,29015916919841163728584713),(43,94905178124557991190765603),(44,6863008519278121459741),(45,30527775301246887563362329),(46,945824577578172823658431889438),(47,7139670653093562208266983422935072),(48,51513589123186028841003061666380062745),(49,767566651718205333346030133252),(50,106115624263846),(51,972878135094853780),(52,100615582425132),(53,941353489002733713),(54,118210252169369),(56,1085496168426414285),(61,14757800630218742456341),(62,963858841145106578),(63,126035128835757664454909977),(64,26296719386516826498449427),(65,534854781291855228594036088977),(66,17046511657),(67,963870387829194903),(68,137450900086931),(69,100616656592982),(72,633898146676459623464479490092),(73,1531274456545337363),(76,1531274456545304581),(78,309521886043781437631295348786),(79,6896650669975604903061648208207892),(80,1414184712981143578),(81,990910679572750483),(82,50476711716525579218378774),(85,117108257234972),(87,12953264275),(92,6368991071057130167259431679688708),(96,11437373174605322534943),(97,4612235514213554298921),(99,34155881083301064517951517),(103,8191327264457341788313),(105,1026938926835900512),(106,52174673550995853722001449922404261904),(108,549710364954037452123745222802),(113,115464000900485858732531741),(120,66498779211523657947078752),(121,8412706208291262996684),(122,100615582433324),(123,31133566412665653045903401),(124,106115154387097),(125,3800484190580992409622),(126,10805747849),(130,11585127269531094720547),(131,1720444884228071486),(138,128658230124755),(139,37782658411540562848325640),(140,1126028563998933170),(143,11437445232199628939305),(145,140203907399782),(148,122608030015634),(152,15385147564608570368041),(158,8412688192240398573716),(162,13134644785966536302633),(163,103374594950223750492332063),(165,12618009843415447494687),(166,57728051781671),(167,3122241815330356378726473568613487779220946948),(168,14094726672420039966751),(169,131403116503085),(170,10920981453922304860198),(172,801734203503042662),(173,9298240007368016109613),(174,633898146012286766470004523104),(175,75566055071195379098968215),(176,4427084497964996982123006344015106246136971280),(177,16845832340),(178,34155881038276063360483348),(182,14020097521898190766125),(184,132507057627180),(189,1026939476591968404),(190,129660873038216801711955976),(192,37783101264002720802775065),(193,10330613552982870114321),(196,9408965510002616615008),(197,7084410014100092207265),(198,106114550341785),(199,88521357598816),(200,106113677910112),(201,12349366420),(202,88520954478620),(203,124825649627337668646330409),(204,7121271975399778410649),(205,88520954880096),(206,106113677860960),(207,106113677795424),(209,5940563246247708852321),(210,1135037413527871533),(211,20771236197687480270429526012243157012),(213,13208337187766832242723),(214,14094726672420039966767),(215,105014837395501),(216,1441205211434975261),(217,130307497607212),(218,13208377722364784074822),(219,124825206662251983023669283),(220,100067035119783),(224,37783433323428041223151652),(228,130872787748327662394236983),(230,1623493642814782324740),(231,3689546993468761587716),(233,1026939476591968409),(234,15237474508084322050083),(235,4686035998007800078361),(236,13208377720163478659113),(239,4169432591648816554031),(240,1126020867551830112),(241,12349284436),(242,1878069769794723860),(243,8892195390737994997815),(244,92919941062758),(246,96218610196582),(247,100615985504321),(249,348489191527894795118908562653857379565664),(250,100616522457190),(252,783718705347706983),(253,819750800968704103),(254,819750800901554279),(256,990910679572824217),(257,15301681193),(258,1711436585461579821),(260,11409866898),(261,563012082607071317),(266,990910129817288800),(269,911158024868910162984988647463),(270,14056981990751726837801),(271,101166412513432),(272,10920936388788704559129),(278,15237573608719084118071),(279,972895730300248087),(280,1720444884026351671),(281,129206710657202),(282,1058443780108345388),(284,619041354936859388411511070823),(285,1022603460071787194532265156663),(286,128654337433645),(287,1053944579064422445),(288,1053944578863022125),(289,1080961228623568941),(291,968374535467466848),(292,940931148534653140179806830621),(294,4612235516959917588512),(296,7220847335950187613460347645870084),(298,1837537374759501869),(303,1062946280492335148),(305,37783433332437439970910249),(306,37783433323428591448727593),(307,77379222417164391754752096),(308,14295441448),(311,14020088508101597437981),(314,32039854976019254292553746),(315,819752450236145826),(316,126035128867289459990429732),(317,12953509909),(318,4612194980716792701013),(320,131957435752551),(324,71938096822548198619160678),(329,4612172441275964211226),(335,13577312604388730445841),(339,12953510036),(340,208915598770235),(341,1396146123604926483),(342,132503030710316),(344,132503030800542),(346,106114751733804),(347,94905178124557991190716445),(348,85837127524166368393043980),(349,1720444882952609847),(352,111225787599528249327460393),(354,8855234388183416438829),(355,16980516960),(356,117108324352147),(358,52174774888763238272141102374784835588),(366,15680241424942859034669),(369,129205166981283),(370,132507057823788),(375,279804977834402329877377556512),(377,31132127517084458569465881),(383,990910129816936596),(384,130856246362214),(385,7121204404911485362199),(388,314474552489148515420305784840),(390,1711436584387780667),(392,1058461373099720867),(396,9224371956933029675186),(402,8412679127312353632336),(405,12349358233),(407,9445818464105128927276),(408,4612194981816908152891),(413,105563317854232),(414,1661881593176129561),(415,10920936392636995239961),(417,15973531750),(418,1581100),(421,84628238598039886771691528),(422,1022575348745987990164649500717),(423,990910679573102745),(424,1135012671697158189),(429,304565894498710824090092585028),(430,990910129816895584),(432,16845856894),(433,4612172457770383466516),(434,1630311),(436,1783460091014864912),(438,1144045712696524903),(439,140203907735654),(440,6287861432944607303451670386704388),(441,1414200105942573098),(443,4361195967373270410603539954032743),(444,309521885785477477703784570905),(448,13288915046),(455,72846599040244785240850534),(457,15973269606),(460,1441187618846138397),(462,130855172620390),(468,141300197097568),(470,14020520861364285906989),(480,1080995317913337959),(484,302088503152099495923960660009),(488,49848240565018580112596429178392518672),(490,140203773485158),(491,871613154393576503571420692549),(493,140203772993638),(494,132507191599206),(495,9445881521099397914726),(498,9224376457233652138147),(499,132506923090022),(500,72844901867707118069547104),(501,36875853483470836132790322),(505,38388006967746290587754541),(506,7896035226495378194534),(508,16778977427),(509,132506923352166),(511,128452353245149422426816524),(512,1080995318114664551),(513,13134563722822712401956),(514,42540164230276493528256497064033910829),(515,633897843854618839655090618464),(516,1067471873238515917),(517,15302434957),(519,140203907137638),(520,15369609357),(521,1080995317913362535),(525,15237479035876023779350),(526,3984960646214058680342),(527,309521885785522502704942096409),(529,120960709206169),(530,13577312604388730470417),(531,72844274606351017906864224),(532,18611240702069575707419062087167696912),(533,132505178579040),(534,114912723607648),(535,1004424227301081185),(536,132505178087520),(537,114912656490593),(541,1531273906789842973),(543,137453047832739),(544,633897843854618836906311549024),(545,14757800630218742456338),(549,6368991071057130144741433542836228),(550,1080995317913477223),(551,16779010195),(552,37782732347130147831619609),(554,4612235513113774563369),(555,9335137998565373460582),(556,1945605622263857220),(558,162181052350480),(559,881516071278052979924819157012),(561,125908645748947),(562,1062975420973621459),(563,116012168552597),(572,9445881516150118727776),(573,13134590742770135441449),(575,6936898553258594094173236882489360),(579,9408807866973765705824),(581,10957928986918277980201),(584,119311441764448),(586,119311441272928),(587,119311307055200),(588,14056905428457946259497),(590,119311374155873),(591,119311239938145),(593,309517654545131344499541573652),(594,8518921546351104436268050149515280),(595,14295769241),(596,12987070831176628543513),(597,8117526766915173908577),(598,124826092304153396034289690),(602,14967070898),(603,77380144857966262831267884),(604,72844901930778955745706080),(605,1860056471937966135),(606,77380144776890474221011040),(609,124826276785104381853261853),(611,4538408005521130176534),(612,117110539100313),(613,52174774963043871980353569658660691972),(621,442408),(624,106114214813844),(625,121510733455456),(626,64986551989824697419333728),(627,121510732996704),(628,1085473624411103334),(629,121510733455388),(630,121510330736736),(631,139103053717600),(632,121510329843740),(633,139103053652064),(634,57430765657768411509448807),(635,869291496448401544),(638,15975682098184864620599),(639,9298154428527721807969),(640,9298154428528259072029),(642,141304358510688),(645,37783101295542764218720297),(646,1585335794821341216),(648,141304359002208),(649,17248952416),(650,141303418986592),(651,8449581680390569566304),(652,122610245099616),(653,140202699612256),(654,122610244640864),(655,140202699579488),(656,122609976205408),(657,140202699120736),(659,141304358903904),(660,1004422578033639521),(661,1144036915529629793),(663,37783433354953239219109968),(664,122610379268192),(665,122610378874976),(666,122609573568608),(668,122610110832736),(669,122610110439520),(670,132507057872940),(671,9445732885817342951520),(672,9445732885817342558304),(673,9445732885816805687392),(674,8191345279406278180960),(675,9445732883617782431840),(676,111225344855152483302219793),(677,9445732885817342435424),(678,77380144785897674012991584),(679,1071974371340607590),(680,85837127659278206108901395),(684,132506520862933),(687,1031443625975152818),(691,37782732347150489736290345),(693,7969952812676766965910),(698,9445818464105330450590),(699,1765464384605634593),(704,732891939128532105004260204567),(705,77380144785897670455730272),(706,1153060609002873052),(707,106114550341728),(708,15369715756),(709,9445818463003671142496),(714,4169428067158065602601),(719,130307497500716),(721,1441205211435065375),(722,15973662822),(723,15237402456538739040281),(725,32039338390617948640468996),(726,14295408668),(729,8744815141316914987162),(730,139103926198368),(731,999917329072046176),(734,8892159401528294359193),(735,9298226494919463764013),(743,1860043277261791314),(745,3800322045599231090729),(746,9445872513899808071776),(752,9298240007368015970349),(754,37783433323425292444082217),(757,131403116462125),(759,3210026235240525332505),(760,1711436584656273453),(761,11437553339481406758953),(762,125908377247788),(763,15772459052),(764,38386604771975918021410824),(765,4612122903329062092829),(767,38388006913699798067814441),(768,1026939476591673491),(769,2292187135104995111894308496736260),(771,1139527813981954144),(772,1783461189855322142),(775,14295916706),(776,95668317397088),(778,1711436585126076445),(781,566265585575116844739963002877874293686292),(783,77380144857937673381552225),(784,38388006967746843094917161),(785,16106987561),(786,1148543813490720812),(788,1040508),(789,37783433377478385121165392),(792,13208364209366475923497),(793,1581084),(799,76169411023216640181608493),(804,589387005910586329450033388489507908878365),(809,10330568512039062544403),(812,126035128849273411609141289),(819,9297978721612471951389),(820,1720444883154198590),(821,1076465325107781728),(825,11843318661460033019952),(827,108211478892378172973981734),(830,117110941868185),(831,12101951383609377824855),(833,37783101295545513803096105),(835,13577366650332568199209),(843,14056991003449009954913),(844,106111261450325),(845,12544475102785877844053),(846,13208364209366676987945),(847,16778936466),(848,132504439734374),(857,1572991),(859,130853629141094),(861,12885598233),(864,137453652058295),(869,9445602264932320223377),(870,216056316706820),(871,27202085455049552476389380),(872,218255339962372),(873,220454363217924),(880,217706389553168),(882,3481897),(883,3514709),(885,3547417),(887,3219725),(890,215507366297616),(892,220455168622608),(893,129661279064764051601522700),(894,224853215133712),(899,314466089934858442595176390699),(903,3350807),(906,3449113),(907,30527148017367840857464854),(909,1711436586065731685),(915,3416349),(917,3547421),(918,7121298996998347890838),(919,1896082519909613618),(920,1042401130417969196137072238600),(921,1441214009675620369),(928,3449129),(931,3547433),(937,3416365),(938,309516445619203623138613297164),(940,3547437),(945,3449143),(948,3547447),(949,3383611),(950,3416379),(952,3547451),(959,3547457),(965,3449161),(966,3481929),(967,3514697),(970,217710416576588),(973,3481959),(974,3481969),(976,14130669882906021011494),(979,3449173),(983,3383639),(995,1130522268021588116),(1001,3514721),(1002,4605276767211846636697727248482646512569040900),(1005,3416421),(1006,3449189),(1010,3383655),(1013,1067470223769706644),(1020,14462751817976563679278),(1022,1130524467246309524),(1025,1531932),(1028,1396148323769245737),(1029,10920927381589718278152),(1030,279807093712985200343967465501),(1035,1876180),(1036,13577312600539970150445),(1037,89464347821972611783745544),(1042,4612172460518827106333),(1043,1581180),(1058,12549718044),(1062,475180),(1066,1441187617638129681),(1069,475164),(1073,14295572633),(1081,1531948),(1090,12986944727088997072925),(1093,108203030288100962167349295),(1094,1396170314471628838),(1097,3911115109376611991556),(1098,864796144299327633),(1100,3416405),(1101,1445706063625732116),(1103,3481957),(1104,1697253593662491852804),(1105,47189459978138878384724701075998933008),(1106,31434469602905265302405128),(1107,12282175636),(1108,3383607),(1110,31132238197548901095252000),(1111,1878070871991263261),(1112,16778936503),(1115,14295687321),(1118,3416445),(1120,16175112236),(1130,12987070831177568092189),(1131,208922041360492),(1134,1711436586065502237),(1136,34154552665510234506338324),(1140,137453652058290),(1145,11806425149668885504025),(1146,12987079838376689066016),(1149,3383679),(1151,14161477780),(1155,968391031162069145),(1156,4612235510914550038560),(1164,25993897523213369436422148),(1165,3911115109377417396240),(1169,38387896215219308503482400),(1170,12416393256),(1175,990912329042010260),(1176,309519166034501308108228821040),(1177,106114751733918),(1180,869295345141883030),(1188,1711437685778587693),(1189,11806208973589176516640),(1194,1153060609606656197),(1200,16980599013),(1203,14093884496543493054526),(1207,11585104753182225391642),(1208,89464347821974261319671843),(1212,37783433354950489835978820),(1213,37782326356633139330547744),(1215,11585127269531094761514),(1218,208915733127276),(1222,131403519107230),(1223,132504104607902),(1225,12349284499),(1232,6288279868767143998676470635765785),(1233,89464311135655545251635236),(1237,4612172442925231693872),(1240,11437445230550093021225),(1241,12101573072442370629657),(1247,3514649),(1250,9445818463005819019433),(1251,1261030437799796756),(1252,10330613552983138574356),(1253,7932955736791659724953),(1254,1531279404817883156),(1255,1531279404482338836),(1260,1603340847884836949),(1261,1531274456680013892),(1263,10957852425724612870180),(1264,1441187619047448601),(1267,16980598910),(1276,11437373172956055093273),(1278,309519165960714329613159235613),(1281,37783433354950489835978772),(1286,12544240880419607257117),(1288,32644834507279763577151508),(1289,37782916828106975730884644),(1290,4612235510914080219156),(1293,32644797613767974040444964),(1294,2398292919958219440136),(1297,1711436584387567645),(1301,10330568524683177787400),(1306,2072620),(1310,1441214007527841809),(1312,106115691372688),(1315,999917878961709203),(1316,99140625102983328589750280),(1318,1396207697866973234),(1319,208915733127260),(1322,15385039471619369934884),(1325,137453047701667),(1326,9445818464106203160752),(1329,4612235508165166907412),(1331,7932955736791659724959),(1336,767561209928672056132652630020),(1337,1441187619047579689),(1338,16778936483),(1343,90673421170501635002310673),(1345,105015307264163),(1346,10920981434130827083801),(1350,34156139369251541724037128),(1358,14093884482798926389303),(1362,963857191877664917),(1366,107598382910851810972770345),(1368,693303852728554641983300378632),(1373,94905178111042243969392659),(1375,2072604),(1377,12101532543345400250376),(1381,4612235519711112765476),(1384,1441187618846269481),(1391,13134568226422339739683),(1392,10330361344806667583505),(1404,1261025489527668753),(1413,1531305793096949828),(1415,179),(1417,1441205211434975257),(1418,11806353092075116109849),(1419,999917328869679127),(1420,3726688208735562776580),(1422,10330325317109160247304),(1423,1711436583582261277),(1424,229256563753019),(1425,1585320401322631191),(1427,13134563722822712401961),(1433,37783433354950489835864084),(1436,68725584339012),(1438,12482699315),(1439,37783433354957087979569237),(1440,107606942218116410311876649),(1441,107599010100150317097525289),(1443,37783433336941040000933929),(1444,37783433377478385121165360),(1448,32644797613773472068378665),(1450,26295833830209098598187012),(1452,38386973832960382815485977),(1454,100616455266454),(1456,10330361346456203501573),(1457,1130522268021661844),(1464,4612172463818771538005),(1469,1715938534814793778),(1471,1507476),(1473,1026939476592181396),(1474,33249297426088229970690070),(1475,137453383622834),(1476,1441205211434917905),(1478,267426484283635825972804730948),(1480,3468402264857574424596),(1481,16624574865259053319356424),(1483,13134644787066249257001),(1486,5192928283519811308399118393860254),(1489,12544240884268099280916),(1491,124825649627337670324174870),(1496,819742003801809045),(1499,14295695513),(1503,4612235519711112724528),(1504,12987070831177568067609),(1514,14646867932857311076356),(1523,860287595661549730),(1525,103669226418631031535222806),(1526,31435871713096798380015638),(1527,3837386685925653004313),(1531,11745296521),(1534,1711489362825265260),(1536,15385147566806989971524),(1538,2804112281281264459785),(1542,132504104542374),(1543,13208337187768711389231),(1549,15385147566806989971476),(1550,139104396091610),(1551,139104127590618),(1558,11437553315291882373142),(1560,572025878663061589),(1561,4612235519711247114276),(1562,14295515285),(1564,14093884491596093153335),(1566,9445818447612454936752),(1569,37782916774054983438393364),(1572,4612194984565418467353),(1577,37783433354947741056475161),(1579,1076461477823897769),(1580,228702781161520),(1581,3911164656671443402770),(1585,1585320401322909713),(1587,229256563884124),(1589,64986884076261718724296848),(1591,15237519572122034954262),(1592,1603340847884836900),(1593,14160674900),(1594,131955422699664),(1595,463918594066292761),(1597,4612194978514614853657),(1599,16175161573),(1600,10872889493),(1611,25993897577256564964868112),(1613,37783433336941039598608429),(1617,1153054011731583152),(1619,141295700803680),(1620,107599010140684363212816420),(1621,138554573095021),(1622,10847144907794861588519),(1623,37782916796572980434305056),(1624,11474424287090700599338),(1626,4612172460517820334109),(1627,26296534919090384597655577),(1628,59156690237917128825461407159616364585),(1631,999917328870719511),(1632,999917329072046233),(1634,76468358412668694836879392),(1637,1581114),(1639,4686036006804966973481),(1642,1711436585461456925),(1643,1441214007528112169),(1648,139103926198485),(1652,11806425167262682292249),(1654,828762940978290711),(1664,1053968221517553861),(1665,137453383622839),(1674,968378385838825634),(1685,534855083523274103454310801556),(1688,132507057823962),(1689,132507057733676),(1690,1148548761561784510),(1691,9445818464107075682480),(1694,14056905430107817541668),(1696,10920927390935567114248),(1704,102761830983068565259853837),(1707,13134568225872583958569),(1713,360476),(1716,1286188),(1717,11275149415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18944368a15013d 0x23446e88290f4e 0x212c056886b09ba 0x21cc42f86650152) (w 0x1acc4418a351102 0x229c0348879068a 0x103a034c0f505aa 0x27e0c483df173a)) (q (w 0x27a07ac48710d9 0x444185130722 0x212c333885e813f 0x6266b48873146a) (w 0x3d621c83cd01e9 0x3d20c9c1930655 0x3d61e480f7086e 0xee423081c90f59))) (q (q (w 0x217442f83550cca 0x1a4439888109ba 0x23416c88c110f2 0x28d40c980ad10d6) (w 0x3de1958d691096 0xe320c9c3551099 0xd1443342af9506 0x64c66b40f781ee)) (q (w 0x214c11281588723 0x1dac3bf8391064e 0x64c46e8823105e 0xd14056886710d6) (w 0x217c165866505d6 0x22046b4884b10e6 0x1a442e82d9146a 0x56619580f710fa)))) (q (q (q (w 0x43c3b580570399 0x1c6c14980111046 0x19942e483311866 0x442b888788023) (w 0x21741aa82cb0b2a 0x219c439885f00d2 0x5646b4884b068a 0x3dc43e8a351102)) (q (w 0x2c3c58582ea8023 0x2edc43584dd0766 0x1e9c6b4884b0022 0x2c7c51a88811052) (w 0x212c42f8bb710d6 0x28d44408d6910e6 0x335c59087768023 0x28d4425888109ba))) (q (q (w 0x217c1aa887d1ad2 0x2494034885d10e6 0x2304008831d10ce 0x220465589aa80af) (w 0x199418680f481ef 0x1d8445e83550596 0x137442240f5823e 0x21f4653858a823f)) (q (w 0x189c15180f682b3 0x9dc0e4845881ef 0x1254436840f0872 0x63c29183b90a8e) (w 0xfc421584b70c82 0x11e41b7809f0cf2 0xd5433280f510fa 0x220407b8ca709ba))))) (q (q (q (q (w 0x28d40c4884b10be 0x21746b4887305ce 0x219c18f892500d2 0x4418e86b31106) (w 0x27a0c7c05710f2 0x21f4699867b08aa 0xc8c07b866501ea 0x219c492806910ba)) (q (w 0x4418e86b31106 0x22040c7805710f2 0x16ec24c868e81eb 0x21e44928881023e) (w 0x3d442f818f00ae 0x11e469940578022 0x3d6441887d194e 0x11ba02bca3500ad))) (q (q (w 0x47e223849709c6 0xc7443380690311 0x21ac056811f0022 0x64e2c4818f80ae) (w 0x16e44d882251961 0xb2c33c8617013e 0x72642e885f06aa 0x27c23784370791)) (q (w 0x7241f88b6309da 0x125c07b887d1a66 0x19940c988790312 0x217c44082cb06aa) (w 0x2b40c78873146a 0x219c441805710d6 0x44492831d0d66 0x3162008c06910ba)))) (q (q (q (w 0x350202bc2950262 0x1a643380250916 0x27e43389ab10b9 0x3de26786650bc9) (w 0x1b4411582d31575 0x95a0c4c6e11236 0xb4456f81b7040e 0x63e0e385570452)) (q (w 0xb2c01982b90895 0x6de32b83048327 0x1a220e4c51f1105 0x149c44141cd96f6) (w 0x3b403b8c96840f 0x2a13bc025138e 0x15dc48d86ef0456 0xe7c0b98b8915a2))) (q (q (w 0x1ccc2d1891b0b82 0xa741cb83570362 0x1c61f680708017 0x34d453a88b117cd) (w 0xf4c22285590cf6 0x165c207836f0246 0x21604281ff0c46 0x80c1dc89df041d)) (q (w 0x137c166412390f2 0xd1c0b683731096 0xdac414876f068a 0x10ac61e42b98596) (w 0x1cc28e804c859b 0x16941ee86370a86 0x138c1a3835d0086 0x15b42ac802d0756)))))) (q (q (q (q (q (w 0x230428984a705d6 0x144c16683cb161e 0x169428c81f280e7 0x15b4698815d0c6e) (w 0xf2c039846908d6 0x16aa039c513059a 0xde09c813f006e 0x220a0f9cb8707a5)) (q (w 0x148424442d18a22 0x146c44140d781ae 0xade1ac82b685a7 0x21e06f80870111) (w 0x2e0a044c497069d 0x9ac65642e78caa 0xc8e2ef8456861b 0xc20ccc3170331))) (q (q (w 0x19b41a640318002 0x6ee0dd83e48657 0x51a040c0b70101 0x165c2c041478292) (w 0xd633680348663 0x220a04ec6630139 0x19ec44143478cf2 0xd3e35a8882869b)) (q (w 0x220a1acc6b11105 0xe0c44143918d72 0xeae35288828707 0x220a1b7c36f1105) (w 0x187444143c58c2e 0xf2e35188828793 0x220a1bdc37b1105 0xf6c441437586ea)))) (q (q (q (w 0xf6e2928882879b 0x220a1c5c38b1105 0xdf444143898712 0xdfe1bf888286fb) (w 0x220a1c3c3871105 0xf544414385870a 0xf7e282888287ab 0x220a1f2c5231105)) (q (w 0x1aa444143f78d5a 0x103e355888287fb 0x220a225c6a71105 0x1a4c1b644558d5e) (w 0x115e349852a86db 0x212a08ec11d1095 0x504425411b8236 0x116627c884a8283))) (q (q (w 0x212a054c0a91095 0x50c425446189ce 0x49e09581268287 0x102092c12b0249) (w 0x4ac02140418256 0x2c609580b08087 0x13fa0d0c12b0341 0x4ac0d144798256)) (q (w 0x4ae09583508347 0x12da1a8c5390c89 0x6d400744878a7a 0x3e1e787af0fca) (w 0x6d6225844d081d 0xf4a1f9c36b07e5 0xf54225839d0392 0x9458e89c6889b))))) (q (q (q (q (w 0x111420480f28917 0x126626086588813 0x139e05584f108e9 0xcda27cc38307f9) (w 0xb4c0da44fb824a 0x1416271892e89ff 0x125c05584f108dd 0x12440e484888157)) (q (w 0xdbc1ce446f888a 0x219416388688913 0x8ac36687f88a23 0x6b41b981050462) (w 0x8c61b5876b11f6 0x21b424980d10055 0xe41db83fe8057 0x5f21ffc5d909aa))) (q (q (w 0xe4a011c023052e 0x57a0bec23d0bd6 0xd1c1f8415f82ce 0x2d644204167869a) (w 0x314a11ec85f10da 0x220443688410cbe 0xb1c31985bb052f 0x69226ac86b063a)) (q (w 0xdec2074519902e 0x34e06980de8a37 0xfda28ec4b31161 0x10c4014451f8792) (w 0x112a014c6430446 0x59c2254521840e 0x14c40b485748a47 0x1402292c44b07fa)))) (q (q (q (w 0x1320e9c63303a6 0x1402293c37f06fa 0xb1c31981d3092e 0x14b628a844a8a57) (w 0x14c615f85150051 0x210229bcbb7102d 0x138c435453d8d76 0xfc400885578a7a)) (q (w 0x156e2d7840d068a 0x16bc1f884b10a39 0x2640c9451d881a 0x1cac411876b06d6) (w 0x1a3441487a7105e 0xb1c4408665012e 0xd9465f40998b76 0xdbc25c835305ea))) (q (q (w 0x314c43680990792 0x208c45482cb0c72 0xce442f86650d1a 0x2662dd82c71102) (w 0x130404c85371081 0x12bc163855b0b7e 0x138c43584610962 0x217420685af07e2)) (q (w 0x14dc29e40998a3a 0xfc4271886b0132 0xb1c206855b0b7e 0x155c1f840998b5e) (w 0x9d20c9c5af081a 0x83c34683b50cc2 0x1f9c3a388bd1802 0xf3c05f857f0fde))))))) (q (q (q (q (q (q (w 0x165c24a886d170a 0xdbc30881db0a8e 0xa5425084af0792 0x44359886710ba) (w 0x1304435892507e2 0x18d42fe840d0b76 0x64c18986370b5e 0x138c1f841938132)) (q (w 0xed40c98880876b 0x64e2d7840d058e 0x2e4a28ec2c71101 0xdd4059885f0596) (w 0x126c012840f091e 0x161c2a381db06ca 0x126e42080970792 0xd8c3b0873f1341))) (q (q (w 0xdb413083451836 0x16bc2dd84c10936 0x12cc257851d0c6e 0x214c187885d0962) (w 0xc7442080970636 0x18d443580990326 0x7dc104426188c2 0x5f653a844f02fa)) (q (w 0x1e241f08b1701d5 0x21e403f83b90e26 0x940be82e50406 0x9841b783dd09aa) (w 0x11844208853012e 0x130425784b30962 0xc7418d830f0b5e 0x21ac28e80990326)))) (q (q (q (w 0xed42d7840d07e2 0xed203fc40d0b5e 0x5f61fd8099881a 0xf4c2228a5b0009) (w 0x16c403f817d0726 0x112432d417d8132 0x2642d8817d05b6 0xd1428c85008133)) (q (w 0x26420682c70c66 0x21e432f8b3e8133 0x16ec26082c71102 0x5f42c7887882fb) (w 0xc6c298417d8132 0x165c03f88530327 0x303c39841f78132 0x2b8442e8c97061e))) (q (q (w 0x20a403080eb0916 0x1c4c39f864d087a 0x1a3462987610fce 0x9404b8c1b1406) (w 0x2104429865f08c2 0x7dc0c988811a62 0x1304163817d05ca 0x18604c807f0b76)) (q (w 0x34c443c82631a65 0x316a03fc8810cbe 0x41404e8561016a 0x22a43b587dd05ea) (w 0x208c414836b0596 0x217419c868d10be 0x34cc2a9858f0b42 0x210443c83f10032))))) (q (q (q (q (w 0x1fc28e865f1a62 0xb1c030886b09c6 0x26420685bb0982 0xb1c29b81a480c3) (w 0x14ac2ee83b480ff 0xb1c319807f0a02 0x1fe1a2831d081a 0x147c2c3406180c2)) (q (w 0x18a04ec5150a66 0xb2c1a985270026 0x217445483b11082 0x208c18d82bf00fe) (w 0x98c34688530032 0x16ec26085530b1e 0x220433280990a2a 0x138c40b4063858e))) (q (q (w 0xfbc163840d0b7e 0xd14008853c80ff 0x1fe271886b00fe 0x27204cc0610d65) (w 0x18cc42f8063074a 0x34c443c8d330672 0x1132031c09900fe 0x71c14a820f03a2)) (q (w 0x214a04ec2630406 0x144c04e80b58a4a 0x10341f885af0b62 0x1a3441787470132) (w 0x34cc03188670cca 0x220403f8d3110f2 0x217c2dd84c1058e 0x11343b08a4c813b)))) (q (q (q (w 0x71c5a886591426 0xff41a980b50406 0x219c04e84f910ba 0x16bc43c809900c6) (w 0x34cc1f88d310b62 0xb1c440851300fe 0x18e20685bb0982 0x112a03fc1c90b6d)) (q (w 0x1c43540998392 0x2d61b580d4813b 0xdac05c83c301a9 0x3ae2498b828173) (w 0x5f61bd83df0761 0x64e1b7839107f9 0xff41d883cd0589 0xe441d841a58326))) (q (q (w 0xdbc1fe41f78586 0xa743398ce884c3 0x21f42cc88788587 0xb6e1e285b8858b) (w 0x228a172c1c9081d 0xd8e1b3836917aa 0x224c2d5866f0651 0xda620b83fe86cf)) (q (w 0x33a1e1c36f0895 0x64a067c49507ca 0xff21eec52702ce 0xdbc22a43ff86f6) (w 0x54e0a98304881b 0xd1209ec0ad0279 0xeac2a1443d8ba2 0x2b424b817a8757)))))) (q (q (q (q (q (w 0x1186169851a82f7 0xff2245c375081d 0x10b42a1449b86ea 0x102c0948142885b) (w 0x146c0e480da8253 0x24e418281b705c2 0x3e40c8858703d6 0x36e1bd83df062a)) (q (w 0x6de14383870099 0x18b40a4827300a9 0x20141cf8155042e 0x4c402b87770e7e) (w 0x71c2eb887d0b36 0x19745fe4149852a 0x72424a80990a82 0xe5402a814710da))) (q (q (w 0x38450d81e706de 0x1562898867032a 0xe0c07d838f0739 0xc14059886d07a6) (w 0xc4c0f78b5d048e 0x9ac02a885d05aa 0x1dfc3ac882904ae 0x1f8c3ee88a90f5e)) (q (w 0x74408b85690fb2 0x2a409182030772 0x52414a81c70bae 0x384008886710a6) (w 0x200c094405590f2 0x125c04486010a82 0x144c02a886b09e2 0x4443388530292)))) (q (q (q (w 0x65407088790152 0x3ee1b084f880ab 0x220208bc3470899 0x15602a8123957e) (w 0xfda094c0071081 0x80c03441478712 0x154034c84110f2 0x214c55f88811ac6)) (q (w 0x1504335840e80ab 0xb444f381c90132 0x12dc0b883f08293 0xab4699835082e3) (w 0x5c20f5c3e505a6 0xfdc1a683470716 0xcbc1f841718a42 0xf1404c426b890e))) (q (q (w 0x152c0d04273868e 0xd34271815f0a82 0x12442a6827307e2 0x57e0e4846f088a) (w 0x175c1dc835b1935 0x51e1e481468343 0x3ec1c18153066d 0x1f7423d40fb86c2)) (q (w 0x54e26e82051052 0x13740d0c4390341 0x79a170c8790022 0x91c1ca885d1346) (w 0x128c3aa808d0266 0x175c14a81c70772 0x1cfc3bb815310fa 0x21b426e80110cb2))))) (q (q (q (q (w 0x15443c820305c2 0x592099c86b10ce 0x5961dc84391aa2 0x18bc30884150a8d) (w 0x26420785fd050e 0x59443681c9092a 0x1d64373880704ba 0x11ec3f187e10fba)) (q (w 0x21f410185cd038e 0x220414a89e7058e 0x21ac43380550022 0x2202099c13310f2) (w 0x21f443c801102a6 0x15409982d1040e 0x21ac003884110d6 0x32e412b413390ce))) (q (q (w 0xc4c3ac87dd013e 0x4243a6882f1052 0x9c400a80450492 0x55410b816b02de) (w 0x1ddc39f8a3d073e 0x440e380570262 0x166c15185c9015a 0x13b41da4045892e)) (q (w 0x1f6c4468b4280af 0x83c39e873f1152 0x7441804153838e 0x286c1b781e702a6) (w 0x54e00885d7038e 0x324095812501f5 0xb5418981ef00ce 0x9cc02b4067815a)))) (q (q (q (w 0x19c42e81530846 0x21f4653811f052a 0x11405680110406 0x125c433805510f2) (w 0x37a022c6850266 0x5ac080810905fa 0xf941a98015072a 0x1d1c22583fd042e)) (q (w 0xfc43f185af0efe 0x2241d989550ad2 0x13bc30385d50846 0x71c2e689e705a2) (w 0x2b40088881023e 0x219c43c859b0546 0x19e0998045092e 0x2204064c2c710f9))) (q (q (w 0x2132022c04500ce 0x1ddc45e81310552 0x166c2e4884111e6 0x3ee2d4861280cf) (w 0x97c0ac842b0081 0x1a741b780f50c82 0x89437e880101f6 0x1db43cd8327056e)) (q (w 0x1d9414582910542 0x21b44fc8cb70ec2 0x57c33283550596 0x2104439887d10be) (w 0x21e402a813300ce 0x2d0a020c867008a 0x27e417c864f029a 0x1dd43bb88a90fb6)))))))) (q (q (q (q (q (q (q (w 0x79c4368395017a 0x175c50d887d02be 0x5dc02081c7052a 0x21e409980671082) (w 0x10602a8867008a 0xff41fb81eb05cd 0x56402640fb8266 0x3ec1c58389055a)) (q (w 0x3d41b7854f186a 0x4cc653887d02be 0xfc207ac055008a 0xd1c1f28d330122) (w 0x2461fe83f7069a 0x88207dc63110d9 0x1d1c080c0251562 0x17f407d87ef0dd6))) (q (q (w 0x21040bb8b0f0122 0x3ee653887d02be 0x10c413582d302e1 0x4c61c4838b009a) (w 0x1f9409885fd0c61 0x3ec1a983950eea 0x57c436884102ee 0x24207dcca710fa)) (q (w 0x10a41f140918262 0x941e78ac301da 0x1fbc3f686eb0f1e 0x3ec31882910542) (w 0x154c04885fd0b22 0x21f40af886d01ea 0x5dc099887910ba 0x15443380451082)))) (q (q (q (w 0x329c0208069194e 0x219c43c804500ce 0x28d4440404180aa 0x95c1148b5480cf) (w 0x23843a9809514fe 0x16c38b873f06ae 0xa540e38177150a 0x21e40f0886d0b9a)) (q (w 0x279c1a0885f09de 0x19c42088810192 0x219c02280410266 0xe32020c85300aa) (w 0x6dc207404587ca 0x1560e483610132 0xa1c0c588950881 0x52404c840f09e6))) (q (q (w 0xb444f381c9092a 0xa0c1c64067858e 0x1a42034c3fd0726 0xe2c5334091880a) (w 0x3d6094886a8193 0x4442040fb8022 0x4ce0cd85828263 0x219a067c365019d)) (q (w 0x72c58c40fb81f6 0xa4c56581cd00f2 0x217c165866506aa 0x14459c84d91006) (w 0x175c16283b90342 0x14621c862710f2 0x217402884dd04f9 0x146433887910da))))) (q (q (q (q (w 0x40c059841d0d41 0x5361b786428293 0x5342a983cf07d5 0x200c42f82cb0cca) (w 0x140c1f285390562 0x163c32e83c282a7 0x10e42eb81a112f2 0xdbc29141558772)) (q (w 0x150c20a842b064a 0x5240a981550982 0x175c0ca80a907a6 0x526436843910f2) (w 0xdbc1fd82b11a6d 0xf4c2c783e505a6 0x137443681a102aa 0x329c42e831f0292))) (q (q (w 0x10443c805110fa 0x1040ff80191102 0x195c1b0863e80a3 0x2d2432389308293) (w 0x2c3c541800482a7 0x566054815589ca 0x1f7422f808d02a9 0x137410288290f4e)) (q (w 0x17f422a415582b2 0xa742cc815502a6 0x12541dc85d7148e 0x33c1c641538392) (w 0x103c02a83c906de 0x21f465381330132 0x22c24a81c902a6 0x220418f814908ee)))) (q (q (q (w 0x144020886710f2 0x21ac094886b01f6 0x15651a805190ce 0x158405f809b1631) (w 0xbd44e7843b141a 0x1ddc45488990fb6 0x22e1dc84390eea 0x10e45c681351421)) (q (w 0x6ec0de409b8772 0x9c07f8c8105d2 0xf54043823f009a 0x641f28069079a) (w 0x16d4048406983fe 0x154c034844b07aa 0xb444f3816b0136 0x48c18f88790b9a))) (q (q (w 0x15443683410d0a 0x1c42082c510fa 0xb1c020886710d6 0x22c1ca406980a2) (w 0x21e42e682c500d2 0xb2c3428123053a 0x21b41a0885f06aa 0x2174163887d00aa)) (q (w 0x219c43581ff0032 0x19a02ac04100a2 0x7fc00c80550682 0x219c43580071082) (w 0x4f2028c04100a2 0x1460288041092e 0x210202ac5ef1099 0x104033c1ff0062)))))) (q (q (q (q (q (w 0x18cc020c05110ce 0x1a61b0848a80a3 0x20a43ee83b90ad1 0x217c332868d010f) (w 0x71c2eb82030672 0x137402088790262 0x2461a280408117 0x2440e385d70945)) (q (w 0x21ac26e808b012e 0x14443c88531102 0x11bc07885408117 0xd2c515409b8392) (w 0xf5404c40bf817a 0x13b427183f1068e 0x21b2067c4910136 0x3c605980bd08de))) (q (q (w 0x12642b483b30111 0x3ee2eb81c70fb6 0x149c06f81c90265 0xa641d8887d06fe) (w 0x37e0ce83df0516 0x125c1a380570ff9 0x149c0d240ff815a 0x15ac02380d28253)) (q (w 0x4a2069c19d092e 0x84407f80d303b6 0x5407d873f01be 0x2b405782030212) (w 0xf7c176831d0ad6 0x67443c8853038e 0x5642084970082 0x210400a867d10b9)))) (q (q (q (w 0x244440808b0082 0x19644df80be802b 0x2be012873f0e8a 0x74414c848910f9) (w 0x9405782131016 0x21e40e3820307a6 0x38417680cf10da 0x27e2069c04107be)) (q (w 0x37e1a98375167a 0x22a417b864b168d 0x2e5c0ed85910fb2 0x214c07880d30aa6) (w 0x30d415340d390f2 0xdec03281f501f7 0x217c33280c30082 0x54069885d0672))) (q (q (w 0x22c42988810122 0x56020887900a2 0x22e1a383d507f9 0x1cb2061c22b01a9) (w 0x3340cc81f905be 0xec4190884081a7 0xdec06d81099266 0xc8404140db87be)) (q (w 0xee434c89788107 0x125c435886d0872 0x67c43c85d70106 0x217c33281311082) (w 0xf9406d852706ea 0x20e02080150392 0x20c084819d1081 0xf9400a804107be))))) (q (q (q (q (w 0x36e0e4886c8107 0x8ac31984df01a9 0x1db445e83270d1a 0x136c06f82cb0ec2) (w 0x20c00a81ff01b6 0x1994293804f06a6 0x217c04888790bae 0x1ada06dc04106ea)) (q (w 0x3f45c14129879a 0x7441f58219086e 0x154c2c78bef079e 0xec42c3853b0252) (w 0x136c16583df0636 0x1441bc886b03fe 0x244665866510da 0x140c0e483e51266))) (q (q (w 0x10400a808301b6 0x9c27b408390f2 0x54293837f1266 0x352013c8410082) (w 0x1dac193822b1746 0x129434687a71046 0xb2c332809709ba 0xd9406740918bae)) (q (w 0xd14048886b00fe 0x6426d83df0c66 0x384027885f03fe 0xc9c26f80c28123) (w 0x1d843b1876d094a 0x43422e40c38cca 0xc9c1948227061a 0xd1406189f881b7)))) (q (q (q (w 0x9c048886d0c66 0x149c42f804f0596 0x10426d835306ea 0x9e00a81ff10f2) (w 0x1b2c24a840704cd 0xc840ce83b1057e 0x13741dc8978809f 0x74a048c6650872)) (q (w 0x2b402985410a0a 0x217c048886b092e 0x13c43686330672 0xec408482b50bae) (w 0xf7c4208321033a 0x5443c80410106 0xc6c00a404f804e 0xee459940538082))) (q (q (w 0x26a048c09709ba 0x21aa04dc49109da 0xd142eb809b0122 0x19741a6834707e2) (w 0x20c00c83df081e 0x540ff88790082 0x14402780e1004e 0x208c637808a8137)) (q (w 0x1304271868d07e2 0xfdc2fe84350a86 0x3f60f48c348187 0x103c32a84730702) (w 0x13b4209854318ea 0xaf443e80c307da 0x217c33283b1057e 0x30e1ef83f70672))))))) (q (q (q (q (q (q (w 0x6442c3898d18ad 0x2f41fb83d30186 0x175c0ff84db10da 0x21e402083df068a) (w 0x217c332837910d6 0x26c43683450672 0x9c027805300a2 0x5402088790106)) (q (w 0xd2402040159102 0x32d442d4015802a 0x4c414a85d71356 0x21e400a888110ba) (w 0x3012013c86710a6 0x7444ed820d077e 0x9b4036830510da 0xe5c12e825706a6))) (q (q (w 0x1dfc3ac87470f4e 0x20bc414831302e6 0x17c44208cb5195e 0xa5416a84cf0bae) (w 0x21e44408131038e 0x9c433886b002a 0x32d4401402790a6 0x217a020c2950bae)) (q (w 0xa542eb8041013e 0x219c00a88790262 0x10445b80268083 0x9e42988811082) (w 0x191c3bb87db0289 0x21e46b1841f162a 0x1060138867002a 0x2b7a027c87300b1)))) (q (q (q (w 0x23c02f86cd0b86 0x14344e3827716c2 0x2b4437a84d70b3a 0x1f4c58988550732) (w 0x20b43bf86eb0fba 0x217c511882f1052 0x21e402782ed10e6 0x32d2027c015030a)) (q (w 0x10402782950bae 0x9c00a887910ce 0x28d4013c8531102 0x13e1ac887c8083) (w 0x21e2028cabf004d 0x1040288015018e 0x29543bb405390ce 0x98402cc353072a))) (q (q (w 0xa544f3885d198a 0x226c1ca405f838e 0x103c4538353011a 0x54268817f085e) (w 0xdbc2a780048107 0x355c32487e2811f 0x16ec60e84a1011e 0x20c1a0869110be)) (q (w 0xa544f3886d0872 0x5443c817f038e 0x20c02c806c8107 0x17c0f783131326) (w 0xa54435887d09a2 0x540bf8879038e 0x2104433804100a2 0x1660138053009e))))) (q (q (q (q (w 0x29fc25080c107a1 0x108c2dd8c1d10da 0x9fc1918ce10d22 0x5a41c688a90ea6) (w 0x9843ba87770896 0x22b4165894b06de 0x217c14a89e710ba 0xf14225405f8682)) (q (w 0x20e4f38ce1085e 0x2b443e88a700bd 0x21e402081c700b2 0x219c00a805102fe) (w 0x9c029804f1082 0x1461aa805a8083 0x20c1e2838b07f9 0x307202cc9e719c2))) (q (q (w 0x5402c869111d2 0x14442e8d0313ce 0x28d443e834110be 0x6144358053009e) (w 0x21e44338007161e 0x10401389e7002a 0x7fc018400790a6 0x9e4338131000e)) (q (w 0x7fc26d85fb1ac5 0xaa416e882a8063 0x54401885f1102 0x9c43c85cd10ce) (w 0x1b3c0b9897a8083 0x2ce403c81cb048a 0x1e9c1dc89cd0382 0x8a42eb82931052)))) (q (q (q (w 0xb2c3328355064e 0x133c2f888230ed6 0x136c435880310be 0x146433888103fe) (w 0xf4c0f684931a55 0x13ac1f883fb07ce 0x974017814308b2 0xedc37d402f98e2)) (q (w 0x44c48d84d3082e 0xbc0e5824b0da2 0x5ac0c381730dc2 0x20b405489250736) (w 0x1d643bf82930216 0x89c41487dd105e 0x1dac19382290456 0x19942eb82a91046))) (q (q (w 0x200c42f83550596 0x3aa017c1ff09b6 0x31c41b785a50152 0x23fc43e802f048a) (w 0x20a43ee80a9124a 0xaa4411876b064e 0xd5416586650bae 0x21e400a880310be)) (q (w 0x219c00381ff09b6 0x1044408051004e 0x21e400a8027000e 0xd54332824c805f) (w 0x21040c2885b0083 0x220426d85d7005e 0x7fc00a887910ce 0xbe55f8027000e)))))) (q (q (q (q (q (w 0xac40a68ca30865 0x984225889502d2 0x171401b405186de 0x1cac44f836913b2) (w 0x1a6c0d487ad0f52 0x2dfc268808d1902 0xbc013817f10f2 0xd04028885f063e)) (q (w 0x21f402781ff0032 0x78c00a800713ce 0xbba01bc007063e 0xd0426d885f06aa) (w 0x7fc43c8037053a 0x9c00a817f000e 0x16644064037805e 0x1c01b8066809f))) (q (q (w 0x43c0b08608806f 0xadc147829b0452 0xb2c1aa832712de 0x16f2028c66512f6) (w 0xd8422a8387070a 0x23541b7885f0a06 0x135c0bf89d900a2 0x20bc39588230ed6)) (q (w 0x20b43e988290fba 0x4aa028c5d70c2a 0x144029c86b0992 0x7fc26d887d063e) (w 0x4c0a740519102 0x154c2c78c710ac2 0x140c42f8361081a 0x318c020803d06a6)))) (q (q (q (w 0x21044f088251782 0x1bac3ee87d300a2 0x20bc414882d0efe 0x22042eb861509ae) (w 0x5fc0ff887d09b6 0x10621089fc807b 0x14631382c51102 0x14c14e85cd009d)) (q (w 0x210c19e8818809f 0xa740278cb5053a 0x21e401b803d0b9a 0xbc0138015000e) (w 0x96c097832c800f 0xff41a98366804f 0x1e0038866805f 0x6340fb80d30099))) (q (q (w 0xf2401bc31706f6 0x13626b8566807b 0x1a027c34d0a51 0x138400240538692) (w 0x276443580ad1326 0x199434688290fba 0x220426b885f0bae 0xc74319833910a6)) (q (w 0x21e400a800700a6 0x17e319800680b7 0x18cc19c804d10bd 0x14c02d8881009b) (w 0x16e43c8007002a 0x1e62eb86650121 0x11dc09c81110885 0x11b4239849d011a))))) (q (q (q (q (w 0xbc40764083886e 0x15ec2bc836707b2 0x1dac16585530656 0xfda047c58f0fca) (w 0x1284257844301be 0x23c2fe8a5d07e2 0x70c1d986d30106 0x4c63883690ac2)) (q (w 0x1f74375882b0b1e 0x20bc39585511052 0x22a403c886b02f2 0x19943468823045a) (w 0x18cc2a984d70bae 0x1c1c88853057e 0x2104029888109b6 0x1e643c801500b6))) (q (q (w 0x31c41b481c3005d 0x16841e2858f0026 0x1dac41582cb00f2 0x1cac2a888290fba) (w 0x1a344118179105e 0x154c26b85d70cca 0x136c00383910c66 0x16c42080531102)) (q (w 0x1e2017c879002a 0x1c665802f068e 0x5443c8881009a 0x1bd2017c053000e) (w 0xd8c3668293021a 0x72c44585510a92 0x1f94395879d0386 0x208c417882b1866)))) (q (q (q (w 0x9bc26b86650596 0x17342a9888109b6 0x18cc42081790b1a 0x9ba026c87d1996) (w 0x21f402f8881043a 0x16c029802f009a 0xbe43c8015000e 0x195c1a689cb0a51)) (q (w 0x16e1b0849a809b 0x328c321806b07b9 0xbc1c8836f057e 0x1ae00388530636) (w 0x1e600a820b10f1 0x149c06d830305f1 0x632041c2cb06a6 0x22c1d882410512))) (q (q (w 0x152414585fd0106 0xb1402884210c56 0x1e443580ad09c2 0x20ac454876b0f3a) (w 0x217c13786651046 0x5419c84db1102 0x214c18d8053005e 0x1ac43e85cd000e)) (q (w 0x1152028c05f10f2 0x14bc2fe850302c6 0xb1433284210c56 0x2b419c83a710be) (w 0x220426b807910d6 0xc6c029801500a2 0x21f42e6800710a6 0x14602f887900d6))))))))) (q (q (q (q (q (q (q (q (w 0x17344408c491081 0x1ac43e805f00a2 0x146029801510f2 0x12b4436814b0311) (w 0x89c3e385030926 0xd4c196819307ee 0xda41de80d50b56 0xecc07b886b015a)) (q (w 0x2b7c55685690c9a 0x1d643ee8a7f164e 0x20bc414882b0ed6 0x19943d8868d1046) (w 0x80c42f86591426 0xdbc319833909ae 0xbc00380150722 0x21e42eb8051038e))) (q (q (w 0x14e029888110fa 0x142035c827000d 0x12b458c40798406 0xca409d81570072) (w 0x1b4411386e1021a 0x69c3268095004e 0x154453f818f155a 0x1dac39587590fba)) (q (w 0x284c411882f1052 0x17c26b81790d1a 0x16c42f866500f2 0x1c00a839106de) (w 0x210402881c7005e 0x21e403585d700a6 0xd3c440402790fa 0x1ac020805e805f)))) (q (q (q (w 0x21e42cd85cd002a 0x5602880270532 0x1e00a8345000d 0x12c1ff804d07ed) (w 0x214a00ac037007a 0xf6c20740278636 0x18cc4334037869a 0x219a01cc0070002)) (q (w 0xf600380010692 0xc740f18b7110f1 0x332a020c8790bae 0x24c0e586510462) (w 0x175c0e083b912f2 0x208c02088290f4e 0x21e426b865f0d16 0x219c01e88810072))) (q (q (w 0x217a026c0070002 0xce4075886d153a 0x3204026886b11fe 0xc74429804109d2) (w 0x208c47d800110ce 0x1c26b865f0d16 0x10601c803d1102 0x332c00380b910f1)) (q (w 0x29fc2b48a130806 0x219c02081c70406 0x208c3b585d70002 0x20a43ee882f0eb2) (w 0x21e426b865f0d16 0xe401e8881000e 0x1c2ff88788083 0xac28483d6809b))))) (q (q (q (q (w 0x1934026886b015a 0x71c1018b470ad2 0x10426d885d03fe 0x20b43d787dd0fa6) (w 0x135c34588231052 0xf444085d70cbe 0x219c18e88790072 0xae43e80070002)) (q (w 0x8c201ec629000d 0x242020c85f0596 0xac420865f0bae 0x1c43c803d0072) (w 0x154c03d822c809b 0x4fc04a80410da6 0x15443348033020a 0x13419c885f06d6))) (q (q (w 0x5e4000886709b6 0xac42081d709ae 0x1cac41188fb0ed6 0xf401c8949105e) (w 0x2d02019c879000e 0x20a43ee87a70bae 0x135c43c80071292 0x242403b87d48083)) (q (w 0x27241b483bd01da 0x284c2018569004a 0x208c0bc85d70406 0x1f7441786eb1056) (w 0x197c0e389491052 0x10426b8879000e 0x210401e80390066 0x209c288402b8056)))) (q (q (q (w 0xce01580070002 0x1a020c43912f1 0x32c002404d8d66 0x14664084950206) (w 0x13a4028804110d9 0x5b441487dd13b2 0x21e42eb83b909ba 0xc740ce80070cbe)) (q (w 0x10601586330066 0x104028c17b10d5 0x5b2020c31d0056 0x1c2eb84dd010e) (w 0x214c1018879038e 0x14402086330066 0xac0268841063a 0x175c04880388083))) (q (q (w 0x1c019865f10f2 0x208c1d640518082 0x132c436876b042a 0x70c1d983b704a2) (w 0x1f743978c710ac2 0xb2c1b582b9006a 0x7fc26d833910be 0x13432f85d70056)) (q (w 0x4c003805110d6 0xcc2a980410b1e 0xb32009c03910f2 0x85407980d7131e) (w 0xd628a8491088a 0x18c4040860b18b5 0xd443683cf1586 0x1f943c7885f03aa)))))) (q (q (q (q (q (w 0x1f8426084cd0672 0x2e5c131885d0fb2 0x4c4298451004a 0x197c43c85530b1e) (w 0xac0268041000e 0xcc01c805110d6 0x13a461a8b7e8027 0x263c32240358636)) (q (w 0x3cc25e842b0322 0x14e24885150812 0x21741a981f500c9 0x8cc42f8a710996) (w 0xef42388c3505b2 0x29fc2b483b3076e 0x20a43b587590fba 0x1d842aa8823105e))) (q (q (w 0x9943468a1307e2 0x130427184ed0932 0x175c248844500a6 0xe402080070cbe) (w 0x80c43c81c70066 0x21ac009803510a6 0xae015804d00a2 0x1ec437580bf04f1)) (q (w 0x1bac05f40538f72 0x940a282650fc6 0xedc69e868c80b7 0xa3423f405f89be) (w 0x7c029864d0aaa 0x2bc05e805b1016 0x197c0e3805f004a 0x7e43c85d7000e)))) (q (q (q (w 0x384029c3f501f5 0x21b400f885d061e 0x80c02080390056 0x4c01a88530066) (w 0x21f4026805110d6 0x2efc1228ca88027 0x43c088805d18b6 0x4140838151035a)) (q (w 0x23ec3ee8293064e 0x20a41b582cb0ed6 0xce44c2885f1046 0x219c2e684db0c66) (w 0x21e431382c50002 0x4c003803d0cbe 0x7c0068cca803f 0x219c0098879007a))) (q (q (w 0x21ba000c0070002 0xfcc665400d8692 0x600083448027 0xbdc17c82cf06e1) (w 0xae1528424803f 0x26fc194812d01d9 0x27e43b087670eda 0xb2c01280bd0bf2)) (q (w 0x7c4032403386d6 0xd616a8a4118d6 0x1aca00ec01d07c1 0x1574000c0070002) (w 0xe64608000800f 0x2c3c17580fd043d 0xf607088530636 0x112c1e983db0ab1))))) (q (q (q (q (w 0xdbc1c881670686 0x2e1a020c00100e2 0x2026c2d706c2 0x171c44940518ada) (w 0x154440d850d0d1e 0x18ec0ae405b96c2 0x138c223846900e6 0xea42ac856d0ae2)) (q (w 0x16a02ec00110fa 0x1c9439e87cb1046 0x9426b81790e22 0x197c49185070976) (w 0x21426b817906d6 0x21f202dc00110ba 0x208a02fc0010ab2 0x130402f82050476))) (q (q (w 0x124442e835d0a0a 0x14fc1d7854480bf 0xaec20a84c10a06 0x20bc41e82c1040a) (w 0xba402e84fd101e 0x21b4248805f186a 0x217c02d803318e6 0x114c32f83450672)) (q (w 0x18cc42e808503fe 0xf3411f40338002 0x74408b8301037a 0x23461a8b9305b2) (w 0x34043f5857280b7 0x432d834d02ce 0xbac1d0808b022a 0x16c00083df161e)))) (q (q (q (w 0x3c41ef80cf004a 0xce442f82cb18f6 0xcc020887d068a 0x38401e885d0c66) (w 0xf60b38b868067 0xf1c1b783d50bc1 0x42b685710686 0x111c227869e8083)) (q (w 0x17dc1f8834d00b7 0x1acc02ec0010bea 0xf4c1e3803c80bf 0xf600080410ae2) (w 0x1c40b381f30685 0x2c3c01e404186de 0xcc02f86b3007b 0x17e63f80008067))) (q (q (w 0xb4c27184470631 0x104000406b869a 0xce01988808083 0x1c601984a71081) (w 0xcec01e833b00b9 0x17603886b2807b 0x102039c0330261 0x2c42d4079961e)) (q (w 0x134c262877f0eb2 0x1a1c285880f09ae 0xf541a1400b8842 0x108c68083d300f7) (w 0x47c24b84f109ce 0x13ea041c001015a 0x115418083e50372 0x29cc31683530bfa))))))) (q (q (q (q (q (q (w 0x20bc415877f0f3a 0x112402685d1052a 0x3402043c2d70cb6 0x21c46b808900f6) (w 0x1744431804d07a6 0x20c056811f01fe 0x2c041812b0002 0x219c429808510fa)) (q (w 0x218c02e807300f2 0x40198071007a 0xd3423040339102 0x15bc000403d87be) (w 0x1761e38000809b 0x2038c59f0001 0x15c400040738bd2 0x1ee2f1800080f3))) (q (q (w 0x2041c5850001 0x307c00040879492 0x22e20880008113 0x2047cd010001) (w 0x118c000409188ca 0x25640b80008127 0x204dc5590001 0x1c0e7409f92c2)) (q (w 0x2a66988000800f 0x2057c55f0001 0x6cc0004085810a 0x628b80008173) (w 0xd419c8049047d 0x3ec0fa81bd0622 0xb541878345088a 0xcc33e830f00a6)))) (q (q (q (w 0xfc4038804c8093 0xd1c0474053811e 0x13c430788b108e6 0x1c616a806b0b5a) (w 0x4ac1b0860f1161 0x2e4028407180e2 0xb546b1818100d6 0x2e400580708173)) (q (w 0x136c420808510fa 0x1acc02082ed10ce 0xd34360400b85aa 0x14e11a805280e3) (w 0xc041e683d5047d 0x16b4278835d1006 0xc04059846e8173 0x18b409b85fd01ca))) (q (q (w 0x1c543ce82590d1e 0x1de43bd8753117a 0x2e40bb88f30eee 0xa8c2e880250586) (w 0x136c420808510fa 0x6f4112805310ce 0x104176800b03ea 0x22dc359807105aa)) (q (w 0x2e01980491102 0x1e403d805b011d 0x2c019c09f00a2 0x10602e84788017) (w 0x132005c00b0129 0x1a0c43e40498766 0x761dd801c80a7 0x7a02dc3b300f1))))) (q (q (q (q (w 0x20bc45486eb0306 0x7e00581db1046 0x29fa038cc390015 0x1b3437c8255038a) (w 0x314384870d0e1e 0x38c19481ad021e 0x7542618759185a 0x20bc454876b11f6)) (q (w 0x135c527836b1046 0x2c16581db0cca 0x2e6142836c80f7 0x2c667801309b5) (w 0x217c2e88c428027 0x2fe26e8339068a 0x30600583771a29 0xc5c07c83910029))) (q (q (w 0x13200ac00b06f6 0x102061c0a9011e 0xbfc6608471095e 0x3160ba8af88083) (w 0x271432180630755 0xafc1ef85270862 0x1ce039864080c7 0x19dc2418ced12cd)) (q (w 0x14243d787e511f6 0xfda063c00b079e 0x1c1c254404f809e 0x1f4c41b8373035a) (w 0x1d843b387630eda 0x135c1b589230596 0x123a065c1790cbe 0x2cc246849f0126)))) (q (q (q (w 0x248c28180cb185a 0x74442f823d06d6 0x197c1b28339181a 0x2104005817909ae) (w 0x21f41a2885310ba 0x174434b40cb8c66 0x135c0658345040a 0x252065c00b0c66)) (q (w 0x32c067c31d176e 0xdcc12282208197 0x1d94179876d0dca 0x217c2f9836b0ec2) (w 0x1cfa069c00b03b6 0x7c34740d5915e 0x88419881c5049e 0x21040ed80d5067e))) (q (q (w 0x135c065834510ba 0x2a7200fc00b0c66 0x2c0ed85090f42 0x129c03d886a81ab) (w 0x38419c885f01aa 0x18cc00f885d068a 0x2e4005401f8196 0x17c60682bf0052)) (q (w 0x21f428a88530636 0xa7c05a401f803e 0x33541a285d10456 0x1dc445e879d06e6) (w 0x164c41e88351072 0x217c42e82cb00e2 0x18cc32f801f0672 0x34a00fc0cf0016)))))) (q (q (q (q (q (w 0x217442083450672 0x7e41380cf003e 0x12e2014c3a500c5 0xafc111802917ee) (w 0x16c56140298636 0x1260248ac280b7 0x1b944df833101d9 0x2c01287650ece)) (q (w 0xbac5d8848e80c7 0xfdc32b865506fe 0x7241ef83650132 0x2ec2038c00b003e) (w 0xbac24783c10096 0xd9432b8655068e 0x312203dc00b003e 0xe44420887d087a))) (q (q (w 0x111c53a4099803e 0x7f402f80c3069a 0x7c15f861f0792 0x21f404a800b181a) (w 0x2641a2884118f6 0x9e42980270c66 0x26fc0118b6106c5 0x1cfc3a281d50e4e)) (q (w 0x20244d889a10e7a 0x18c19c885f0596 0x5e401384d7068a 0x209c00586331082) (w 0x17f41a98196804f 0x116c29682e50f46 0x2cc24784370caa 0x137442f82cb1726)))) (q (q (q (w 0x7244358069012e 0x9463b886d00fe 0xa44298d6b03b6 0x7c01383df06ca) (w 0x18e00588410c66 0xdfc21b83f901b1 0x1ec04b82e5017e 0x1fc0e4807110d6)) (q (w 0xc6c00f83df06ca 0xa1410440718016 0x49c1d882c90b0e 0xf94140893301ba) (w 0xf7c20783fd05a6 0x2c18d8339003e 0xd34047807880f7 0x1e600f807b068e))) (q (q (w 0x1ee00583ef09fd 0x2c3c32d846705d5 0x6d420083ed009a 0x266005801f0896) (w 0xc9c0e882250411 0x1ee43b4877105f6 0xb2404c85030906 0x7c1ef807b024e)) (q (w 0xce442f82cb0636 0x10b204cc00b079e 0x2640b383cb09da 0x149c1be83a501ba) (w 0xf7c03c835306fe 0x21b405e801f004e 0x138c25f40799082 0x314c03c886a8133))))) (q (q (q (q (w 0x1744332807110da 0x9c19c834510be 0x18c43e88410c66 0x123c21b8a6280c7) (w 0xb2c3328b930166 0x1a404b84dd10be 0x21b403f81c910d6 0x214c0ed802518ee)) (q (w 0xf7c1b2884100c6 0x2c319801f004e 0x7e067885d104e 0x10a013c04f07f9) (w 0x8bc184404f8116 0x31c3e5406394c6 0x115a034c86d11ea 0xc24059848f096a))) (q (q (w 0x23461a8035008e 0x18cc16a830f06ca 0x7c17684db004a 0x18a023c00b088a) (w 0x234023886b093e 0x136c0128365054e 0x18cc26b865f05da 0x1a4005801f1082)) (q (w 0x136c187865f09ae 0x18cc420817905da 0x21aa023c827003e 0x18e4368c31116e) (w 0x21ac04681e50c35 0x3444838353114e 0x18cc32f836500da 0x7c031800b003e)))) (q (q (q (w 0x209c023863309ae 0x13402e80b0808f 0x1bc32083c507e2 0x263c05483b10346) (w 0x32401d8037054e 0x31ec43e839106f6 0xb5418783451082 0xde023801f0c66)) (q (w 0x106c388827b01cd 0x5e4012803710da 0x18cc26d88410b2e 0x2cc03281d105da) (w 0xb54187837b060e 0x209c005801f008e 0x214c2cb8052806f 0x135c023801501f2))) (q (q (w 0x7c1a280370c66 0x11c017803b8016 0x100433f804c805f 0x9c1a4828510fe) (w 0x3420d8787005e 0x33442985970076 0xdc07c801500da 0x19418381d10166)) (q (w 0xb54187804706f6 0x21f2006c00b003e 0x341a285150026 0x263c02183e88027) (w 0x35c0008035005a 0xd142228491186a 0x136c0ff800d061e 0x5600f82a705da)))))))) (q (q (q (q (q (w 0xc3c05880030181 0xa9c17684db03fe 0xe942134027803e 0x3400f8a410746) (w 0x18cc00a8026805f 0xc3c0578540802b 0x9e006801f05aa 0x9c030846b0099)) (q (w 0x140f882a70b0e 0x42c11282c90412 0x140c34a80a112fe 0x2cc327864d08fa) (w 0x1f9420d857d0afe 0x136c2cb876b0f5e 0x7c19c885f05da 0x9e00583cf001a))) (q (q (w 0x16a01ac2a7003d 0x165c01380378f0e 0x136c4368841004a 0x9e005801f05da) (w 0x25fa01dc04f0689 0x120c24086950ca2 0xbc18580b3174e 0x30d40de82250076)) (q (w 0xb543b587af006a 0x7c187833910be 0x9c0e880370016 0x942cb81ff005a) (w 0x7c17684db1082 0x9e005886d079e 0x7543c6801d0da1 0x1e8c3d4850f0f2a)))) (q (q (q (w 0x5c5c885db0b8e 0x21ac14b809709ba 0x21b41e78081004e 0x1a1419c885f002a) (w 0x21041a286330026 0x7c17684db0b2e 0x188443e40138016 0xbb426d8597068a)) (q (w 0x4e009800b003e 0x3400f803d0135 0x14d403983f0802b 0x5f41ff83f7068e) (w 0xf41ef82b30792 0x7c187837b001a 0x13d405882a6802f 0xc3c0148015002e))) (q (q (w 0x3400f837b0c66 0x90c0be40158016 0xd40538aa500fa 0xc3c1bd8307068a) (w 0x1fc00a801f05aa 0x5e005800d06ca 0x7c00b81ff0031 0xa141e040178026)) (q (w 0x72417283f7068e 0x131c629401d8016 0x21ac2e8884110da 0x18cc1a2801710fa) (w 0x740e883070166 0xc3c16a8305002a 0x4c00f837b07be 0x2204067800b001a))))) (q (w 0x4e359800d8692 0x561e283470a41 0x20a00bc00d10cd 0x17c08c401d86b2) (w 0x7e009805d02ce 0x1d1c1ca83530201 0x2c587877f0dd6 0x4f)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,972894631594926176),(3,198178726851264516),(4,402911603716811825032272988491718301294610),(5,102),(6,193),(7,562167407786493761940685252263152001318937),(8,1253420),(9,127),(10,1085496717711753312),(11,64),(12,1499176),(14,139104395952254),(15,132505446949042),(17,15827743289148413550609),(19,130872971774374952667709465),(21,13577312604388730413073),(24,761177063012442156),(25,2072789),(28,1974316),(31,402911604487639949898563575517626958413828),(32,41875063400077838698413800022088622109),(34,552179293008115110560371032160),(36,12102127019047042867208),(38,1933508),(40,236),(42,3210026233040763879449),(43,128657693253728),(44,5192923329040641087499013211537505),(46,14295867589),(47,1974507),(51,11342643265),(53,986405428328906848),(61,9445858997602226258016),(63,968391031161602144),(64,3210048753236917297171),(66,14295048233),(67,12102127018496212934664),(68,16980484314),(71,128657491927237),(72,129757204881619),(73,14564368595),(74,212),(76,75566055066688480936673376),(78,14227611673),(79,2072827),(81,990910679572750483),(82,50476711716525579218378774),(84,16175177946),(85,959382179619274780),(97,132506856407253),(98,1261023840260227089),(120,7858880481733566996503),(122,14228324417),(127,1130520614727041120),(141,120407194820636),(142,120406926319644),(143,986405426651365472),(145,1015836),(146,981871590588432413),(149,1135012671696248861),(152,360472),(160,10805796892),(163,9445818455307559755902),(173,9298240007368016109613),(179,16845996158),(192,37783101264002720802775065),(213,13208337187766832242723),(215,105014837395501),(216,1441205211434975261),(236,13208377720163478659113),(239,4169432591648816554031),(252,783718705347706983),(253,819750800968704103),(256,990910679572824217),(258,1711436585461579821),(260,11409866898),(269,911158024868910162984988647463),(272,10920936388788704559129),(284,619041354936859388411511070823),(288,1053944578863022125),(308,14295441448),(314,32039854976019254292553746),(341,1396146123604926483),(343,58035486835507955630366878),(353,34156139369260887371522073),(355,16980516960),(356,117108324352147),(360,141304223744096),(361,122610244370528),(365,9224457534123116150910),(369,129205166981283),(408,89464310928484464364560407),(422,16846119038),(428,141304224686206),(434,1630311),(482,132507192090750),(507,1153052361390276734),(510,1153058959533785214),(543,137453047832739),(549,1153058959534047358),(587,119311307055200),(597,8117526766915173908577),(621,442408),(625,121510733455456),(629,121510733455388),(632,121510329843740),(673,9445732885816805687392),(714,4169428067158065602601),(723,15237402456538739040281),(726,14295408668),(729,8744815141316914987162),(743,1860043277261791314),(745,3800322045599231090729),(746,9445872513899808071776),(752,9298240007368015970349),(769,2292187135104995111894308496736260),(775,14295916706),(778,1711436585126076445),(809,10330568512039062544403),(857,1572991),(870,216056316706820),(890,215507366297616),(906,3449113),(915,3416349),(928,3449129),(931,3547433),(959,3547457),(965,3449161),(974,3481969),(1001,3514721),(1010,3383655),(1025,1531932),(1069,475164),(1073,14295572633),(1081,1531948),(1090,12986944727088997072925),(1104,1697253593662491852804),(1106,31434469602905265302405128),(1107,12282175636),(1108,3383607),(1110,31132238197548901095252000),(1118,3416445),(1131,208922041360492),(1145,11806425149668885504025),(1164,25993897523213369436422148),(1208,89464347821974261319671843),(1241,12101573072442370629657),(1252,10330613552983138574356),(1294,2398292919958219440136),(1306,2072620),(1350,34156139369251541724037128),(1375,2072604),(1377,12101532543345400250376),(1415,179),(1418,11806353092075116109849),(1425,1585320401322631191),(1456,10330361346456203501573),(1475,137453383622834),(1525,103669226418631031535222806),(1526,31435871713096798380015638),(1527,3837386685925653004313),(1562,14295515285),(1587,229256563884124),(1593,14160674900),(1595,463918594066292761),(1619,141295700803680),(1634,76468358412668694836879392),(1642,1711436585461456925),(1652,11806425167262682292249),(1713,360476),(1717,11275149415)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x21f2014c7910091 0xc4440402d8072 0x21b2017c017146a 0x4c1b2807f00aa) (w 0x2746b1817709b6 0x2c09881ff002e 0x604016402f805e 0x4c46b18a351102)) (q (w 0xb60178853002e 0x1c540d58b61000d 0x1dd43bc88a50fca 0xe443e88f30546) (w 0xf3c439885f0102 0xd9403f802510da 0x214c0bb8085005a 0x4c404e802f1ac6))) (q (q (w 0x1e00580170026 0x7c06184eb0955 0x7e58785ad00be 0x21f42e885930585) (w 0x1c55f801f1102 0x5a00fc00b002e 0x1dc48c402d80ce 0x27241988b23007e)) (q (w 0x1c543a087d30046 0x1de43be81bf038a 0x135c58a8a1d114a 0x5c0038295030a) (w 0x162011c00b004a 0x217c456885d170e 0x4c1ac801d0682 0x5c0c28b0f000e)))) (q (q (q (w 0x26ca00ec00b013e 0x1e2c3ce82210436 0x33a43bc877b0e82 0x8c440801d10fa) (w 0xb44298d6b052a 0x2c0038017003e 0x7600b80f51082 0x144157863707ed)) (q (w 0x46c0a080050a86 0x646538803023a 0x4c1a682d30132 0x30c223801d09c6) (w 0x66006887d00be 0xfdc10485fd0149 0x4ac1998121066a 0x136c65380070032))) (q (q (w 0x4c1a682d30132 0x17c0618447003a 0x3c4006800b10fa 0x740098b0f09b6) (w 0x4740fc82088033 0x10fc04c81470482 0xfbc1a6844705a6 0x2c00e8013000e)) (q (w 0x1740b3865a803f 0x173a011c01308e6 0xf8400a87870a06 0x10dc02683b3011e) (w 0x200c00f80a90046 0xf3c587801d09e2 0x11ca00ac00b0026 0x7e00e844709c6))))) (q (q (q (q (w 0xecc00f80a9010d 0x5dc01387911586 0x7fc653887d002a 0x5c0038295010a) (w 0x6463b885d004a 0x1fc4368685079e 0x2c009801d06ca 0x9c0548028802b)) (q (w 0x542d6817700d6 0xa540128c7710ba 0x1a1443e8019010a 0xf3c00b8b0f000e) (w 0x741b2807f10da 0xe5a00ac00b0026 0x6600b85a70eea 0x1bd438a86530d99))) (q (q (w 0xe7c010801b0ef2 0x217c4018177143a 0x77400c835f06aa 0x136c0788bef03be) (w 0xd9403f886d079e 0x1c14e8013003a 0x2c00a8593002e 0x10640078c668033)) (q (w 0xf8454687870f12 0x10dc04984750766 0xf3c58784f10046 0x1c2e88017053a) (w 0x6400a80250b26 0x741b2807f10da 0x2282007c00b0026 0x6fc0e281d90056)))) (q (q (q (w 0x1fbc40780bb016e 0x5dc0138a1d114a 0x9463b885d001e 0x1fc43683cf0032) (w 0xa74009801d06ca 0x164c00385d1002e 0x180a007c00b002a 0x18b426680bb0036)) (q (w 0x3a432980c501de 0x1c543ce8cd5040a 0x1ddc3bc877b117a 0x16b40d48177073e) (w 0x164c007808d186a 0x21b400a829d0ba2 0x74009836500fe 0x21040058007002e))) (q (q (w 0x175403d8088800f 0x220404f82d1058e 0x3d400e80070026 0x124c0204007802e) (w 0x1c229886d18e6 0x4e1348006801f 0x219c00985d310b5 0x34003800b0022)) (q (w 0x5e4538006802b 0xaac007888504e9 0x176c129813f06ca 0x1f4c30a820f0b8e) (w 0x22a439388bd0e82 0x1dd43bb87790efa 0x540d884d702fe 0xa5400b885d03b6)))))) (q (q (q (q (w 0x219c0088013010a 0x1c0058685015a 0x66091800f801a 0x2172007c00f1101) (w 0x5fc0098017198a 0x640078a3510ce 0x1c006800b015a 0x6611c812a801f)) (q (w 0x16ca00dc863000d 0x7ec141804b024a 0x56c23a401d85c6 0x3c08f8497011e) (w 0x64002401f800e 0x125c055800107e2 0x47c35980ff0022 0x2b400d8017001e))) (q (q (w 0x1c005800d0066 0x112c11b80448033 0xf1416d823907fa 0x2440268201011e) (w 0x5c07f84970032 0x2a43598ca70036 0x3c056811f10fa 0x86003800b001a)) (q (w 0x2cc5f58bed0909 0xcd41fb82c90a06 0x214008812b035e 0x4c00b885d03b6) (w 0x1fc43683cf194e 0xf14055800306ca 0x1124051805705b6 0x2a407f84970042)))) (q (q (q (w 0x3c01980ad023e 0x3400586b310fa 0x740024003800e 0x125c00080190bc2) (w 0x189c007811f0022 0x165442f82d7002a 0x217443380130006 0xcc056801b002e)) (q (w 0x600680070016 0x3fc0268239011d 0x217c007811f0d66 0x219c00980030b2a) (w 0x2b400d801710ba 0x1c00580010c1e 0x7400f4005801a 0x44000860f000a))) (q (q (w 0x54313800f023e 0xc2ca885f05ae 0x5c42e88670026 0x2c01980ad0036) (w 0x22000c00d000e 0x1dfc3a3839f12e2 0x1d405188d7105e 0x17440ef80150002)) (q (w 0xa5442e81db0006 0x440098017010a 0x219c0198881015a 0x2c003800f092e) (w 0x95001a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h44 h58 h59 h60 h64 h66 h82 h90 h94 h100 h113 h116 h122 h123 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3825,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z971,(R u101 Z1932 101),Z2808⟩,⟨⟨Z410,(R (R Z4165 u60 60) u124 124),Z410,Z410⟩,(R u71 Z1171 71),(R (R Z2194 u44 44) u59 59),(R u121 Z3150 121)⟩,⟨Z594,Z1384,Z2380,Z3395⟩,⟨Z775,Z1590,(R Z2620 u59 59),Z3620⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3868,(R u36 Z159 36),(R u36 Z159 36)⟩,(R Z1021 u116 116),(R u36 Z2028 36),Z2850⟩,⟨(R u90 Z469 90),Z1199,Z2276,Z3252⟩,⟨Z644,Z1437,Z2415,Z3446⟩,⟨Z805,(R u94 Z1633 94),Z2700,Z3703⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R Z3957 u60 60) u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R Z1074 u69 69),(R u57 Z2080 57),Z2909⟩,⟨Z512,Z1227,Z2329,Z3310⟩,⟨(R u94 Z681 94),(R u94 (R u90 Z1533 90) 94),Z2468,Z3510⟩,⟨Z868,Z1730,Z2757,Z3753⟩⟩,⟨⟨⟨Z360,Z4071,Z360,Z360⟩,Z1129,(R (R Z2143 u44 44) u58 58),(R u57 Z3110 57)⟩,⟨Z546,(R u121 Z1277 121),Z2351,Z3332⟩,⟨(R u71 Z745 71),Z1560,(R Z2562 u58 58),Z3574⟩,⟨(R Z938 u3 3),(R (R u36 Z1842 36) u44 44),Z2783,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,Z980,(R u101 Z1937 101),Z2815⟩,⟨(R u65 Z428 65),Z1177,(R Z2219 u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z598,(R Z1391 u123 123),Z2388,Z3424⟩,⟨Z780,Z1597,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3653⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3876,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,Z1028,(R Z2035 u39 39),Z2862⟩,⟨(R u90 Z478 90),Z1205,(R u37 Z2291 37),(R Z3259 u123 123)⟩,⟨(R Z651 u69 69),(R Z1470 u30 30),(R Z2430 u103 103),Z3454⟩,⟨Z811,Z1641,(R u37 Z2716 37),Z3712⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R u121 Z2100 121),(R u57 Z2924 57)⟩,⟨Z522,Z1235,Z2335,Z3317⟩,⟨(R u7 Z713 7),(R u94 (R u90 Z1539 90) 94),Z2483,Z3519⟩,⟨Z880,(R (R (R Z1760 u66 66) u97 97) u100 100),Z2764,Z3757⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4077,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1139 7),Z2158,(R u57 Z3117 57)⟩,⟨(R (R Z569 u28 28) u44 44),(R u94 (R u90 Z1320 90) 94),Z2361,Z3338⟩,⟨(R u71 Z751 71),Z1565,(R Z2567 u58 58),Z3579⟩,⟨Z947,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2791,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z993,(R u101 Z1941 101),(R Z2829 u39 39)⟩,⟨Z444,Z1187,Z2250,(R Z3205 u122 122)⟩,⟨Z609,(R u90 Z1422 90),Z2401,Z3432⟩,⟨Z794,Z1606,Z2651,Z3660⟩⟩,⟨⟨⟨Z259,Z3880,Z259,Z259⟩,(R Z1049 u5 5),Z2057,(R Z2884 u64 64)⟩,⟨(R Z488 u66 66),Z1215,(R u101 Z2307 101),Z3292⟩,⟨Z659,(R u94 Z1475 94),(R Z2457 u44 44),Z3488⟩,⟨(R u1 Z827 1),Z1657,(R u101 Z2734 101),Z3718⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3992,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1092,(R Z2112 u97 97),(R u57 Z2928 57)⟩,⟨Z529,(R u57 Z1253 57),Z2342,Z3322⟩,⟨(R u7 Z720 7),(R u94 Z1550 94),Z2487,Z3527⟩,⟨Z917,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2768,Z3761⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4146,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1146 7),(R Z2167 u122 122),(R u121 Z3132 121)⟩,⟨Z573,Z1358,Z2368,Z3375⟩,⟨Z764,Z1571,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3596⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2796,Z3801⟩⟩⟩,⟨⟨⟨⟨Z155,Z3841,Z155,Z155⟩,(R Z1017 u82 82),(R u36 Z2023 36),Z2837⟩,⟨Z455,Z1195,(R (R Z2270 u100 100) u124 124),(R (R Z3233 u59 59) u64 64)⟩,⟨Z626,Z1428,Z2409,Z3437⟩,⟨Z801,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u36 Z2659 36),Z3670⟩⟩,⟨⟨⟨Z267,Z3884,Z267,Z267⟩,Z1067,(R u57 Z2067 57),Z2889⟩,⟨Z499,Z1221,(R u101 Z2317 101),Z3299⟩,⟨(R Z675 u30 30),(R u94 (R u90 Z1527 90) 94),Z2462,Z3505⟩,⟨(R u65 Z849 65),(R u36 Z1726 36),(R Z2748 u113 113),Z3724⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4034,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1100 u30 30),(R (R Z2138 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨(R Z540 u67 67),(R u121 (R u90 Z1270 90) 121),Z2346,Z3327⟩,⟨(R u71 Z736 71),Z1556,(R u57 Z2499 57),Z3534⟩,⟨Z924,(R u36 Z1822 36),Z2772,Z3775⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z4155 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1163 71),Z2183,(R u121 Z3142 121)⟩,⟨Z577,(R (R Z1366 u28 28) u59 59),Z2373,Z3386⟩,⟨Z771,Z1585,(R Z2615 u59 59),Z3616⟩,⟨(R Z966 u67 67),(R u37 Z1912 37),Z2803,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3826,(R u65 Z31 65),(R u65 Z31 65)⟩,Z974,(R u101 Z1933 101),Z2810⟩,⟨⟨(R u65 Z415 65),(R (R Z4166 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R (R Z2195 u44 44) u59 59),Z3155⟩,⟨Z595,Z1388,Z2382,Z3397⟩,⟨Z776,Z1592,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3645⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3873,(R u36 Z160 36),(R u36 Z160 36)⟩,(R (R Z1022 u82 82) u116 116),(R u36 Z2029 36),(R Z2855 u103 103)⟩,⟨Z470,Z1200,(R u37 Z2278 37),Z3253⟩,⟨(R Z646 u69 69),Z1447,Z2418,Z3449⟩,⟨Z806,(R u94 Z1634 94),(R u37 Z2703 37),Z3707⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3958,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1076,(R Z2086 u33 33),(R Z2910 u116 116)⟩,⟨(R Z514 u3 3),Z1228,Z2330,(R Z3312 u124 124)⟩,⟨Z700,(R u94 Z1534 94),Z2470,Z3512⟩,⟨Z871,Z1731,Z2758,Z3754⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4072,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1132 7),Z2145,(R u57 Z3111 57)⟩,⟨Z547,(R u121 Z1279 121),Z2356,Z3333⟩,⟨(R u71 Z746 71),Z1562,(R Z2563 u58 58),Z3575⟩,⟨(R Z940 u3 3),(R (R u36 Z1843 36) u44 44),Z2784,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,Z989,(R u101 Z1938 101),Z2817⟩,⟨Z436,Z1182,(R Z2220 u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z599,(R Z1392 u123 123),Z2389,Z3425⟩,⟨Z788,Z1598,(R (R Z2646 u113 113) u123 123),Z3654⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3877,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,Z1032,Z2051,(R Z2880 u64 64)⟩,⟨Z479,Z1209,(R u37 Z2294 37),(R Z3260 u123 123)⟩,⟨Z652,(R Z1471 u30 30),(R Z2432 u103 103),Z3458⟩,⟨(R u1 Z814 1),(R u94 Z1644 94),(R u37 Z2719 37),Z3713⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z3977 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1082,(R u121 Z2102 121),(R u57 Z2925 57)⟩,⟨Z523,(R u57 Z1248 57),Z2336,Z3318⟩,⟨(R u7 Z714 7),(R u94 (R u90 Z1543 90) 94),Z2484,Z3521⟩,⟨Z883,(R (R (R Z1761 u66 66) u97 97) u100 100),Z2765,Z3758⟩⟩,⟨⟨⟨(R u71 Z367 71),(R (R Z4137 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1141 7),Z2161,(R u57 Z3118 57)⟩,⟨(R (R Z570 u28 28) u44 44),(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2362,Z3339⟩,⟨Z758,Z1566,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3589⟩,⟨Z948,(R u101 Z1891 101),Z2792,Z3789⟩⟩⟩,⟨⟨⟨⟨Z61,Z3835,Z61,Z61⟩,(R Z994 u28 28),Z1957,(R Z2830 u39 39)⟩,⟨Z447,Z1191,Z2253,Z3211⟩,⟨Z618,(R u90 Z1423 90),(R Z2404 u39 39),Z3433⟩,⟨Z795,Z1614,(R u36 Z2653 36),Z3663⟩⟩,⟨⟨⟨Z261,Z3881,Z261,Z261⟩,Z1050,(R (R Z2059 u100 100) u103 103),(R Z2885 u64 64)⟩,⟨Z493,Z1217,(R u101 Z2310 101),Z3293⟩,⟨Z663,(R u94 Z1476 94),(R (R Z2458 u44 44) u64 64),Z3495⟩,⟨(R u1 Z828 1),Z1712,(R u101 Z2736 101),Z3719⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z3996 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1095,Z2117,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z531,(R u57 Z1254 57),Z2343,Z3323⟩,⟨(R u7 Z722 7),Z1553,(R u57 Z2490 57),Z3528⟩,⟨Z919,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z2769,Z3762⟩⟩,⟨⟨⟨Z386,Z4147,Z386,Z386⟩,(R u7 Z1148 7),(R Z2168 u122 122),(R u121 Z3136 121)⟩,⟨Z574,(R (R Z1363 u28 28) u59 59),Z2369,Z3382⟩,⟨Z768,Z1572,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3613⟩,⟨Z956,Z1905,Z2797,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u36 Z156 36),Z3854,(R u36 Z156 36),(R u36 Z156 36)⟩,(R (R Z1018 u82 82) u116 116),(R u36 Z2024 36),Z2839⟩,⟨Z458,Z1196,(R (R Z2273 u100 100) u124 124),(R (R Z3234 u59 59) u64 64)⟩,⟨Z629,(R u90 Z1431 90),Z2411,Z3439⟩,⟨Z802,(R (R Z1630 u30 30) u64 64),Z2660,Z3675⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3885,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1070 u69 69),(R u57 Z2070 57),Z2901⟩,⟨Z500,Z1224,(R u101 Z2320 101),Z3300⟩,⟨(R Z676 u30 30),(R u94 Z1529 94),Z2463,Z3506⟩,⟨(R u65 Z851 65),(R u36 Z1727 36),Z2753,Z3733⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4043,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1101 u30 30),(R (R Z2140 u44 44) u58 58),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨(R Z541 u67 67),(R u121 (R u90 Z1271 90) 121),Z2347,Z3328⟩,⟨(R u71 Z739 71),Z1557,(R u57 Z2503 57),Z3536⟩,⟨Z926,(R u36 Z1828 36),Z2773,Z3776⟩⟩,⟨⟨⟨(R u1 Z396 1),(R (R Z4159 u60 60) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u71 Z1165 71),Z2188,(R u121 Z3143 121)⟩,⟨Z581,(R Z1367 u59 59),Z2374,Z3388⟩,⟨Z772,Z1586,(R Z2616 u59 59),Z3617⟩,⟨(R Z968 u67 67),(R u37 Z1913 37),Z2804,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3827,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z976,(R u101 Z1934 101),Z2811⟩,⟨(R u65 Z424 65),(R u71 Z1174 71),(R Z2196 u59 59),Z3158⟩,⟨Z596,(R Z1389 u123 123),Z2383,Z3410⟩,⟨Z777,Z1594,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3651⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3874,(R u36 Z161 36),(R u36 Z161 36)⟩,Z1023,(R u36 Z2030 36),(R Z2858 u103 103)⟩,⟨(R u90 Z472 90),Z1201,(R u37 Z2281 37),Z3257⟩,⟨(R Z647 u69 69),(R Z1468 u30 30),Z2420,Z3451⟩,⟨Z807,(R u94 Z1635 94),(R u37 Z2710 37),Z3708⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3961,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1077,(R u121 Z2093 121),(R Z2911 u116 116)⟩,⟨(R Z515 u3 3),Z1231,Z2332,(R Z3313 u124 124)⟩,⟨(R u7 Z707 7),(R u94 (R u90 Z1537 90) 94),Z2472,Z3514⟩,⟨Z876,Z1732,Z2760,Z3755⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4075,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1135 7),Z2148,(R u57 Z3112 57)⟩,⟨(R Z567 u28 28),(R u121 Z1280 121),Z2358,Z3335⟩,⟨(R u71 Z748 71),Z1563,(R Z2565 u58 58),Z3577⟩,⟨(R Z943 u3 3),(R (R u36 Z1844 36) u44 44),Z2786,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z991 u28 28),(R u101 Z1939 101),Z2821⟩,⟨Z440,Z1183,(R Z2221 u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨Z602,(R Z1393 u123 123),Z2392,Z3427⟩,⟨Z790,Z1600,Z2648,Z3656⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z3878,(R (R (R Z191 u66 66) u67 67) u100 100),(R (R (R Z191 u66 66) u67 67) u100 100)⟩,Z1038,Z2052,(R Z2881 u64 64)⟩,⟨(R u90 Z482 90),Z1212,Z2299,(R Z3262 u123 123)⟩,⟨Z653,(R Z1472 u30 30),Z2435,Z3469⟩,⟨(R u1 Z817 1),(R u94 Z1645 94),Z2722,Z3715⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3980,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1083,(R u121 Z2106 121),(R u57 Z2926 57)⟩,⟨Z525,(R u57 Z1250 57),Z2339,Z3319⟩,⟨(R u7 Z716 7),(R u94 (R u90 Z1544 90) 94),Z2485,Z3524⟩,⟨(R Z885 u26 26),Z1765,Z2766,Z3759⟩⟩,⟨⟨⟨(R u71 Z368 71),(R (R Z4144 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1143 7),(R Z2164 u122 122),(R u57 Z3123 57)⟩,⟨(R (R Z571 u28 28) u44 44),Z1341,Z2366,Z3372⟩,⟨Z759,Z1568,(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3591⟩,⟨Z950,(R u101 Z1892 101),Z2793,Z3791⟩⟩⟩,⟨⟨⟨⟨Z141,Z3837,Z141,Z141⟩,(R Z995 u28 28),Z2011,Z2833⟩,⟨Z451,Z1193,Z2256,Z3231⟩,⟨(R Z621 u5 5),Z1425,(R Z2406 u39 39),Z3434⟩,⟨Z797,(R (R Z1627 u28 28) u30 30),Z2654,Z3665⟩⟩,⟨⟨⟨Z262,Z3882,Z262,Z262⟩,Z1056,(R (R Z2060 u100 100) u103 103),Z2887⟩,⟨Z496,Z1219,(R u101 Z2313 101),Z3294⟩,⟨Z665,(R u94 Z1481 94),(R (R Z2460 u44 44) u64 64),Z3500⟩,⟨(R u1 Z830 1),(R u36 Z1723 36),(R u101 Z2742 101),Z3721⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4010,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1097 u30 30),Z2126,(R u121 Z2940 121)⟩,⟨Z535,(R u121 (R u90 Z1265 90) 121),Z2344,Z3324⟩,⟨(R u7 Z723 7),Z1554,(R u57 Z2493 57),Z3530⟩,⟨Z921,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z2770,Z3763⟩⟩,⟨⟨⟨Z387,(R (R Z4150 u60 60) u124 124),Z387,Z387⟩,Z1151,(R Z2169 u122 122),(R u121 Z3137 121)⟩,⟨Z575,(R (R Z1364 u28 28) u59 59),Z2370,Z3384⟩,⟨Z769,Z1583,Z2594,Z3614⟩,⟨Z958,(R u37 Z1907 37),Z2798,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u36 Z157 36),Z3861,(R u36 Z157 36),(R u36 Z157 36)⟩,(R (R Z1019 u82 82) u116 116),Z2025,Z2841⟩,⟨(R Z461 u26 26),Z1197,(R (R Z2274 u100 100) u124 124),(R (R Z3236 u59 59) u64 64)⟩,⟨Z632,(R u90 Z1432 90),Z2412,Z3443⟩,⟨Z803,(R (R Z1631 u28 28) u64 64),(R u36 Z2663 36),Z3677⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3886,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R u57 Z2074 57),(R Z2906 u116 116)⟩,⟨Z503,Z1225,(R u101 Z2322 101),Z3304⟩,⟨(R Z677 u30 30),(R u94 (R u90 Z1531 90) 94),Z2465,Z3508⟩,⟨(R (R Z859 u82 82) u113 113),(R u36 Z1728 36),Z2754,Z3746⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4047 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1102 u30 30),(R (R Z2141 u44 44) u58 58),Z3105⟩,⟨(R Z544 u67 67),(R u121 Z1274 121),Z2348,Z3330⟩,⟨(R u71 Z740 71),Z1558,Z2541,Z3545⟩,⟨Z932,(R u36 Z1831 36),Z2780,Z3778⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R Z4162 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1167 71),(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨Z583,Z1373,Z2377,Z3390⟩,⟨Z773,Z1588,(R Z2618 u59 59),Z3618⟩,⟨(R Z969 u67 67),(R u37 Z1915 37),Z2806,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3828,(R u1 Z36 1),(R u1 Z36 1)⟩,Z977,(R u101 Z1936 101),Z2813⟩,⟨(R u65 Z427 65),(R u71 Z1175 71),(R Z2217 u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨Z597,(R Z1390 u123 123),Z2385,Z3413⟩,⟨Z778,Z1595,(R (R Z2643 u113 113) u116 116),Z3652⟩⟩,⟨⟨⟨Z184,Z3875,Z184,Z184⟩,Z1025,Z2031,Z2859⟩,⟨(R u90 Z476 90),Z1202,(R u37 Z2285 37),(R Z3258 u123 123)⟩,⟨(R Z649 u69 69),(R Z1469 u30 30),Z2427,Z3452⟩,⟨Z810,(R u94 Z1636 94),(R u37 Z2712 37),Z3710⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3963,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1079,(R u121 Z2096 121),(R u57 Z2923 57)⟩,⟨(R Z519 u3 3),Z1232,Z2333,(R Z3316 u124 124)⟩,⟨(R u7 Z710 7),(R u94 (R u90 Z1538 90) 94),Z2482,Z3515⟩,⟨Z877,Z1755,Z2762,Z3756⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z4076 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1137 7),Z2152,(R u57 Z3116 57)⟩,⟨(R Z568 u44 44),(R u94 (R u90 Z1315 90) 94),Z2359,Z3337⟩,⟨(R u71 Z749 71),Z1564,(R Z2566 u58 58),Z3578⟩,⟨Z945,(R u37 Z1885 37),Z2790,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z992 u28 28),(R u101 Z1940 101),Z2824⟩,⟨Z441,Z1184,(R Z2222 u123 123),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z605,(R u90 Z1421 90),Z2394,Z3430⟩,⟨Z791,Z1603,(R u36 Z2650 36),Z3658⟩⟩,⟨⟨⟨Z247,Z3879,Z247,Z247⟩,(R Z1046 u5 5),Z2053,Z2882⟩,⟨(R u90 Z485 90),Z1213,(R u101 Z2304 101),(R Z3263 u123 123)⟩,⟨Z657,Z1473,(R (R Z2456 u44 44) u64 64),Z3477⟩,⟨(R u1 Z823 1),(R u94 Z1648 94),(R u101 Z2729 101),Z3716⟩⟩,⟨⟨⟨Z334,Z3983,Z334,Z334⟩,Z1089,(R u121 Z2109 121),(R u57 Z2927 57)⟩,⟨Z526,(R u57 Z1251 57),Z2341,Z3321⟩,⟨(R u7 Z719 7),(R u94 (R u90 Z1545 90) 94),Z2486,Z3525⟩,⟨(R Z889 u26 26),(R u36 Z1773 36),Z2767,Z3760⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4145,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1145 7),(R Z2166 u122 122),(R u57 Z3124 57)⟩,⟨(R (R Z572 u28 28) u44 44),Z1352,Z2367,Z3373⟩,⟨Z761,Z1569,(R (R (R Z2590 u82 82) u113 113) u116 116),Z3593⟩,⟨Z952,(R u101 Z1901 101),Z2795,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u36 Z154 36),Z3840,(R u36 Z154 36),(R u36 Z154 36)⟩,(R Z996 u28 28),(R u36 Z2022 36),Z2834⟩,⟨Z453,Z1194,Z2262,(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z625 u5 5),Z1426,(R Z2408 u39 39),Z3436⟩,⟨Z799,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u36 Z2657 36),Z3666⟩⟩,⟨⟨⟨Z264,Z3883,Z264,Z264⟩,Z1062,Z2064,Z2888⟩,⟨Z497,Z1220,(R u101 Z2316 101),Z3298⟩,⟨Z670,Z1499,(R (R Z2461 u44 44) u64 64),Z3501⟩,⟨Z833,(R u36 Z1724 36),(R u101 Z2746 101),Z3722⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4014 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1098 u30 30),Z2135,(R u121 Z2941 121)⟩,⟨Z538,(R u121 (R u90 Z1268 90) 121),Z2345,Z3325⟩,⟨(R u7 Z725 7),Z1555,(R u57 Z2497 57),Z3531⟩,⟨Z922,(R u36 Z1819 36),Z2771,Z3764⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4151,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1161 71),Z2170,(R u121 Z3138 121)⟩,⟨Z576,(R (R Z1365 u28 28) u59 59),Z2372,Z3385⟩,⟨Z770,Z1584,Z2613,Z3615⟩,⟨(R Z964 u67 67),(R u37 Z1910 37),Z2802,Z3809⟩⟩⟩,⟨⟨⟨⟨Z158,Z3866,Z158,Z158⟩,(R (R Z1020 u82 82) u116 116),Z2026,Z2843⟩,⟨Z467,Z1198,(R (R Z2275 u100 100) u124 124),Z3251⟩,⟨Z638,(R u90 Z1434 90),Z2414,Z3445⟩,⟨Z804,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u36 Z2666 36),Z3689⟩⟩,⟨⟨⟨Z288,Z3945,Z288,Z288⟩,(R Z1073 u69 69),(R u57 Z2076 57),(R Z2907 u116 116)⟩,⟨Z509,Z1226,Z2325,Z3305⟩,⟨(R Z678 u30 30),(R u94 (R u90 Z1532 90) 94),Z2466,Z3509⟩,⟨Z865,Z1729,Z2755,Z3752⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z4062 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1125 u82 82),(R Z2142 u58 58),(R u57 Z3106 57)⟩,⟨(R Z545 u67 67),(R u121 Z1276 121),Z2349,Z3331⟩,⟨(R u71 Z742 71),Z1559,Z2560,Z3572⟩,⟨Z935,(R (R u36 Z1839 36) u44 44),Z2781,Z3780⟩⟩,⟨⟨⟨(R u1 Z401 1),Z4163,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1169 71),(R (R Z2193 u44 44) u59 59),(R u121 Z3149 121)⟩,⟨Z593,Z1379,Z2379,Z3394⟩,⟨Z774,Z1589,(R Z2619 u59 59),Z3619⟩,⟨Z970,Z1931,Z2807,Z3824⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
