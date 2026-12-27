import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1526907 : Store4 := (node (node (node (node (node (lf 155653) (lf 468400752277356552) (lf 6241804357) (lf 17114833147)) (node (lf 3288604689) (lf 29140480991253) (lf 69825498701855) (lf 3211529)) (node (lf 119309428072601) (lf 11732696719620923834398) (lf 61029808136231) (lf 3277149)) (node (lf 6644097059) (lf 57729259986953) (lf 17114718443) (lf 117659958689846))) (node (node (lf 13221568645) (lf 1433647) (lf 119311441748167) (lf 68727664771132)) (node (lf 3422740499) (lf 279253416822489110) (lf 1144036915530088606) (lf 3178785)) (node (lf 10738679948) (lf 140200551833775) (lf 7047274569) (lf 3309935)) (node (lf 55528894308389) (lf 745549) (lf 1153052362061512880) (lf 126457259802696))) (node (node (lf 9740061028098951421956) (lf 16040452263) (lf 123159866687640) (lf 572024230804963390)) (node (lf 30238650343447) (lf 101717107974313) (lf 6913040483) (lf 3277107)) (node (lf 14966579355) (lf 1153027620231119024) (lf 15638012073) (lf 1376296)) (node (lf 1368103) (lf 14832771277) (lf 2023603) (lf 139653412798566))) (node (node (lf 9731940485) (lf 3691421747) (lf 6510321741) (lf 17249050849)) (node (lf 963857191877664914) (lf 137451705614490) (lf 55531981545509) (lf 3211591)) (node (lf 106113677910169) (lf 125358017413317) (lf 1639378441399517260) (lf 1835104)) (node (lf 127005875314855) (lf 15101206733) (lf 7986798679) (lf 127005875314855)))) (node (node (node (lf 1204357) (lf 97318121808009) (lf 6174687300) (lf 17114816747)) (node (lf 9731940489) (lf 29140413874196) (lf 12913288357932669026334) (lf 3211535)) (node (lf 972878685320454294) (lf 12953575583) (lf 4353927054535982366758) (lf 3277151)) (node (lf 11476967587) (lf 360328107062231048) (lf 17114718383) (lf 138550679928886))) (node (node (lf 882795696314450053) (lf 4228243499) (lf 122609976533143) (lf 1153060609606910172)) (node (lf 945853788618670227) (lf 531458844581478422) (lf 53332622934096) (lf 3309861)) (node (lf 14765260940) (lf 35738356260913) (lf 7047258153) (lf 3219847)) (node (lf 99517145063587) (lf 1794253) (lf 974931) (lf 125358687682646))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 14967087323) (lf 9445881521099734106334)) (node (lf 47832446984211) (lf 101717107875993) (lf 6913024035) (lf 3244349)) (node (lf 1318945) (lf 1153027619828400288) (lf 7315742763) (lf 109962437656616)) (node (lf 56628003282983) (lf 13758931085) (lf 1859795) (lf 56628003282983))) (node (node (lf 253969) (lf 3691405331) (lf 12839492374438441861196) (lf 3162371)) (node (lf 13745439023113) (lf 68723839311925) (lf 486445941139456036) (lf 3162443)) (node (lf 15100813465) (lf 56630687899719) (lf 16980484325) (lf 2080894)) (node (lf 819750800968704162) (lf 14027399313) (lf 17114783959) (lf 819750800968704162)))) (node (node (node (lf 1089541) (lf 8560118005452542083208) (lf 1761367) (lf 2056411)) (node (lf 11879456905) (lf 101167217918116) (lf 140202833862871) (lf 3326223)) (node (lf 1269787) (lf 140200686117047) (lf 8781695141208057757862) (lf 3228003)) (node (lf 15235080355) (lf 119310502125705) (lf 17248936173) (lf 123158187999296))) (node (node (lf 40133315338245) (lf 11879702699) (lf 9076770979996205891734) (lf 140754468831452)) (node (lf 29138736029701) (lf 135802505322647) (lf 123710025212113) (lf 3309863)) (node (lf 4228112407) (lf 35738289143856) (lf 128108608659657) (lf 100065759117336)) (node (lf 125906229469349) (lf 1679437) (lf 1007667) (lf 125359358771296))) (node (node (lf 110512261111941) (lf 11879702697) (lf 14967070931) (lf 9445881518900173848766)) (node (lf 10256777044239291965458) (lf 106115288604825) (lf 15772459235) (lf 3211583)) (node (lf 53328528744465) (lf 4899512325) (lf 15906726059) (lf 126455112319016)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 2023543) (lf 56628540203047))) (node (node (lf 1302673) (lf 12148170915) (lf 16980386013) (lf 3227907)) (node (lf 13745371906056) (lf 1564735) (lf 1062977070778040516) (lf 3293515)) (node (lf 106113677861009) (lf 127008023060679) (lf 1135037413930598604) (lf 117659824472116)) (node (lf 26940786663461) (lf 712787) (lf 16577650871) (lf 26940786663461)))) (node (node (node (lf 2483200005) (lf 11745452195) (lf 531476438915366982) (lf 68727731888189)) (node (lf 7674638256168252833928) (lf 34638307680295) (lf 140202699612319) (lf 3211543)) (node (lf 14698111123) (lf 12819292319) (lf 1908841) (lf 3244397)) (node (lf 29139809902627) (lf 8560226109437932765320) (lf 1153052362330144976) (lf 139650862661696))) (node (node (lf 22541666230281) (lf 11745452199) (lf 123709622509721) (lf 69827243532351)) (node (lf 10182836929063844724740) (lf 9076626847213796245654) (lf 9445746397716005191840) (lf 3211569)) (node (lf 12819112095) (lf 141300197744817) (lf 128108608430249) (lf 123155503644696)) (node (lf 1026919682362613922) (lf 6241755205) (lf 549504032302579762) (lf 126459138850916))) (node (node (lf 110512261243017) (lf 11879653521) (lf 1810525) (lf 141304359002305)) (node (lf 118208171548823) (lf 864792845361676440) (lf 15772442787) (lf 3178821)) (node (lf 10625756950164884619280) (lf 11953940561512800755716) (lf 1941613) (lf 1490998)) (node (lf 10847144912193109418018) (lf 53331750363153) (lf 974903) (lf 10847144912193109418018))) (node (node (lf 1187857) (lf 12282388627) (lf 53332690034775) (lf 3293443)) (node (lf 119307817394327) (lf 69823350956079) (lf 1062977070777794724) (lf 3244369)) (node (lf 2617548835) (lf 1646665) (lf 69826438291503) (lf 138550545711156)) (node (lf 216195324652584968) (lf 5839151123) (lf 8389615723) (lf 216195324652584968))))) (node (node (node (node (lf 286725) (lf 97318121824421) (lf 6241804309) (lf 16980599019)) (node (lf 5436088337) (lf 33538661720085) (lf 69825364451415) (lf 3227913)) (node (lf 119309428007049) (lf 11732696719070564040734) (lf 4353927054535982596166) (lf 3162463)) (node (lf 3422904355) (lf 44535120437257) (lf 16040943791) (lf 123157516910646))) (node (node (lf 11074117765) (lf 3288719399) (lf 122610110881991) (lf 563017030879117372)) (node (lf 3025491222364862709779) (lf 531458844581576742) (lf 1843297) (lf 3244321)) (node (lf 14765260954) (lf 140200551833759) (lf 7047274537) (lf 3342703)) (node (lf 55528088969221) (lf 876621) (lf 1153051262549885104) (lf 138551887888456))) (node (node (lf 9740205143287027277828) (lf 8781505959783715651750) (lf 119311374549144) (lf 572024230268092478)) (node (lf 47830836387863) (lf 101717107974297) (lf 7181475939) (lf 3309875)) (node (lf 12819095703) (lf 1153027620231119008) (lf 1925227) (lf 98967321215016)) (node (lf 30239321546787) (lf 15906513101) (lf 2056419) (lf 139654889193596))) (node (node (lf 13758505101) (lf 3557187619) (lf 8389402717) (lf 17249050817)) (node (lf 963870386419859607) (lf 137451705548954) (lf 57731139018789) (lf 3227975)) (node (lf 123708011454623) (lf 112163609419908) (lf 15906726117) (lf 1867876)) (node (lf 100617059360931) (lf 123709085556881) (lf 7986798647) (lf 100617059360931)))) (node (node (node (lf 1335429) (lf 128105521160357) (lf 6174687252) (lf 17114816731)) (node (lf 10805715085) (lf 32988905898004) (lf 12913288357382577635358) (lf 3244303)) (node (lf 972878684850667656) (lf 17114341567) (lf 4353927053985891008550) (lf 3318163)) (node (lf 12013838499) (lf 468414498119122952) (lf 140203773485287) (lf 139650191573046))) (node (node (lf 1122313) (lf 4228243495) (lf 9076798002144061571270) (lf 140754468946156)) (node (lf 29138736029715) (lf 105015777091751) (lf 53332622934048) (lf 3211559)) (node (lf 2214846487) (lf 35738356260897) (lf 57731139051561) (lf 92369177608216)) (node (lf 125905424130211) (lf 1925325) (lf 974899) (lf 126458199326806))) (node (node (lf 110510650499205) (lf 1369121227842846736) (lf 14832853203) (lf 9445881521099734106302)) (node (lf 47832447049751) (lf 106115288703145) (lf 7181459491) (lf 3277117)) (node (lf 35736342749209) (lf 1613893) (lf 7449960547) (lf 117659019165736)) (node (lf 56628540153895) (lf 15906611405) (lf 1859763) (lf 56628540153895))) (node (node (lf 385041) (lf 11289650596080848748562) (lf 15101305051) (lf 3187075)) (node (lf 18143619768329) (lf 173727132655668) (lf 468429893160960036) (lf 3195211)) (node (lf 12953329809) (lf 179226167279687) (lf 15906676941) (lf 100067638165556)) (node (lf 1035923583082487970) (lf 15101206673) (lf 17114783927) (lf 1035923583082487970)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 52232641470487) (lf 2072701)) (node (lf 11879587985) (lf 12148162724) (lf 123710025162911) (lf 3178773)) (node (lf 1302683) (lf 140200686117039) (lf 9076843046387410583718) (lf 3309923)) (node (lf 15235113123) (lf 128106595147913) (lf 17248936169) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 11879702695) (lf 9076798002144061472918) (lf 2089087)) (node (lf 1677893637) (lf 7010591510958326464662) (lf 141302345490653) (lf 3309867)) (node (lf 6375596055) (lf 35738289143840) (lf 128108608659625) (lf 105563317338136)) (node (lf 125905424130181) (lf 5436448837) (lf 811091) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 12953460911) (lf 14967070875) (lf 9408965512754617893054)) (node (lf 100615582834835) (lf 864792845495992488) (lf 15369789603) (lf 3244351)) (node (lf 53330676293657) (lf 55530236715013) (lf 16040943787) (lf 138549740404776)) (node (lf 10846928735012546469922) (lf 1712209) (lf 1040503) (lf 10846928735012546469922))) (node (node (lf 1433745) (lf 12148170899) (lf 16980353229) (lf 3252619)) (node (lf 17593863946248) (lf 35738356211759) (lf 1062977070778040484) (lf 3342667)) (node (lf 123708011454617) (lf 14362935495) (lf 1957999) (lf 123157382692916)) (node (lf 26940786663433) (lf 745555) (lf 1144050110474928310) (lf 26940786663433)))) (node (node (node (lf 4630683653) (lf 15772016811) (lf 531476438915366934) (lf 68726792364093)) (node (lf 1204243) (lf 34638307680279) (lf 140202699579551) (lf 3227927)) (node (lf 10805797005) (lf 17114325175) (lf 7047274597) (lf 3211631)) (node (lf 55528088969251) (lf 8560262138234951729288) (lf 1153052362330144944) (lf 117661166649416))) (node (node (lf 40133852274697) (lf 12819226795) (lf 119311441666201) (lf 69826438225983)) (node (lf 1237015) (lf 9076653869361651826838) (lf 9445746397716005126304) (lf 3260721)) (node (lf 14966595743) (lf 141300197695665) (lf 15638241481) (lf 125354526933016)) (node (lf 1026913085091496068) (lf 7315497029) (lf 2056439) (lf 138553766936676))) (node (node (lf 756688309946753156) (lf 12953460881) (lf 6510321755) (lf 17249067233)) (node (lf 118209782161559) (lf 12819194011) (lf 1053968771944571042) (lf 3195205)) (node (lf 10805829785) (lf 125907840344261) (lf 68726792478821) (lf 1572928)) (node (lf 96218610196643) (lf 1513254010118275088) (lf 8523800679) (lf 96218610196643))) (node (node (lf 2214731785) (lf 1466531) (lf 69825498701915) (lf 3326211)) (node (lf 119307280507017) (lf 69823350956063) (lf 1892455) (lf 3342673)) (node (lf 3422855203) (lf 44535120453701) (lf 1648378493627318318) (lf 139650057355316)) (node (lf 468400752277372964) (lf 14698602707) (lf 8389615707) (lf 468400752277372964))))) (node (node (node (node (lf 286739) (lf 92919941079177) (lf 5570600981) (lf 16980599003)) (node (lf 5436219409) (lf 32988906012708) (lf 69825364418591) (lf 3260685)) (node (lf 828750302635278472) (lf 12953575607) (lf 4353927054535982596134) (lf 3211615)) (node (lf 3615787041520735256611) (lf 57729796874249) (lf 17114718439) (lf 125356540198966))) (node (node (lf 13221601413) (lf 4228259887) (lf 122610110881943) (lf 68726725247036)) (node (lf 10403111059) (lf 531458844581576726) (lf 53332690051153) (lf 3277089)) (node (lf 120957017735308) (lf 9371810785588483047582) (lf 57731273269289) (lf 3252619)) (node (lf 55528894275589) (lf 876635) (lf 1007735) (lf 139651399532616))) (node (node (lf 9740205152083120300036) (lf 1450033) (lf 123159866572952) (lf 572022031244836926)) (node (lf 47832447000599) (lf 106115288719529) (lf 6778806307) (lf 3178813)) (node (lf 14966841503) (lf 1153027620231053472) (lf 7449976939) (lf 100066832859176)) (node (lf 56627600613411) (lf 14832738501) (lf 2056403) (lf 56627600613411))) (node (node (lf 13758472325) (lf 3557187603) (lf 68725987057741) (lf 17248821441)) (node (lf 1253401) (lf 137450900242586) (lf 59930162274341) (lf 3260743)) (node (lf 10805780625) (lf 125358017388676) (lf 16980484331) (lf 1884262)) (node (lf 127005875298467) (lf 15101206729) (lf 7986667575) (lf 127005875298467)))) (node (node (node (lf 1335443) (lf 6789194545579406164104) (lf 5503483924) (lf 2089211)) (node (lf 11879456909) (lf 101167217918116) (lf 123710025195735) (lf 3260687)) (node (lf 7969822190145161576584) (lf 106115691372719) (lf 9076870068535266394310) (lf 3342687)) (node (lf 15235063971) (lf 468418346611163144) (lf 140203773452463) (lf 109964048269376))) (node (node (lf 13745036271621) (lf 7449468967) (lf 8191327264458147414166) (lf 140754468946140)) (node (lf 1677893651) (lf 105015777091735) (lf 53332622835744) (lf 3227943)) (node (lf 4228128799) (lf 35738356162593) (lf 7047028777) (lf 1245208)) (node (lf 125906229436579) (lf 1925339) (lf 1007715) (lf 138552827412566))) (node (node (lf 92919001325701) (lf 1369129474381430800) (lf 16846135515) (lf 9445881521099733975230)) (node (lf 10256632915856673923090) (lf 106115288703129) (lf 13060772241828668530722) (lf 3309885)) (node (lf 53330676293663) (lf 5167980613) (lf 16040960235) (lf 123156577386536)) (node (lf 30239724199971) (lf 14832738445) (lf 1728691) (lf 30239724199971))) (node (node (lf 385055) (lf 12282405043) (lf 16980353243) (lf 3195139)) (node (lf 18143619751945) (lf 173731159212093) (lf 486444291670442020) (lf 3244363)) (node (lf 15100813457) (lf 179227241021511) (lf 16980484301) (lf 105565196386356)) (node (lf 1035927981531652258) (lf 1008921229187940496) (lf 16577781975) (lf 1035927981531652258)))) (node (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 47834326425623) (lf 68727732019293)) (node (lf 14027071633) (lf 12349513892) (lf 140202833862815) (lf 3227925)) (node (lf 1269907) (lf 140200686117023) (lf 9076870068535266164902) (lf 3178861)) (node (lf 8338730055520019054755) (lf 8560262142083443769540) (lf 17248936145) (lf 126456722931776))) (node (node (lf 40133852209157) (lf 12819243183) (lf 9076798001593970114710) (lf 69827243663455)) (node (lf 3556974613) (lf 9076653869361651925158) (lf 9445746397716005191888) (lf 3326251)) (node (lf 6375858207) (lf 35738289045536) (lf 15638257865) (lf 109961363914776)) (node (lf 125906229436549) (lf 6241787981) (lf 811059) (lf 138553498501216))) (node (node (lf 110511187435657) (lf 106114751733905) (lf 14698569883) (lf 17249067261)) (node (lf 118207768879251) (lf 833265998702641304) (lf 15772475619) (lf 3277119)) (node (lf 53330676293649) (lf 6778626117) (lf 15772442795) (lf 139649252048936)) (node (lf 10847144907794660253730) (lf 53331750395977) (lf 974951) (lf 10847144907794660253730))) (node (node (lf 1433759) (lf 1499315) (lf 1135030266232520908) (lf 3260675)) (node (lf 17593863929864) (lf 35738356211743) (lf 1044961022799544484) (lf 3178833)) (node (lf 123708011454609) (lf 15436677319) (lf 69826438324327) (lf 125356405981236)) (node (lf 26940786647049) (lf 679955) (lf 2056315) (lf 26940786647049)))) (node (node (node (lf 4630814725) (lf 15771984035) (lf 531472590289027094) (lf 68727664902236)) (node (lf 1543675923) (lf 30239992635415) (lf 1008928926708973726) (lf 3277079)) (node (lf 14832378011) (lf 17114325167) (lf 57731273498697) (lf 3244399)) (node (lf 55528894275619) (lf 8560262142083443769480) (lf 1071986469257216176) (lf 123158724870216))) (node (node (lf 40134926016521) (lf 16040452267) (lf 123709622395033) (lf 572024230805094494)) (node (lf 30238247673875) (lf 9076653868811560468630) (lf 9445746397715736690848) (lf 3326257)) (node (lf 10671579287) (lf 141300197630113) (lf 15638241449) (lf 138548666662936)) (node (lf 1026919682161262724) (lf 7315628109) (lf 2023651) (lf 139653278580836))) (node (node (lf 900812294115631236) (lf 864788446912512144) (lf 68725987057755) (lf 17249067201)) (node (lf 118209782145171) (lf 104465551409306) (lf 1876069) (lf 3227973)) (node (lf 12953329823) (lf 125907571875973) (lf 68726792429645) (lf 1638472)) (node (lf 100616656707747) (lf 1513262256791060496) (lf 8523800663) (lf 100616656707747))) (node (node (lf 3288473609) (lf 1466515) (lf 69825498701911) (lf 3350935)) (node (lf 119309428007063) (lf 69823216672815) (lf 61029942616135) (lf 3178845)) (node (lf 6644080675) (lf 40136939708425) (lf 1648386740300103726) (lf 105565330604086)) (node (lf 468396903785332744) (lf 14430134419) (lf 8523833451) (lf 468396903785332744))))) (node (node (node (node (lf 141839281831940) (lf 101716705222821) (lf 6241689621) (lf 2072827)) (node (lf 2951695242168969035784) (lf 32988906012692) (lf 12913153249393756520478) (lf 3162383)) (node (lf 972865490711134344) (lf 12953575599) (lf 4353900032388126785574) (lf 3244383)) (node (lf 11208532131) (lf 468418346611163204) (lf 16040911023) (lf 126456051843126))) (node (node (lf 13221798021) (lf 7449485359) (lf 122609976631447) (lf 141304224653533)) (node (lf 14161240211) (lf 531454995955236886) (lf 53332690051105) (lf 3178789)) (node (lf 14765211788) (lf 1581121) (lf 7047258185) (lf 3187075)) (node (lf 10773348921001831055364) (lf 181426532859980) (lf 974947) (lf 123159664394326))) (node (node (lf 84122371432581) (lf 35737416622121) (lf 6376104027) (lf 140203773386943)) (node (lf 30238650327059) (lf 106115288719513) (lf 7181492323) (lf 3195197)) (node (lf 8191210140627843104918) (lf 9445602264933327044768) (lf 7315742819) (lf 105564391079976)) (node (lf 30239724216359) (lf 15906480325) (lf 2056371) (lf 30239724216359))) (node (node (lf 112159850864772) (lf 3691405347) (lf 8389369933) (lf 1157564759124213952)) (node (lf 18143619768341) (lf 1126004372394033306) (lf 486445941139456068) (lf 3342663)) (node (lf 12953329817) (lf 1630279) (lf 139104127639781) (lf 2064508)) (node (lf 127005875364007) (lf 123709085524113) (lf 17114783975) (lf 127005875364007)))) (node (node (node (lf 10872832132) (lf 8560118009301034123428) (lf 6174572564) (lf 2056427)) (node (lf 10805715081) (lf 12349513906) (lf 140202833862875) (lf 3293455)) (node (lf 972878685320454280) (lf 106115691372703) (lf 9076870068535266394278) (lf 3195235)) (node (lf 11476983971) (lf 468418346611146760) (lf 1144045712696983726) (lf 117660629778496))) (node (node (lf 22541129293829) (lf 7449600047) (lf 9076798002144061571222) (lf 139105000063196)) (node (lf 3556941843) (lf 105015642742935) (lf 53332488618016) (lf 3260711)) (node (lf 6375612447) (lf 35738221944865) (lf 15638257893) (lf 98966247473176)) (node (lf 99517145063557) (lf 15705260236) (lf 1007699) (lf 139652339056726))) (node (node (lf 110511187370117) (lf 106114751783081) (lf 14832853147) (lf 9445881521099197104318)) (node (lf 10256777031044749778962) (lf 101716973658265) (lf 15504023779) (lf 3326269)) (node (lf 35736342700049) (lf 6778593349) (lf 15906726115) (lf 125355600674856)) (node (lf 56628540137507) (lf 15906480269) (lf 1126035161941164210) (lf 56628540137507))) (node (node (lf 148437157003280) (lf 1482931) (lf 15101305037) (lf 3219847)) (node (lf 17593863946260) (lf 173731159187508) (lf 486445941139210276) (lf 3260747)) (node (lf 15101075617) (lf 179227241136199) (lf 139104127590605) (lf 109963242962996)) (node (lf 1384489) (lf 1728595) (lf 16577781943) (lf 1384489)))) (node (node (node (lf 4630585349) (lf 163834346455083) (lf 52232641372183) (lf 68727732019261)) (node (lf 14027202705) (lf 1499191) (lf 140202699612375) (lf 3277077)) (node (lf 1794203) (lf 12819292335) (lf 9076870067985174806694) (lf 3195245)) (node (lf 1351717) (lf 7969930299079227113608) (lf 17248919785) (lf 138551351017536))) (node (node (lf 40134925950981) (lf 16040468655) (lf 123709622509769) (lf 69827243663423)) (node (lf 3556941829) (lf 9076653869361651925142) (lf 8302034753247350751392) (lf 3178801)) (node (lf 10805829783) (lf 35738154827808) (lf 15638257833) (lf 117657945423896)) (node (lf 810740302977712260) (lf 7315529805) (lf 679987) (lf 139653010145376))) (node (node (lf 110512261177481) (lf 12953460905) (lf 9224371956933029675162) (lf 141304359002337)) (node (lf 100615985504407) (lf 864792845495894168) (lf 15504007331) (lf 3350935)) (node (lf 10625612834976808763408) (lf 6778560517) (lf 9224444023324234498218) (lf 1474612)) (node (lf 10847144912193109426215) (lf 53331750395921) (lf 974935) (lf 10847144912193109426215))) (node (node (lf 11678236816) (lf 12282388643) (lf 1826911) (lf 3285391)) (node (lf 88520954929289) (lf 69823350956087) (lf 1062975421309026468) (lf 3211601)) (node (lf 1335331) (lf 15436792007) (lf 69826438324271) (lf 126455917625396)) (node (lf 57727649128457) (lf 6107619411) (lf 8523849851) (lf 57727649128457)))) (node (node (node (lf 11074084997) (lf 128654538793122) (lf 531476438915268630) (lf 68727664902204)) (node (lf 5570207763) (lf 34638307581975) (lf 1144037465621479582) (lf 3326231)) (node (lf 14832328845) (lf 17114325151) (lf 57731273498665) (lf 3285391)) (node (lf 29139809902597) (lf 8560262142083443753096) (lf 1153052362329948336) (lf 125357748158536))) (node (node (lf 40134926082057) (lf 12819226791) (lf 123159866687688) (lf 572024230805094462)) (node (lf 47830433718291) (lf 106115288719541) (lf 9445746396616225063072) (lf 3195187)) (node (lf 12819095707) (lf 869299194036617376) (lf 128108474212521) (lf 139648178307096)) (node (lf 1026919682362613892) (lf 14027432133) (lf 2023635) (lf 138553901154406))) (node (node (lf 147339658502148) (lf 1466419) (lf 8389369947) (lf 141304358772929)) (node (lf 118209782210711) (lf 137451705614506) (lf 59930162520133) (lf 3342661)) (node (lf 15100813471) (lf 125907840311429) (lf 1639370194860933196) (lf 1753174)) (node (lf 100617059377319) (lf 14027432137) (lf 8523800631) (lf 100617059377319))) (node (node (lf 5435957257) (lf 1482805) (lf 53332690001951) (lf 3178761)) (node (lf 101715631349897) (lf 69823216672799) (lf 61029808365639) (lf 3244381)) (node (lf 3422871587) (lf 44535120453641) (lf 16040943847) (lf 109963377180726)) (node (lf 468400752277372936) (lf 119861130453138) (lf 8523833435) (lf 468400752277372936))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f1620d85b70549 0x11fe065847f05ea 0x1f1e2368473075d 0x72c28285b50545) (w 0x1c0e180cc8f93 0x19bc339866d0d36 0x84a337c6890d16 0x3a3e5c53703c2)) (q (w 0x1da3e6c1a9035e 0x1ada0afc16d02be 0x1bc12586870e4e 0x1da3e8c0810f9f) (w 0xb441a447d3863e 0x1c33e867a8fab 0xfac12c85a08faf 0x1f6e12283308fb3))) (q (q (w 0x84c10a818703d9 0x19c439286ec8fbb 0xd543efc007074e 0x1f8e13082868fc3) (w 0x19c600386730ce1 0x1bc33687290d11 0xfac25d4673800e 0x1f9e0a983328fcb)) (q (w 0x84a3f4c1a10509 0x1f223f5c25900a6 0x14c3ee47c98bc6 0xb4418a825700ee) (w 0x1fb60e582a28fbb 0x1fbe0b1817500ed 0x1a46037867d0d21 0x5841a347f18dce)))) (q (q (q (w 0xc443ee47f384ae 0x1fd629187a08fbb 0xa323fbc1b10521 0x11ac1d747f984de) (w 0x72c28247fb88de 0x1ffe13c800e8ffb 0x20061398271001d 0x18aa401c273051d)) (q (w 0x1ca437548058c02 0x201e03783a70d12 0x1d1a357c71f0d5d 0xe72404c2cd059e) (w 0xb443b6480b87ca 0xb3c3ab480d859e 0x171c317480f8422 0x204e12b875a9023))) (q (q (w 0x103240ac5e9085d 0xc2c170481787e2 0x206e167828e9033 0x85410981870379) (w 0x20761278076837b 0x1da40fc30d0565 0x8d611a88218272 0xc3415dc5c10575)) (q (w 0x1da40fc1df103e 0x98414448238612 0xc442f5864a904b 0x130428d84ea904f) (w 0xadc2dd82e09053 0x20b62d786209057 0x20be1b885ed0861 0x1a74372c71f0dc9))))) (q (q (q (q (w 0x20ce2c2864a9063 0x20d61e383c50c51 0x13c241bc56909e5 0x8ec03b4839899e) (w 0x9f413d800e9077 0x20fe1748766907b 0x1da420c2e90e79 0xc1415b484383be)) (q (w 0x84c0c38214908b 0xc4c18a8076908f 0x212e30283ae9093 0xc5c159484d8c06) (w 0xc6c15b484f83be 0xb9409c883a90a3 0x11f4320413985c2 0xc1e18388229077))) (q (q (w 0x19f61d3867d0de5 0x10ec40b88250f01 0x44c18c882a9047 0x213c03b882b84ea) (w 0x208e085882304ea 0x1d62429c169020d 0x208e41182c9104a 0x1dc242ac463081d)) (q (w 0xcd242bc43b102e 0x2ec429485985e2 0x216416f48538056 0x1dc08a800f0432) (w 0x181c41e815b0272 0x21543bc4859820e 0x208c429877310b2 0x1e403d807d0176)))) (q (q (q (w 0xac00b8013002a 0x9dc3ff48538022 0x208c42b885290b3 0x5400980170056) (w 0x1932411c0bb00f2 0x195c429c4910bd2 0x21761f284b690b7 0xb2416888250ef9)) (q (w 0x4c015810b10bf 0x1e3a430c0bb002a 0x21960b38863902e 0xcfa433c21f05c5) (w 0x218c183886984ae 0x1f4e18e87d290c7 0x218421d886510c5 0x217c00b801300f2))) (q (q (w 0x43242fc0150026 0x20343b6816710ae 0x5c015882310be 0x51a411c0bb0026) (w 0x208c3ae48578226 0x200440d40318062 0x206e2f582b69003 0xc601880111001)) (q (w 0xe9a400c1b10525 0x134c27948238dd6 0xb4018872c90bf 0xc61b88434805b) (w 0x1da402c6591009 0xc6417048618432 0xbc3a048638226 0x16c4310402d805a)))))) (q (q (q (q (q (w 0x16ac2d88640805f 0x19142d2864290cb 0x19162db840c8c87 0x21b605a886b850e) (w 0x21be1c5807f070d 0x127a438c3f10835 0x139a439c14108a6 0xcd243ac5450a96)) (q (w 0x212a43bc07d00f6 0x18b4425c5650ada 0x17dc30f48798c62 0xddc29c837290f7) (w 0x21fe394866c90fb 0xe9a440c4c109d1 0x1da335c66b0dd2 0x1da441c093046e))) (q (q (w 0xe5a442c25b04a6 0x180441948878852 0x14342e1864a9067 0x222e26884f09113) (w 0x94403b488d8ac6 0x224606b8076911f 0x1662449c3fb0855 0x15a431448958aca)) (q (w 0xc5424a86508c53 0x16142f385a1110a 0x226606c842e912f 0x6cc108489b8926) (w 0x1a3438f86d4913b 0x1fe236ac06f0606 0xb441a347f9859a 0xeba44fc17104aa)))) (q (q (q (w 0x6fa450c3cb0aa2 0xb820dcc1b90016 0xa2a0dfc275060a 0xf1442648a3816a) (w 0x7f2426c8790c56 0x7ea452c1cb0a4a 0x1fb2453c51f0396 0x14c428947ed8bc6)) (q (w 0x22a626785ed06e2 0xd8a455c0db0211 0x13cc27a83c70042 0x13a2456c1b30422) (w 0x2ec07748af8b5a 0x22ce01f80f09163 0x1bba45ac6610f6d 0x83233bc3a70cee))) (q (q (w 0xf3c09446ef81ee 0x18c245bc1670c62 0x212e30187c71096 0x103245cc0b50511) (w 0x14cc27948bb816a 0x36c16482b6917b 0x1f062ea87c0917f 0x103a460c03f01e9)) (q (w 0xd3c20748c38696 0x231e1a78816918b 0x232627585b30819 0x10c2465c15301dd) (w 0x17142dd88cd81b6 0x234626084e6919f 0x10c2469c3f10811 0xe9a46ac375088a))))) (q (q (q (q (w 0x17643c546ed8dda 0x236629784f291af 0xa3246dc3c909ed 0x13c246ec1b10596) (w 0x23861ad88df8a76 0xad2471c3f10815 0x36c08548e583c2 0x1a26344806e91cf)) (q (w 0x141a474c5730b3d 0x179415248eb86d2 0x16dc20548ed818a 0x2342478c28911df) (w 0x68441248d1869e 0x30405e867291e7 0x23de2d7840a91eb 0x1f7a47cc4630815))) (q (q (w 0xe6a47dc4c70992 0x22c440f439b80b2 0x23fe05a80f491fb 0x10d2480c60f037d) (w 0x20821c8c42f0722 0x208615c82b7047e 0xa9a481c3d90719 0x1564317490584c2)) (q (w 0x24260e082bc920f 0xe9a485c26f0525 0xba43cc490d8de6 0x10cc1fd849e921f) (w 0xb1440f49118862 0x244e1e68474903f 0x24562f385850a19 0x189430e8283115d)))) (q (q (q (w 0x1a0a457c46311f2 0x16410946838e4a 0x1b7639286dc922f 0x19a63938669000d) (w 0x187248cc5f70c81 0x11e420c491b8b62 0xbc143447987ee 0x247e08a8122923b)) (q (w 0x87a490c1b309e5 0x11dc21749238aa6 0x23be4778286924b 0x1922493c4cf1229) (w 0x17dc31049298b0a 0x24b62d582869257 0xd22028c0511139 0xeb423a489d84aa))) (q (q (w 0x24c61f8841c925f 0x24ce31085af0811 0xd1249ac30b068d 0x134427949378616) (w 0x16ec32749398ac6 0xc8c03b464f8ca2 0x95440e43238642 0x2076306864c8ca3)) (q (w 0x193a49dc2610509 0x24f64428849092a 0x1d2249fc8490c9d 0x14843a847f58fea) (w 0x1e1a3fac7f50a5a 0x12c449f49418bb2 0x44c442493f87d6 0x197c49f88969287))))))) (q (q (q (q (q (q (w 0x1da44bc5350b0a 0xe5249fc30f061a 0x106a1e0c3c50782 0x174c3e049458176) (w 0x112c224842a8f83 0x17b41b883c108ea 0x15341d7444b8876 0x251e2d085a30796)) (q (w 0x59c21d82c71155 0x176439f87af0f16 0x13e23c5c5d30bae 0x35c42148ab8a7a) (w 0x102a4a4c2b7056a 0x1014275494b8506 0x137c2dc494d8b66 0x22bc2048617129f))) (q (q (w 0xa12457c283129a 0x2546312893309ca 0x13944a9c5af0c39 0x22bc412840f0816) (w 0x22be2ec826112a2 0xa224a8c34b09f1 0x9843f449558342 0x1d8c0d0888092af)) (q (w 0x150429d85590e82 0x251e4a3859f0a32 0x16044a3825b1279 0x1d941f2846b0ff6) (w 0x16142d04897912e 0x199444b493d8a6a 0xd6436e8718912f 0xeec26f80b70abe)))) (q (q (q (w 0xfc446985b90816 0x22141788344928f 0x12f423b84930c82 0x150c4a3875f086e) (w 0x11640b787fb0c3a 0x17dc1f2866506f2 0x1da43ac82610ba6 0x9841514493912e)) (q (w 0xbc43c58759112f 0x7041a4833f0cba 0x95c2a082d10426 0x1e023c5c16701ca) (w 0xb824acc5d70bb2 0x251a4adc44d089e 0x251e30e85b90a8e 0x112a4aec2610fd9))) (q (q (w 0x11f448c444b8a6a 0x257e178830b0ed2 0x19743b485f7128d 0x251e1f8895f068a) (w 0x72c15380bb020d 0x184c21d844b0eca 0x219a4b0c5d904c2 0x11d400583ad089a)) (q (w 0x44c09083cd00ce 0x251c12d888504a6 0x9844b0875f12be 0x1d643b087410bb2) (w 0x124c1bc84590f16 0x103a226c61302ce 0x170c46f478b92a2 0x86445782df0ec6))))) (q (q (q (q (w 0x1d9403b800f0a46 0x4842258113022a 0x59c1bc89470ebe 0x98402c874100aa) (w 0x11d41e683cb078a 0x1764027883d12b6 0x112e30984590ec2 0x482433c1a10ec5)) (q (w 0xf3422588850226 0x1d6441e895b08ea 0x113402a804f060e 0x112e309849302ce) (w 0xb72226c5d311ad 0x222216ec2e30b8e 0x14ec27c42e38b0a 0x18742ac84e50ec6))) (q (q (w 0x102c20785af0696 0x1cb405a8825032e 0x112e22c844b0eb2 0x1a3220bc4170a0d) (w 0xdc421944938e3e 0x16fc219468d8bda 0x112c3ad442d885a 0x1a1c39386a08867)) (q (w 0x1a8603781570897 0x93434e871f0d75 0x22940fd803d019e 0x145a41ec1cb054e) (w 0x70c0c248898ae6 0x22be29388ae914b 0x235e254837b0831 0x20f617f82fd1079)))) (q (q (q (w 0x17ec2fc834d0cf9 0x1c31089330cf6 0x2bc05b81990506 0x112e225806e8cfb) (w 0x237e32e85850b35 0xa8c02981c10425 0xcfc17883070a7a 0x15141d3494785a2)) (q (w 0x1d9437981cb0a0a 0x13e433d852f0dae 0xfcc1a5834d000e 0x67c0cc85b307ea) (w 0x209447c840f032e 0x156445787630bb2 0x11f446b467b8a5a 0x482379c3f111a6))) (q (q (w 0xd8c0128475089e 0x20f43f64025878a 0x133c29784f0889f 0x113c4a8c765107b) (w 0x19ec057867d004a 0x394457876304c2 0x1564309875b02ce 0x176437985f70c3a)) (q (w 0x1d7429684590ec2 0x9842ec89470e82 0x59c3ae88af0ec6 0x1d8422c87690eb6) (w 0x11244898120804b 0xc2408980d9028e 0x943098167110a 0x1d6c3b486f30ebe)))))) (q (q (q (q (q (w 0x1d8422c875d0bb2 0x59c32e8344804b 0x192a0a3c75b0616 0xb842e0827b1246) (w 0x1974442811305ba 0x113e306830b04a6 0x963ad8025028e 0x13e429e867b0e81)) (q (w 0x23e42d7861d0ab2 0x65c3ae88af0ec6 0x2d4207834b104a 0x943b087590e5a) (w 0x9621984590eb2 0x1ba0a3c94d0811 0x71c20e80cb0cde 0x8040fd803d06fa))) (q (q (w 0x238c1a880af0506 0x19be2ec83f111a6 0x19ee2428483100d 0x6641fa83f30fbd) (w 0x19f6478840b033e 0x24da379c0b50fc5 0xfac474444f889e 0xd1417883070c7e)) (q (w 0x10e444d48af8cca 0x1734072866f0ebe 0xb8429682d50b82 0xc2408987410686) (w 0x22bc12288851026 0x17dc495861d0ab2 0x9fc307844f0ed2 0x1d743ac85d908b2)))) (q (q (q (w 0x19943fd816f0866 0x23c2012c75b004a 0x2d40774309816a 0x19be05a891c8867) (w 0x226e0b382c7067d 0x22be39581a10e75 0x10b2474c5810c95 0x171c15a491381b6)) (q (w 0x251e2e3864c926f 0x257e2f880df056d 0xc140b382c70685 0x11d41e284f692c3) (w 0xb744ad85c31142 0x6843b18275037e 0x4743a08309032e 0xd041a282c502de))) (q (q (w 0xc144b0872d0c26 0x37c46a411d88b2 0xfbc442853b0a5e 0x238c3af85f10816) (w 0x11d41e283cb09f2 0x1d8c0cb80b50c26 0x116439683090342 0x1fec4a189009143)) (q (w 0x258413a895b1142 0x1da46ac11d060a 0x93c1a1896382ba 0x1d04162896584aa) (w 0x476182811d11aa 0x1da46ac3051135 0x5240b5815d11fa 0x10aa0aec2c5067e))))) (q (q (q (q (w 0x11141ba863d08ee 0x197429d852f0ed2 0xfbc2d4861d0a8a 0x17c433e840b0bf2) (w 0xf2c27c88e30ebe 0x184c23a83b1078a 0x6843b18197016a 0x199422c872d0612)) (q (w 0x9d44ad815d0e82 0xc1446a872d016a 0x35c415415d823a 0x57408e833b110a) (w 0x228412b8740823b 0xc1408e827512b6 0x230c014433b82ba 0x87403b800f0122))) (q (q (w 0x44c08a82df0462 0x1fec480860f023e 0xc240cb82750676 0x57408e872d016a) (w 0x943ad8459060a 0x1aec38f86a4804b 0x57621e885c823b 0x15ec37587290e35)) (q (w 0x11dc320433b874e 0x19f630782de88eb 0x23e235dc5830aad 0xa22375c46312a6) (w 0x217627487fb8b6a 0x1ba439387150abd 0x37415b46e9874e 0x23562fb861c9143)))) (q (q (q (w 0x143a47ec5b509d1 0x2d414349538b86 0x8d6049823492cf 0x13ba4b4c46311e1) (w 0x118c30e496b869e 0x19b6336800692db 0x994131819f0ce1 0x17ac306865292df)) (q (w 0x1c43f869892e3 0x124e249806e90ff 0xdc41cd49738d3a 0x25d6062841a8737) (w 0xdc4286497787e2 0x130428249798bda 0xc4432e834692f7 0x248e11e892292fb))) (q (q (w 0x213a4b8c31b12e1 0x146c440484f84ea 0x1fce16887f29103 0x11fa45bc473116d) (w 0xb244a4447f8bca 0x19d633a80069293 0x1ba003c679000d 0x1a1c03746798d16)) (q (w 0x1be347806e8d0f 0x9aa345c6bf04d5 0x1b0c135468f8d82 0xe9e37883a684d7) (w 0x133235fc70f0999 0x1c4c26646c18e22 0x1b0e3938702899b 0x1b1a343c7270d0d)))))))) (q (q (q (q (q (q (q (w 0x1ca436d46c78e52 0x1bc639487168db7 0x208a336c7290cd9 0x1ca435f47038e52) (w 0x1a2e394868a8d7f 0x1a52371c7250dc5 0x1c9434d46958e4a 0x1ab639286ac8d37)) (q (w 0x1a12360c7250d81 0x1c7c33a46858e3e 0x1e38580068ceb 0xe9a037c70b00dd) (w 0x1b5c34f43a78e16 0x1ad636b86b48d3f 0x1b3a35ec6d70d79 0x17944bb46cf8dae))) (q (q (w 0x113e32e844e8daf 0x69a385c3130fb9 0x19c435386ed0aba 0x464007470f8cd2) (w 0x14442de85148e23 0x1c4e13d82e48a23 0xc1c03b811305b9 0x1c7e30688188e2f)) (q (w 0xb7a024c0490131 0x1c9613a831b0c1a 0x1c9e089831905b9 0x1c46308871105c1) (w 0x1ca613182650ce1 0x1f7608b8611037d 0x206602a83e90131 0xdd2411c887096d)))) (q (q (q (w 0x221e216842f0bda 0x1c3222bc61108ad 0x121c04089778d22 0xcc4310812f088e) (w 0x25fe2fb89190666 0x26061f5865b097d 0x260e3d885290e99 0x162e2f3858b0a19)) (q (w 0x13d427983c706c5 0x1fc63f8836e878f 0x26160e381c311e9 0xeba4c3c5c90855) (w 0x15ea4c4c42f07f6 0x102a4c5c06f0e42 0x15b41d7498d87ea 0xfd405e80a2931f))) (q (q (w 0x3bc01c88f48147 0x54407a40bd81ea 0x120440349918072 0xd3c464499388f6) (w 0x130428349958a56 0x265e2f181cb0a3e 0x266633c86e306d9 0x264a41dc5dd1075)) (q (w 0x24324cdc3d907aa 0x13aa4cec45b08c2 0x2dc3ef499f869e 0x19ac37a49a1815e) (w 0xbec33c49a387b6 0x120406849a585f2 0x70405d82bc934f 0x180c2b3862e9353))))) (q (q (q (q (w 0xd6c29884f09357 0xfcc22d840a935b 0x26c61e984ac935f 0x18fa4d9c6ad03b1) (w 0x70444449b585e2 0x26de1a580289113 0x26e6096812f0c81 0x102c20683b906b1)) (q (w 0x1a2436c866d07ea 0x21fc06849bb8d0e 0x3424dec3f107ea 0x111c20549bf88fa) (w 0x4cc07749c187e6 0x1c1424349c38296 0x198c32a8798938b 0x27261f985b8938f))) (q (q (w 0x1aaa4e5c9c1090d 0x273600e86ab8cda 0x205c20583b908d1 0x1bf4384848707e2) (w 0x1bf64e086870926 0x1c0633b870108d1 0x273e20583b90819 0x205a4e8c3bb081d)) (q (w 0xcc07a49d386b2 0x22d632a88b493ab 0xa4c14a826d05ad 0x9b415f828e93af) (w 0x276e22d84aa93b3 0x18fa4eec03f03f9 0x3b419a49df844e 0x540ff49e18402)))) (q (q (q (w 0x273c38049e383f6 0x27964e0840b0e03 0x279e01c814f01e9 0xa324f4c13101dd) (w 0x13a24f5c26d057e 0xbf434449ed8336 0x54c19b49ef85fe 0x27ce2b4876293e3)) (q (w 0x12ea4fac5d710e1 0x15b431849f787c2 0x27ee1a584f693f3 0x7fa4d4c9a903fd) (w 0x8b40ff41d983b2 0x8040bc81fe93fb 0x1f94191864e93ff 0xdac2834a018922))) (q (q (w 0x26a64d480f29407 0xa8a502c14f0cf1 0x26141524a07838e 0x17b401849858546) (w 0x28261fd85ce8063 0x13da505c4370971 0x28362ac861b1186 0xd624f6c4c513d9)) (q (w 0x230407a840f0066 0x206e188881a941f 0x2846124814f066d 0x10222bbc5770c7d) (w 0x6643364a1387e6 0xd5c0d188c8942b 0x135c0f2850e942f 0xbe41984a198bde)))))) (q (q (q (q (q (w 0x118c4954a1b848e 0x282e2488a0a943b 0x19c250fc4911251 0x1922510c6ed098a) (w 0x141a511c5810c12 0x130c2734a258b66 0x28a6113833a944f 0x28ae116822703f5)) (q (w 0x12aa516c3f50b71 0x1032517c12b0266 0x196c5004a3187ea 0x28ce23186209403) (w 0x28d63ce83710f4d 0x23e420d80e70955 0x118c1f885dd08fa 0x28e62a585b8946f))) (q (q (w 0x3a51dc803001d 0x9cc1388a3d836a 0x28ea138c28f052a 0x188251fc1b5035a) (w 0x9040f44a4188be 0x26bc1a688068483 0x11f431e4a43881e 0x177c3204a458bba)) (q (w 0x29262fb8a4785ee 0x196c18d85eb11d1 0x9a433648e98c1e 0x2fc3394a4b84ce) (w 0x8740ca40c38186 0x293e1f2839e949b 0x1bb2528c1a109d5 0x29561b58a538dc6)))) (q (q (q (w 0x1fee0d087fb14a1 0xa92422c2751089 0x223a528c26105ee 0x63c10f488f84b2) (w 0x9f408a82e094af 0x296e0d2828894b3 0xcca52bc23914ad 0x14f441b4a5d829a)) (q (w 0x18a64258628906f 0x18ac42685c309e1 0x2d43fd484b8ad2 0x2136301862a8ff7) (w 0xcd244ec16b1139 0x1f5c36f4a5f82a6 0xda42814a6186b2 0x2996013836294c7))) (q (q (w 0x268622d84611341 0x3d2533c367083d 0x8dc2c74a6983ea 0x106a11bc5a30b32) (w 0x163e06288ed0b6e 0x201a535c5b30a05 0x2840664a6d8bfe 0x29c643282a294df)) (q (w 0x29b2539c3f10831 0x29942784a6d8bfa 0x17340a2895e94cb 0x10c621684311222) (w 0x29d631785c309e5 0xaf253bc1970525 0x29e613b85ef03ca 0x23324a3c947056d))))) (q (q (q (q (w 0x187253dc5c90b7a 0x2740664a7d8b5a 0xa2c4b7828694ff 0xbe417d880692df) (w 0x2a0e0e0850a9503 0x251a542c34f0ff5 0xa1209dc1370276 0x2ac14348fd91fa)) (q (w 0x1a2433c866d0e52 0xa140588728928f 0x55419b40b18516 0x7c41424a878492) (w 0x7c613083310546 0x2a2617b85df112d 0x19b2545c3b3100d 0x3c4546c0ad0166))) (q (q (w 0x156c0cd87de951f 0x2a4e2db841c9523 0x12aa54aca4b0d11 0x2a660a98a9788c6) (w 0x19ca54dc19709e9 0x23e2339c1c70386 0x3d2416c463105a 0xd3c4364a9d8292)) (q (w 0x2a861b48418953f 0x2a8e03f807b0959 0x179c32481450c95 0x196c3244aa58b0a) (w 0x14bc4934aa78922 0xd0409d8882924f 0x4ee18885eb0686 0x133c454824112f1)))) (q (q (q (w 0x4841e680669107 0x135428743cd8246 0x13544bc4aa98afe 0x5ac4b1457f8afe) (w 0x11cc2b6862e92c7 0x2aae0ce86708adb 0x20ca3f4c5b50fd1 0xad2419c6550bce)) (q (w 0x2ab60f085ef0592 0x2abe11382230a09 0x192a558c07d0da9 0x18c2559c58d0626) (w 0x179c5594ab588b2 0x28862618a209567 0x139a176c2ed0509 0x187a55bc40d0b66))) (q (q (w 0xa2255cc5f90ab6 0x2aee0d082650156 0xa3a55ec8f70c39 0x236a55fc273059a) (w 0x8fc0ca48db879e 0x18441d74ac18476 0x14e41b885149587 0xaec15945158bda)) (q (w 0xaee13782e08567 0x2b160d981ab001d 0x24610780910421 0xd92542c52b1509) (w 0x2c0f540218042 0x9dc0f282b8958f 0x123c305864c9593 0x2b3609e80e09597))))))) (q (q (q (q (q (q (w 0x852567c1531181 0x12043204ad180ae 0x177c4f7868915a7 0xc4c2c4864a95ab) (w 0x2b6611d821e95af 0xaea56dc963067d 0x6cc10a42bb8c0e 0xbe42bc863e95bb)) (q (w 0x240410f4adf8bb6 0x95403b8717027a 0xad40ef81dd15b6 0x1c5e13a8305056e) (w 0x1072052c0a51599 0x7c1094901944a 0xc8415a420f841e 0x9e4070421383be))) (q (q (w 0xc861ff85ce81c3 0x2896306831b0c95 0x16841e1809507d9 0x17dc31e40958b36) (w 0x2b864398434959b 0x50e15c81430569 0x11f441d85af0831 0x147426088ea95c7)) (q (w 0xf640aa84ae91d7 0xff406e843495cb 0x25964b2834095cf 0x9d40ef83170569) (w 0x24fc4af807695d3 0x259444e893e92bf 0x222e29f888a913b 0x2952028c53f00a1)))) (q (q (q (w 0x29229fc47d08f6 0x9d415a49658be2 0xd3c2064a55860a 0x29ae535841c95d7) (w 0xeb43888ad905c9 0x46413e800d0012 0x514228849e8013 0x10a421283968233)) (q (w 0x118c174866e872f 0x1a443868488875b 0xd4c0d284ea884b 0x130428e899e86a7) (w 0x2ec0a4810888a3 0xe40198a948e1b 0x267e0c781ea8e23 0x2b0a527c43d149d))) (q (q (w 0x13542c54ac38c1e 0x20f62b4883c8b17 0x2b9a2bfc5350afd 0x15ac4704ad98be2) (w 0x26b626789ac91c3 0x2362526c27b1499 0x17c446648d9899e 0x2a9e2f48aa6919b)) (q (w 0x2b5a109c5eb0425 0x14744684ad78cba 0x2630880088a3b 0x2902051c2690145) (w 0x14c444148d18bf6 0xb8e2f382e29107 0x2272028c0511159 0xb1438b489d858a))))) (q (q (q (q (w 0x22b62f08a6a8e2f 0x163a411c4371045 0x17943e2458f8bca 0x29ae2ee8ae28f8b) (w 0x28a526c4d91499 0x172427840a3815a 0x115e08b845695c7 0x1fb2528c5df14a1)) (q (w 0x112c0ac4ae790ca 0x2bb616382b68897 0x15ac577c563075d 0x209c55981e895e3) (w 0x144428685c309ae 0x6643384ab38bce 0xfc0794af3833e 0x2c617480b095eb))) (q (q (w 0x2bde3de82f70f09 0x2be6249869d01a1 0x11b457dc565075d 0x2bfe236862c95fb) (w 0x2c060b580610251 0xb8233ec5510cf9 0x2bf2581c611022e 0x21341d74afd8796)) (q (w 0x2136236847315fa 0x28aa389c60f0e25 0x96c4244afd832e 0x1c82582c3490686) (w 0xe40794b0780de 0x8bc31e4b0982a2 0x15943184b0b8c82 0x2c3e0898122961b)))) (q (q (q (w 0x149c588c34f156d 0x1c4e10e87129627 0x2b8a58ac26f051d 0x2c543b54b178a76) (w 0x16841e1859a9633 0x2c763068ad69637 0x21e229fc53f0a05 0x2b44c6487988e2)) (q (w 0x2c860598a16963f 0x24ba591c0b50815 0x18ec20c492f8756 0x1fb428385090b66) (w 0x14940e583690bca 0x2c9e01e8902964b 0x18b2408c8110525 0x23b21e5c62b0796))) (q (q (w 0x17dc41d4b2984c2 0x2cb6174877c9657 0x29fa597c09d0ce5 0x21fe05b80af10fe) (w 0x19b24d9c9b31349 0x169c1514b31815e 0xba450e4b338b6a 0xaa42d582a0966b)) (q (w 0xaa605a873a8543 0x2c03b81130799 0x2cde5748076879b 0xb2c1474b398286) (w 0x2cf60cb88809677 0xa3a146c2c10519 0x2d061608b3f84da 0x21ea5a1c09d054d)))))) (q (q (q (q (q (w 0x65c4854b4585d2 0x2d2620a8506968f 0x2d2e13782c3051d 0x1a425a6c1cb0541) (w 0xab40544b4f82aa 0x145a156c11514b2 0x196c3274987930e 0x2d4e0c4829296a3)) (q (w 0x16b4144840709d5 0x2d5623e883b10ca 0x18c25abc6550c55 0x34c15c4b5988e2) (w 0x2d7605d841e96b7 0x18ba5afcaf30dd9 0x2a3437e4b618c0e 0xad44b282b28dfb))) (q (q (w 0x241e22c890692cb 0xaca5b1c7d70dcd 0x22fa5b2c1c10176 0x22ea45fc5f104ea) (w 0xd2c54d4b67869e 0x16ac05a88bb0512 0x9d415c4a9b8b52 0x2dae1fe82ac96d3)) (q (w 0x181c5b6c9f30c5d 0x2dc634d80d096df 0xed625583b50959 0xe525b9c9f30ecd) (w 0x1e825bac53507ca 0x1ea25bbc7b9150a 0x22e25bcc79b150a 0x115a5bdc1a10b56)))) (q (q (q (w 0x1eea5bec46b07f6 0x1af43734b7f96f6 0x16a45914b81849a 0x2e1605a88ca9707) (w 0x1f0a5c3c95b075d 0x20fc3ad490f921e 0x2e2e439842e9713 0x1e52596cb2d0f11)) (q (w 0xdba5c6c7bf05d2 0x15642794b8f96c6 0x2e4e43387409723 0x1eaa5cac5e10f01) (w 0x2e525cbc7870bca 0xeba5cacb970bc6 0x16142874b978c12 0x7a60c381e89733))) (q (q (w 0x2e6e0e082f10565 0x1ec25c8c1971721 0x1ef25cec5a916ce 0x24b25cfc755150a) (w 0x2a143dd492d816a 0x4ee09d8826950b 0x1e8a5cfcb9f0f49 0x1da542c753150a)) (q (w 0x2ec2194ba18b12 0x11342e883710862 0x54c2eb87af0f82 0x2e8e2e987990f6e) (w 0x2e8c3d2803f11fd 0x174c3cc87b702a6 0xebc42c8a089747 0x20f426788e106ba))))) (q (q (q (q (w 0x16ac4aa457f8afe 0x25542bf87bc92ab 0x2d41d687c30c0e 0x1ebc3e0844d0ba2) (w 0x2e8c22285d30bae 0x174c3cc80e50f6e 0x1ef429487fa9413 0x181c5ba857f0696)) (q (w 0x1f041b8844d0ba2 0x174c2eb87af086e 0x1fee48782868aff 0x174c2d580b50afe) (w 0x2dd6297884a8aff 0x1fec2e987c1116a 0x128c2bf8b9f016a 0x174c2d587551412))) (q (q (w 0x15fe072827f05b2 0x263a157c2af0a21 0x9d42e745658aca 0x14d448a47fb8c1a) (w 0xadc05d80f2916b 0x1e8c01f82750636 0x17642e882e9165a 0x282626e8b6c922b)) (q (w 0x28245cfc4591645 0x249a5d1c6010b52 0xc6c4194ba586e2 0x2d44aa8785174f) (w 0x1ee24aac57f0bb2 0x25545bdc5d516f6 0x1eb24aac57f1746 0xba45c68915174a)))) (q (q (q (w 0x15fc072827f05b2 0x16ac4b385d70baa 0x2dfa48ac95502a6 0x24564aa8915075a) (w 0x1d141d68ba70ea5 0x17542bf89150ea2 0x23e43cb49158bb2 0x245648a875a92ab)) (q (w 0x1d825d1c2e9050d 0x14d42cc4915922a 0xf4c1c64ba58b0a 0x14bc493859906ce) (w 0x249c3d54ba98b0a 0x123c4c74bab86e6 0xf9444a8649174a 0x1eac30085350b0a))) (q (q (w 0x175c2ea85d10f5a 0x11c425a48958cb6 0x10dc2bf849107ca 0xabc1714ba5922a) (w 0x14d41b8868d0b0a 0x10dc5d287890f7e 0x17642ea88950922 0xabe2bf89150cb6)) (q (w 0x18aa171cbab16f1 0x2de630088958ad2 0x2a9c3058af11751 0x1e8c2c2852d007e) (w 0xb8c32d8b790f7e 0x2dda578c5d50bae 0x2a1430086490b0a 0xabc171849115e2))))))))) (q (q (q (q (q (q (q (q (w 0x17542bf85d10cb6 0x259a157c9150bae 0xabe2d582af05d2 0xb8e30086571251) (w 0x12442ea87950ba2 0xc8a494c5d70f1e 0x196c25a864d07ce 0xdc421b842b0b8a)) (q (w 0x1df42ea87950ba2 0x175c3c784910bb2 0xf9e4948797004a 0x280225ac27510a1) (w 0x1e3401f8585153a 0x24a43cb802507ce 0x1e543c7877d016a 0x175448a857f055e))) (q (q (w 0x1d4a157c5d90bae 0x17543a885d105c6 0x15fc2eb874b0922 0x2a9a171c2af122a) (w 0x2e8c17143e78b0a 0x16ac1578747016a 0x161429a8ab2855f 0x209a171c65d06e2)) (q (w 0x1e0c2bfc65d0b0a 0x15fc4ac48278f66 0x24561ed84a890a3 0x24a629685290f3d) (w 0x271c31684591705 0x174c30382af064e 0x1e22500c5d30f86 0x19645bc4a858afe)))) (q (q (q (w 0x263a54ec5d50f7e 0x2014316856708da 0xabc54e8a850cb2 0x2a6a402ca010bb2) (w 0x18042ea87bf0a5e 0x201650088050b86 0x2dec2ec857f0eb1 0x2a161578a01100a)) (q (w 0x2014542860116fd 0x23e43db48059402 0x280605a85d30b52 0x175441385a911f1) (w 0x183450080b50bb2 0x209e15788051402 0x1da2500c8510f55 0x214c5004a858ba6))) (q (q (w 0x2a142eb85d50cbe 0x1da500c2af104e 0x256424887ef0fca 0x280418883150626) (w 0xabc4138a850cbe 0xabc4028327004a 0x214a18aca850c1a 0x18342bf48058c1a)) (q (w 0x17643a285d50ea2 0x174c18a8755055e 0xc561fe85ce855f 0x20dc4908859158a) (w 0xeb43e186070ad2 0x11342e88533099e 0x175c3d782af0f82 0x2e12413c5d30f32))))) (q (q (q (q (w 0x11b431749218176 0xc415e8145093e 0x172428a85911242 0x1ebc1b885130b96) (w 0x174422681e10bae 0xeb43e186070a6e 0x1f0415787990f6e 0x2bfc24f4a018ba6)) (q (w 0x248401882bd028a 0x144c2e485cb1402 0x11340f085d106e2 0x181c29b85d70f5e) (w 0x1e643db83ad0f86 0xc62e987c1055e 0x1ef40188b670f49 0x174c3db85a9104e))) (q (q (w 0x17441628a548063 0xc415787c103c2 0x29415e4031889a 0x180418d827505c2) (w 0xc6c13a82bc828b 0x1eb40f081448f6f 0x17542e889590f56 0x195431641458bae)) (q (w 0x10a62148970904f 0x14dc2c285110f6e 0x78410788589243 0x28062e3857e841f) (w 0x78418882c5056a 0xa145c8861e9537 0x1eaa54ec5a50b56 0x13da559c5d50bae)))) (q (q (q (w 0x20cc01844f78ace 0x2bc418d803095e3 0x1eda578c5d90eb2 0x255405a81531162) (w 0x2cb401885a90ba2 0x2cb40f080b50bb2 0x1d942ec82af15e2 0x2e72458c92d0baa)) (q (w 0x1454287879d099e 0x1e0c0f085370b0a 0x174445887b30f4e 0x175c2ea8031055e) (w 0x2a6c3ac47a78bb2 0x174415780310f4e 0x180409d40318bb2 0x1c5c3c3413b8cb2))) (q (q (w 0x17542ec87a70062 0x512018c2af0ba2 0x1da43068657143e 0x174c07285d10c26) (w 0x5165c48031055e 0x2e3432b831b10a5 0x2acc018860d0baa 0x250232cc1450f82)) (q (w 0x24b40a286590baa 0x19664a98aa6828b 0x145e28b887d0a1d 0x19662c285370cb1) (w 0xc4416289370c99 0x1254070471783c2 0xb1438b82b3056a 0x25f2070c1e10622)))))) (q (q (q (q (q (w 0x84c4af87ef04aa 0xc4332889c84ab 0x11361578145089a 0x197c2e880e112b1) (w 0x124438b875881c3 0x3942e880e10cbe 0xc422685d9055e 0x171c12a40e1828a)) (q (w 0x124418882c50c9a 0x197c0708ab30f0e 0x5142ea85d9089a 0xc62e882af0062) (w 0x13aa070c8410e65 0x6840a2c34f0a56 0x9562d387bb0f46 0x42a0a2c5a70289))) (q (q (w 0x8d408242af809a 0x78415982b9041e 0x1022107c04d0592 0x1d4a226c5a9069e) (w 0x594087452b84aa 0x197e02a80768b53 0x28522d3c5a709d5 0xa1c1428019015e)) (q (w 0xc8c4a447178b56 0x1136231844c8647 0x166a3d3c1e50a25 0x145a3e0c599012e) (w 0xc8c03b85cb0b1a 0x223c3e5458d83c2 0x1fbe2d28a328f97 0x1da420c16500ed)))) (q (q (q (w 0x42408780d900a6 0x20d404b83ec81b3 0x20f44bc85990b36 0x192204bc4cf0a5e) (w 0x14321f6c60b092e 0x51241ac6490846 0x58403b41458342 0x183452c416182e2)) (q (w 0x2bcc1a686ec90fb 0x1fc63f8838c913b 0x22c616481e10565 0xc52496c8590571) (w 0x2364013800f10b2 0x133c2b4883d0c0e 0x14dc107892c862b 0x173c2108512841f))) (q (q (w 0x14bc18a827703ca 0x12d218ac607099e 0x17442c289270852 0x1cc42eb8737150a) (w 0xe32214c0310bb2 0xb64214492d807a 0x382214c1ef04fe 0x16ac1428937974e)) (q (w 0xc42ec8731150a 0xc421488af915e 0x15a404b442983de 0x25e30085850caa) (w 0x1d7a4a0c52f1539 0x2dcc5ab49498bae 0x254e17484dd150a 0x2e224aac165020d))))) (q (q (q (q (w 0x254e542860d12a6 0x257e0cb8b7311b1 0x25c542497d850a 0xa143f7895e812f) (w 0x1ed24afc4dd0b56 0x254c04b895f1282 0x1d6204bc949099e 0x1fbc3c449418bb2)) (q (w 0x174c4e38b7492a7 0x257a4e3cb8912bf 0x28cc3cb495f812e 0x25c3c889c712be) (w 0x2e9c54240978b4a 0x22d653d88b492bf 0x22d24e3ca8506e2 0x169c1a7879d146a))) (q (q (w 0x169e4c187b10342 0x22d62ec895f0eb1 0x169c4e387ef04a9 0x7bc54285d71712) (w 0x22d44a480970852 0x1e0c596895284ab 0x9562ec88b504aa 0x169e40a85c507cd)) (q (w 0x2a144a4849101b6 0x176421482550eb2 0xc449b873084ab 0x2d5a214c5d9150a) (w 0x2a1430684dd13e6 0x1e140a2877e902b 0x10ec40a85d912be 0x2e244a482550852)))) (q (q (q (w 0x10a42d5897c8853 0x22ba40ac4dd0c26 0xa12457c1ef0062 0x205421485ab10ce) (w 0x10ec0a2879c902b 0x51601887390f62 0x1614493842312e1 0x1e7612a8949150a)) (q (w 0xdbc1c3886f07b9 0x1b8437b83bd080e 0xa1c38b861f0c42 0x1e744a98782870f) (w 0xf7640a84290bb2 0x22bc21d87ef0a55 0x10a440a83dd028a 0x5164a4825503de))) (q (q (w 0x1cf21eec60107cd 0x14b41ee80e1070e 0x128c21c84370e6a 0x16ac12a8949028a) (w 0x175c2ea80310b4a 0xb1c09d40e1950a 0x17642bf8730828b 0x9560188a8501c2)) (q (w 0x95612a860d1509 0x183407088511509 0x28045764387950a 0xc441c380db07bb) (w 0x9540708a850ba2 0x125c44940e19282 0x162c1ce83bf075e 0xdc402c85390736))))))) (q (q (q (q (q (q (w 0x2bec2cd42558876 0x2a944478b1b07da 0x18042c285370caa 0x17444af89590e8a) (w 0xe1e0708a850bb2 0x35c2c680530f95 0xb2454285d11162 0x175c39b80e10e96)) (q (w 0xe6e542831b0062 0xf721dfc2e90fdd 0x36c1df87470622 0x174439587530e9a) (w 0xe1c0708a850062 0x174449043bf8736 0xefc0f0839b150a 0x1dfc2268788877f))) (q (q (w 0x1cc4070874504aa 0x174454289590062 0x17641df83870f06 0xf7608a80a8870f) (w 0xefc1c380970f09 0x20d406c40978bb2 0xd1c30484d50626 0x2c6c04a83ed075e)) (q (w 0x19742c282570a6e 0x1d1412a809705a2 0x17441df89590e62 0x38454285d90062) (w 0x124421c85a6812b 0xc4395874b01b6 0x2540708a850bae 0xe6c0f08658812f)))) (q (q (q (w 0x17445428095012e 0x8fc44c8076812f 0x19643ec864f0b8a 0x161429b865b07ce) (w 0x1cc43a284390922 0x38404a809712b2 0x176401885d1150a 0xe62018c5d50eca)) (q (w 0x1e9a04ac01f004e 0x2e2c054409789ae 0x36613c83fd01ba 0x374054887315b1) (w 0x59441040e187fa 0xd1e3e3812284ab 0x79c1c3c3170579 0x11cc1b043998bde))) (q (q (w 0x11c03081290052 0xe64431807686c3 0xd860b283608737 0x29e452682db068d) (w 0x10221dfc1e5032a 0xfbc0238061136e 0x10a62f785cf0736 0x952226c1150241)) (q (w 0xcec31e425581f2 0x3ec3e5452b9616 0x113400740fb8286 0xc6403b80470112) (w 0xadc08281e703ca 0x50e2f782550572 0x15a41b1802711b1 0x19a434941e5907a))))) (q (q (q (q (w 0x36c13a8142889b 0x5342554143887e 0x162e1a884088aff 0x6e22c6c27516d5) (w 0x13542148027107a 0x11642368473075e 0x9d41cd80610252 0x51c46244298c0e)) (q (w 0x13144d04147869e 0x51c4ca85a78986 0x16ae0d0834f09d6 0x25a214c429001d) (w 0x173c0dc84210a5e 0x163421484d7077e 0x36c2f782750c0e 0x25e0a18101087e))) (q (q (w 0xebc23980650251 0x18bc23981e48287 0xba43a943bf8ad2 0x20fc3ab44218e86) (w 0x10a450e87668853 0x2b2204bc09709af 0x17bc18a458d8bde 0x17ec1a686e8862b)) (q (w 0x118c49986250bf2 0xc5448787c31466 0x1e9429685ab0f7a 0x10fc04b877b0eaa) (w 0x11942a2852a812f 0xdfc4fe431588ba 0x20ec535864314da 0xf54197814d0656)))) (q (q (q (w 0x11f457284a90956 0x269412383348c13 0x17f437646598cf2 0x29fc41d89af139e) (w 0x1a4e1f8814d0656 0xbec2dc82650199 0x17f4522883b0a96 0x12ac1da845b0e06)) (q (w 0x1b9c371869f0d26 0x27d420c836d0dc2 0x1c5e3af847d07e2 0x17fc1b683b314a5) (w 0x29ac46984a90bfa 0x1c5a39ac47d1076 0xa5c27d83790876 0x1cde04b876901ca))) (q (q (w 0x1d7c3a6c47d14e5 0x5340aa879d9332 0x1e723d3ca1b06f2 0xcdc199824905f6) (w 0x10ec1bc84fb0f4e 0x284143479d9436 0x29723d3ca7f019a 0x20c43d347b185f6)) (q (w 0x11f43a689f506da 0xa5c072879d0e96 0x1ec421d837909f6 0x1cde04b87370ed2) (w 0x2bc1dd8b5f0509 0xbec53785b88f3b 0x17f4522883b0a96 0xed422d87028f7b)))))) (q (q (q (q (q (w 0x286c4cc47cb8956 0x1f2c0a681550d26 0x1b9c371869f0f7a 0x1d344fa836d0dc2) (w 0x1d0c3b8847d07e2 0xde421d87370ef6 0x13ec14b80e5012e 0x1a4e05b8670812f)) (q (w 0x25e3ad80970ec1 0x17bc13a80fb16d1 0x25e04b82c903c2 0x15cc15a85cb0a2d) (w 0x17bc41d863d05e2 0x2da207dc47d03c2 0x17bc07d85af128a 0x145e3c7847d03c2))) (q (q (w 0x27d204bcb4b012d 0x11f44fa47378176 0x20560d68a3c8fdf 0x13c4418c5930aad) (w 0x6e441ac5670c56 0x11cc21a83af0b92 0x4a4439811705b6 0x181c01180270242)) (q (w 0xb7c11c81ea90a3 0x21440db486f857a 0x13cc418862a90a3 0x10d41d785c90ace) (w 0x21cc08b82db06be 0xd8403081210052 0x3c303837500ee 0x218c437831710a2)))) (q (q (q (w 0xdd407085f10c0e 0xd86236812286bf 0x10ec081810106bd 0xd8c41a4103812e) (w 0x181c00584730f8e 0xd8e03183ae86bf 0xfec1af81291356 0x6e40c681890b9e)) (q (w 0xd8c094418d8c0e 0x29341a387c7022e 0xaac18b8077031a 0x63630388630be2) (w 0xaae15e818f05bd 0x10ec2f88607031a 0x40e13a81030202 0x4a41af88670ead))) (q (q (w 0x414015808903fa 0x10ec303886300ee 0x64415b823f0382 0x1fd42f882550572) (w 0x8fc0f5899f0876 0x40c15c8097056e 0x40e13a87410be2 0x6dc1ae8569162d)) (q (w 0x14ec27941b78372 0x1f4536423f8ad2 0xd540fe81fb145e 0x1d8c4338b5509d6) (w 0x15e428081b7047e 0x190432184190b5a 0x1d9423e852313ea 0x1d5c1f785c90ebe))))) (q (q (q (q (w 0xcc44a581fa836f 0x2064094824508b2 0x190c280807700c2 0x11f453583f10a46) (w 0xd1e3af8765001e 0xc5c0db82ad0eae 0x6de303886305e2 0x86c156c56d075d)) (q (w 0xd1e3ab8607068e 0x29fc0aa869b1349 0x11f447189f50956 0x11643af835f85f6) (w 0xb7c10f867d0c5e 0x50c00743638c0e 0x50c10d83628287 0xb7c170811714b2))) (q (q (w 0xb7c08b83470c0e 0x3940db82e114b2 0x181c431843f052e 0x6de0818101012e) (w 0xed425682491345 0x8e416f4347866a 0xd1a1b1c3170566 0x4142fe85ff0292)) (q (w 0xbc43af847d1076 0xd8c0f5865f0566 0x10fc1bc8097036e 0x1d0430388630206) (w 0x273c34e8a7e836f 0x1dda33eca6d0926 0x19f450d85790e2e 0x27d41a3814d02aa)))) (q (q (q (w 0xfc42fe85ff0c86 0x20c63af883b08fa 0xb7c08b821d0559 0x1d02156c60705c2) (w 0x6dc15682f11062 0xde404b829701ca 0x19f2081c103087e 0xcea0dbc14d02aa)) (q (w 0xed41a3824706d2 0x15e40db8831866a 0x20ec32185fd0bfe 0x40a0dbc3f108fa) (w 0xaac437410384ea 0x40e0818768906b 0x112a428c2ad10dd 0x40c3b0407b80f6))) (q (q (w 0x2ec3f7875e8207 0x1da4081886f81b6 0x13fc2dc41038ec2 0x40c3ad4893948a) (w 0xa1244cc4d70207 0x17ec49980af113a 0x118c48e85b10bf2 0x243c3e187a51466)) (q (w 0x1e9621d81031132 0x189244ccb350ecd 0x17e42fd88d30f3a 0x28cc231891d0b62) (w 0x226448787c30f5e 0x1ebe34c87a68f3b 0x1e943ce47c38e06 0x1a6c3d3479d8206)))))))) (q (q (q (q (q (q (q (w 0x108450e87528f4b 0x1d56081879d0eaa 0x1e7648c832b0955 0x22763bc84291439) (w 0x22be595846306bd 0x40c3aa889d0ef5 0xccc124844a8eab 0x1d543b0477b8662)) (q (w 0x26e404186a08eab 0x2c2c25588b18952 0x1e5c5c48a1c916b 0x1db43cc8791121f) (w 0x2142081c1030eaa 0x1e723aac60704ea 0x40a3c8ca1d08c6 0x13400741039696))) (q (q (w 0x95407081dd020a 0x36c2f882c90572 0x10fc1ba827501c3 0x141212ac103012e) (w 0x10d2428c5ad0c6a 0x11d61f785af08ea 0xaca490c6071411 0x213c03b48439086)) (q (w 0xb240b2815b126f 0x95402c81050206 0x4124a0c1030592 0x21419a494582ca) (w 0x854011800e9293 0x15044478819108e 0xb2459b821580b2 0x211e3f787aa9033)))) (q (q (q (w 0x45c10c821b0285 0x1dc0a1c2e105be 0xac42dd85c1042a 0x34c06b80f91032) (w 0x40c16482551282 0x10d42e680e0842b 0x4140ad884081c3 0x40c02c82c9109e)) (q (w 0x1dc459a87ac8563 0x11f439b82b09033 0x85412a843b1032 0x9560298944842b) (w 0xb2412a882b1085 0x20ae2ba8a448563 0xac4420c31900ed 0xac61648255109e))) (q (q (w 0x16cc3208b9b0a0d 0x1e3a421c4190b5e 0x250405d80db13ea 0xdd40704941842a) (w 0x1e3c2f880db0876 0x8544a0847708fa 0x2cfa04bc103012e 0x2d2c04b40e18592)) (q (w 0x40e3e68294812f 0x1e4204bc0970ec1 0x36c158421588fa 0x25e04b87688563) (w 0x41c15e8ac700b9 0x1d4038815b0232 0x2334488842d0b9a 0x17606d85f106ea))))) (q (q (q (q (w 0x27223c8c53b0ec5 0x1c54394866b0bfe 0x15d41aa85610e32 0x2cd444085031052) (w 0x13745c989418982 0xd9c28c80110f22 0xe1a3c8c5f11222 0xe1e42c800f03c6)) (q (w 0x56c0b280770f22 0x17c406c80db020e 0x1e4604b84fb00ba 0x46415e899f05cd) (w 0x10b42e6807510e6 0xb9e46688cf1222 0x17c406d87910726 0xe4e04b84fb00ba))) (q (q (w 0x36c2f8836705cd 0xf0c57742e789f6 0x17241fd81b909e2 0xf4c2568477085e) (w 0xe1c2f88027073e 0x56c0b280770be2 0x36c16181070292 0x13ec02e85f101b2)) (q (w 0x17c41c3865e8373 0xaf21c3c04f01b6 0x216400781870632 0x36c0dc804f070e) (w 0x13ec02e85f101b2 0x2b0c09c41b9812e 0xe7c01483c30236 0x1d8a014c35d09f2)))) (q (q (q (w 0x25021aec5231282 0x2e4c1ae874f0a36 0xa613a80290022 0xea41b289b1073d) (w 0x134c2178477093e 0x78c15e8ac10b92 0x1dc014800f10b2 0x41c0a4815b02ca)) (q (w 0x1742f880d901b6 0xa60dc809709f6 0x21cc24f84490245 0xaf456085c90722) (w 0x197c42c800f03c6 0x6e42f880d901b6 0x174014804f01fe 0x1d9a014c09709f6))) (q (q (w 0xc6415e81eb055a 0x36c59a807504ea 0xb9c01484fb0be2 0x276a014c0970726) (w 0xb0c3ab407588f6 0x6e61e984ae81ff 0xa63af802901fd 0x92419487a51349)) (q (w 0x252425640ff85f6 0x1b7453f89d283c7 0x17f44ce86ed0d3e 0x6840cf85010c7a) (w 0xda423e820103fe 0xab622d84610a46 0x2a8c33e882b100d 0x3fc230845b055a)))))) (q (q (q (q (q (w 0x6dc17d82f906be 0x1d3423e89f507e2 0xa5c072874101ff 0xa601482c30eae) (w 0xc5c03b865f12a9 0x9d441a42ad8632 0xa6014875a85cf 0x2e4c18cc4591411)) (q (w 0x16c42d782890816 0x174156875486bb 0x214256405d8be2 0xd7e23e841a855b) (w 0x42c084808f1041 0x1d7a1b2c5f101b6 0xd9414b80e501fe 0xd8c32f438784ea))) (q (q (w 0xda405d87490216 0x218c23e874d13ea 0xd9430383870e96 0x23c03b438784ea) (w 0x9d4085810906c6 0x25c014838686c7 0x13e0278858870f 0xd8e084815b06c5)) (q (w 0x1dc423e88710176 0xa3c13a83650c0e 0xa404b838704ea 0x206407f8752870f) (w 0x1de21c8c27f166a 0x3945a58771115e 0xe4413a8365052e 0xa5c072827506ca)))) (q (q (q (w 0xe1e0148097070e 0x23c41085bb06c5 0x27d405d810b0212 0x11f413a83650f1e) (w 0xa413a83650f1e 0xdd2014c387012e 0x10c41b2810b009e 0x1d82027c5f101b6)) (q (w 0x63453c40298052 0x5940838047001e 0x24441cc837100ee 0x17c406d80d900ba) (w 0x11e13a860710c6 0x1fa4275405d8ebe 0x1741b2875e811f 0x17613a80971132))) (q (q (w 0x1dc41b280471139 0x17613a809700ba 0x2db206cc11905c1 0x14b430485ab08b2) (w 0x124a08cc4110e2e 0x286c3d3869d150e 0x39443881190f62 0x1d5c303847d052e)) (q (w 0xc5449541198052 0x6362fb8b45159a 0x46444c82150ef1 0x11c1b2405d80ba) (w 0x2d2c02e404784ea 0x4663de87ca80bb 0x1d4a18ac097008d 0x1743a18315166a))))) (q (q (q (q (w 0xfc446b88d2862b 0x19b43d887ae86c7 0x2884275819d0506 0x149c40b80af016e) (w 0x116c504874f069e 0x21c41b1845908c2 0x52408c428388fa 0x1b8437381070d3e)) (q (w 0xa0c3a4836d0cbe 0x21c405d88630732 0xa5c072874d07e2 0x11f40148751012e) (w 0x1d2c303874304ea 0x632141c05d062a 0x11f414187530842 0xa43a183150e96))) (q (q (w 0xffa02ecb4b00ba 0x11641b1418d88aa 0x154044878d0252 0x5944fa80bb020e) (w 0x11f44fa80bb0736 0x1e5404b80470f1e 0x181c13a805d0052 0xa602e876d121e)) (q (w 0x106a023caa303fd 0x118c45a40558262 0x2d2c014405d8bee 0xc5c03b40298ec2) (w 0xa0e5ae88428113 0xa0a18ac6071129 0x13a141c52106d2 0x25c02743658592)))) (q (q (q (w 0x14c2d4404f8592 0x2ba4303886300ee 0xa404b82c904ea 0x17044318936870f) (w 0x25c08681650b76 0x50a086c0290592 0x213c18b80d301ee 0x1704164886300ee)) (q (w 0x1d7a0a1c0530b76 0x50c08641658be2 0x59423e89f50176 0x83a086c3870052) (w 0x7842f782c901b6 0x106c2d780fa8287 0x50c28b40fb88fa 0x13e027802882cb))) (q (q (w 0x42a107cb350f45 0x42e01482c9012e 0x211c141820f0edd 0x42a107c81908fa) (w 0x13c40c847d0e6e 0x56c084410b821a 0x83c05d884f00ee 0x25c085805300b2)) (q (w 0x43402780290592 0xae415787fe809f 0x7842f782c90b1a 0x42c05d80fa8217) (w 0x13c0a182c91032 0x13e0868029012e 0xd943c7847d00b9 0x1e5c014809701ca))))))) (q (q (q (q (q (q (w 0xb24086804f02ca 0xa407087610052 0xbdc3ac40298ed2 0x1761fe83dc809f) (w 0x6d40d68097801e 0x2b8405440e18526 0x6d40d6800f07fa 0x20a207dc26f0526)) (q (w 0x1e14085c34f14ee 0x124c12489e2821b 0x1a6434e8a4b0287 0x21942bc8481019e) (w 0x1fb45a687c904d2 0x1494086815b8396 0x4320b2c02901ca 0x9bc014816505ee))) (q (q (w 0x118c4088752821b 0x10240cb855908b2 0x130423a84eb0a3a 0x1d3c17b8521069e) (w 0xa407d810d0e8a 0x1e1207dc37906ea 0x436292815b08a2 0x1d3a0b2c45115ed)) (q (w 0x3840b2810d08a2 0x3ec2e08293032e 0xa4a07dc02901ca 0x42c3c9410d902a) (w 0x3ec137805d021a 0x42e0d6800e81f7 0x3f41bc80fb087d 0x56a07dc02905a6)))) (q (q (q (w 0x1dfc3a482f70fea 0x148c17b815a82cb 0x10ec3c0874b041f 0x1e3a0b2c0e502ca) (w 0x3ec0b2878d0876 0x15644b540fb8052 0xa4c2e281970c5e 0x48c3df8873086a)) (q (w 0x11d4204845908c6 0x18bc3df42af869e 0x51c2ac845908c6 0x16ec149819712d6) (w 0x9bc07087b9055e 0xbdc1ba87a10fea 0x1e543d587870876 0xb4c07e810101f6))) (q (q (w 0x6dc20d40fb8052 0x29ac43285af0fda 0x190a080c47d1076 0xa8c3a681b78a02) (w 0x1d14157ca470b62 0xae623e804f0202 0x11f43a282f7055d 0x3ec07282b8855f)) (q (w 0x171405442b98052 0x14121b2c11514b2 0x13041c3c5b90c6e 0x9bc1b2810d0f26) (w 0x2b9c43882f10536 0x1d1c0e5852307e2 0xb4c07e82b90efa 0xae607d847d0052))))) (q (q (q (q (w 0xa8c1c8c1c70675 0x17f42ff84610c86 0x291c39a83938b62 0x1d443ca878705ee) (w 0x11f421f83790572 0x3ee01480fb0822 0x19042d68a7709d5 0x28ac12486888573)) (q (w 0x129c31f8703066a 0x51c2d684c308c2 0x120423d834f09d6 0x14b415c8a770737) (w 0x1dfc0708785069e 0x38607e87810876 0x6b43af80fd012d 0x2cba04bc293036a))) (q (q (w 0xa8c152814d02aa 0x1d7207ec8650956 0x291a15cc763069e 0xae41cd84eb0b5a) (w 0xe6e49487630eba 0xfd4152809d0815 0xe6a1cfc66d1496 0x1d9a1d4c293032e)) (q (w 0x10ec1d443c39232 0x4c50b40e181c2 0x71c33c86830086 0x7ec100814d02aa) (w 0x13aa1d4c529066a 0x3843af43dd86ae 0x190c2fe898a81c3 0x25c0704421948e)))) (q (q (q (w 0xb4c137802905a6 0x386014804f0052 0x1cd437084610e05 0x20ec1b685fd0bfe) (w 0xde427d84318e9a 0x3f607e840a8893 0x104421f844901f5 0x1a7c08c444981c2)) (q (w 0x266437086e702aa 0x466438874d06da 0xbdc17d82f907e2 0x11f421f83790892) (w 0x13ec07280e10822 0x25c16940e181f6 0x1ab40ea40978052 0x2ccc376863f045a))) (q (q (w 0x116c2d684c3098a 0x13bc0a384eb077a 0x1a5405c4449869e 0x1024376801907ea) (w 0x149c53b844888ab 0x25c27d82f70e9e 0xa4169874501f6 0x3843a5843b0e92)) (q (w 0x25e01482d304de 0x10442188379087d 0x3843a282f7012e 0x25e07d84fb0052) (w 0x1d6a070c0810559 0x50c3364097812e 0x15e406786990d3a 0x1f2413382690266)))))) (q (q (q (q (q (w 0x72c3f68ae7169a 0x2ccc20b40fb85ee 0x72c2918ae7169a 0x14340c382408287) (w 0x45c1b042418a26 0x25e04b8760855b 0xe7c34d8001019d 0x2b9451786890cf2)) (q (w 0x56e0ad87648003 0x1d6421f841101ca 0x1eaa1b0c7f50052 0x404218416582ca) (w 0x105e1d98408873f 0xde421d839f02c9 0x59601480e506c2 0x15b42b985f50c7d))) (q (q (w 0x70429781e50a1e 0x15b21b0c4cf112e 0x11d60b281e50c0e 0x2e224fcb930735) (w 0x68c1fa86750d2e 0x51c46284090336 0x127c3ab44d3869e 0xa43ac8475093f)) (q (w 0x143613e805c88eb 0x11d444e842903e1 0x13aa23ac0290eb2 0xd3c47981470b4e) (w 0x10c43af41478342 0xdb2289c37909f6 0x10ec289451796c6 0x16360aa84208a4b)))) (q (q (q (w 0x1d6c0b2852508e9 0x17606a805c82cb 0x59604b8b1502c9 0x1e1c19481c503f5) (w 0x1ca459881e5050a 0x290c05780b715e6 0x2b942a189a50d12 0x282422c87c708e6)) (q (w 0x1dfc29685ab0f0a 0x1e2430382f905f6 0x46223ac2f7166a 0x1e0423e83f101fe) (w 0x39423a83790876 0xa417b82f905f6 0xa40b282f71632 0x9f402e4097812e))) (q (q (w 0x1d0404b875a80bb 0x3fe4148448812f 0x292204bc0970ec1 0x1d143a5875308fa) (w 0x17f42ff83468233 0x2d3a0b2c2f7148e 0xf541c84347829a 0x12a42fe85ff0546)) (q (w 0x190457388650c86 0x106441886428723 0x291c2d785fd0bfe 0x1d62224c47d05ee) (w 0x17408644758052 0x90411f452584de 0xdc42f68531099e 0x14b40f2815a8a63))))) (q (q (q (w 0xd820adc41105ee 0xbdc3b787a10bda 0x56c23989208b4f 0x56e208820f0b4e) (w 0xa40ad85310ec9 0x56e0728411041e 0x59224fc2f7093d 0x92419786730902)) (q (w 0x23cc1d480af016e 0x1e7c0f888970342 0x127a0b2c2f70ede 0x3620adc47502b6) (w 0x1a3441788730b9a 0x11dc2b9898681b3 0x7042d888650c7e 0xea62f682a1054a))) (q (w 0x219432188890545 0x1a3441784770b92 0x17b41b883a90176 0x394107815b0eca) (w 0x11d420882f7012e 0xadc4d70e82 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1315876011559538508985770817362423781653676055),(3,222653386473476),(4,1794195),(16,125358017388681),(18,121504424001589),(20,9371954901326381654134),(22,12645524643845),(23,68725651243059),(24,974901),(35,31435650401695414199042065),(36,62870636635070970534658181),(39,100064081485887),(40,70126147164348933305843845),(42,4353854987594686259231),(46,14429659283),(55,222654191878160),(58,69825498669088),(61,3541982045879048273929),(68,105015642669200),(71,31435797858561011438919716),(72,8560118005452542083217),(74,8560226109437932511365),(75,628941247809623310370184618102),(81,30238314799123),(82,117658147291287),(88,14647277780216490262553),(94,136187308481103552499790544900),(97,26295833830209098598187012),(108,628949106344103781104203931798),(112,53332622581777),(125,314468205850213194672860635160),(126,172883050476401059038436724276665512173572),(127,172883050618395258935373659203903437471780),(128,2576158204646452408862083878559768),(129,101167217844370),(133,1031423831544316036),(134,125906229543058),(140,623986464046552558603178876968),(142,2498849),(156,1125997774183284880),(157,1148557006153908407),(161,38387748668284466287271977),(162,1148557006153900185),(163,31435797989172547592560681),(173,345764107536748944691285312710233809494081),(174,8302034753246343725209),(175,15100919969),(176,106114550341785),(178,310370752982938702669590071331380523245592),(198,117661905412242),(219,4685936917165657014311),(220,114905475416096),(222,574473093789347045242559332484),(223,137451906982042),(236,5963285945831363328468749115473928),(241,3579091724402914754577),(242,1139537714687344840),(244,819750800968704165),(248,35665710034617308832768041),(263,314467903397397362131052339224),(265,9408668240540568248489),(266,4686036009553343733825),(282,12819243169),(283,77380624464303882124443856),(287,1139536614974365860),(288,609136625549358428175966994597),(298,828755250437603473),(309,14905212434527920865298),(312,15369437365),(321,455617247499271786557034127433),(326,824258249557876900),(336,34088551759894),(340,1026904284635504661),(341,75566940379783134979580054),(342,16980336800),(343,3691814534105552573220731363008552),(344,118209782292633),(345,855785096552431766),(348,15302459461),(349,139100973080730),(366,12752076954),(369,9408879927316784357544),(371,75566940559930968700682390),(374,11658900736126159831076),(387,12953575568),(388,50581091942425),(394,17181941989),(396,139105000005725),(400,75566940541931965434445970),(401,77078097622773474673238160),(413,4095654622005155168302),(419,1842025578270933025),(425,3837377684774920298501),(430,9335178493571107299348),(431,4686004472810408919062),(432,42041825411457979323795465340673515573),(433,4353868502242530353225),(434,104465551245459),(451,2576158204948905274243567503949862),(456,2576158202832953021498094042669097),(457,21103989461651469096651740310084706345),(459,67405547480326508163293320),(460,1040432131183337622),(461,37887054676263269580969630417262288932),(463,2576158202832694677004671514910744),(467,222658218901580),(468,4685771473527575439172106614923286),(470,563003284097769497),(474,53332622811168),(479,1139548160182231240),(480,8560284664479895593158),(481,1134976933005344830),(483,8560320698774136848516),(485,140754468946125),(486,95668451672208),(494,468429893160697861),(499,1148555359436939479),(502,9445881518900173824215),(523,50583038468173),(528,2576118587843931478344164735959056),(530,38084705520614416947855376),(532,138550545227837),(534,999917878962077846),(536,38387748663786365895901246),(537,29139205824534),(548,314472436869225420590084857888),(549,3541982045879048273936),(550,152284642295812),(551,17114341536),(552,56631627423780),(554,2150163226157940727610714804650005),(555,122060556427474),(570,9371954901324368101430),(572,531478088451285062),(575,436896996973273119),(585,220455168622608),(602,1148553157259223190),(614,14905446649199623692322),(617,31435797966654549254283288),(635,9335110973118714773668),(646,14429634707),(648,1071984270166769830),(649,69823362194501734536847422),(650,8781690628810659405990),(651,3763460089244863840260),(654,59380540940361),(658,125908511269017),(661,314473646569893875051563532364),(671,172883050740102098074403659647592524513352),(690,16980484314),(694,16980590797),(699,4686022498755132506159),(703,436900847075991583),(709,50583038402565),(710,21103563479053891729211879816413061150),(711,423386197889835033),(772,2576123540511779221356104093507625),(788,140754468774108),(801,69826371108926),(802,4563820564),(807,1153061708313116862),(808,106114751733918),(812,119688341907599528437202960),(820,213857293451268),(821,213862125879372),(822,216056316706820),(823,563000534983155737),(824,218255339962372),(825,16624242828372074685399044),(826,220454363217924),(827,220459195646028),(828,217706389553168),(829,38387305910397901178519568),(834,3285261),(835,213858098855952),(836,215507366297616),(837,14499384064906310729746),(838,8523395679932774949014),(839,14757638481938244452370),(840,224853215133712),(841,1787958191406096402),(845,3252503),(848,2361390425161636970512),(853,162180246945796),(854,3252519),(855,3285287),(858,3350827),(861,9224435015574619545770),(862,3350833),(863,14499618279578013556770),(864,14647192232167689969698),(865,3187039),(867,3219773),(871,3350845),(874,4648863263041232551952),(875,51682885427225),(877,3219781),(878,3252549),(881,3252551),(882,3285319),(884,490950640211279948),(885,68726725287956),(886,217710416576588),(887,455615133428830169469295992983),(888,3219821),(889,32989040255001),(894,7971294012382574010228826316152848),(896,37480611550193828399562772),(897,216061149134924),(901,77077581325616841105940633),(902,972878684849709079),(903,2535571103424877829778603610619908),(904,16624611794784794387357705),(905,15771918490),(911,140200686010522),(914,17114259626),(915,12282314911),(916,218256615301124),(934,572022030372364358),(957,237704134875028256913866604568),(965,8707908163809546305556),(974,314474553264218049228617293885),(987,1148553157191975062),(992,1153052362330144913),(993,2150158270165952858578208893894679),(994,423386197889835030),(995,16980459741),(996,4058752127206357917737),(998,99517145063570),(999,220701673193193488),(1000,220701673193218078),(1001,17114325136),(1002,9445602257235738886297),(1003,224852409729028),(1004,9445804950009054306449),(1005,97311141642300),(1006,14698422455),(1007,3911115109376611991556),(1008,32040260867452464355491844),(1009,32989040254996),(1010,9445746397716004733073),(1011,436884902144081945),(1013,8560118005452541993105),(1014,463904850171019305),(1015,69825498636310),(1016,2109623164542644871220977918410760),(1017,9445602264932320272537),(1018,126457260343401),(1019,1031425481885761705),(1020,106115020128409),(1021,1148553160078016695),(1022,35667370430758769427669033),(1024,125906229543081),(1025,12349513875),(1026,1153061707440644286),(1027,3911115109377417396240),(1028,833265447134036008),(1029,8560302678878136615048),(1030,833258850064269364),(1031,70123933284833114327154740),(1033,11879653440),(1034,125906229436562),(1035,5839028244),(1036,76170222652902944119898177),(1037,9408708773487305965718),(1038,1153061708849987774),(1039,869295345141883030),(1041,4564086919426348967861356447588488),(1042,30240126828564),(1043,140204713132252),(1044,56631627382820),(1046,68725986787348),(1049,140204712976574),(1051,1139536614974103716),(1052,1062977070912282820),(1053,572024229395619902),(1054,139103724937412),(1055,138542827675701),(1056,105015642800272),(1058,1107991623554752662),(1060,140200686117008),(1061,140754468798693),(1062,17181941981),(1063,828762948495548566),(1064,38387933203288546393972774),(1065,9445881521098324631742),(1066,68725986852884),(1067,999903581619609750),(1069,9408979025751650787518),(1070,3984965149811403948052),(1071,1062977070777532579),(1072,94019184214160),(1073,137451235852447),(1074,69825297104947),(1075,125347882672165),(1076,869299194036560032),(1077,37387422310420),(1078,37387422310425),(1079,824242854582804577),(1080,64877494984726),(1082,499958389490360388),(1083,35738288791561),(1084,17181941985),(1085,69827377856572),(1086,17114316947),(1087,16322454072808188686819349),(1088,59380540940324),(1089,69823915659915026832359586),(1090,12953460894),(1091,8191327264458147430550),(1093,8707921674610912297129),(1094,129208187396292),(1095,11879653534),(1096,824254399589310608),(1097,2576168112700459921436119235354674),(1099,531458844581601318),(1100,1134976931595821109),(1101,869299193969508505),(1102,9297969730908039159860),(1103,9445602264932320223377),(1104,74356870862036485904154771),(1105,32988905898009),(1106,29620711947609596695445539),(1107,3800484172986323378212),(1108,1040457422434017446),(1109,1062975419295539364),(1110,4058752127208035762198),(1112,21103969179240354177017310490860462104),(1113,328785314464317460),(1115,1153060606586658969),(1116,29140413874201),(1117,45084540575769),(1118,8707903660214080315556),(1119,968378385771602073),(1120,328785314934104084),(1121,13221199892),(1123,55531176271892),(1124,468429891147431956),(1125,436884899660742676),(1127,9261238420732495978649),(1128,8389353532),(1129,6174728260),(1130,69827377856604),(1131,292183169190877664491053064261),(1132,129757876101284),(1133,1031448573240443021),(1134,1031430429688086697),(1135,9408902454662783312048),(1136,125909249663177),(1137,6174728212),(1138,74357461157846844609806505),(1139,7969961814929762885768),(1140,140203504967863),(1141,4353895527688249614374),(1142,391847256133091353),(1143,50581561843732),(1144,50581091942420),(1145,454893802491289620),(1146,16624427273292065200537604),(1147,8255143956),(1148,68725986967572),(1149,3800475185030400983044),(1150,3984965149811873849380),(1151,29139205824520),(1152,35667149065317487313469462),(1153,3837359656632313847816),(1154,531454996156563478),(1155,139104999022685),(1156,9076653868811560337447),(1157,1482916),(1158,224307486343244),(1159,9298023774103567597621),(1161,8191327264457341984921),(1162,101553347939368097936900112),(1163,70125113957525223174881433),(1164,572025880072405054),(1165,68726725247027),(1166,563000534983155732),(1167,14765260947),(1169,16040419490),(1170,9076770979996205498463),(1171,140203236565190),(1172,125357748199465),(1173,69827377725500),(1174,3837283095438648746001),(1175,138554237518045),(1176,64877025083414),(1177,68725651308604),(1178,9445881489759491457184),(1180,129208187396260),(1181,32989040255012),(1182,9445881510651823202480),(1183,106115691372688),(1185,12953460891),(1187,148568824678609120487421378564),(1190,468429892154064917),(1191,36876591420795475506798642),(1192,129757741613158),(1195,454896551404675113),(1197,121510733267122),(1198,463904850171043881),(1200,140750441865369),(1201,12953436321),(1202,57430765657770610398552216),(1203,32988906012697),(1204,563003283292323860),(1206,68727664902241),(1207,1787962040972025876),(1208,140203706269879),(1209,153384959328272),(1210,4353854987594686193689),(1211,192967377928208),(1212,8781695141208057897161),(1213,4353927054535982620710),(1215,2576175540340437329749044825129006),(1216,9408852908468805566609),(1218,292172589650920822259486687236),(1220,74357571982444069276713110),(1222,6174179347),(1223,139104127631578),(1224,436871705521192977),(1225,38387305919409498479771664),(1227,463926291654434857),(1228,3763460089245669244944),(1229,38387305919409498815537198),(1230,224307486400605),(1234,1783495275789672464),(1235,688333048816540436867087261714),(1236,40877614981350712323733611348555407368),(1237,139103993372892),(1238,1062976521022054601),(1239,6510305300),(1241,2576118579079145463128063090114576),(1242,860257356004376686),(1244,572024230804463647),(1245,247609770219082711967595626500),(1246,3062402729309374701572),(1247,688333048816540419273290604562),(1248,6376087572),(1249,427877700808679444),(1250,14462679751585358856222),(1253,12913153249393487626260),(1254,1328599825708761106),(1255,5503557652),(1256,59929558360084),(1258,184665178586120197),(1259,864790645533081752),(1260,12953510069),(1262,3837251552646923583513),(1263,4686022498752112500783),(1264,257511175503540295367609491477),(1265,468400752277372933),(1266,4575269964623404220436),(1267,292756517445337105),(1268,283744370790965268),(1269,106115154485412),(1270,486445941138989091),(1271,1765480877145907216),(1272,436884902009765913),(1273,16980484196),(1274,6308945942),(1275,9445746397716005101728),(1276,140754468700365),(1277,1062975421308764229),(1279,468400752277348360),(1281,807172572763133262769930436646),(1282,14610114065644726239257),(1283,4353710854812276744233),(1284,139105000005852),(1285,77380661308244735919988896),(1286,69219341839917902650122260),(1287,802215371996959989540373864468),(1288,292766963879583761),(1289,6174761028),(1291,468429889335361541),(1292,1071984270166646947),(1293,571992890830872617),(1294,69827377766460),(1296,3726688208735562776580),(1297,1153061708850094302),(1298,1153061708850118839),(1299,486447590608248900),(1300,4095654622005155168305),(1301,499956736397221924),(1302,549504032302317587),(1303,53332488216599),(1304,4563566611),(1305,68727664812092),(1307,572025878663061529),(1308,4501537039771236974642),(1309,101167217787012),(1310,1031423831544447122),(1311,125906430894245),(1312,68727664762940),(1314,572024230268117079),(1315,572024229194113079),(1317,216057726263300),(1319,8560302670631463493768),(1320,571992890495377430),(1321,179777265418316),(1322,1107991623554752678),(1323,15704875175),(1324,16778772627),(1325,454892702778163205),(1327,436884902143983641),(1328,30225949719762041823182852),(1329,35667370430758769427931209),(1330,71335183677961895713243301),(1331,896281203341713430),(1332,1807965587151371051028),(1334,4686026979260921790480),(1336,4686004471159463534630),(1337,64877494984774),(1338,9335115478367811109028),(1339,12148162597),(1342,68726725304412),(1344,38387305887873854989656080),(1345,6161744005855072501830),(1347,436884902009708561),(1348,571992890495377446),(1349,32039854998550446904426512),(1350,216056316764181),(1351,1769933346932178952),(1352,2535571101913720717392102952157188),(1353,531472589483565078),(1354,2029371556979827408900),(1355,68725987065888),(1356,563003286044024857),(1359,454903698565799961),(1360,4353895523839958990921),(1361,53332622319625),(1363,1148555359906701527),(1364,1108014716520554662),(1365,14647169687227289714692),(1366,8523251546600273944729),(1367,4353900032388126613551),(1368,38083487850835427406888969),(1370,140754468831325),(1371,486445941139210260),(1372,68726658211900),(1373,454892702174224403),(1374,68726725246996),(1375,106115020038291),(1376,8338788606713825362083),(1378,125905424130194),(1381,9445881518899301408958),(1382,572025880072536158),(1383,3578997148809330630676),(1384,70125113957525223174865041),(1385,4686022498754461417503),(1386,118479416344720865891827728),(1387,1148555360443310255),(1389,869299194036617390),(1390,70126146975193350909526149),(1391,572024229798092847),(1393,1062977070777917636),(1394,436899746289295377),(1395,4685936917165052977193),(1397,55530840727572),(1398,74356059205296692592320662),(1401,1787958191875989522),(1402,328785314934104086),(1404,25993897577256564964868112),(1405,139104127500492),(1406,743154968391180329),(1408,120959232254085),(1409,14698397874),(1410,1153061705292906656),(1411,201763470950416),(1412,436871705521209361),(1413,572024230804963375),(1414,140754468823260),(1415,14765260959),(1416,486445941139251220),(1417,59380406493204),(1418,1507509),(1422,140204242903215),(1423,6174220307),(1424,468429889335402501),(1425,50583038238745),(1426,38387195193896963911598121),(1427,3837359656632314044433),(1428,391847256133115929),(1434,572025878662881333),(1436,74355727132375419045855376),(1437,106115020243113),(1438,90716957892709),(1440,12282405033),(1441,4353679326865300561939),(1442,572025879401078837),(1443,1482789),(1444,292185285143130405016711774231),(1445,12282405017),(1446,463904850170945558),(1448,1148548761964495038),(1449,99517749092515),(1451,140204713132268),(1452,140754468831457),(1453,74355727132375418844422291),(1456,16980476124),(1458,855785096551391255),(1459,454908647240540185),(1463,16980344932),(1464,14647102133782165250066),(1465,15905816676),(1470,123709958086871),(1472,1472712265810952208),(1474,436884901539815446),(1475,1053963822531330226),(1476,138551350501429),(1479,3763523139639647027204),(1481,125355600289829),(1482,126458199982199),(1483,140204578652364),(1484,9408947490659057287334),(1487,121501538230297),(1488,140203772854416),(1489,562985691106394132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1526907,get4 s1526907 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1526907 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc24fc4610675 0x20ec30486430bfa 0x1fd43d587a108fa 0xd842dd83be89af) (w 0x257444b81c709ae 0xe420f8c2f703e2 0x1dbc23e86070632 0x7c617b81f10ee2)) (q (w 0x144c1cf820f0f55 0xc6617b80e506f2 0x11f423f858d0891 0x225c0a381c70f52) (w 0xe4a0a3c2f712ba 0x134c23e883b0202 0x5940a387710eea 0x39418c81f11252))) (q (q (w 0x40623a82f702b6 0x11f44fa870d0891 0xb4c04b81011032 0x4060ad84750052) (w 0xd8c321822d093d 0x291c2fe85ff112e 0x1d0c23e82af0862 0xa40ad81010e96)) (q (w 0x432080c47505ee 0x16dc2c5414784de 0x434482a51496 0x7cc3f8415b95ca) (w 0x129c25283350492 0x65c17b839a82cb 0x56a0f8c26f0526 0x56e0e381c302ca)))) (q (q (q (w 0x3640b2c0bb0751 0x83c303876506e2 0xb4e17b80e50822 0x5961b881650d19) (w 0x25c29282d303e1 0xf0a0f8c4750202 0x2bf424942d385ee 0x1a741b38b270526)) (q (w 0x2ec31f80cf085a 0xa8c15085b104d2 0x11dc17b841102b6 0x278c021415b8902) (w 0x71c33f804383fe 0xcec3358a2900d6 0xc662ae863f0ab6 0x1e8c3cf85f712da))) (q (q (w 0x83c17b892902b6 0xc620adc47b0822 0x1ee42fb896d0a52 0x56c1bc81650f7e) (w 0x9bc169847708f6 0x394208820f05ee 0x11d404b81f10a4a 0x68c1ee40978202)) (q (w 0xecc1a3890c8203 0x116425484ab0812 0x17fc1518a09045a 0x190c2fa85af0bfa) (w 0x56e17b864110ca 0x7c62fe86350a7d 0x1d7a04bc0970e81 0xb4e0ad820f88fa))))) (q (q (q (q (w 0x17f41cf849f06c5 0xc6632186410bfe 0x14a4080849f01f9 0xa8c0e383190f52) (w 0x16b42d785fd0bfe 0x190457388650c86 0x394169820f05ee 0xc6207ec09708ea)) (q (w 0x2b9c43287ad140e 0x3f410782f71232 0x3f604b847501ca 0x18b431785970a21) (w 0xdcc22c85730382 0xde41b186430546 0x1d4421885b10bea 0x11f41578119148e))) (q (q (w 0xa404b80fd0e96 0x1f3a04bc47505ee 0x25c3ad40fd810a 0x46651084ea812f) (w 0x23cc05780b7080e 0x72c4bd420f8342 0x2a240e88a6c855f 0x2632169c2610b72)) (q (w 0x266c2574319815e 0x1c8c1eb8690868f 0x14041b0c57b0676 0x106432184ad045a) (w 0x17f42ff82a308fe 0xbdc52385b10b5e 0x25c3b0436388fa 0x148c0a180fa812f)))) (q (q (q (w 0xb3c58a40fb85ee 0x3fe29380fe8287 0x74428e89070001 0x14dc55483ae8003) (w 0x43b285ed0ada 0xe4620881c10eb6 0x11f43a681b70861 0x6de21f875f06f2)) (q (w 0x7440f2c1e50ec9 0x2b94067869d0926 0x120422c84730632 0x2a24528815b1412) (w 0x56e3ae875b0c0e 0x108c29b85910a21 0x11b422b862f0c5a 0x41c8876507f6))) (q (q (w 0x1d8c15c80ff033a 0x181c52881ef02b6 0x2a240db84110382 0x10ec3ae875b05ee) (w 0x1d6c17b8a89036e 0x623a809701ca 0x240a0dbc53d14e9 0x73c1b7867910ee)) (q (w 0x1a6c33686e5039a 0x74606786990d3a 0x17f412586bd1339 0x5345178a47066a) (w 0x74403680690902 0x17f44ce414d85ee 0x1a45178ad503a3 0x19b434e80cf00da)))))) (q (q (q (q (q (w 0x28c21c8c7d70cea 0xb3c3fb4393815e 0x25c0a187568737 0x140415140018002) (w 0x10c43a6864310ca 0x40a1cfc2f708fa 0x40e406876d1006 0xe4c07f81a50299)) (q (w 0x1d8c15c875d0a4e 0xbdc5448a5102b6 0x222c05b88c281ff 0x11cc18c83af0722) (w 0x2824313845908da 0x1d943038315039e 0x2a240e08a511152 0x2dc52d414d8822))) (q (q (w 0x5540f881e282b7 0x31c4e782d30b72 0x56c1c880af07ea 0x1d9428d84c1039e) (w 0x5343b1860701b2 0x7bc07280ff06f2 0x2a241308001012e 0x11d452880bb05ee)) (q (w 0x21425740018822 0x108206cc155066a 0x190c0aa8369045a 0xd8c1cf847f0e9a) (w 0x1d7c07fc2f708fa 0x623a8a890002 0xe4406781cd12e5 0x55611180fc829b)))) (q (q (q (w 0xcd4257822701f9 0x736240857e81fb 0xbdc23e80ff14e1 0xcd40aa84ae81ff) (w 0x6000875682ab 0x1d6c0008143012d 0x78e167889c8003 0x6bc0d4805d001d)) (q (w 0x22740f18295113a 0x40e487810283c7 0x20620f1c89903c5 0x1d640f180ff0286) (w 0x404b80290206 0xa6095844a8003 0xa4204bc4d109ed 0x43b0410384e6))) (q (q (w 0xf433940018ed2 0x78e2a3861e8257 0x2e1459181cd1379 0x1cb4184819f0332) (w 0x6c0578a2083e3 0x68442e84ef09d2 0x40f842738a52 0x26942a2863e85a7)) (q (w 0x2c843eb8729121a 0x2aec4c8827304c6 0x116c1ae82890a52 0x2e4c3b180b508c2) (w 0x282400081ef0e5a 0x2192139c60708b2 0x1ca432c89a50902 0xa5c13982d286bb))))) (q (q (q (q (w 0x2c7c579830884e7 0x71c33c872d05a7 0x7c417b8a8901b2 0xd7414441f1839a) (w 0xcc50487850342 0x23fc05a86070072 0x2f21aec73102a6 0xaa40a988ff0066)) (q (w 0x14a410740bd8e76 0x2824230845b017a 0x181c0e181c708b2 0x7c422c835d1512) (w 0x20da05ec00104e6 0xebc18484d1032e 0x11cc236872d0e82 0x26f20f8c6071412))) (q (q (w 0xc245918015033a 0x1d8c0a988ff170a 0x73400081f10e5a 0x56c0a6420f817a) (w 0x5520a6c2610e76 0x7c40a64155839a 0x5540a9831901fe 0xbdc5448a5101b2)) (q (w 0x2f400081cd041e 0x536000872c81ff 0x11403489bf1545 0xd5c33686810d32) (w 0x98c1328b671176 0x17f438140698b6e 0x138434085b902ab 0x1165b388bb008a)))) (q (q (q (w 0x1142d78ad31379 0x54c5c288ff10ee 0x2d4144819d02b6 0x2a8c31c85b883e3) (w 0x26f445d804509c2 0xa240ce81f105f6 0x2e1447f806902b6 0x269a022c153016a)) (q (w 0xe0c1be84ad0e9a 0x19a434c86d906b2 0x99445d80170cda 0x1d8a0adc5b704c6) (w 0x116c230814d008a 0x11622c86071412 0x88c00a817911e9 0x2d419a8877104a))) (q (q (w 0x29440a6815311fe 0x3fc02282f71512 0x1a40ad4015817a 0x2e1419b82f703ea) (w 0x23fc3f389671146 0x543b0404582a6 0x1a607e863e802b 0xfc42dc40bd8b5e)) (q (w 0x3fe00a8b8881fb 0x23ba0adcb350e79 0x56c05a804508c2 0x18fc50889a4808b) (w 0x1bb43538545034e 0x7427287290cd2 0x119c14588bb168a 0x16dc131826508be))))))) (q (q (q (q (q (q (w 0x2d414385f70cde 0x3fc02287390f6a 0x103a00ac0150002 0xed41ac404586aa) (w 0x14068847d102e 0x2a8c07940059376 0x5600a875a81ff 0x24520adc22b0a09)) (q (w 0x7c634889930df6 0x6de2b481b1036d 0x27e2107cb410e61 0x1b2c177427388e6) (w 0x36412382a98926 0x734309833314be 0x543ab435d82a6 0x1b3c0e8864086c7))) (q (q (w 0xe3a1bec61305de 0xfc2968acf080e 0x1f9c1be84a50723 0xdf600a814d06ba) (w 0xf6c37b86c705dd 0xeba1cfc613095a 0x18143ae83a991c2 0xed650489ab0b86)) (q (w 0xe7c1dfc4810551 0x9241ae846106fa 0x543f38335048e 0xd760a681530c26) (w 0x1c0c34385fd0aed 0xdf61ed86f70dea 0x17fc17786cf1219 0xd743a0439f8bfa)))) (q (q (q (w 0xe7c4ef87ce86bb 0x184c19983350787 0xf5457281cd03de 0x54c1ae8015095e) (w 0x2f420443d7829a 0x73403a837d0766 0x7bc06c8153095e 0x2f60a6835d07ae)) (q (w 0x1ea21bec613073d 0xe242938367085a 0x3cc20380bb071e 0x89c3e7887701ea) (w 0x18fc23b8481094a 0x11841be86411076 0x11140a983350666 0x7bc00a800106f2))) (q (q (w 0xd7405e8459036e 0x16e21ebc14d06c6 0x19dc06882670996 0x1b24365869b0ce2) (w 0x156451084ec87bb 0x1672210c62f0ec6 0x82c3ae83af07be 0x180c149828f131e)) (q (w 0x101c21085c70c0a 0x21dc07a80b3015a 0x12042b982270f9e 0x7bc1be86410c7e) (w 0x11640db845b08c2 0xf5c0a98335048a 0x5340a980150666 0x2f61b1835d017a))))) (q (q (q (q (w 0x6de2d78417073d 0x6dc31f82270551 0x73406c83350666 0xf6a06cc153095e) (w 0x1bec3e781b7807e 0x16cc0c242a98d22 0xecc10b84090b6e 0x1f3c15481f30746)) (q (w 0x232c0798337151a 0x1b2c35980d105de 0x124c03786890d36 0xbe417d82f7134a) (w 0x12ac23e84af163e 0x1b1c34c435d82a6 0x3cc19b80d105de 0xbdc1ae807f010a))) (q (q (w 0x11f42578b1f05f6 0x184c00a81530956 0x16e21aec14d017a 0x201c546854b02fe) (w 0xaa431e852d03fa 0x116c23084a507b6 0x100c34886fb0d12 0xed408c876286c7)) (q (w 0x11f406880f303ee 0x101c1b184ad0722 0x116417b80b3015a 0x269434d845b08c2) (w 0xbbc19b869103a2 0xbec17c84930d96 0x541ae8613017a 0x16e21b1c14d02a6)))) (q (q (q (w 0x232406884010142 0x12b4002847d0986 0x230415481f70066 0xd8c07780f5100e) (w 0x1b7422d846105ee 0x1a440e889a50d36 0x124c36582ef066e 0x184c05e82fb05f2)) (q (w 0x5340a9801506ba 0x8042948b6e800b 0x53400282490072 0xcda002c35d08b2) (w 0x124c3e786cb05de 0x1d342ba836c8067 0x18f407980d1133a 0x746252807f07b2))) (q (q (w 0xaa61da86070841 0x17c0e880870076 0x116c05980ad080e 0x1b3c22c846106fa) (w 0x1a14364869b0dc6 0x5430982ef0d96 0x1034261835880bf 0x34405083f50b72)) (q (w 0xec551802d08fa 0x17c07780f5133a 0x1b2436786dd0d36 0xbdc19b82ef06fa) (w 0xd74002803308c2 0x54c05e82fb05f2 0xb600a8613029a 0xe241c7852106dd)))))) (q (q (q (q (q (w 0x34434e86e50552 0x3cc05980ad080e 0x38403e847d01ea 0x14019802d010a) (w 0xbec17b8613002a 0x11840a6815305f2 0x2f41ae845908b6 0x16dc0eb8184800b)) (q (w 0x295a016c4090a06 0x5c20740338aaa 0x143b0403b81ea 0x17e38088f6800b) (w 0x2c52043c2c1051d 0x73403440a185ae 0x364230839e80d3 0x6e42cf40bd8bee))) (q (q (w 0x536231896d0ab2 0x53405e83bf0c81 0x54c05e863f0ae6 0x297c1228249048e) (w 0x118c034414d8fce 0x5343a980698bee 0x14333872d02a6 0xf6a0a6c001002a)) (q (w 0x1a6c37d80d115ea 0xbec17b89a50d22 0x17c43d541b985f2 0x9bc02782bd0bde) (w 0x80405d81c10a46 0x6e401c8b0903f2 0x28dc58f84af076e 0xbc450e896d0652)))) (q (q (q (w 0x6e623185f702a6 0x18720e8c55d0c39 0x74440382a98ab6 0xd7623185f700ea) (w 0x3ca0dcc1b90ecd 0x156c03f86ed16e2 0x1d4257835d0aba 0x6e60dc874086bb)) (q (w 0xd8e01f852d0401 0x22740a681b90e59 0x5360008015000a 0x2b420183dd05dd) (w 0x1f407a80f30166 0x190419a84810786 0x118422d80bd1076 0x54c0f780d90666))) (q (q (w 0x7bc396815300d2 0xdfc0168a8c80d3 0x3cc4658383070a 0x1ab437a80d107b6) (w 0x269434386890d36 0x54c17c82fb05ee 0x146411b402d963e 0x6140eb84fb0a06)) (q (w 0xd641b584090b6e 0x1b6c54686af0dca 0x2cc06886990d3a 0x1fc57280f501e6) (w 0x150c2a38549005a 0xbe417d82f70dd2 0xf4c03a8b1f0ab2 0xb60a984af076e))))) (q (q (q (q (w 0x18ec016846306b9 0x25b43ce8215163e 0xbec17b81ef143a 0x118c2fb815305f2) (w 0x1a417b820f0ece 0x14333889d029a 0x2752002c001002a 0xc9c002402d8166)) (q (w 0x115420740058c66 0x165a3800480d3 0x1fe3c482c10ea5 0x18cc00a80050ead) (w 0x6b442f4005864e 0x36616b828e817b 0x275a002c0050ec1 0x53c344414d832e))) (q (q (w 0x75e3e687408373 0x1422107c5ef11c9 0xa0c29083690c76 0xda431d88ac842b) (w 0x2a8211bc2830a42 0x150440542ef87e2 0x5621b7c37706bb 0x14c087406b80d6)) (q (w 0xe0e0b4810e86fb 0x15044478ad100ed 0xe26203828a870b 0x286c199812f0ef5) (w 0xe7e00e87288723 0x7621d1c03f03fd 0x52c50241d993fe 0x5ec0bf81fc8767)))) (q (q (q (w 0x284450d86890d16 0xefe2b783ae876b 0x7420dcc14b0371 0xe4432041d188ce) (w 0x13a42038a688723 0x117c51484c3144e 0x17a1e1c1d10c3a 0x17e2fe85ff0b5e)) (q (w 0x201a1c1c0590705 0x10321ebc9c31382 0x99428281d3139a 0xa1c14585b504c6) (w 0x22fc3af41d387e2 0x89c3e843d98e5a 0x18fc1988333090a 0x25fa1eec5f71232))) (q (q (w 0x128c1ee8331044e 0xf762fb863f000a 0x101c38189c31389 0x74430e84e708be) (w 0x15143e1887087bf 0x2d9410a44018c76 0x6042dc4215846e 0x8de21e83828303)) (q (w 0xa1a06fc0df00ed 0x2dca1c1c0af04ca 0x17ac25a441789ba 0x108e2f587b68843) (w 0xe621f6c5e907d9 0xc444b439984ea 0x10c62f587fa885b 0x23aa222c601104d)))))))) (q (q (q (q (q (q (q (w 0x9d443144498bc2 0xbbe2f082ee8897 0x241222ac65d1609 0x9f41b244758062) (w 0xd962ee874c84fb 0x2142157c51f055d 0x9dc155449f8b4a 0xaae330887884ef)) (q (w 0x17a0b2c5df02c9 0x17ac191405f8bee 0xabe2f182ae8647 0xa52252c2751671) (w 0x374286429583ae 0x636053818c81bb 0x3cc01f80391331 0x64c26d44a79262))) (q (q (w 0xb0410744b58aaa 0x17bc0f082bc8987 0x134e2ae84e68997 0xa4226bc07b0401) (w 0x2bcc1424291836a 0xde01b812a89b7 0x140a095c2f91365 0x13b61b482ef0c76)) (q (w 0x2ec31d8a830565 0xbc41b4893105de 0x143606b885689ef 0x16445f820f06dd) (w 0xcda1b7c43d0592 0x135e17c82fb09ae 0x23b21fbc3f70835 0x2ac4b745139526)))) (q (q (q (w 0x52055c0b115e6 0x31428940158062 0x140e26385028163 0x16e2055c2e90155) (w 0x6c41464513876a 0x1544172428d84ea 0x149623e858e8a3f 0x1cb2298c4670dd1)) (q (w 0xbdc3ac853f9696 0x1e8455687488aa3 0x9d428d85290a4e 0x6840ce870e8aab) (w 0x676260845106a6 0x10e406d88cf05cd 0x6743cd85f1117e 0x6762aa84fb06ea))) (q (q (w 0x14aa047c1a1011d 0x674173c703138a 0x6762e985f70946 0x1f5c05b810103a5) (w 0x16e4131890d0802 0x174c1f883830982 0x16e414084ea83a7 0xd3c46380b71442)) (q (w 0x33420e428187e2 0x1c0c370869906da 0x6741f881d30502 0x74422f87570706) (w 0x17dc55c887b1256 0x155417c82fb05ee 0x1cb43b385d305e2 0x10a417b87590aa2))))) (q (q (q (q (w 0x1d62066c7630aa2 0x74e17b819d9696 0x135a140c27506dd 0x201c3a08b930492) (w 0x23a1a9c2f905f6 0xd4a1c4c1a10712 0x15742ad892b08be 0xdbc2fb84a30c3e)) (q (w 0x1d021a9c2f104ea 0xdbc3ab83530a52 0x1d643b382f104ea 0x1544066872d05ee) (w 0x3363b185510852 0x3341a9c5d30009 0x18c4581898e819b 0xaac1a9436f961a))) (q (q (w 0xf72066c0cd0aa3 0xf762fb85d30722 0x10a41ee455585d2 0xd4c251853f0ef2) (w 0xe24495453f819a 0xe263b3852905d2 0x26e4125811d02b1 0xcc419982270102)) (q (w 0x17dc174811d8c7e 0x14fc1c487670ba6 0x56606683530946 0x5643dd85550a7d) (w 0x154406683530946 0xb9c036833a82b3 0x92e22c845680db 0xcd207dc5d301f5)))) (q (q (q (w 0x28a419d86a500d6 0x1ae24184850cee 0x1b2173c45f1425 0xb9c2e9863f00d6) (w 0x74448c834f10ea 0x1b62e985f70c7e 0x11bc0358543075d 0x5940ae875f08d6)) (q (w 0x11dc251876502d2 0x18fc48c81d1087a 0x3ec036875d0bee 0x1d9c25185d30a52) (w 0xd4c39682ab0eb2 0x1d9c25183dc80d7 0xb9c30d806881f7 0x1a61a7851d08a2))) (q (q (w 0x20a40e08197101d 0x293c1b3834b0a0e 0x10f42a0805906ba 0x15d403487410eba) (w 0x174c0e882e90982 0xb3c11b40698bee 0x1d743a081658eae 0x128c31f806900da)) (q (w 0x3ec17485f70ba6 0x1d04174816480d3 0x3ec03485270eba 0x1ac39683530ece) (w 0xd4c15580cd02b2 0x15042ce40698ec6 0x174c08e406b87ca 0x15a43308b5880db)))))) (q (q (q (q (q (w 0x1e8c10a87be819b 0x22fc140820f0f5a 0x174c3c482750592 0x151c27b40fb85e2) (w 0xf643ae87650dd2 0x24ac22f846710f6 0xb2410784dd0ba6 0xbc4140827505e2)) (q (w 0xbdc07d80690eb2 0x1b207dc3530e5a 0x7bc1a984a30bee 0x572036c76701f6) (w 0x10040b4863d08ee 0xbdc39683530ba6 0xd6c57140fb85f6 0x18f423b842f1312))) (q (q (w 0x1ba42ac85430a8a 0x174c26e80db0be2 0x10f42fb875f0eb2 0x119c43d80fb05ee) (w 0x17dc495845908be 0x1cb41a980690a76 0x1cb40ce875681f7 0x57207dc0fb05ee)) (q (w 0x246419984770292 0x4762e9892b08b2 0x174c1a984a30721 0x3ec08e41598bee) (w 0x1d0207dc3530e5a 0x1aac0ec406d80da 0xcdc26b807b033e 0xe0c17c82fb05ee)))) (q (q (q (w 0x2694349896e80f7 0x13b4131807b0492 0x128c37485470b72 0xe0c03484dd06a6) (w 0x1d7429685d307e2 0xfac1cc807680f7 0x143448984b706ea 0x4760b480db0872)) (q (w 0x11dc31e85450dd1 0x17dc3af84dd023a 0x1ec3ac82f10ba6 0x116422f846710f6) (w 0x1cb403483531256 0xbdc03680fb0bee 0x1ec0e9875680f7 0x1d9c03681590e5a))) (q (q (w 0x1ee29d884a80db 0x1b4066c0cd06a5 0x2994279406d80d2 0x9bc1cd874081f7) (w 0xc9c07289d6823b 0x5fc0c0415983de 0x3cc3af83f10186 0x92419780dd005a)) (q (w 0x7f4515800f05ae 0x6d40d68a3f06c6 0x39431f8159032e 0x17dc0f785d3064e) (w 0xfc29680cd0ece 0xca40a6836282bb 0x5740f7832701ca 0x234033414d8eba))))) (q (q (q (q (w 0x524091812108de 0x3c1228115066a 0x5642b981b50b3a 0xf943b385f70c7e) (w 0x53429d80bd000a 0xeba0acc5d3019a 0x14ec49c84f906b6 0x170c30783a882bb)) (q (w 0x5740da800f14b2 0x2f40ac82f11606 0x5360a6853b04de 0x8ec10f81ad13ad) (w 0x45c3088b0305ca 0x5342b58563075e 0x9bc0f7832701ca 0x9bc4008740829b))) (q (q (w 0x3360668429029a 0x174c00282ab0851 0x30c30d89ec829b 0x103a061c52911c6) (w 0x149c1a78b110c36 0x57603e87ce82b3 0xcac07780c315f1 0x2c8417b82fb05f2)) (q (w 0x139a061c9e70a52 0xb9c51084eb1522 0x26940bf867082cb 0x7ec20280390b72) (w 0x59419480c30402 0x17dc0e885291642 0x1c9c04440c38ba6 0x2c541d782d700c6)))) (q (q (q (w 0x1c4c17282dd0c22 0xc9c48581bb0312 0x183c09c408984de 0x11ac237816d075e) (w 0x224090c1270242 0x534137800501ca 0x2262e980cd03de 0x9bc011c0230525)) (q (w 0x174c00280890242 0x1672044c14d04de 0xebc105820707c2 0xb84491860f1476) (w 0x4e60d4826f05ba 0x116415c88d30ebd 0xc94091806b01ba 0x1cc038816d04b2))) (q (q (w 0x16741058a3a80d7 0x11bc1f08123046a 0x18fc2b9806b00ce 0x75c004813905e2) (w 0x174c319890b0352 0x186c588406b8e82 0xae43ae840f0a4e 0xc9c03540dd8ec6)) (q (w 0x17dc0a680cd000a 0x1409085d30112 0x1ae2e9814d04de 0x1ac090c1af0525) (w 0x53413780890e82 0x226307851e80d7 0x2242b883cf024d 0x1ac2ac88d508b2))))))) (q (q (q (q (q (q (w 0x1d9c0a6826f019a 0x2b7c33d83de80d7 0x28643b284c10a36 0x1f942ab85970ab2) (w 0x246431f84770ae6 0x1cc16f832505e2 0x19c10e84d900f2 0x128c3198327001e)) (q (w 0x174c2fb81d1000a 0xebc011860f0a86 0x3343b1814d04de 0x37405681648047) (w 0xaf405288230572 0x16c16b85291642 0x2c540d481d7030e 0x39416f85bb0526))) (q (q (w 0x5341378005064e 0x17dc066876303a2 0x28202dc00f0ba6 0x19e0a6832701ca) (w 0xc5c03381a90525 0xf3410c805b0143 0xf240318065001e 0x47c08d802307c2)) (q (w 0x53413785d3000a 0x8e08a8113022e 0x8845608b3d0af5 0x4a4381815f0e36) (w 0x156446a845908be 0xbc431f85730aae 0x74410e84d905be 0x183c2a185d30bee)))) (q (q (q (w 0x30c5a0874080b7 0x19c417384c509ca 0x53402789a51502 0x2c7c066876303a2) (w 0x13e2fb84590c3a 0x2641eb824513c1 0xae4272804b1456 0x1d8c0e8852902ca)) (q (w 0x18fc48c80790022 0x122025c5d30bee 0x13c0258741111e 0xfac22c8b1f0c3a) (w 0x57c03b812900f2 0x174c00282df0436 0x17dc0a6826f019a 0x46008860f0a86))) (q (q (w 0x57c18b812100cd 0x1d8c02d800f0022 0x140a6826f019a 0x174c0898023022a) (w 0xf9402580768093 0x114416b875d062e 0x1d940cb81af03ae 0x155c26a8293162a)) (q (w 0x116458f861d0ab2 0x18fc2b980490252 0x3c00882f105b6 0x3942a1860f00b6) (w 0x9bc2e98005064e 0x17dc08a8113029a 0x4601180cd0ec6 0x101c2dc84df0c39))))) (q (q (q (q (w 0x19d40b2868f0093 0x2ec07780ad129a 0x14a45908297057a 0x6a40eb818705ae) (w 0x16ec1498b15032e 0x9fc19380e505be 0x17dc0e8814d04de 0x86405081770ba6)) (q (w 0x9bc2e9800502be 0x3343b18115029a 0x2204095404b8292 0xf4401c855913da) (w 0x65c01381fb0402 0x14a417b83290526 0x156444083c2809f 0x14a40cb802707a2))) (q (q (w 0x13c31f83350526 0x1d8c0a6826f0e82 0x4842e985f7019a 0x141f0814d04de) (w 0x12c00781490ba6 0x441d7846f0252 0x45408b80050046 0x154403587670ba6)) (q (w 0x8e0ed81948023 0x612025c0570131 0x15244dd83590c8a 0x29044038ab90a8e) (w 0x23040fa81f30dba 0x17c3e789a5005a 0xbe417d80050946 0x21ec19b80f500fa)))) (q (q (q (w 0x4449584670ba6 0x13e2a88767005b 0x174c2948a210a25 0x28f202bc2fb05ee) (w 0x19b413e89d702ee 0x2ec07480570ec6 0x9fc178832701ca 0x1414253848680b7)) (q (w 0x157c2a385450c7a 0x7d40f981f70232 0x1c2438a805b01e6 0x1f3c24986870d12) (w 0x2b417c82fb0946 0x119c22f85f70166 0x21ec4958403080e 0x154419b804f0ece))) (q (q (w 0x13e00885d3000a 0x13c02dca110e81 0xc1ac404f8022 0x2fc1da826b0a5a) (w 0x1b7417d82f701d6 0xd6202fc2f90766 0x17c45980f1002e 0x1d0417c83b30dba)) (q (w 0x272c1f888170b72 0x151c2a287090c7a 0x201c249806f1572 0xbe417d827f0946) (w 0x117c43d85f700b6 0x1d9c008892b08ce 0x174c0028551009e 0x5fc0bd81f8802f)))))) (q (q (q (q (q (w 0x157c2a386710b72 0x6e437885d300ae 0x1d0419682f90766 0x2b405980ed0806) (w 0x21ec2fb827f002e 0x44495846708be 0x5e2a8804f0ece 0x1d6413e82c10529)) (q (w 0x1f3c03e80f30176 0xbdc1788011066e 0x5c0f782f905f6 0xa3455c8762809f) (w 0x117c2338759100e 0x13c0a787671256 0xbe417d82f70022 0x1d5a00bc551002e))) (q (q (w 0x5c016804f816a 0x15e1cf88a2805b 0xfc440b85b90eae 0x1514384863d1396) (w 0x201c1d984930a8e 0x128c016814f009e 0x5c17c82fb000a 0x24ac233845f0bee)) (q (w 0x1600885d310f6 0xecc19b807d11fd 0x98c00e8057128e 0x2d4451896710d6) (w 0x142a880110ef2 0x1617d82f9002e 0x119c1138545100d 0x24ac43d863f08be)))) (q (q (q (w 0x52c19880810bee 0x442e980050666 0x16e2002c5510ece 0x4637486151442) (w 0x1d843af8923154d 0x187c2fa82df0ed2 0x1f5c0bb84030022 0x13940c24011921a)) (q (w 0x188431285ad0dd2 0x122c54b80111266 0x85c14f80c504ce 0x1c1435a87d70606) (w 0xbc4381890d0da2 0x1d62008c0b3015a 0x16e414d8763051a 0x187c31085470806))) (q (q (w 0x4200bcab90bf2 0xb600b826f08ce 0x24cc31283bb0021 0x234400b826f005a) (w 0x1419b807d01e6 0x1d6426187648023 0xbc400885d50bb2 0x92419b401184de)) (q (w 0x362008c0110e82 0x1b5414b87cf03de 0x1419380e5066e 0x214a008c01104de) (w 0x1d7c30680178cb6 0x2a5c016c7690ec2 0x4c409a800513ea 0x19da008c2f10022))))) (q (q (q (q (w 0x189449985f90776 0x3d2027c8d10c42 0x16e008833702ba 0x1407780c50059) (w 0x1b54416801105e2 0x44002805b13ce 0x1b5a008c01113d2 0x89419b405b88ee)) (q (w 0x154c52b40118022 0x248c0c985ce80bf 0x296432582df07fe 0x1da2033c60d1606) (w 0x12cc094406b8c1a 0x1864b8864b00c2 0xe8a040c1b50525 0x1401640998a5a))) (q (q (w 0x109436b40a182a6 0x1417988d10142 0x54c0a7814b05e2 0x18400740bf8022) (w 0x108c13b807700be 0xb7c3b087590bd6 0x9bc170811314b2 0x1044052806b00c3)) (q (w 0x2fc36a82210142 0xb840a7814b01ca 0x440a4815300d6 0x1da413782f1000a) (w 0xd43ae4011800a 0x19c4546843701ea 0xf8c33c8689096e 0x5dc237807700f2)))) (q (q (q (w 0x8f42a98923075e 0x1d7c2f484910ca6 0x44416f80a30ec2 0x9bc17081131606) (w 0x2864918b50806b 0xf3433880790cf1 0x2cc05081770432 0x27d423b80a301de)) (q (w 0xb8408882df0ec2 0x16e205fc0c504de 0x2fc01a40c38bf6 0x4417a82f30656) (w 0x8f40af403585e2 0x1d7c2f484910ca6 0x2fe13782df0ec2 0x27d423b88610141))) (q (q (w 0x44c16f876102da 0x31413782e1017e 0xd61788035017e 0x108c11c815f00c1) (w 0x1d640168411014a 0xb613782df05c2 0xd43b0800501ca 0x1ac002876905e2)) (q (w 0x11dc54c4035800a 0xa4c0d782d680c3 0x864050c00f162a 0x296416f832701ca) (w 0x19b205fc29704de 0x1a2454680a30076 0x118c0bb807700f2 0xbcc17a80bf0142))))))))) (q (q (q (q (q (q (q (q (w 0xcac19380e5052e 0x44c52c8111006a 0x9bc178801105c2 0x18603089708077) (w 0x28613782df047a 0x9bc16f892300c1 0x3cc0db84ae80c3 0x1d040778a8d0dee)) (q (w 0x259405d83b10582 0x63c10e8277075e 0x1dc03c806102ee 0xec3ac85eb0142) (w 0xd4231832b01ca 0xb840898b0305be 0x1da413782f10022 0x46002806b000a))) (q (q (w 0x12a01ac5d714e5 0xbc400b403b911e 0x2142fc8a8a802f 0x27c446886211266) (w 0x12e0a98463095e 0x193432584951741 0x11bc3f240618cb6 0x16240af406b82be)) (q (w 0xf84237864f0976 0x1dac1d68782810b 0x14141c0836a8143 0x92c1d740a38a16) (w 0x2142df8581009e 0x1224326864f0e12 0x1dc406289f508ee 0x2344306865b10a6)))) (q (q (q (w 0xbc400282f50de6 0x13e3ac84a30022 0xbd4379804b0ee5 0x4402780a105e6) (w 0x12e00886130852 0x1d5a027c2d90841 0x4d44fa40118022 0x4b44f440858262)) (q (w 0x15609a8054817f 0x13e13a84cb009d 0x8ac1128099034d 0x1aa436c830306b2) (w 0x19b400386690da2 0x21ac30f801d09ca 0x99423388a3017e 0xa1c48e85b104c6))) (q (q (w 0x2d40258297000a 0x1d82003c01105d2 0x114c24e4011875a 0x143b4404b8282) (w 0x2e1a003c0070133 0x118402240cd8b02 0x18ac4ad8afa808b 0x9bc22280dd8796)) (q (w 0x18343d687710caa 0x3b63e6829281d7 0x192c31683cb0199 0xbc413787670caa) (w 0xeba066c5e9000e 0x192c24b858104e6 0x3343bc86550c9a 0x1c07585e90c1a))))) (q (q (q (q (w 0x16041d740cd85e2 0x3d61f9840a81d7 0x21f448587cd01b1 0x9bc178832701ca) (w 0x644006832081b3 0x27d405d82bd03d6 0x18c4c084430076 0x16042c283af08de)) (q (w 0x19343258acb08ee 0x1cc038816d07d6 0x17ac20880610cb6 0x1fc54386d4801b) (w 0xbc400280bb056e 0x8941368297000e 0x1efc1b487a28077 0x164c2ca8585073a))) (q (q (w 0xd9c015864d0ca6 0x27d449880f308ee 0x54c04283370076 0x39400687b50882) (w 0x17ac2eb841105e2 0x183400380d904da 0xae06680070ef2 0x18b4315854d0f8d)) (q (w 0x181c178864b0c0e 0x18606e862c8077 0x181c178803b0b82 0x140a015c02b0caa) (w 0x1bdc371870306d6 0x26a401f83db0df2 0x9b404387530a46 0x12ac256845b01b2)))) (q (q (q (w 0xebc2ea80790762 0x16242c087bf00ee 0x11dc42987b50b0a 0x15cc326849b092e) (w 0x1c3d685e90c96 0xac195832905e2 0x173a039c0070ef2 0xb7c13b8193084e)) (q (w 0x7ec1cb890880ff 0x1eec1b185290f46 0x20400f8027032e 0xf4c03f800f0526) (w 0x17a43298477095a 0x21f413680870ea6 0x9c5a98922804f 0x196c3da826d05be))) (q (q (w 0xca400382f101b2 0x1de401580730656 0x9e30680070f5a 0x63415e80330861) (w 0x17ac16f82e1014a 0xbc407280d904da 0x9c00387790822 0x195403040278c1a)) (q (w 0xae013860705e2 0x170401386550075 0x2e2414340278056 0x9c13080b5064e) (w 0x1eb2015c0070f12 0x23fa00bc007002e 0xcdc11280bf1562 0x1400b87b502a6)))))) (q (q (q (q (q (w 0xa5c0038027016a 0xbbc2718358802f 0x2ec02787bf0a0a 0x54c234844713ea) (w 0x8bc1158225066e 0x1b4c37f86d90606 0x273c00e80570cd2 0x98c13288a310d6)) (q (w 0x39414388ef0b6a 0x9fc1788005064e 0xc41f88055052e 0x5c01380b5000e) (w 0x18340158027107e 0x181c42d8760802f 0x2ad2015c2f1002e 0x125c2c084ab131e))) (q (q (w 0x1954326864b08ee 0x181c178802b0bd2 0x1eca015c75f002e 0x34407880a31066) (w 0x19d43eb869d0dce 0x228c00e822f0456 0x98c13288bb0daa 0xa1c2da85b704c2)) (q (w 0x52c01380b50062 0xac1958153029e 0xce1788017000a 0x154c0528a570579) (w 0x17ac32582df05c2 0x1bcc143878104be 0xcac019865710b6 0x2d417880e50056)))) (q (q (q (w 0xae00b8607004e 0x17ac325805f0e49 0x19541b740338846 0x31422c875904ea) (w 0x5c17880ef11c6 0xee01380b50056 0x2d414382610eb1 0x13e01d832b004e)) (q (w 0x27d405d86550065 0x15c37f8469088e 0xa1c477886b139e 0xec0a9832b009e) (w 0x1c178802b07e2 0x5c3038027016a 0x1d82003c0050ed2 0x9e3af801790a6))) (q (q (w 0x1f94235806b01d5 0x11bc4fb402b82be 0x19242c083af0067 0x5242f4849116fa) (w 0x1d843af80070666 0xee003833302a6 0x1f9a015c02b0c91 0x196c3b0804f800e)) (q (w 0x1f9c3da403b8076 0xee306803a80ab 0x25da02bc0070665 0x1b5c15084890446) (w 0x54c3ac805f818a 0xcc4468814b029e 0xec00380050666 0x1ae2a087d880c3))))) (q (q (q (q (w 0x53c0a986fd0371 0xcc413382230296 0x27d447682a10666 0x1843c480c5000e) (w 0x17ac033403b8076 0x17ac40e849104da 0x13c3b0865b0636 0x53c3e7403b8076)) (q (w 0x1c19983310296 0x1ce18d82b480c3 0x19342c4802b0fa5 0x12ea015c60d0c92) (w 0x39c1e988e308b2 0xbbc20e838d08ee 0x5241f885e106d2 0x2160758aa680ff))) (q (q (w 0x21e248860d16fa 0x124402b81490066 0x1bcc3c040a38cb6 0x2ca43c340a58ee2) (w 0x2e7c3b540cd8eee 0xd423b80b10972 0x1dfa058c3f106d2 0x334058876f1652)) (q (w 0x2e5405280570292 0x15e00380e50886 0x1dac3bf8a9f0f09 0x23440a5814f00be) (w 0x15c49383330662 0x196c0518373014a 0x15e2518007000a 0x2863b986f30141)))) (q (q (q (w 0x1dc4043846f1415 0x128c00286f300be 0x52446883310cb6 0x1c199814f0296) (w 0x13c050405f8eb2 0x21c02f8056810f 0x2ec21040578076 0x14142b9897080bf)) (q (w 0x22cc54684c9038a 0x1a240f782d900be 0x175419380e500c2 0xccc0a7814b0a42) (w 0x14c430f405f800e 0x16b426084c70c42 0x124402f408791a2 0x18401f807f0ee2))) (q (q (w 0xccc1988087155e 0x1dbc3bb85d50a42 0x1f3a02fc65b000e 0x212030c6790156) (w 0x37c21a85c507f6 0x12ec1f080610442 0x17ac33784590fca 0xcc4248865b06ea)) (q (w 0x1c199814f0292 0x18600383330296 0x53c5578351128d 0x98c199886d0296) (w 0x259c19885210b6a 0x1c03087ab0f36 0x23a41d740618062 0x12e425f848f07c2))))))) (q (q (q (q (q (q (w 0x19bc19984590292 0x1044221865b000e 0x17e02f80e500c2 0x187c00e84e514c1) (w 0x98c13288a310d6 0x19bc23389670b62 0x17c3ab80b506f2 0xfb40198b96803b)) (q (w 0x161432d849107ce 0x39c23b89f48067 0x234c22c88170972 0x1dc44938775069e) (w 0x524019844306e6 0xccc3b7865b01ca 0x1f6c49e4033800e 0x196c003803307ca))) (q (q (w 0x156446c87628067 0x21ac30f819709ca 0x2d44b385b11146 0x15c01d801d0066) (w 0x13c0088772803b 0xce24c864c8023 0x4601d801d0021 0x763bc86f30f11)) (q (w 0xc6c00688050f59 0x259c32d825f0c1a 0x1543bc801d01ca 0x36003803b0022) (w 0x18b2008cafb0c55 0x195400ec607109a 0x24c2006c00d0077 0x3404c404f86da)))) (q (q (q (w 0x15653e84e8801b 0x2964054831f01c5 0x12440154057822a 0x57c4c087d280bf) (w 0x17c1378067063a 0x2240c685ce80c3 0x223c2cf407f8a9e 0x160424a84b100fe)) (q (w 0x11bc23583af1446 0xac323806a80ff 0x17c13780670fa6 0x17c03f80610886) (w 0xae32d826f01ca 0x17ac14980570f99 0x39401585bf0bd2 0xc6c016402b84de))) (q (q (w 0xc9c14782d7052e 0x1407284a304de 0x22c091402b8056 0x24bc10f402d824e) (w 0xb9418e87d3005a 0x6a43e6811514b2 0x1d9a016c26f0526 0x194c23b8153152e)) (q (w 0xc6c39281891246 0xb44eb828f05ae 0x1d84137832701ca 0x21dc1118a94805b) (w 0xa8415283350166 0x31446580f308fe 0x17a42f5875f0eb2 0x1d840a9802d0ba2))))) (q (q (q (q (w 0x34214802b000e 0x143b4803b0c1a 0x1e0d28aaa800b 0x16e2006c2791141) (w 0x2c1c2be402b813e 0x9b415f82b4805b 0xda4290850680af 0x62c15a405f8bae)) (q (w 0x179c1204061830e 0x1064065899880cf 0x32428b406b8836 0x1fe1f889f50832) (w 0x1ca042c5e71731 0x11f420f40738bd6 0x22e2fc82a88113 0x1c4200ac0150f31))) (q (q (w 0x2d3415782a7045e 0x2a3c37040998396 0x4d44cc836d0072 0x23b40e181cb038e) (w 0xfc420e86d7054e 0x16145124039818a 0xa8c09880ce813f 0x5c418340a1854e)) (q (w 0x22f2051c3490682 0x100c2dc40a5899e 0xd0c18786508153 0xd5c33840ab8692) (w 0x33612983408163 0x1f12067c5e90c95 0x30407780bf025e 0x3061a58096817f)))) (q (q (q (w 0x28a068c04d15b9 0x96c18340a385a2 0x33206cc3430692 0x3640b58963060e) (w 0x1e00386ec819b 0x3660b080f9103d 0x376182827505bd 0x38e05a8159153d)) (q (w 0xbaa036c00500d9 0x3fa073c6710d92 0xb2c58a40eb82a2 0x8ac0e5899881df) (w 0x3142ec88ed054e 0x7ec03e81fc81e7 0x3d622f80f480fb 0x33a07cc26f0e3d))) (q (q (w 0x17ca067c30b0c1a 0x14bc3b240ff89f6 0x46e27d83768223 0x1d9208fc4cf0ec9) (w 0x143c3b241218b0a 0x4ae2888764824f 0x7aa096c4fb03d9 0x14d43b2412f89f6)) (q (w 0x4e62f78764826b 0x1d920a0c5390ec9 0x14dc3b2414b8a66 0x53e27d870a829b) (w 0x1d920a8c5ed0ec9 0x7843b241538bce 0x5762c3876482b3 0x1d920afc3710ec9)))))) (q (q (q (q (q (w 0x237c3b2416d83ce 0x5fe4d6876482f7 0x1d920c0c83d0ec9 0x20e43b241859106) (w 0x62e4bc87648313 0x1d920c6c5150ec9 0x2143b2418f85c6 0x2960528764810b)) (q (w 0x1d92033c0670ec9 0x13ec25a409f813e 0x1624189864e8323 0x12044dc84aa8327) (w 0x3d458f87de832b 0x864011419d9642 0x24c03b402384f6 0x24e1a18233026e))) (q (q (w 0xce432880d70565 0xc1c170413785a2 0x69e2f58a24834b 0xce424803300ed) (w 0x6a6161826d0521 0x6be0a981210c95 0x216088811f0109 0x113a0dac2d1122d)) (q (w 0x8cc0f441b792c6 0x21408f817b09e6 0xbc405d827c8373 0x5c60b8837c8377) (w 0x6de2f48b1d036d 0x10820e9c27916b5 0x182c01941d981a6 0x77c377881e8067)))) (q (q (q (w 0x1b8450141db82c2 0xd3c0ce8703038a 0x16cc07a840f0116 0x91c01441c58816) (w 0x1ba2014c3310666 0x1400a41e1800e 0x79c1a9873e83cf 0x60188001002a)) (q (w 0x28a00ac2570369 0x2051c66304ae 0x12a000c6550cc2 0x5ac0d28589019e) (w 0x64c3068ad70b82 0x113c0b7865d12c6 0x33e0b787608097 0x1d820b5c6610ec1))) (q (q (w 0x11c43b0416f8cca 0x5a60b48760834b 0x1d820dac65b0ec1 0x12443b041e787c2) (w 0x7ae1f2876083d3 0x1d820f6c3eb0ec1 0x10dc3b041f3887a 0x7de21c876083eb)) (q (w 0x1d820b9c1730ec1 0x58c3b04207891a 0x5d60ba876082c7 0x1d82105c4bf0ec1) (w 0x12ec3b0420f8972 0x87625e8760842b 0x210fc4a3087d 0x19740c940018cc6))))) (q (q (q (q (w 0x2ae16280aa8327 0x520b8c2d102e1 0x177404440158a82 0x88e2f08aa08113) (w 0x6e20edc2d103b5 0x179403541b98222 0x8962ed828280d7 0x26203fc5e500fd)) (q (w 0x5742d040998bc6 0x168a113c077110a 0x6c4081422b83d6 0x8d608884f48207) (w 0x8de0af81f50729 0x1d6a11dc1b10ec5 0x906396823d800a 0x23dc04581d10339))) (q (q (w 0x3c20cec52908c6 0x26606280bf0132 0xef431881650ecd 0x103455b83f50ab2) (w 0x17a05fc4590a52 0x4ba078c5b5053a 0xfb41d7412f830e 0x4842b1856b06e6)) (q (w 0x47c32e81b900ce 0x61e2ac895080cf 0x5bc0ba8163044d 0xe741e080208373) (w 0x57c0dc82370416 0x860f5813503ea 0xaa0dcc71d0af5 0xae1d387df099a)))) (q (q (q (w 0xd12113c5410455 0x5d403b422b819e 0x5d4055423782c6 0x11f41124175927e) (w 0x94e2908a628497 0x17e41dd81e10509 0x18844998625005e 0x40a0f0c38311a2)) (q (w 0x9440964103859e 0x13406881a90422 0x2e0d882cf0016 0x4b655e846302dd) (w 0xc140df889b12c9 0x5a40f9820a8353 0x4043f041b183d6 0x27b430e85ad09ce))) (q (q (w 0x99c45241bf8116 0x8463388a210336 0x70c10b82290545 0x1f7c35982110306) (w 0x6fc2ae83a70dda 0x8b44c941838116 0x18fc15180790a8a 0x6fe17883071232)) (q (w 0xd020bac16f02e9 0xb1412b817502de 0x846000884a82eb 0x11c070c47d01c1) (w 0xee419d404788fa 0x1b8c0dc4217871e 0x16bc2fe841906da 0x6e623e883b0c86)))))))) (q (q (q (q (q (q (w 0x85a041c0830951 0x4ac28c81b91546 0x12a40e0857306ce 0x16bc20c850106c2) (w 0x32c43282a3045a 0x17fc32185fd0f8a 0x6e623e85d91076 0xdc020800303a9)) (q (w 0x19fc35883b9071e 0x1a1c037806b14da 0xd8428c84a90372 0x8b41b385010256) (w 0x15cc15184190382 0x3242d785ff0bfa 0x20ec32188650196 0x149423e85d90f8a))) (q (q (w 0xde08e84288007 0x1d1c3a786630629 0x326051876c8083 0x6442e780a701d9) (w 0x181c13782bb05be 0x1cbc064874281db 0x16b427f8a448193 0x44258792823b)) (q (w 0x28c425873a8323 0x198c03d41b98cc6 0x6440dc87490e9e 0xe6c46e87328323) (w 0x324137804101da 0xe1c28c851b0322 0xbbc14d829f023a 0x11f42ec89f506ca)))) (q (q (q (w 0x3fc00182f705e2 0xfc431982970822 0x3265a483868083 0x11f42d9811d0831) (w 0x32606482a681db 0x3fe2db829b0835 0x72c29180ed0192 0x11f42ec80410323)) (q (w 0x140452240418006 0x106c20f82a70b5e 0x176402080c501fe 0x1d3a020c00308fa) (w 0x15142748111029a 0x7540bc85190af6 0x1bc39086b10b66 0x4ac17e82ff01d6))) (q (q (w 0x106c2d78a450ae6 0x3fc15381c10082 0x176420f83670006 0x802037c47d018a) (w 0x19cc4598019049a 0x4ac28c806f007e 0x70452286b70ae6 0xfe41b389990d0e)) (q (w 0x107c07582a70b5e 0x176406280ff0836 0xbf417f82f708fa 0x27d2037c0410006) (w 0x1a84256414d853e 0x266453941b986fe 0xa7c126804283ab 0x19fc17b89990112))))) (q (q (q (q (w 0xbfc17e86870d6e 0x9340dc81fe8087 0xfc420d8419053e 0xbdc34386b70086) (w 0x10e23e82fd05fe 0xc021814d008d 0x11f42ec806f0082 0x5362a2857a8087)) (q (w 0x1d8a0dcc11f09e5 0x14644f981b90a52 0x4aa0dcc1970a52 0x4ae0e0829f14ce) (w 0x5f42a586bf0dc1 0xfc420c85b906da 0x15cc31b812b03f2 0x146400180ff0082))) (q (q (w 0x384021852d0a52 0x4ae2ec847d1546 0x106c14f81b903f1 0x2a8c0958a450b5e) (w 0x104001847d01c2 0x14b40ea80430bb2 0xbfc23e85d90086 0x106020800305fa)) (q (w 0x1caa021c0830955 0x20e40487330596 0xfc420488d700d5 0x28c396406b8086) (w 0xc17b875b00de 0x59c15680108147 0x1d1c3038663116e 0x1bc020872d0146)))) (q (q (q (w 0x642008c00305ee 0x106001847d0bb2 0x224c01a80431331 0xfc423180ff06ca) (w 0xbf417f847d0bb2 0x7c2037c5f70006 0x22c46a80430aba 0x22406286a08147)) (q (w 0x15d41ed836d095a 0x1a4440386f50dce 0x582070c47d0d0e 0xfdc403412b849e) (w 0x151435083d5018a 0x235425580430952 0xbfc17b847d0bb2 0x187a0c8c00305fa))) (q (q (w 0x1d6a0dcc54505d6 0x1aa0eac00305ee 0x1b5c177873d08c6 0xbf423e85d9059a) (w 0x2c540ea80110006 0x1b5c231873c83ab 0x234c1bd84a883e3 0x140406441f9806a)) (q (w 0xbfc4cc80ed09fa 0x32623e80ff05fa 0x3ac20f80ff01e5 0xb343a9873d018a) (w 0x1e5c1378b151676 0x32420f40ed8bb2 0x3ae23e80c501d6 0x1b8436381b90e05)))))) (q (q (q (w 0x3ce153850106da 0x4742a58a5306d9 0x3cc20a811d8b72 0x324021846508ba) (w 0x17dc3ab81d505ee 0x11f4566800301fe 0x20408540438bb2 0x119402380e08193)) (q (w 0x32439d80a30a52 0xb34137890b04fa 0x2ec14f80830eb6 0x3ac021808908f2) (w 0xbf417885d9159a 0x443ab81d501da 0x11f400182f705fe 0x1cf2021c757162a))) (w 0x20e008847d0dae 0x11f40f881f900dd 0x41c0830022 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17249050677),(1,572010484828979255),(2,532505),(3,32040260867456313921413138),(4,1794195),(5,70126146961678702662951015),(6,9076766462650938220691),(8,1139480531223371831),(10,905329639316308121),(11,9445881521097653338208),(14,2097405),(16,77379665139018312492826720),(17,1017909734395904163),(18,121504424001589),(19,9445881521095974846550),(20,237704134875028254163946627088),(21,166077403320543785660809668695388919603204),(22,4649079464410648657936),(23,68725651243059),(24,974901),(25,77380661402819776862339216),(26,6308945990),(27,9298190421581283958824),(28,35666521736389799212032025),(29,2089213),(32,4685936918815998140457),(33,572010484828921908),(34,55531847393300),(35,38387232132428803246178321),(36,309521886412729824957035855893),(37,2089153),(39,12027808616895589449750),(40,70126147164348933305843845),(42,4612172464368527310884),(43,9076667383459068944550),(45,122601385418777),(46,14429659283),(47,463924643527991334),(48,9076653869361651818659),(51,5172588922327787114415901260423270),(52,125352848924696),(53,292184680458841657168147963950),(54,8523358268),(55,4686035998007800430647),(57,1148519072331612326),(58,69825498669088),(61,140754468774089),(62,468396903785332753),(63,30831076779911655041810436),(64,125906229543045),(65,684616968858951735),(66,140203101831270),(67,68726389760060),(69,68726658211932),(71,3837377668281373466665),(72,8560118005452542083217),(73,77378373754333815217905815),(74,8560226109437932511365),(75,1139539913710534820),(76,31133566489222997480775700),(79,1153061708849668198),(80,688330328327437770552456183826),(82,1062975417483559014),(84,4501537032623471607829),(85,1153027619761234080),(88,1787984582034079762),(94,1062977070777671843),(95,77374979116511308003049476),(96,1139539913710272581),(97,4612217497065594961970),(102,17181450424),(103,12953329760),(104,70126146975193350909665413),(108,8006756223334684565657),(110,137451906982058),(111,968374536876777616),(113,563005483657895961),(115,2361457989601676378116),(119,12953493673),(120,3800421132487614685207),(122,8389353492),(124,140200686035098),(125,8707908163813707972808),(126,549504032302620722),(128,468429893160738821),(129,1031423831812808851),(134,125906229543058),(136,15638241382),(140,257522056869060610790890029060),(141,14362927207),(142,1416263397510116512938774360277718210586402866),(143,15369789542),(144,17114718310),(147,9076870068534930358374),(149,869292046204280985),(150,1157531215495790612),(151,783718705347731559),(154,15638012006),(155,77680605177708426292412569),(156,16577388646),(157,1148557006153908407),(160,128106594902118),(161,12148088985),(162,1148557006153900185),(163,15369412754),(165,128108473950310),(166,1648378493828644910),(167,77077581158982553905078375),(168,16577650790),(169,17114783846),(170,1769984480800096332),(172,100616656707686),(173,35667370430758769427734575),(174,16040452198),(175,118210990497894),(176,106114550341785),(177,106113677910112),(178,309516445619239662930479955972),(180,10805780576),(181,17249050720),(182,100617059360870),(183,17248559200),(184,972883633726759057),(185,106113677860960),(186,106115154387040),(189,9408902454660233035878),(191,1062975419899781222),(192,139103590449254),(193,20771581015994598354142641426553520132),(194,69218936178212807294337126),(195,125907235610726),(196,1062977070777794662),(197,8781695138458540515430),(198,8781618563517892575334),(199,9408807862025627959398),(200,314474553005963631096836464695),(201,140202632290479),(202,4686022498754461663263),(206,37782658542131757164208148),(210,16980353120),(211,140754603065527),(212,75564984997889724002992294),(215,1153061709118160998),(216,1153042464376037472),(218,17249067104),(219,17114521793),(221,9865519127),(222,574473093789347045242559332484),(223,262729725157539400210365685034191027626034),(226,170160791683032704197450680827467960360980),(230,572010485164548127),(232,68727664844877),(233,9076626847212990832787),(235,99516876472360),(236,1148519072331407507),(237,58337423097463289532391577),(240,68725651243061),(241,563017030812065852),(242,1139536613497962598),(243,14027432032),(244,140202699579488),(245,14027399264),(246,14026940512),(249,119310501748832),(250,119311441666144),(251,119311441272928),(259,122610245099616),(261,9445723876418527690848),(263,9445732885817342558304),(264,139103792046133),(265,9408668240540568248489),(266,9445732885816805687392),(270,9445732883617782431840),(271,119311374549089),(273,463922444504809545),(274,55617339782617703566205001),(275,9445795925764081000544),(277,1153027620231053408),(282,1031448572636463206),(283,106114550341728),(285,99517145063524),(286,1572889),(287,1139536614974365860),(288,1573016),(293,55617339782617703767531593),(297,4353927053985891147849),(298,828755250437603473),(312,15369437365),(336,34088551759894),(343,495452590638030889),(344,118209782292633),(345,855785096552431766),(348,15302459461),(361,1787979633158070297),(371,8389353540),(374,11658900736126159831076),(375,56631157776457),(387,12953575568),(388,50581091942425),(394,17181941989),(396,6174449683),(401,9408663734191557648528),(419,314468810091802620344194678816),(431,4686004472810408919062),(433,328789163828871193),(450,7416419875631530279070),(457,4563836947),(467,222658218901580),(479,1139541013557977306),(483,8560320698774136848516),(523,15906676860),(532,138550545227837),(534,34088551882790),(537,29139205824534),(548,463926292795432998),(549,16778715295),(550,152284642295812),(552,56631627423780),(554,140200686059680),(555,122060556427474),(570,30240126844950),(585,220455168622608),(591,4686026994657910317094),(594,9076626847213192265872),(617,4612154448320548937796),(621,14646985039643440128018),(661,314473646569893875051563532364),(690,16980484314),(788,140754468774108),(801,69826371108926),(820,213857293451268),(822,216056316706820),(824,218255339962372),(826,220454363217924),(827,220459195646028),(828,217706389553168),(840,224853215133712),(845,3252503),(861,9224435015574619545770),(864,14647192232167689969698),(865,3187039),(871,3350845),(878,3252549),(881,3252551),(884,490950640211279948),(885,68726725287956),(886,217710416576588),(897,216061149134924),(916,218256615301124),(965,8707908163809546305556),(992,1153052362330144913),(995,16980459741),(996,4058752127206357917737),(1001,17114325136),(1002,9445602257235738886297),(1003,224852409729028),(1006,14698422455),(1007,3911115109376611991556),(1009,32989040254996),(1013,8560118005452541993105),(1014,463904850171019305),(1015,69825498636310),(1017,9445602264932320272537),(1020,106115020128409),(1022,35667370430758769427669033),(1027,3911115109377417396240),(1033,11879653440),(1034,125906229436562),(1035,5839028244),(1037,9408708773487305965718),(1039,869295345141883030),(1042,30240126828564),(1056,105015642800272),(1058,1107991623554752662),(1061,140754468798693),(1063,828762948495548566),(1066,68725986852884),(1070,3984965149811403948052),(1075,125347882672165),(1076,869299194036560032),(1079,824242854582804577),(1085,69827377856572),(1087,16322454072808188686819349),(1088,59380540940324),(1090,12953460894),(1091,8191327264458147430550),(1094,129208187396292),(1095,11879653534),(1096,824254399589310608),(1103,9445602264932320223377),(1105,32988905898009),(1107,3800484172986323378212),(1109,1062975419295539364),(1112,21103969179240354177017310490860462104),(1116,29140413874201),(1117,45084540575769),(1123,55531176271892),(1128,8389353532),(1129,6174728260),(1130,69827377856604),(1133,1031448573240443021),(1136,125909249663177),(1137,6174728212),(1139,7969961814929762885768),(1143,50581561843732),(1144,50581091942420),(1145,454893802491289620),(1147,8255143956),(1148,68725986967572),(1149,3800475185030400983044),(1150,3984965149811873849380),(1152,35667149065317487313469462),(1157,1482916),(1158,224307486343244),(1164,572025880072405054),(1165,68726725247027),(1167,14765260947),(1170,9076770979996205498463),(1173,69827377725500),(1174,3837283095438648746001),(1176,64877025083414),(1177,68725651308604),(1178,9445881489759491457184),(1181,32989040255012),(1183,106115691372688),(1185,12953460891),(1190,468429892154064917),(1191,36876591420795475506798642),(1192,129757741613158),(1195,454896551404675113),(1198,463904850171043881),(1200,140750441865369),(1201,12953436321),(1204,563003283292323860),(1206,68727664902241),(1207,1787962040972025876),(1210,4353854987594686193689),(1213,4353927054535982620710),(1218,292172589650920822259486687236),(1224,436871705521192977),(1227,463926291654434857),(1237,139103993372892),(1239,6510305300),(1242,860257356004376686),(1256,59929558360084),(1260,12953510069),(1262,3837251552646923583513),(1266,4575269964623404220436),(1269,106115154485412),(1270,486445941138989091),(1271,1765480877145907216),(1274,6308945942),(1277,1062975421308764229),(1286,69219341839917902650122260),(1287,802215371996959989540373864468),(1291,468429889335361541),(1298,1153061708850118839),(1299,486447590608248900),(1301,499956736397221924),(1302,549504032302317587),(1305,68727664812092),(1308,4501537039771236974642),(1314,572024230268117079),(1317,216057726263300),(1322,1107991623554752678),(1339,12148162597),(1347,436884902009708561),(1372,68726658211900),(1374,68726725246996),(1375,106115020038291),(1378,125905424130194),(1382,572025880072536158),(1389,869299194036617390),(1391,572024229798092847),(1394,436899746289295377),(1395,4685936917165052977193),(1397,55530840727572),(1398,74356059205296692592320662),(1401,1787958191875989522),(1408,120959232254085),(1409,14698397874),(1413,572024230804963375),(1415,14765260959),(1417,59380406493204),(1423,6174220307),(1426,38387195193896963911598121),(1441,4353679326865300561939),(1443,1482789),(1445,12282405017),(1451,140204713132268),(1456,16980476124),(1472,1472712265810952208),(1476,138551350501429),(1479,3763523139639647027204),(1481,125355600289829),(1488,140203772854416),(1489,562985691106394132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1526907 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x11f456684630321 0xb4443440898bb2 0x1be044806e8147 0x1d4a044c6370239) (w 0x59c17880410146 0xc17b806f0f2e 0x1b82020c0830022 0x2241b68a4502aa)) (q (w 0x17f451c8a448113 0x1d4c29680468193 0x116c04488070146 0x11f401a82f108c2) (w 0x10403583f10192 0x1e5c4fa829f02ce 0xbfc17b847d00de 0x1764008800305fa))) (q (q (w 0xe041804304c2 0x17dc0e8804902c9 0x2c3c44240118a52 0x5bc06783070456) (w 0x45c2508214806b 0xd4091807103da 0x1044319816f019e 0x1060f68306806b)) (q (w 0x221201ac0030069 0xd0c1a48123027e 0x7ac2214043859a 0x2c0a023c215041e) (w 0xc1405140498636 0x24fc19f406b81b2 0x76c106806f80a6 0x422041c2c9026e)))) (q (q (q (w 0x58416481711122 0x1ae035808303be 0xda429085d51201 0x2ac09581da8107) (w 0x24fc159406b80d6 0x1ac164820500a6 0x207c0b0810480a7 0x92c3af40898592)) (q (w 0x1ac101833e8157 0xc1416481df02c2 0x5410f81748193 0x59c08740c98192) (w 0x222064c0c90592 0x1ba044c0c901b6 0x824164805301ee 0x342029c06b0112))) (q (q (w 0xac43af406b84b2 0x2260b5884a80df 0x6f404ac3e90129 0x1504447838500ee) (w 0x3464ec87568193 0x2e4a06cc567077d 0x23c420781970182 0x1d8c02280068183)) (q (w 0x103c0cb834b012e 0x150c05a8309135e 0x2c2c45840078632 0x11623d85ff00ea) (w 0x36403ac0010c55 0x11b423983af0c06 0x1d5c19380250ece 0x1ca436782ec812f))))) (q (q (q (q (w 0x10241aa86ed121a 0x1d8c5c98529129a 0x30405b8045012e 0x14c0a287410ed2) (w 0xebc2a180070e5a 0xc42368473034a 0xc9c012876708b2 0x2d2c12040078eae)) (q (w 0x127c32140458eae 0x15e40e482f915be 0x25e034876880a7 0x9d40ac807380e6) (w 0x1ca060c2c901ca 0x1d6c06084490382 0x1bc16480e504ea 0x322039c4dd0e82))) (q (q (w 0x9fc191821300e2 0x13741648275008a 0x46c039875d00b2 0x25c3a0806f0822) (w 0x16626e80e50eb6 0x5640a087eb0949 0x1cc3ae80590272 0x24202cc7410592)) (q (w 0x1c60e984a5158a 0xb2409c814b02b2 0x1c6164807080e7 0x2463a082c90fd5) (w 0x25e42788410565 0x1dc00781ab0045 0x24404b80d701a6 0xb2403885bd00a2)))) (q (q (q (w 0x14f402c87630e82 0x8e3a080590ec6 0x1d0402c853d0ec5 0x21fc17489e480a3) (w 0x17c26484c700da 0x92c11284850826 0x39402282970106 0x1d8c039806f0592)) (q (w 0x1d0401181c100b2 0x403d406f8eb6 0x1d740368b8900e3 0x1d8c022875b00de) (w 0x1ac007406f80b2 0x1bc3b481d90646 0x1d8c01181dd00a2 0x9d43a082c900b2))) (q (q (w 0x16043e340238482 0x42b28a250c62 0x9d40228b890092 0x1f1c31840498bd6) (w 0x15843b385430002 0x1ca4203871903c2 0xa2c1ab83550ab2 0x12404788fd050a)) (q (w 0x68426e80690ed2 0x114011875b0a52 0x181c03a4023847a 0x782024c767082e) (w 0x114024c04905d2 0x14601187630eb6 0x21c129860d004d 0xc6c0d3809f0ae6)))))) (q (q (q (q (q (w 0x1da42f581b10eba 0x1d9c5c4846300da 0x1d6c02280310c52 0x8f439680230ec6) (w 0x1da2011c05108b2 0x2e24231806d036a 0x8c3ad80010ece 0xd12011c04500a2)) (q (w 0x8dc10a4027910a 0x89a022c65d0326 0xc14011405182de 0x1ae4f5802280b3) (w 0xd041a1823312c5 0x258a000c0230002 0x1be1a083430462 0xcf44b182390351))) (q (q (w 0xcfa039c0dd04ea 0x112c0378073110a 0x2212037c02301ba 0x24c1a0407382c6) (w 0x59c219872c80f7 0x21e01180bb0292 0x48c046813d00ed 0xcfc11980070252)) (q (w 0x8c3ab82b7010e 0x1bc2e385bb056a 0x22141a4406b80d6 0x8c182806a810f) (w 0xd0c039834080d7 0x21a039c02302de 0xc34187823702de 0x21e011807380e6)))) (q (q (q (w 0xad410181df15b5 0x75c3ab88b904be 0x1ac0cb80230e82 0x23602c85f1001a) (w 0xad43ab825f1171 0x1ac0cb802300ae 0x1d9c303806e811f 0x65c3ab80b512d2)) (q (w 0x24602c808700d6 0x13042838b8106d5 0x88404888150ec6 0x70409781fb00fa) (w 0x2340f78523011e 0x1ac0cb8023064e 0x17c4006841106f2 0x239a046c5d500b2))) (q (q (w 0x171c037408f8876 0x4d404a409380b2 0xad415b816d01be 0x1cb4046815f0126) (w 0x184007801f011e 0x16403585f1001a 0x1ee32e807a803f 0x8c4fa847d0ed2)) (q (w 0x7c3af8059010e 0x16401180570176 0x17ac1af8768811b 0x242047c3f10bae) (w 0x1d7c043808f011a 0xaca046c0bb003e 0x1d9c02c808d0002 0x65c04380b512d2))))) (q (q (q (q (w 0x601180d100d6 0x23602c860d00dd 0x2ec2e385bb15d9 0x1da423e89f500de) (w 0x1d7c000872d011a 0x8c0438059003e 0x4e42f880aa8003 0x211400fc0010eba)) (q (w 0x14b44ee406f8046 0x6cc2288762810f 0x3c043874102b2 0x65c3f7875f001a) (w 0x1bc05d80010eba 0x704035805900c2 0x6011801f14aa 0x1bc000886f0e59))) (q (q (w 0x8c32e89608003 0x1d9a006c0010ed2 0x65c05a89690276 0x8c000876900d6) (w 0x206a006c00d0e5a 0x1d5c136805700f6 0x1da418885eb001a 0x8c03980230002)) (q (w 0x118c442822a8003 0x112c1828abd001b 0x1d5c163872d016a 0x7e0008023057e) (w 0x8c22583050019 0x283c0a48026801b 0x6641dd86690db2 0xc2458f840f033e)))) (q (q (q (w 0x1d04225801f001a 0x1d9c18284dd058a 0x1cb405a80070c52 0x415f8757058e) (w 0x65c506400d8046 0x7e05a830911de 0x16dc0cb89fb1175 0x7c30d82871146)) (q (w 0x49200fc0b50ab2 0x1c0cb88db1286 0x9e0008023057e 0x9c1b188e10eb9) (w 0x25b4067822b048a 0x17d430783af003e 0xc143ee800d0b86 0xb143a086290ece))) (q (q (w 0x1d5c00382c70e5a 0x360008023057e 0x156430d86310ecd 0x14a442e83090516) (w 0x1d04006876310ce 0xb1c39680b5058a 0x8c15f8757000e 0x8c33180078002)) (q (w 0x2bcc3608a2c801b 0x7e01882890332 0x343b3812d000d 0x1d5c163872d016a) (w 0x9e0118001057e 0x2d44b7861b05a5 0x19e40ad811080af 0xd2c0ca863f09f2))))))) (q (q (q (q (q (q (w 0x264442a84630ed2 0x151c2a2816f0cba 0x1c01880b50bf2 0x1d9c01380570ab2) (w 0x1d5c163872d001a 0x8c1628741057e 0x119c4e840318002 0xc428c84f880b3)) (q (w 0x21540cb8b930696 0x164376816f12d2 0x3d4013855900ae 0x2d4003800d0ece) (w 0xb1c3a087570e5a 0x8c00082c5057e 0x4443fe87408003 0x65c27c85190a7a))) (q (q (w 0x43ac85d9104a 0x1d8c2a285470ab2 0xcc1d740078ab6 0x64c0f681e7001b) (w 0x8e2f481e9008a 0x62411d85230e81 0x9e3b1851909f2 0x2542018c23b1155)) (q (w 0x9c01887410ffa 0x15642ec80070eae 0x15142a380010eb2 0x121a003c55b0ec6) (w 0x9e31e863f05fe 0x1e2a018c23b0149 0xa1c412861b032e 0x52c018875704c2)))) (q (q (q (w 0x43ac87630ab2 0x39402582408063 0x8415c40338ed2 0x1d642ec840f038a) (w 0x1d7c29484dd0002 0x86072824102de 0xae40f581f50415 0x8422c80cf017e)) (q (w 0x1374072824102de 0x863af8529142e 0x264413389ef1309 0x14a450b85d9033a) (w 0x31404c804e808b 0x1ba40228021118e 0x1bb437187030bb2 0x43ac803300b2))) (q (q (w 0x139441282ea808b 0x1b3400288551466 0x1d6401985f7074e 0xce02c86e90002) (w 0x1d5c16580cf0691 0x5bc028875d01c6 0x1d0437488130066 0x9040028559008a)) (q (w 0xeba019c05901ca 0x33c22b821503ce 0x11dc1f7845902de 0x18f4206840f10aa) (w 0x90400087590bb2 0x1164011404581ca 0x197440b840f0ebe 0x1da442a80e50482))))) (q (q (q (q (w 0x1514003834b008a 0xca003c5430bf2 0x24d2003c00701ea 0x1d6c40982d102e6) (w 0x9844798ba30e82 0x8e0da80010eb2 0xce0b982cd08a9 0x99c13480b10819)) (q (w 0x27d43af40458b6e 0xbc417a80170912 0x43ac85d9054a 0x146c4bd404f8ed2) (w 0xbcc14f81af0afa 0x3f202bc5d905e2 0x5c0d7875f0982 0x6d400087590bb2))) (q (q (w 0x1861678254802f 0x70c3ef80c70d21 0x1d042948a17038e 0x5c3e9807900c2) (w 0x13c05d80570546 0x8c3ab80330eb6 0x1c39685d90c1a 0xe9c390890d036a)) (q (w 0x1ba402286770e12 0x1da407a80590dda 0x23da011c0010eb2 0x632011c0230c2a) (w 0x70c0e787410242 0x28400087590382 0x1d7c34d875d0ce2 0xd3c1ab85b707ea)))) (q (q (q (w 0x23e447186ed0dd2 0x176407a805910aa 0x1da400380010eb2 0xd22011c02308c6) (w 0xae442a816f02e6 0x1d6c39682d11026 0x16437484dd00d2 0xce011800701ea)) (q (w 0x23e40e083f50141 0xcc02880150006 0x1a6c39685591026 0x1a43ad86ed008a) (w 0x3d402c86e909ba 0x1c00087590bb2 0xfd40c140158046 0x285c07a846311f2))) (q (q (w 0x43ac85d90a52 0x238c1b589968067 0x82c23b84590a56 0xde40f581f3043a) (w 0x11637686e30bb2 0xae457583f502c9 0x5bc0b980450eba 0x1d042948a170066)) (q (w 0x1374034875b002a 0x17dc07a80590dd2 0x1cb400087590046 0x9a45164015800e) (w 0xce1a584f08047 0xf4c4964045881a 0x10ac10e849306ce 0x9c0fb81510e12)))))) (q (q (q (q (q (w 0x1141f783f10ebe 0x14b43fe811f0222 0xbfc17e863d08ee 0xbdc3ad817302de) (w 0x43ac85d90c7e 0x7ac0f9821c808b 0x5bc0b980450eba 0x18fc23b82f70eb6)) (q (w 0x43ac85d90c7a 0xe94003872d0ab2 0x1d8c2a285470bf2 0x1ff2022c0150ab6) (w 0x972028c5d90a46 0x166411981e7001a 0x4440a9859b0f82 0x360da8121010a))) (q (q (w 0x156400680450ed1 0x1442ad87630a86 0x542a385450e82 0x2152022c0010eb2) (w 0x47c08880450066 0x43ac874100a2 0x1d8c2a285470ab2 0xc4019c0150ab6)) (q (w 0x166a018c0150ab6 0x95c44f87f31742 0x3a022c65d029e 0x14f405e800b0206) (w 0x59c4da88688017 0x1d6c16880450ed2 0x2c3ab82611746 0x1764019853d0062)))) (q (q (q (w 0x1cb42ac80010eb2 0x1d8c2a285f9000e 0x21a003c0150ab6 0x7043ae83c7032e) (w 0x54408f81270316 0x9c2b985750222 0x1b1404086770d86 0x8417587630d96)) (q (w 0xd413f826f0ebe 0x1da416a85f710f6 0x140b7804b019a 0x116407a872d0482) (w 0x176455e846308ce 0x1c00087590e82 0x5a40b780428017 0xfc4111800c802b))) (q (q (w 0x2c4c3af84a10ec6 0x8543ae81f708ee 0x79c0b481b10416 0x434034400d875e) (w 0xf3c00681b50ed2 0x247c0898117075e 0x48c00a875b04de 0x5a407284590252)) (q (w 0x150c55e84630016 0x81c1d7400d800e 0x7dc105820f03ce 0x12c3b480350ebe) (w 0x343ab8b8902de 0x184c2a185f90c3e 0x118c005816908b2 0x1c0008759157a))))) (q (q (q (q (w 0xf412281fe801b 0xbc44f783590456 0x72c291895d0726 0x7c0cf8af302de) (w 0x98447988251712 0x1b7438184630c26 0x119c07a800d0dda 0x1d0443d85f7157a)) (q (w 0x3600380010eb2 0x1d6c08a814700d1 0x343ab80150246 0x2c0b480e508b2) (w 0x360038abd08c6 0x1d5c137891f0219 0x860258b88803f 0x2c4c3b1801f0fc6))) (q (q (w 0x1da40da81b10eba 0x118c0058169001a 0x1c3098abd08b2 0x83a005c0010eb2) (w 0x7dc55e845902d2 0x1c0f481b70482 0x1f8c00f400d836a 0x5a40d882b9006e)) (q (w 0x90455e8459102e 0x184c00087590eb6 0x6d400581ef000e 0x1f52018c00d0ebe) (w 0x2c0188257036a 0x116402d80468067 0x1d64019872d11c6 0x343af81b50002)))) (q (q (q (w 0x1cb423b89748067 0xcc11b81730326 0x343af83f10062 0x3600087590bb2) (w 0x246423b80410429 0x235422c834505e2 0x95c00087590bb2 0x2c00380cf02de)) (q (w 0x1a2018c00d0ed2 0x904002806d006e 0x343b480310eb6 0x1bac00581ef0c26) (w 0x99c0734007800e 0x902005c0010eb2 0x6d2006c0ef0286 0x72c0d78691150e))) (q (q (w 0xa9c17882f305ea 0x24340c1809d054a 0x24cc1dd85f50036 0x23443128621005e) (w 0x17640458529000e 0x1a43b480010eb2 0x1132017c00509ba 0x8c2dc80b904ce)) (q (w 0x101400d84df0c2e 0xc453b80548063 0x1764294800704fe 0xbc00280010eb2) (w 0x60a017c00d0e82 0x10242d983f50202 0x14a4137802f05ce 0x343a085d90eb6)))))))) (q (q (q (q (q (q (q (w 0xa9a017c0010eb2 0x99c0e182a30376 0x6c05c86970cea 0x26c02e875f11a6) (w 0x17641378293102a 0x1d8c000875904fe 0x1d040028241005e 0xbe003875b001a)) (q (w 0x9a404e81b5009d 0x1d643b4860d000e 0xbc401440318002 0x6d400b8249009e) (w 0x68c2da85ad0402 0xc40b281010026 0x1c55c87030e0a 0x1da43068529000a))) (q (q (w 0x1f7c3828030802f 0x289c4f680190e06 0x101c00b861b09de 0x117c2318467000e) (w 0x8c0b240178a52 0x130427381010c2a 0x1d8c03480168053 0x11642318169003e)) (q (w 0x1d6c1208005005e 0x5e006874104fe 0x1d8a014c4670051 0x118c0678029003e) (w 0x9fc0038459080e 0x343a08523002e 0xa600087590bb2 0x72c0748b4703f9)))) (q (q (q (w 0xbe29180010eb2 0x2c495804b0ed1 0xb34396802f054e 0xc9c13f800704e2) (w 0x343a081cb002e 0xa400087590bb2 0x9a45a1402f8ec6 0x4c00c81fc8063)) (q (w 0x4c411783008027 0x235448d87ed054e 0xa400b832709ca 0x66c33886d3055e) (w 0x148c0188013005e 0x1c00687410396 0xa600087590bb2 0x30a019c4d302c9))) (q (q (w 0x93435c87031496 0x220403e8a2b0ab6 0x10141aa8029114e 0xbc26082af0066) (w 0x72c29180310026 0x343a080070bb2 0x5c19380010eb2 0x44005892a8027)) (q (w 0x7ec122817b0ed2 0x5c193827f0062 0x43ac85d9129a 0x101c00687410a52) (w 0x4d42ac80070036 0x4600984dd0572 0x24c43b4818f0ebd 0x16e414c829d0c7e))))) (q (q (q (q (w 0x1b9c2fd814d06da 0x19c43eb87df0e3a 0x70c00980170bb2 0x1d040008759038e) (w 0x11543b44029801a 0x1cb42fb82cd02ce 0x4401480ad0046 0x253400b855b09be)) (q (w 0x14a400087590bb2 0x1c00d800d0e82 0x137415c834f06aa 0x14a4003840700aa) (w 0x462008c00d0e82 0x5439680b3015a 0x102422c846708c6 0x1c4a6801105ce))) (q (q (w 0x343a08529002e 0x16cc1fa80328023 0x2b43fc872c802b 0x102423381650047) (w 0x1d042948017002a 0x4400c8197001a 0x17ec3764015800e 0x2c31140298bf2)) (q (w 0x8c33880290b72 0x10141aa84e109ca 0x640cd8015080e 0x1c2ec8011032e) (w 0x1d64006874104fe 0x2e00b83270002 0x19a008c11f0469 0x446a87690222)))) (q (q (q (w 0xde40088187002b 0x343eb86df06b2 0x2c3b18013002e 0x1c00d84070696) (w 0x8e4a887628033 0x61439680390ebd 0x5c00a8abf06f2 0x205413381770026)) (q (w 0x1d042ec800b0ec6 0x15640008759001a 0xd2c00580130046 0x122200ac007080e) (w 0x1764498807f0196 0x25b43ae81850ebe 0xeec1a6836d11aa 0x6438386e70742))) (q (q (w 0x6b400d86710fae 0x1c2038011002a 0x4c00587630696 0x26c0008759001a) (w 0x1d8c0098011102a 0x2052008c34b0016 0x3e42e78293014e 0x17dc3b4815304de)) (q (w 0x7a00ac11f0bea 0x6622c8463019e 0xfc0e18b8f0715 0x6143ae852d010e) (w 0x2cc00c88d30ebe 0x205404d8abf0e5a 0x1d0413f8197035a 0x440008759001a)))))) (q (q (q (q (q (w 0x4c0058763002a 0x2e4858007002e 0xa140cc81e30055 0x9842ec85b911f6) (w 0xa2006c0010eb2 0x2dc130800d09b6 0x1d644ab8007015e 0x3600587570002)) (q (w 0x2ec3ae81f3020d 0x3c23a805f009a 0x4540bb81790142 0xa43ef82850d36) (w 0x48c2dc85f90c32 0x118c22f816911f6 0x176422c840308ce 0x2dc000875904c2))) (q (q (w 0x4605a872d015e 0x187c01380351711 0x16e437685470a96 0x1164201846308be) (w 0x1c1c13086130bb2 0x57412140138052 0x1dc3a082190396 0x18c0df80a3001e)) (q (w 0x15141d7802700ca 0x1d642ec8543074a 0x70444281670002 0xfcc4a782e6802b) (w 0x28400a87df0abe 0xd408b81150226 0x59c01281230252 0x24ac30e8b890852)))) (q (q (q (w 0x1cb413086130026 0x43ac85d9016a 0x19b434c87190e0e 0x2bc05b86710052) (w 0x4e003800b0eae 0x1d5c309802103c1 0x8430f40158016 0x117c2dc86ed0a8e)) (q (w 0x4c3b480150806 0x176413086130052 0x2dc33880010eb2 0x1c0058757015e) (w 0x8ac16d85568027 0x2214013816f0ae6 0x1aea00bc60f0226 0x55c03c80770436))) (q (q (w 0x134400b8195095e 0x44c3b183af0c1e 0x7442ac83b7022e 0x17dc46a8123006a) (w 0x10a43b48167004a 0x119c0f080151712 0x1c1c00983b10742 0x2dc30986710d46)) (q (w 0x1c05a872d015e 0x1d6400587570bb2 0x15642ab40138002 0x5bc16f896d0b96) (w 0xd1410d85830c1e 0x1941838077075e 0x44c00788851602 0x4a40918117022a))))) (q (q (q (q (w 0x24ac0be80a8802f 0x5a00cc5f7050a 0x2e242148167004a 0x98430985f70032) (w 0x176400380b50e5a 0x43ac800b0eae 0x1d5a00bc01302ee 0x17d40d740198042)) (q (w 0x10b42dc801105e2 0x340bc817d0e82 0x117c0da8019050a 0x54201846708c6) (w 0x176400980170ed2 0x43ac82610c26 0x1e003800b0eae 0x65c40a893b0ead))) (q (q (w 0x26aa005c0010eb2 0x2ec443400d88b2 0xbdc57382a108ee 0x2d5c3b440118396) (w 0x1d6430380110027 0x2c9401640118002 0x20c099850901e2 0x72c2ec82ef06d2)) (q (w 0x341978346802b 0x150c17b806d15ce 0x440fb8013048e 0x90430380010eb2) (w 0x1d040f2875d064e 0xeac26880fb0a7a 0x1d5c194895c801b 0x341fe88150016)))) (q (q (q (w 0x1f412380150ebe 0x14642a1819703f6 0x3ec29e87410396 0x794309841709a2) (w 0x43ac875d0756 0x12448587568017 0x2d8422c800b001b 0x2052005c613082e)) (q (w 0x1d7c108875700ba 0x8fc446834b11a6 0x116419382410a76 0x1344309841716c2) (w 0x1164006400b8016 0x36309841716c2 0x14c23d8575100d 0x7340c08ae70f92))) (q (q (w 0x14b41d883c505ee 0x1d041d78ae50ed2 0x2054004816b0caa 0x9043ab83150286) (w 0x43ac8459064e 0x181c3ae800d00ea 0x2c309841716c2 0x2492008c071001b)) (q (w 0xff406a8ae70b7a 0x1d7c0bf88e10876 0x2417b8003075e 0x19543a0800f0ed2) (w 0x50c05e80810112 0x443ab831504de 0x105c005800d0a76 0x90430980010eb2))))))) (q (w 0xec3b44001864e 0x6002800100d2 0x4001c0070ecd 0x1d6c331801c8003) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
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
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h64 h74 h86 h93 h94 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3901 u22 22) u86 86)
  have u67 := (R (R Z3902 u22 22) u86 86)
  have u78 := (R (R (R Z3961 u14 14) u22 22) u86 86)
  have u33 := (R (R Z4003 u22 22) u86 86)
  have u97 := (R (R Z4004 u22 22) u86 86)
  have u39 := (R (R Z4006 u22 22) u86 86)
  have u103 := (R (R Z4007 u22 22) u86 86)
  have u42 := (R (R (R Z4008 u22 22) u86 86) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1526907 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z996 u28 28) u148 148),(R u42 Z2122 42),(R u121 Z3132 121)⟩,⟨(R u7 Z342 7),Z1296,Z2392,Z3352⟩,⟨Z591,(R Z1577 u29 29),Z2613,Z3746⟩,⟨(R u1 Z827 1),Z1828,(R u120 Z2834 120),Z4042⟩⟩,⟨⟨(R u65 Z65 65),Z1129,Z2198,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z401 1),(R (R Z1362 u28 28) u155 155),(R Z2434 u103 103),Z3469⟩,⟨(R (R u78 (R Z699 u74 74) 78) u94 94),Z1597,(R u60 Z2655 60),Z3824⟩,⟨Z879,(R u37 Z1875 37),(R u120 Z2910 120),Z4109⟩⟩,⟨⟨(R Z162 u3 3),(R u71 Z1174 71),(R (R Z2272 u106 106) u124 124),(R (R Z3234 u64 64) u191 191)⟩,⟨Z499,Z1422,(R u57 Z2490 57),Z3559⟩,⟨(R u71 Z746 71),(R Z1654 u94 94),(R u120 Z2692 120),(R (R Z3980 u22 22) u86 86)⟩,⟨Z917,(R u101 Z1933 101),(R u121 Z2938 121),Z4161⟩⟩,⟨⟨(R u78 Z284 78),(R u57 Z1239 57),(R u42 Z2340 42),(R u120 Z3304 120)⟩,⟨(R Z541 u67 67),(R (R u93 Z1496 93) u94 94),Z2551,Z3644⟩,⟨Z790,(R (R Z1759 u97 97) u106 106),(R (R Z2777 u22 22) u56 56),(R (R Z4010 u22 22) u86 86)⟩,⟨Z952,(R u120 Z2051 120),(R u57 Z3013 57),Z952⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1008,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨(R u71 Z361 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2406 u39 39),Z3384⟩,⟨(R Z595 u74 74),(R u93 Z1582 93),(R Z2619 u179 179),Z3754⟩,⟨(R u65 Z843 65),(R (R Z1840 u44 44) u164 164),(R u120 Z2841 120),Z4048⟩⟩,⟨⟨(R Z87 u74 74),(R u7 Z1143 7),Z2214,(R Z3205 u122 122)⟩,⟨(R Z436 u74 74),(R (R Z1366 u28 28) u155 155),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3495⟩,⟨(R (R u78 (R Z704 u74 74) 78) u94 94),Z1608,(R u60 Z2662 60),Z3868⟩,⟨Z892,(R u101 Z1891 101),(R u57 Z2921 57),Z4141⟩⟩,⟨⟨Z179,Z1199,(R u101 Z2304 101),Z3258⟩,⟨Z509,Z1428,(R u57 Z2503 57),Z3601⟩,⟨Z758,(R Z1658 u94 94),(R u37 Z2710 37),Z3987⟩,⟨Z924,(R u101 Z1938 101),(R u121 Z2942 121),Z924⟩⟩,⟨⟨(R u7 Z304 7),(R u57 Z1251 57),(R Z2353 u14 14),Z3317⟩,⟨Z548,Z1513,(R (R Z2563 u58 58) u178 178),Z3661⟩,⟨(R u78 Z797 78),Z1773,(R u120 Z2790 120),(R (R Z4016 u22 22) u86 86)⟩,⟨(R Z964 u67 67),(R u120 Z2056 120),(R u121 Z3037 121),(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨Z35,Z1020,Z2170,(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z366 71),(R (R Z1338 u74 74) u122 122),Z2414,Z3390⟩,⟨Z599,Z1586,Z2643,Z3769⟩,⟨(R u65 Z853 65),Z1853,(R u120 Z2887 120),Z4072⟩⟩,⟨⟨Z154,(R u71 Z1158 71),Z2220,(R (R Z3210 u94 94) u122 122)⟩,⟨Z454,Z1386,Z2463,Z3505⟩,⟨(R u7 Z722 7),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2676,Z3943⟩,⟨Z905,Z1905,(R u57 Z2925 57),Z4147⟩⟩,⟨⟨Z183,(R u120 Z1215 120),(R u101 Z2313 101),Z3262⟩,⟨(R Z519 u3 3),Z1437,(R u121 Z2519 121),Z3608⟩,⟨Z776,(R u42 Z1727 42),(R u101 Z2736 101),Z3994⟩,⟨Z935,Z1957,Z2999,Z935⟩⟩,⟨⟨(R u71 Z320 71),(R u121 Z1270 121),(R u78 Z2371 78),Z3321⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1553,(R Z2588 u122 122),Z3668⟩,⟨Z801,Z1799,(R Z2804 u86 86),Z4026⟩,⟨Z971,(R u57 (R u42 Z2067 42) 57),(R u121 Z3041 121),Z971⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u93 Z1060 93),(R (R Z2191 u44 44) u171 171),Z3168⟩,⟨Z386,Z1352,Z2424,Z3424⟩,⟨(R u93 Z644 93),(R u93 Z1591 93),Z2647,Z3813⟩,⟨Z866,Z1867,(R u120 Z2906 120),Z4078⟩⟩,⟨⟨Z158,(R u71 Z1167 71),Z2256,Z3227⟩,⟨(R Z461 u14 14),Z1391,Z2484,Z3546⟩,⟨(R u71 Z739 71),Z1641,Z2683,Z3953⟩,⟨(R Z912 u86 86),(R u37 Z1910 37),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4153⟩⟩,⟨⟨Z187,(R u120 Z1227 120),Z2329,Z3294⟩,⟨Z526,(R Z1446 u124 124),(R u121 Z2532 121),Z3632⟩,⟨(R Z780 u14 14),(R Z1735 u33 33),Z2753,(R (R Z4000 u22 22) u86 86)⟩,⟨(R Z943 u3 3),Z2029,(R u60 (R u57 Z3003 57) 60),(R Z943 u3 3)⟩⟩,⟨⟨Z334,(R u121 Z1277 121),Z2383,Z3325⟩,⟨Z579,Z1562,(R Z2593 u122 122),Z3691⟩,⟨(R u1 Z814 1),Z1818,Z2824,Z4032⟩,⟨(R (R Z991 u28 28) u148 148),(R u57 Z2080 57),(R u57 Z3110 57),(R (R Z991 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z997,(R u42 Z2124 42),(R u121 Z3136 121)⟩,⟨(R u7 Z343 7),Z1305,Z2394,Z3353⟩,⟨Z592,(R Z1579 u29 29),(R Z2615 u179 179),Z3750⟩,⟨(R u1 Z828 1),Z1831,(R u120 Z2836 120),Z4043⟩⟩,⟨⟨(R u65 Z67 65),(R u7 Z1135 7),Z2201,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z410 u137 137),(R (R Z1363 u28 28) u155 155),Z2435,Z3471⟩,⟨(R (R u78 (R Z701 u74 74) 78) u94 94),Z1598,(R u60 Z2656 60),Z3825⟩,⟨Z880,(R u37 Z1876 37),(R u120 Z2911 120),Z4112⟩⟩,⟨⟨(R Z163 u3 3),Z1177,(R (R Z2273 u106 106) u124 124),(R (R Z3235 u64 64) u191 191)⟩,⟨Z500,Z1423,(R u57 Z2493 57),Z3560⟩,⟨(R u71 Z748 71),(R Z1655 u94 94),Z2700,Z3981⟩,⟨Z919,(R u101 Z1934 101),(R u121 Z2939 121),Z4167⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1244 57),(R u42 Z2341 42),(R u120 Z3305 120)⟩,⟨(R Z544 u67 67),(R (R u93 Z1497 93) u94 94),Z2557,Z3645⟩,⟨Z794,(R (R Z1760 u97 97) u106 106),(R u120 Z2780 120),(R (R Z4011 u22 22) u86 86)⟩,⟨Z954,Z2052,(R u57 Z3014 57),Z954⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1011,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u71 Z362 71),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2408 u39 39),Z3385⟩,⟨(R Z596 u74 74),(R u93 Z1583 93),(R Z2620 u179 179),Z3756⟩,⟨(R u65 Z845 65),(R (R Z1842 u44 44) u164 164),Z2843,Z4049⟩⟩,⟨⟨Z141,(R u7 Z1146 7),Z2217,(R (R Z3206 u94 94) u122 122)⟩,⟨Z443,Z1372,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u7 Z710 7),Z1609,Z2663,Z3940⟩,⟨Z894,(R u101 Z1892 101),(R u57 Z2922 57),Z4142⟩⟩,⟨⟨Z180,(R (R Z1205 u22 22) u56 56),(R u101 Z2307 101),Z3259⟩,⟨Z512,Z1431,(R u57 Z2506 57),Z3602⟩,⟨Z764,Z1712,(R u37 Z2712 37),Z3991⟩,⟨Z926,(R u101 Z1939 101),(R u121 Z2943 121),Z926⟩⟩,⟨⟨(R u7 Z305 7),(R Z1256 u29 29),(R u78 Z2359 78),Z3318⟩,⟨Z551,(R (R (R Z1521 u14 14) u22 22) u29 29),(R (R Z2565 u58 58) u178 178),Z3663⟩,⟨(R u78 Z798 78),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u120 Z2791 120),Z4017⟩,⟨(R Z966 u67 67),(R u120 Z2057 120),(R u121 Z3038 121),(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1021,Z2183,Z3158⟩,⟨(R u71 Z368 71),(R (R (R Z1339 u74 74) u94 94) u122 122),Z2415,Z3412⟩,⟨(R u93 (R u78 Z628 78) 93),Z1588,Z2644,Z3773⟩,⟨(R u65 Z856 65),Z1854,(R u120 Z2890 120),Z4073⟩⟩,⟨⟨Z155,(R u71 Z1161 71),Z2221,Z3211⟩,⟨(R u42 Z455 42),Z1388,Z2464,Z3524⟩,⟨(R u7 Z723 7),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2677,Z3945⟩,⟨Z906,(R u37 Z1906 37),(R u57 Z2926 57),Z4148⟩⟩,⟨⟨Z184,(R u120 Z1217 120),(R u101 Z2317 101),Z3263⟩,⟨Z522,(R Z1442 u124 124),(R u121 Z2523 121),Z3609⟩,⟨Z777,Z1728,(R u101 Z2742 101),Z3997⟩,⟨(R Z938 u3 3),Z2011,(R u60 (R u57 Z3000 57) 60),(R Z938 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1271 121),(R u78 Z2375 78),Z3322⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1558,(R Z2589 u122 122),Z3670⟩,⟨Z803,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2806,Z4027⟩,⟨Z976,(R u57 (R u42 Z2070 42) 57),(R Z3050 u124 124),Z976⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u93 Z1064 93),(R (R Z2193 u44 44) u171 171),Z3178⟩,⟨Z387,Z1353,Z2427,Z3425⟩,⟨(R u78 Z680 78),(R u93 Z1592 93),(R u60 Z2649 60),Z3820⟩,⟨Z868,Z1868,(R u120 Z2907 120),Z4106⟩⟩,⟨⟨Z159,(R u71 Z1169 71),Z2258,Z3231⟩,⟨Z493,Z1392,Z2485,Z3548⟩,⟨(R u71 Z740 71),Z1650,(R u120 Z2685 120),Z3954⟩,⟨(R Z913 u86 86),(R u37 Z1911 37),(R u121 Z2935 121),Z4156⟩⟩,⟨⟨(R Z188 u67 67),(R u120 Z1228 120),(R u42 Z2330 42),(R u120 Z3298 120)⟩,⟨Z529,(R u93 Z1487 93),(R Z2537 u97 97),Z3633⟩,⟨(R u78 Z785 78),Z1750,Z2758,(R (R Z4002 u22 22) u86 86)⟩,⟨Z944,(R (R Z2034 u39 39) u56 56),(R u57 Z3010 57),Z944⟩⟩,⟨⟨(R u7 Z339 7),(R u121 (R u93 Z1279 93) 121),Z2385,Z3327⟩,⟨Z581,Z1563,Z2594,Z3696⟩,⟨(R u1 Z819 1),Z1819,(R (R Z2829 u39 39) u56 56),Z4033⟩,⟨(R (R Z992 u28 28) u148 148),(R u121 Z2102 121),(R u57 Z3111 57),(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z999,(R u42 Z2126 42),(R u121 Z3137 121)⟩,⟨(R u7 Z344 7),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2401,Z3376⟩,⟨(R Z593 u74 74),(R u93 Z1580 93),(R Z2616 u179 179),Z3752⟩,⟨(R Z833 u145 145),Z1837,(R u120 Z2837 120),Z4044⟩⟩,⟨⟨(R u65 Z68 65),(R u7 Z1137 7),Z2203,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z424 65),(R (R Z1364 u28 28) u155 155),Z2437,Z3472⟩,⟨(R (R u78 Z702 78) u94 94),Z1604,Z2657,Z3854⟩,⟨Z884,(R u37 Z1885 37),(R u57 Z2919 57),Z4113⟩⟩,⟨⟨(R Z164 u3 3),Z1182,(R (R Z2275 u106 106) u124 124),(R (R Z3236 u64 64) u191 191)⟩,⟨Z503,Z1425,(R u57 Z2497 57),Z3598⟩,⟨(R u71 Z751 71),(R Z1656 u94 94),(R u37 Z2703 37),Z3982⟩,⟨Z921,(R u101 Z1936 101),(R u121 Z2940 121),Z921⟩⟩,⟨⟨(R u78 Z291 78),(R u57 Z1245 57),Z2343,(R u120 Z3310 120)⟩,⟨Z546,(R (R u93 Z1498 93) u94 94),Z2560,Z3647⟩,⟨(R u78 Z795 78),(R (R Z1763 u97 97) u106 106),(R u120 Z2781 120),(R (R Z4012 u22 22) u86 86)⟩,⟨Z958,(R u120 Z2054 120),(R u57 Z3015 57),Z958⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1017,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u71 Z363 71),(R (R Z1336 u94 94) u122 122),Z2409,Z3386⟩,⟨Z597,Z1584,Z2641,Z3757⟩,⟨(R u65 Z847 65),(R (R Z1843 u44 44) u164 164),Z2850,Z4067⟩⟩,⟨⟨Z152,(R u7 Z1148 7),Z2218,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u42 Z444 42),Z1373,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3501⟩,⟨(R u7 Z713 7),Z1614,(R u60 Z2667 60),(R (R Z3941 u22 22) u86 86)⟩,⟨Z899,(R u101 Z1901 101),(R u57 Z2923 57),Z4145⟩⟩,⟨⟨Z181,(R (R Z1206 u22 22) u56 56),(R u101 Z2310 101),Z3260⟩,⟨(R Z514 u3 3),Z1432,(R Z2511 u33 33),Z3603⟩,⟨Z768,(R u42 Z1723 42),(R u101 Z2729 101),Z3992⟩,⟨Z928,(R u101 Z1940 101),(R u121 Z2944 121),Z928⟩⟩,⟨⟨(R u7 Z314 7),(R u121 Z1265 121),(R u78 Z2365 78),Z3319⟩,⟨Z557,(R (R (R Z1524 u14 14) u22 22) u29 29),(R (R Z2566 u58 58) u178 178),Z3665⟩,⟨(R u78 Z799 78),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u120 Z2793 120),Z4019⟩,⟨(R Z969 u67 67),(R Z2059 u103 103),(R u121 Z3039 121),(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1022,Z2185,Z3166⟩,⟨(R u71 Z369 71),(R (R (R Z1340 u74 74) u94 94) u122 122),Z2418,Z3415⟩,⟨(R u93 (R u78 Z631 78) 93),Z1589,Z2645,Z3810⟩,⟨Z859,Z1865,(R u120 Z2893 120),Z4074⟩⟩,⟨⟨Z156,(R u71 Z1163 71),Z2222,Z3225⟩,⟨(R u42 Z456 42),Z1389,Z2482,Z3525⟩,⟨(R u7 Z725 7),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2679 120),Z3948⟩,⟨Z910,(R u37 Z1907 37),(R u57 Z2927 57),Z4151⟩⟩,⟨⟨Z185,Z1225,(R u101 Z2320 101),(R u120 Z3292 120)⟩,⟨Z523,(R Z1444 u124 124),(R u121 Z2525 121),Z3610⟩,⟨Z778,(R u42 Z1729 42),(R u101 Z2745 101),Z3998⟩,⟨(R Z940 u3 3),Z2022,(R u60 (R u57 Z3001 57) 60),(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 (R u93 Z1274 93) 121),(R Z2376 u106 106),Z3323⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1559,(R Z2591 u122 122),Z3689⟩,⟨Z804,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2817,Z4028⟩,⟨Z982,(R u57 (R u42 Z2074 42) 57),Z3105,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u93 Z1067 93),(R (R Z2194 u44 44) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z389 1),Z1355,(R Z2430 u103 103),Z3427⟩,⟨(R u78 Z682 78),(R u93 Z1594 93),Z2650,Z3821⟩,⟨Z873,Z1869,(R u120 Z2908 120),Z4107⟩⟩,⟨⟨Z160,(R u71 Z1171 71),Z2267,(R (R Z3232 u64 64) u191 191)⟩,⟨Z496,Z1393,Z2486,Z3551⟩,⟨(R u71 Z742 71),Z1652,(R u120 Z2686 120),Z3958⟩,⟨(R Z915 u86 86),(R u37 Z1913 37),(R u121 Z2936 121),Z4157⟩⟩,⟨⟨(R Z190 u67 67),(R Z1229 u86 86),Z2332,(R u120 Z3299 120)⟩,⟨Z535,(R (R u93 Z1494 93) u94 94),Z2541,Z3635⟩,⟨(R u78 Z787 78),Z1754,Z2770,(R (R Z4005 u22 22) u86 86)⟩,⟨Z945,(R (R Z2035 u39 39) u56 56),(R u57 Z3011 57),Z945⟩⟩,⟨⟨(R u7 Z340 7),(R u121 (R u93 Z1280 93) 121),Z2388,Z3328⟩,⟨Z582,Z1571,Z2600,Z3742⟩,⟨(R u1 Z821 1),Z1822,(R (R Z2830 u39 39) u56 56),Z4035⟩,⟨(R (R Z994 u28 28) u148 148),(R u121 Z2106 121),(R u57 Z3116 57),(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1007,(R u42 Z2135 42),(R u121 (R u93 Z3138 93) 121)⟩,⟨(R Z360 u136 136),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2404 u39 39),Z3382⟩,⟨(R Z594 u74 74),(R u93 Z1581 93),(R Z2618 u179 179),Z3753⟩,⟨(R u65 Z840 65),(R (R Z1839 u44 44) u164 164),(R u120 Z2839 120),Z4045⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1139 7),Z2209,Z3198⟩,⟨(R u65 Z431 65),(R (R Z1365 u28 28) u155 155),Z2439,Z3488⟩,⟨(R (R u78 (R Z703 u74 74) 78) u94 94),Z1606,(R u60 Z2661 60),Z3866⟩,⟨(R Z887 u22 22),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2920 57),Z4140⟩⟩,⟨⟨Z178,Z1187,(R u37 Z2278 37),Z3257⟩,⟨Z505,Z1426,(R u57 Z2499 57),Z3599⟩,⟨Z754,Z1657,(R u37 Z2706 37),Z3984⟩,⟨Z922,(R u101 Z1937 101),(R u121 Z2941 121),Z922⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R u57 Z1250 57),(R u42 Z2346 42),(R Z3313 u124 124)⟩,⟨Z547,(R u93 Z1499 93),(R (R Z2562 u58 58) u178 178),Z3651⟩,⟨(R u78 Z796 78),Z1765,Z2784,(R (R Z4015 u22 22) u86 86)⟩,⟨Z961,Z2055,(R u121 Z3036 121),Z961⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1018,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z365 71),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2411,Z3388⟩,⟨(R Z598 u74 74),Z1585,Z2642,Z3767⟩,⟨(R u65 Z849 65),(R (R Z1844 u44 44) u164 164),(R Z2858 u103 103),Z4071⟩⟩,⟨⟨Z153,(R u7 Z1149 7),Z2219,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u42 Z450 42),Z1384,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3503⟩,⟨(R u7 Z714 7),Z1620,(R u120 Z2674 120),Z3942⟩,⟨Z904,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2924 57),Z4146⟩⟩,⟨⟨Z182,Z1213,(R u101 Z2311 101),Z3261⟩,⟨(R Z515 u3 3),Z1434,(R u121 Z2516 121),Z3604⟩,⟨Z775,(R u42 Z1726 42),(R u101 Z2732 101),Z3993⟩,⟨Z932,(R u101 Z1941 101),(R (R u121 Z2945 121) u122 122),Z932⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 (R u93 Z1268 93) 121),(R u78 Z2370 78),Z3320⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R Z2567 u58 58) u178 178),Z3666⟩,⟨(R u78 Z800 78),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2796,Z4022⟩,⟨Z970,Z2064,(R u121 Z3040 121),Z970⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1047 u5 5) u22 22) u29 29),Z2188,Z3167⟩,⟨(R u71 Z370 71),Z1341,Z2420,Z3417⟩,⟨(R u93 (R u78 Z635 78) 93),(R u93 Z1590 93),Z2646,Z3811⟩,⟨Z864,Z1866,(R u120 Z2896 120),Z4077⟩⟩,⟨⟨Z157,(R u71 Z1165 71),Z2254,Z3226⟩,⟨(R u42 Z460 42),Z1390,Z2483,Z3545⟩,⟨(R u71 Z736 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2680 120),Z3952⟩,⟨(R Z911 u86 86),(R u37 Z1908 37),(R u57 Z2928 57),Z4152⟩⟩,⟨⟨Z186,(R u120 Z1226 120),Z2325,Z3293⟩,⟨Z525,(R Z1445 u124 124),(R u121 Z2529 121),Z3613⟩,⟨(R Z779 u14 14),(R u42 Z1732 42),Z2748,(R (R Z3999 u22 22) u86 86)⟩,⟨(R Z942 u3 3),Z2026,(R u60 (R u57 Z3002 57) 60),(R Z942 u3 3)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1276 121),Z2382,Z3324⟩,⟨Z577,Z1560,(R Z2592 u122 122),Z3690⟩,⟨Z811,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2821,Z4029⟩,⟨Z989,(R u57 Z2076 57),(R u57 Z3106 57),Z989⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1072 u69 69) u86 86),(R (R Z2195 u44 44) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z396 1),Z1358,(R Z2432 u103 103),Z3430⟩,⟨(R u78 Z687 78),(R u93 Z1595 93),Z2651,Z3823⟩,⟨Z878,Z1870,(R u120 Z2909 120),Z4108⟩⟩,⟨⟨Z161,(R u71 Z1172 71),(R (R Z2270 u106 106) u124 124),(R (R Z3233 u64 64) u191 191)⟩,⟨Z497,Z1421,Z2487,Z3555⟩,⟨(R u71 Z745 71),(R Z1653 u94 94),Z2689,Z3959⟩,⟨(R Z916 u86 86),(R u101 Z1932 101),(R u121 Z2937 121),Z4160⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z1235,(R u42 Z2335 42),Z3300⟩,⟨Z538,(R (R u93 Z1495 93) u94 94),Z2547,Z3641⟩,⟨(R u78 Z788 78),Z1757,(R (R Z2776 u22 22) u56 56),(R (R Z4009 u22 22) u86 86)⟩,⟨Z948,(R u120 Z2049 120),(R u57 Z3012 57),Z948⟩⟩,⟨⟨(R u7 Z341 7),Z1288,Z2389,Z3351⟩,⟨Z589,Z1572,Z2606,Z3745⟩,⟨(R u1 Z825 1),Z1825,(R u120 Z2833 120),Z4038⟩,⟨(R (R Z995 u28 28) u148 148),(R (R Z2112 u97 97) u106 106),(R u57 Z3117 57),(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
