import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2264376 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473789) (lf 155653) (lf 155653)) (lf 24741763391493) (lf 8486466157489704943750) (lf 69826572574767)) (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (lf 11068262641749675245580) (lf 101553901283135817486237712) (lf 208915397443676)) (node (node (lf 30238247673875) (lf 126456320278586) (lf 30238247673875) (lf 30238247673875)) (lf 132504104607917) (lf 1810525) (lf 3277083)) (node (lf 6375596059) (lf 69823350956087) (lf 1603340847951921220) (lf 3178833))) (node (node (node (lf 4630585349) (lf 425991) (lf 4630585349) (lf 4630585349)) (lf 30239724216359) (lf 114362699792520) (lf 8855513644349823500462)) (node (node (lf 1187857) (lf 13892911144) (lf 1187857) (lf 1187857)) (lf 8707709974640019669132) (lf 5839151123) (lf 140203773386943)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 169328347856932) (lf 121510666272924) (lf 3309867)) (node (lf 35736342749209) (lf 140200686117039) (lf 130857387475110) (lf 3490139))) (node (node (node (lf 7231862348606289805445) (lf 14362402902) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707362447494) (lf 7315497029) (lf 132507124990160)) (node (node (lf 14027202705) (lf 12214255668) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 1761367) (lf 3457285)) (node (node (lf 10268876937) (lf 14362001487) (lf 10268876937) (lf 10268876937)) (lf 104465886920854) (lf 123710025162911) (lf 3424567)) (node (lf 123705863954589) (lf 1441187619047604256) (lf 7449960547) (lf 3457381))) (node (node (node (lf 79790579942186610048679940) (lf 10201096216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879653543) (lf 647239) (lf 8523800679)) (node (node (lf 3556941843) (lf 13087719478) (lf 3556941843) (lf 3556941843)) (lf 35737416572945) (lf 5973401625) (lf 3260687)) (node (node (lf 88521223397525) (lf 131956831289446) (lf 88521223397525) (lf 88521223397525)) (lf 104466222637210) (lf 12986944727638820388896) (lf 3522881)) (node (lf 2617548835) (lf 5167980613) (lf 7584194605) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (lf 2751766533) (lf 57729796874311) (lf 110621361578709332567638062)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (lf 97318390292645) (lf 114912724066449) (lf 208915397443676)) (node (node (lf 47832447000599) (lf 13087801408) (lf 47832447000599) (lf 47832447000599)) (lf 132504104607889) (lf 6241869853) (lf 3178785)) (node (lf 10805829787) (lf 34638576148511) (lf 1603340847951675428) (lf 3391829))) (node (node (node (lf 4630683653) (lf 12482723847) (lf 4630683653) (lf 4630683653)) (lf 56628540203047) (lf 1695949) (lf 1974385)) (node (node (lf 3288473609) (lf 131952670539816) (lf 3288473609) (lf 3288473609)) (lf 3288719399) (lf 6241804357) (lf 140203706269886)) (node (node (lf 18143619768329) (lf 15435874371) (lf 18143619768329) (lf 18143619768329)) (lf 169328347742228) (lf 69825498701911) (lf 3457325)) (node (lf 53328528777241) (lf 140200551866551) (lf 7047274537) (lf 3277151))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 22542605918217) (lf 14832771277) (lf 132506990543024)) (node (node (lf 1812111379) (lf 1597492) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 103367511432038939215151126) (lf 3383707)) (node (node (lf 10404224882845128286226) (lf 15436734566) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499305) (lf 140202699579551) (lf 3359035)) (node (lf 88521223381137) (lf 12953559217) (lf 16040960235) (lf 3408231))) (node (node (node (lf 110510650499205) (lf 13892780056) (lf 110510650499205) (lf 110510650499205)) (lf 1400875) (lf 1695943) (lf 7986798647)) (node (node (lf 1677893637) (lf 117659958689846) (lf 1677893637) (lf 1677893637)) (lf 91880723694654925561987088) (lf 6510288969) (lf 3277077)) (node (lf 6936696433977169445004) (lf 106115557187757) (lf 123709958095008) (lf 3342663)) (node (lf 6644097059) (lf 630853) (lf 892973) (lf 3391859)))) (node (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (lf 95119098552483) (lf 99135164195684672269221896) (lf 132507192090799)) (node (node (lf 9961593105864873607174) (lf 11274715176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915460059301) (lf 132506252353737) (lf 69826975096895)) (node (node (lf 84023517438318590189256710) (lf 117660629778496) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959857203) (lf 6510321741) (lf 3309863)) (node (lf 10671579287) (lf 69823216672799) (lf 108203214782563847118798918) (lf 3539285))) (node (node (node (lf 11074084997) (lf 1105987) (lf 11074084997) (lf 11074084997)) (lf 127004935774371) (lf 1925339) (lf 62129856716849)) (node (node (lf 5436219409) (lf 102266124582956) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 6241853461) (lf 3252619)) (node (node (lf 10330573015638421454868) (lf 17046683715) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437260579116744491030) (lf 69825364418591) (lf 3375413)) (node (lf 53328528744465) (lf 140200551833759) (lf 7584161865) (lf 3408225))) (node (node (node (lf 1368199) (lf 17046757502) (lf 1368199) (lf 1368199)) (lf 26940786647049) (lf 15906480325) (lf 974899)) (node (node (lf 10134659219) (lf 14362001460) (lf 10134659219) (lf 10134659219)) (lf 35737416622121) (lf 122609976533143) (lf 3326217)) (node (node (lf 102814874558611) (lf 17047347326) (lf 102814874558611) (lf 102814874558611)) (lf 1384601) (lf 1843297) (lf 3277119)) (node (lf 123705863938193) (lf 565315) (lf 1941613) (lf 3539303))) (node (node (node (lf 110512261243017) (lf 131951596797976) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431523) (lf 53331750395977) (lf 1007723)) (node (node (lf 3556941829) (lf 139650191573046) (lf 3556941829) (lf 3556941829)) (lf 106114751783085) (lf 1794139) (lf 3326231)) (node (lf 8117414157133615890572) (lf 105565801250972) (lf 843875) (lf 3457353)) (node (lf 11476983971) (lf 1630279) (lf 132507057627309) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 10470088732) (lf 1089541) (lf 1089541)) (lf 94569275629700) (lf 114912455614601) (lf 140203773485287)) (node (node (lf 1302663) (lf 11274838056) (lf 1302663) (lf 1302663)) (lf 6936768500368374268044) (lf 8855378520966094717072) (lf 14093884496544902398014)) (node (node (lf 118209782145171) (lf 139650862661696) (lf 118209782145171) (lf 118209782145171)) (lf 3691405347) (lf 6241755165) (lf 3457321)) (node (lf 14966579351) (lf 106115691405487) (lf 131407143297191) (lf 3473751))) (node (node (node (lf 13221601413) (lf 1695751) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 6241787981) (lf 13577312605488510795824)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 1531274456747098132) (lf 3326211)) (node (node (lf 10268893333) (lf 123158724870216) (lf 10268893333) (lf 10268893333)) (lf 11437512784544503480342) (lf 123710025195735) (lf 3506485)) (node (lf 87046200935750735069642768) (lf 35738356162593) (lf 1925227) (lf 3539297))) (node (node (node (lf 40134925950981) (lf 10200973336) (lf 40134925950981) (lf 40134925950981)) (lf 89464347790445215167578120) (lf 15906480269) (lf 811091)) (node (node (lf 1220629) (lf 17046683700) (lf 1220629) (lf 1220629)) (lf 26941055115281) (lf 122060220711062) (lf 3326221)) (node (node (lf 981886983952621714) (lf 139652339056726) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957909018) (lf 53332287299617) (lf 3408193)) (node (lf 123708011454609) (lf 1614019) (lf 7315742765) (lf 3309935))) (node (node (node (lf 9887797112474236461060) (lf 100066027552796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 129205167055019) (lf 53331750363153) (lf 8523833435)) (node (node (lf 85772108734610) (lf 12482895930) (lf 85772108734610) (lf 85772108734610)) (lf 106114751766697) (lf 14967087323) (lf 3473689)) (node (lf 4228128799) (lf 35738356244511) (lf 6913024035) (lf 3195211)) (node (lf 2751766563) (lf 98531217821735768159698950) (lf 62129856929895) (lf 3375485))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506557) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020234789) (lf 1646665) (lf 69826438324327)) (node (node (lf 112710479126669) (lf 13892812828) (lf 112710479126669) (lf 112710479126669)) (lf 11068532859376786292772) (lf 101553901350691461298487312) (lf 25502367852)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 132503030833297) (lf 6510321755) (lf 3326235)) (node (lf 4228112407) (lf 69823350956079) (lf 1603340847951921188) (lf 3211601))) (node (node (node (lf 2483134469) (lf 1105972) (lf 2483134469) (lf 2483134469)) (lf 56628003282983) (lf 114362699776136) (lf 9372026984762365821102)) (node (node (lf 1140957193) (lf 117659019165736) (lf 1140957193) (lf 1140957193)) (lf 8707709976289488437388) (lf 6241853523) (lf 17114710238)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 169328347856916) (lf 1826911) (lf 3375405)) (node (lf 53328528793625) (lf 140200686117023) (lf 130857387475110) (lf 3162463))) (node (node (node (lf 1105927) (lf 15033171975) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 5167947789) (lf 132507124990128)) (node (node (lf 7674638256168252833928) (lf 12482723892) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 52232641372183) (lf 3482023)) (node (node (lf 10805780617) (lf 14362992726) (lf 10805780617) (lf 10805780617)) (lf 12953510041) (lf 140202833862815) (lf 3473719)) (node (lf 106113677910169) (lf 175926222913568) (lf 7449960491) (lf 3506533))) (node (node (node (lf 79791760533807327459983364) (lf 13087473688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11342766217) (lf 778319) (lf 8523800663)) (node (node (lf 29139004497941) (lf 109963377180726) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446953) (lf 53332287348809) (lf 3293455)) (node (node (lf 88521223397517) (lf 139653412798566) (lf 88521223397517) (lf 88521223397517)) (lf 855787295844155546) (lf 123710025212113) (lf 3547567)) (node (lf 2885984291) (lf 598085) (lf 7584194637) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (lf 29140078338053) (lf 57729796874309) (lf 110621361574202983892762670)) (node (node (lf 918828891648401540) (lf 131951865233436) (lf 918828891648401540) (lf 918828891648401540)) (lf 103915728511147) (lf 132506252353741) (lf 25502253148)) (node (node (lf 47832446984211) (lf 109964048269376) (lf 47832446984211) (lf 47832446984211)) (lf 7084346957107568115856) (lf 6510321741) (lf 3424547)) (node (lf 10805829783) (lf 69823216705591) (lf 1892455) (lf 3424597))) (node (node (node (lf 4630814725) (lf 12483354682) (lf 4630814725) (lf 4630814725)) (lf 88858040197222780681601030) (lf 1794253) (lf 62129856946225)) (node (node (lf 5435957257) (lf 139649252048936) (lf 5435957257) (lf 5435957257)) (lf 4228259887) (lf 6241804309) (lf 3187075)) (node (node (lf 18143619751945) (lf 15436636262) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 53332690001951) (lf 3522861)) (node (lf 35736342732817) (lf 140200551866543) (lf 62129454243913) (lf 3318163))) (node (node (node (lf 581639) (lf 16107044871) (lf 581639) (lf 581639)) (lf 57727112241189) (lf 15906513101) (lf 1007735)) (node (node (lf 3422724115) (lf 13422362676) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 103367511405016791359471638) (lf 3178761)) (node (node (lf 10404368998033204142098) (lf 16107044943) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1499289) (lf 8265145767599913156766) (lf 3391803)) (node (lf 106113677893785) (lf 12953559201) (lf 15906726059) (lf 3424615))) (node (node (node (lf 110512261111941) (lf 117657945423896) (lf 110512261111941) (lf 110512261111941)) (lf 10994520702001000833058) (lf 1827023) (lf 7986667575)) (node (node (lf 3556974613) (lf 123157516910646) (lf 3556974613) (lf 3556974613)) (lf 91882494582086001678942224) (lf 6510288921) (lf 3211543)) (node (lf 8117288054694580748428) (lf 106115557187741) (lf 1013431976714698912) (lf 3375433)) (node (lf 6644129827) (lf 565253) (lf 7315497005) (lf 3424627)))) (node (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (lf 95119098552453) (lf 99135754527523827993837576) (lf 140203907735783)) (node (node (lf 1187975) (lf 100066832859176) (lf 1187975) (lf 1187975)) (lf 130303739125925) (lf 123709085524113) (lf 69826438225983)) (node (node (lf 84023517546408279781031942) (lf 123158187999296) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3557187619) (lf 6510321693) (lf 3375401)) (node (lf 12819095707) (lf 96114251527134608856825886) (lf 108203214782563847118798886) (lf 3359063))) (node (node (node (lf 13221568645) (lf 1597575) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 1053962173398220994) (lf 13577312605488510992464)) (node (node (lf 10805715085) (lf 105564659515436) (lf 10805715085) (lf 10805715085)) (lf 4228243495) (lf 5973254165) (lf 3260675)) (node (node (lf 10330573011789929414664) (lf 17047249022) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512784544503578662) (lf 105784551419033653416149022) (lf 3391797)) (node (lf 53330676293657) (lf 7084410014100092207262) (lf 7584161833) (lf 3440993))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 57727112224777) (lf 13758931085) (lf 1007715)) (node (node (lf 10403094675) (lf 15033172020) (lf 10403094675) (lf 10403094675)) (lf 62125695688745) (lf 14899929286) (lf 3178765)) (node (node (lf 120409073885339) (lf 123159664394326) (lf 120409073885339) (lf 120409073885339)) (lf 105565331456152) (lf 53332690051105) (lf 3309887)) (node (lf 123708011454621) (lf 581699) (lf 7584194667) (lf 3359083))) (node (node (node (lf 6198790635083801870468) (lf 139648178307096) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129204227498147) (lf 62128917192781) (lf 1007707)) (node (node (lf 83417800140907063963435012) (lf 105565599039546) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 132503030849709) (lf 6376104027) (lf 3375385)) (node (lf 1302559) (lf 1564735) (lf 876643) (lf 3490121)) (node (lf 93469629776035) (lf 56630687899719) (lf 131957302051020) (lf 3449251)))) (node (node (node (node (lf 872488965) (lf 11274616839) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 114362699792580) (lf 140203773485231)) (node (node (lf 1433759) (lf 13087604776) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 712787) (lf 14093884496544365527102)) (node (node (lf 118209782210711) (lf 13422362691) (lf 118209782210711) (lf 118209782210711)) (lf 3691405331) (lf 123709890977949) (lf 3506473)) (node (lf 14966841503) (lf 106115691405471) (lf 15973802182) (lf 3490135))) (node (node (node (lf 11074183301) (lf 1105999) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 7315529805) (lf 13577312605488242360368)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 1531272257321074708) (lf 3350935)) (node (node (lf 10805780631) (lf 126457259802696) (lf 10805780631) (lf 10805780631)) (lf 12819292327) (lf 140202833862875) (lf 3522869)) (node (lf 87046201075363972919820304) (lf 1441187619047604256) (lf 7449976939) (lf 3375461))) (node (node (node (lf 22541666230281) (lf 100065759117336) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 811059)) (node (node (lf 29138736029715) (lf 102266795671606) (lf 29138736029715) (lf 29138736029715)) (lf 62125695672361) (lf 122060220711062) (lf 3162383)) (node (node (lf 1286173) (lf 126458870415456) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 12986944728738600517712) (lf 3440961)) (node (lf 7084274890716363292816) (lf 1630403) (lf 7315742765) (lf 3375473))) (node (node (node (lf 9887797121270329483268) (lf 102265050841116) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 62127843385361) (lf 8523833403)) (node (node (lf 83572884127876) (lf 13893058618) (lf 83572884127876) (lf 83572884127876)) (lf 97318390276241) (lf 14832853147) (lf 3490073)) (node (lf 6375612447) (lf 69823350956091) (lf 7047241797) (lf 3244363)) (node (lf 29140078338083) (lf 127008023060679) (lf 69826572574827) (lf 3391869))))) (node (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (lf 29139809902597) (lf 44535120453701) (lf 69826438291503)) (node (node (lf 112711552868493) (lf 117658213859356) (lf 112711552868493) (lf 112711552868493)) (lf 11068532859376786292748) (lf 123709085556937) (lf 25502367836)) (node (node (lf 30238650343447) (lf 139650460008506) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607913) (lf 6510321755) (lf 3391773)) (node (lf 6375596055) (lf 69823350956063) (lf 1603338648525766692) (lf 3342673))) (node (node (node (lf 4630618117) (lf 12214255623) (lf 4630618117) (lf 4630618117)) (lf 56628540153895) (lf 745549) (lf 9372026984762097385646)) (node (node (lf 2214731789) (lf 123156577386536) (lf 2214731789) (lf 2214731789)) (lf 1433647) (lf 5973368901) (lf 17114710206)) (node (node (lf 18143619768341) (lf 15033172035) (lf 18143619768341) (lf 18143619768341)) (lf 1387137825643986964) (lf 69825498701915) (lf 3391789)) (node (lf 53330676293663) (lf 105015911309487) (lf 7584161895) (lf 3211615))) (node (node (node (lf 73735) (lf 15033491552) (lf 73735) (lf 73735)) (lf 1384489) (lf 7315628109) (lf 1085498367919390896)) (node (node (lf 1204243) (lf 12885426228) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 103367511432038939215151174) (lf 3514795)) (node (node (lf 720660063086346376) (lf 15033172047) (lf 720660063086346376) (lf 720660063086346376)) (lf 1581239) (lf 140202699612375) (lf 3506487)) (node (lf 123705863954585) (lf 12953575613) (lf 7181459499) (lf 3539301))) (node (node (node (lf 79791760605864921497911300) (lf 109961363914776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879653513) (lf 909391) (lf 8523800631)) (node (node (lf 1946361877) (lf 12214460470) (lf 1946361877) (lf 1946361877)) (lf 62125695639569) (lf 53332287348761) (lf 3326223)) (node (node (lf 121506840682651) (lf 139654083887216) (lf 121506840682651) (lf 121506840682651)) (lf 103366643761306) (lf 123709958095056) (lf 3211591)) (node (lf 2886000675) (lf 4899512325) (lf 7584194605) (lf 3539313)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (lf 3557138469) (lf 44535120437257) (lf 132507192090855)) (node (node (lf 385041) (lf 139648446742556) (lf 385041) (lf 385041)) (lf 97318390292621) (lf 123709085556881) (lf 2089087)) (node (node (lf 47832447049751) (lf 12885549120) (lf 47832447049751) (lf 47832447049751)) (lf 8855301943827497287824) (lf 794717) (lf 3211559)) (node (lf 12819112095) (lf 69823216705583) (lf 61029808365639) (lf 3473749))) (node (node (node (lf 78582687194285503361908741) (lf 12885426183) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 88859811084653856798556166) (lf 1925325) (lf 62129856913489)) (node (node (lf 3288604689) (lf 11543150636) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 5570600981) (lf 3195139)) (node (node (lf 48930482233353) (lf 16107044931) (lf 48930482233353) (lf 48930482233353)) (lf 34638307581975) (lf 69825498701855) (lf 3178801)) (node (lf 53330676293661) (lf 140200551866527) (lf 62129454243881) (lf 3342687))) (node (node (node (lf 1122439) (lf 16107233392) (lf 1122439) (lf 1122439)) (lf 57727649128487) (lf 14027432077) (lf 974947)) (node (node (lf 1812127763) (lf 647220) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 103367511432038939215052822) (lf 3211529)) (node (node (lf 10404369013426501156891) (lf 16107823216) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 1581225) (lf 9371954918371161129118) (lf 3440955)) (node (lf 123705863938201) (lf 12953460897) (lf 16040943787) (lf 3457383))) (node (node (node (lf 110511187435657) (lf 123155503644696) (lf 110511187435657) (lf 110511187435657)) (lf 10994736874783114616866) (lf 1958095) (lf 13798732086115580952630)) (node (node (lf 29139004465157) (lf 126456051843126) (lf 29139004465157) (lf 29139004465157)) (lf 91882494649641645491191824) (lf 5973286937) (lf 3227927)) (node (lf 8117414157133615939732) (lf 103916399599773) (lf 123709957996704) (lf 3408201)) (node (lf 87650737709102135901454371) (lf 109964384813188) (lf 7315497005) (lf 3539315)))) (node (node (node (node (lf 1597603) (lf 10200743943) (lf 1597603) (lf 1597603)) (lf 94569275629730) (lf 99135754527527676485877768) (lf 132507192058031)) (node (node (lf 1302673) (lf 102265856147496) (lf 1302673) (lf 1302673)) (lf 130304007577765) (lf 132505178546321) (lf 14093884496544902529118)) (node (node (lf 118207768879251) (lf 126456722931776) (lf 118207768879251) (lf 118207768879251)) (lf 3557187603) (lf 761933) (lf 3408169)) (node (lf 14966579355) (lf 96114251522628260181950494) (lf 108203214755541699262988326) (lf 3408215))) (node (node (node (lf 10000375941) (lf 13422362631) (lf 10000375941) (lf 10000375941)) (lf 127005875314855) (lf 1679437) (lf 13577312605488510992432)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (lf 7449468967) (lf 6241689621) (lf 3285391)) (node (node (lf 10330573015638421454856) (lf 13422420040) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512784544503578646) (lf 105785658228184424664121374) (lf 3424565)) (node (lf 53330676293649) (lf 9371810785588483047582) (lf 7047028777) (lf 3490145))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 15906611405) (lf 1007699)) (node (node (lf 10403111059) (lf 15435874356) (lf 10403111059) (lf 10403111059)) (lf 62126769446959) (lf 14899929238) (lf 3195149)) (node (node (lf 102815008776339) (lf 126458199326806) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 53332690018337) (lf 3350935)) (node (lf 106113677861009) (lf 680003) (lf 7584194667) (lf 3211631))) (node (node (node (lf 7379454317793297612932) (lf 92369446043676) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 129205167038635) (lf 62127843418129) (lf 1007675)) (node (node (lf 86321931657363) (lf 12482797626) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849705) (lf 6376087579) (lf 3408153)) (node (lf 2214846491) (lf 35738356244535) (lf 811043) (lf 3539273)) (node (lf 1351717) (lf 98530627489893313900199942) (lf 130307833036972) (lf 3187075)))) (node (node (node (node (lf 1409359877) (lf 11275395112) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 936859236700815496) (lf 140203773452463)) (node (node (lf 1695903) (lf 109962437656616) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 745555) (lf 14093884494345342271550)) (node (node (lf 6715326495144419672198) (lf 13423370312) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840803) (lf 123709890863261) (lf 3522857)) (node (lf 1318945) (lf 140200686117051) (lf 15973802150) (lf 3539287))) (node (node (node (lf 13221666949) (lf 1695879) (lf 13221666949) (lf 13221666949)) (lf 6715398561535624495238) (lf 5436448781) (lf 13577312604388730732592)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 1531274456344330260) (lf 3416479)) (node (node (lf 10268893321) (lf 131954818023496) (lf 10268893321) (lf 10268893321)) (lf 12819292311) (lf 123710025195679) (lf 3359031)) (node (lf 88521357631641) (lf 175926223028272) (lf 7315742819) (lf 3391845))) (node (node (node (lf 40134926016521) (lf 102264782405656) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331929608) (lf 1695823) (lf 679987)) (node (node (lf 1677893651) (lf 105565330604086) (lf 1677893651) (lf 1677893651)) (lf 35737416605713) (lf 6510288983) (lf 3211535)) (node (node (lf 10478164982626875818004) (lf 131956428636256) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 855787295844155546) (lf 12986944728738600517664) (lf 3473729)) (node (lf 8264866511433774596240) (lf 1613893) (lf 925805) (lf 3408241))) (node (node (node (lf 9887797121271134814221) (lf 105563585773596) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 1053944579064422562) (lf 62128917192721) (lf 8255266875)) (node (node (lf 85772108734596) (lf 117660227125306) (lf 85772108734596) (lf 85772108734596)) (lf 132503030833321) (lf 14967070875) (lf 3522841)) (node (lf 2080595991) (lf 35738356211759) (lf 7315726405) (lf 3260747)) (node (lf 3557072931) (lf 7896134315035445444742) (lf 69826572574823) (lf 3416479))))) (node (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (lf 3557105701) (lf 40136939708425) (lf 110620845065368920025317422)) (node (node (lf 95118293049477) (lf 123155772080156) (lf 95118293049477) (lf 95118293049477)) (lf 11068532859376786243596) (lf 132505178579145) (lf 208915397443676)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 132503030800529) (lf 761947) (lf 3440925)) (node (lf 6375858207) (lf 34638576148527) (lf 1603340847549022244) (lf 3375445))) (node (node (node (lf 2483200005) (lf 12214919222) (lf 2483200005) (lf 2483200005)) (lf 56628540137507) (lf 12175328519692063703106) (lf 9372022478413690945710)) (node (node (lf 2214731785) (lf 126455112319016) (lf 2214731785) (lf 2214731785)) (lf 3288719403) (lf 5973368853) (lf 17114579134)) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (lf 1387137825643986964) (lf 53332690034719) (lf 3440941)) (node (lf 35736342732825) (lf 105015911309471) (lf 7047274569) (lf 3244383))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 26940786663461) (lf 14027432133) (lf 132507124760752)) (node (node (lf 1543675923) (lf 548916) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 103366625961301253300994070) (lf 3547567)) (node (node (lf 1269787) (lf 15435874383) (lf 1269787) (lf 1269787)) (lf 12282306713) (lf 140202699612319) (lf 3522871)) (node (lf 123708011454623) (lf 12953575601) (lf 109412288176133265261609002) (lf 3359079))) (node (node (node (lf 84122371432581) (lf 10201194520) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 1712335) (lf 7986798679)) (node (node (lf 29138736029701) (lf 13893025846) (lf 29138736029701) (lf 29138736029701)) (lf 62126769446929) (lf 48934106505241) (lf 3358995)) (node (lf 121506572230805) (lf 104466155389082) (lf 1013431976714698912) (lf 3227975)) (node (lf 3422871587) (lf 4899512325) (lf 893005) (lf 3359091)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (lf 3557072901) (lf 99135754527527676485877828) (lf 140203907735787)) (node (node (lf 647215) (lf 94569274638376) (lf 647215) (lf 647215)) (lf 130304007577771) (lf 132505178579089) (lf 69827243663455)) (node (node (lf 84022336846697872777953286) (lf 13893107776) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691421747) (lf 6510321693) (lf 3227943)) (node (lf 14966595743) (lf 69823216672815) (lf 61029808365607) (lf 3490133))) (node (node (node (lf 10000343173) (lf 12886007872) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 1925327) (lf 62129856913457)) (node (node (lf 5436088337) (lf 100067101294636) (lf 5436088337) (lf 5436088337)) (lf 4228243499) (lf 6241853509) (lf 3227907)) (node (node (lf 10330320810210796666888) (lf 16107724912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 65425170161703) (lf 69825364451415) (lf 3309873)) (node (lf 35736342700049) (lf 140200551833775) (lf 57731273269289) (lf 3375457))) (node (node (node (lf 1237127) (lf 17046683655) (lf 1237127) (lf 1237127)) (lf 57727112241161) (lf 14832738501) (lf 974931)) (node (node (lf 82814444134824463330082835) (lf 1695796) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 35737416622125) (lf 103367511432038389123694614) (lf 3227913)) (node (node (lf 102815008792731) (lf 17046683727) (lf 102815008792731) (lf 102815008792731)) (lf 1581209) (lf 9371950412022486253726) (lf 3522875)) (node (lf 106113677893777) (lf 869299194305052832) (lf 130857723322538) (lf 3506535))) (node (node (node (lf 110512261177481) (lf 126454038577176) (lf 110512261177481) (lf 110512261177481)) (lf 102816082665643) (lf 1712209) (lf 1040507)) (node (node (lf 3557007381) (lf 131953610063926) (lf 3557007381) (lf 3557007381)) (lf 97318524526761) (lf 53332287234073) (lf 3277079)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 123709823778976) (lf 3424585)) (node (lf 11208532131) (lf 112163408068740) (lf 132507057873069) (lf 3228023)))) (node (node (node (node (lf 873787397950718084) (lf 10201653272) (lf 873787397950718084) (lf 873787397950718084)) (lf 92370051022980) (lf 99135754527527676485861384) (lf 140203907735727)) (node (node (lf 1433745) (lf 105564391079976) (lf 1433745) (lf 1433745)) (lf 130303739076749) (lf 132506252353681) (lf 14093884496544902529086)) (node (node (lf 118209782161559) (lf 131954281152576) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 761885) (lf 3424553)) (node (lf 12819095703) (lf 106115691405495) (lf 108203214782563297027211302) (lf 3424599))) (node (node (node (lf 11074117765) (lf 13422878792) (lf 11074117765) (lf 11074117765)) (lf 127005338427555) (lf 5436448837) (lf 111225344864161882050265136)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (lf 7449600047) (lf 1531274456747098180) (lf 3293443)) (node (node (lf 10330573015638421438472) (lf 117661166649416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437512780695877238806) (lf 105785658223678075989245982) (lf 3473717)) (node (lf 87045020344130017658339344) (lf 1581121) (lf 62129453998121) (lf 3514795))) (node (node (node (lf 22541666164741) (lf 94568200896536) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929636) (lf 14832738445) (lf 1007667)) (node (node (lf 84672462880915) (lf 16107044916) (lf 84672462880915) (lf 84672462880915)) (lf 35737416605737) (lf 14430027926) (lf 3244301)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909034) (lf 53332555735073) (lf 3375425)) (node (lf 123705863905425) (lf 811075) (lf 893035) (lf 3285391))) (node (node (node (lf 1155085) (lf 10469408796) (lf 1155085) (lf 1155085)) (lf 102816082649251) (lf 62128917192777) (lf 8523833451)) (node (node (lf 86321931657349) (lf 109963645616186) (lf 86321931657349) (lf 86321931657349)) (lf 132504104607919) (lf 104576584825608357357961242) (lf 3424537)) (node (lf 2214846487) (lf 35738356244527) (lf 7181492323) (lf 3162443)) (node (lf 29139809902627) (lf 98531217785703672605851654) (lf 1957999) (lf 3219847)))) (node (node (node (node (lf 2483101701) (lf 11543085063) (lf 2483101701) (lf 2483101701)) (lf 56627600613411) (lf 110514207752328) (lf 9372026984762366017742)) (node (node (lf 927837191354318982) (lf 11274936360) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488486540) (lf 679955) (lf 115457101795695841518534718)) (node (node (lf 7895918115861830975622) (lf 1695811) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959840787) (lf 123160135155916) (lf 3195179)) (node (lf 35736342749213) (lf 140200686117047) (lf 15503769766) (lf 3359067))) (node (node (node (lf 13221798021) (lf 14362001415) (lf 13221798021) (lf 13221798021)) (lf 8486285992611741450374) (lf 6241755205) (lf 132507191877809)) (node (node (lf 14027071633) (lf 139649520484396) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 1531274456746983444) (lf 3449251)) (node (node (lf 10805780629) (lf 139651399532616) (lf 10805780629) (lf 10805780629)) (lf 12282290327) (lf 140202833862871) (lf 3408183)) (node (lf 106113677910173) (lf 175926223028256) (lf 7315742763) (lf 3424613))) (node (node (node (lf 40134926082057) (lf 105563317338136) (lf 40134926082057) (lf 40134926082057)) (lf 10920940892388331913224) (lf 663631) (lf 13651140118577370775602)) (node (node (lf 29139004465171) (lf 12214362166) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446957) (lf 5973401673) (lf 3244303)) (node (node (lf 10478164982626875768844) (lf 139653010145376) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 104466222637226) (lf 12986944728738332016672) (lf 3506497)) (node (lf 1335331) (lf 5167980613) (lf 7584194637) (lf 3441009))) (node (node (node (lf 95117487743109) (lf 13087506460) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 101553310987325458780586000) (lf 8255283293)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 106114751766673) (lf 122060556427418) (lf 3244315)) (node (lf 4228112411) (lf 35738356211743) (lf 7046996005) (lf 3342667)) (node (lf 29140078370853) (lf 8486430125394151096454) (lf 62129856897071) (lf 3441021))))))
set_option maxRecDepth 524288 in
private def p2264376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x15c42d48aaf15c2160a3dec7fd0f792c6e09b89df06452c661878336962f11e420a4b15961629b43424b138cae196c34487c10b052c4624d84df07c612ec587ca330b012c362bb857913012c2e28684b8932b26545794b098caa12e2583c30f06412c160828101131d2c0e1038b01861e0c9257fc78908261ff43b649b787c626da399c7330f122bf61928a2d8cba12e238cca2d0e312bee3448af994da12e257bc68315eb27ec31e4af3821219ac19a435d829e0d72578c3f30b292bbe17f82f1013d0ba6174897392e6024251dc7c10b0128c634087c194761f0237dca310df51bf62ee86828def1fcc37b46c78d8e1bf2576c6dd01212bae4ef81368d871b0c38c4ae981221e043fa86da8e2f1fcc38b4acb81ca2b2a4c8c9910e2d2b9e23b856095cb086c1f8859e8ef71dec2134ae393ba1e22570ca270e2926de2b885808fcf15c424d8667097626dc3c388090fcd2b7e08b84d68aa7154c0984add87c616c42c44adb80aa097a56cc4eb036604c256bc0ef0a1e2b4256ac5850cb212ea568c4e915a12b4e1f18a2095a30f8c25f4acf86ea0efa565c1a915952b362768acb80be04da3bec0eb09750806100825e8d6b109c35a877c959302241514ac784420e1c1994ac58f6e1bea561c9910ded1afe39a87370d7e1b0c3ff87c115831a243298582957f18ec20785f707e2168a55ec3111391274e0e289d2957719a41128332957319d41ba8683156f26841de4ab5808e012419b4a518d32294434247bd8f7a1fec559c5831563194c3414aaf8b52089412b4a118cae19445084aad844a16bc12d4aab81d60ca210cc8090f25085610a800904312aa606984fb02ad1aae057825704be0acc04886db0d561c243c081b900be11fa553c091072a2a9637087d70ea116662cc8266954714e42694aa187020ef24ecc9d90e912a7e4d88a88900f201c4048730953b264c3fc4a9b8a72135254cc2f5013d2a5e09d856c952b0c2417b809e9527125404f4a91892e15b2547c0bd057a027a3bbc6ab0eee109a546c31106412a2e2b88582951319bc3414a878fe61ffa542c5c90c460b24161835e950719941c085fd0b5a25b22e0c5bb0b821602540c49b099129fe20980ab081d1a7607584ed0646197425d469b8d3a192c34d4a7d8cf60d5a53dc6510cae1a6253cc6530cae29de2c28a7593160c82539c61705ea191a537c50d14dd29c60e581cd122529be36283270cae197434284bd14db1ffc51fc7f30f151b1639a87390d7e1b143ff878f147d29ae332838b066929a632b868494cf150404f43a5874a027c532c14f074e0d821d2c26f0749298e24e8507097929863bc8426874b0e941af46bd8d7a1e2425d4a5f87560eb404f4a5d8a7e1a9a52dc27106c909de13b835e87370e641cd4a598a521a620c4c189149b0d841b2818d1499295e177809e94ab12142b74a53892215ba528c9f50ff1282e1d083a3013d1f1e50587c6949f275c25d4a4d8582027a382c7fd0e09292e1e18a17065127f639986bd13f929261fd84d6948f19bc522c5e90d05290e4cc8594948319d43424a3f897a28f632a868494570a1c515868294771f8c4004a39873e1a9251bc3d907b6107a51ac98b0b090e6e1cd809e94671f043f1878c94631edc4014a2f8576063404f4a2d8d861cda515c8010e531f8c3944a298fba289e3fe87bc944b0e741b044478842107c22383ee94471afc3d94a21893612ea50fc4910c91287628b868894370fec2cf47258ffa1c9250cc7350fe61c9a17cca1905f20bf448b4a1991660c1445e4a1792ea1d6238fc7f70e3d2856248842094271fcc3df458f8b1e1a5a508c9e50779283e4c98712941b06540ab4a0b90121f6a504c73d10121bca503c091084e1b743fb8778940b26841e14a038ebe1ed63db87b4940315744ffc7fb0ffa1ec24fec759078527ee4cf87dc93f327d43ed49e58d2e279440347cb8fe61f2a3a3c6c70e8d27de28781ad0ab927d6404880693e71f2c3f9880c93e3064406a811c93df069c1e149ed901a1d063f9874093d720344f4c7f30f2d279e0c984fe93cb20243ab49e38d8e1cea4f0c13313bf1ccc4eec7fd0de9276e32f86850fce276640487f893af26bc39c49d58a2e1a124e9c1d7013d27462d4893a939f1f9c32f46cb8122019436d87f50d9527360a783609397020415146e58ed21aee04886bb0dc927260ff8320938f020406149c5841a0c824e1c1c703b2027a4e0c5d10d1126fe1a6889c937b03ac19146c9861e0894199873d0d921cc44dc49bb862226e61038320936f126c32f49b583660efa4d9c3110d120c8c4d8c97b0ffd26be362878e935b075c2b649ab86220c8a4d4c055018526960d989a4934f26841df49a5877e268e34289a18eb2267e3fe87fa933b125c2b5499b8cd215c410182250b06164c4ccc7bb132f20243e349958eae264e404873c93231fcc3ad498f8006024435687f70db91ac600186af8d621aba4c6c58313171cdc4c4c7e30f81261e18783228ec31b1c3b049858ffa1e224c1c095012e0eca4c0c003084e25fe35787f10ef525f6218852092f71afc39a49798cea1a0a4bbc497060e191a4bac7fd0e6525ce36d87f50e5925c61b6835b053d25be0e881c1013d25b611285930cb60cca4b5c66b0212139426545ff845217fc2c94969821a14ac1bf84c90cba0cd24b3c2df0779) (q (ReplayFast.packedGroup 6 0x20cc2194015802a10ca005c00b0865004e0098432802f24bc00b47e3924e005a3f0c863002d1f5e47080168fa7242400b47cd9192005a3dbc923002d1eae49580168f4721fc00b47a19266005a3cfc89b002d1d5648e801687b70f6c00b46ab8eaa1aaa381c7550e051bc63aa86f08db31d5436c46d18eaa1b42048c7ab0121000e3d580028d671f5c359466d8fe219b2387c7f10e1d1bb63f886ec8ecf1fc43b3479b8fee2982356c7f70d591b563fb86d48d731fd435c47638fea1e8a38ec7630e391cae3b1872a8dbf1fcc36f41ed8fe607b23b7c7f30edd1b6e3fe86da8e971ff43a546c18f6e1b023b9c7b70f351dc63db8772805b1f8c016470b8fc61f82373c7e30f991b8e3f187708b8f20242e344f7901213da067c809019d19b63f7866c8cbf1fb432f46df8fd6197a36dc7e90cbd171e3e985c689ef1e7c27b46c18f4213da0f6c70b03d9033e37380ce81231b8c04846b98db6024235bc6df012100b6360802c80071adc00146b38d66000a355c6b90005138e22f86aa880b138c2024aa996862d12547c047160925a633589688c0f11943034a8587ae2c3251bc4e9159506262368a84813b02740c44447946e111a4cdc5a913351b2e02286ca92ff13844bf45ff8cd217fa535c31714d508be024822e84570124115410f808e043a116c0490459182623286088903117c240460b88ca182a29bc4630a6d14ce23185328a6b118c29a4065808a0192031c04500c50186022806087f3012c1fc43f780960fda1fac04b07e911fe22f847e8907117c2414113808e044a088c047022118862368a8e80e70134039449988ce126208fc04f023d04860278120823b013c08e424180a2090211fc051047d15362368620847b014411e424380a2090a1f6c46b0a990f661ec83ec8c3f11b430f462388da188a312c46d0c49153e235854e8a9711ac2a5440187b610021fec3db07f9189e236862687ff0f6c1ff4075809a01d23c9c2c30f25059e0b38aa893e3013c4f84bb78926027a5dac5fd176715c42c94bb196121a125d7c53f0ad12eb61fd859a92ff126c08484c8884f000c4bf84268dc31b840484a878a2e2a1a5d5c3150626081435844278a0e109a356c6ad00052ea62e8829a884f14542134ba787c6104a5d2c22504b51d3e3b1874e97470d64398874990121d22517c0bd145d2e8632d8582939f20244e74b9f86060bcc04f49c784e20d7a3bcc06d138d09ce13981f28dff03c40a586af80061abc37f4607884e181c3bc87f70fa92e76164809e9737148c2694a2d945a0c8a5ccc45508ae0a7a5cbc685172b26c41944b93809e01441a04b9195f21a125c7c36d171b09d41af4b8b8c1e1a925c4c20710a92e1e22484550c892e060508a0696df0dac5c08b6e970b14c42978a0697072d8c25b4b81873a0dac4e68a9496ff184c32147098e120242202c55b080a13120dbc091036e1c2636d87f50e112df630c86a4950f03bc5434b7b88d6119c2b64b798cde1a12552c3fb09b10e4e1c98aa501211b863eb86e096ef115428f4b75861e2aea4e3c495138d2dce040816896af17c43224b45968a2d5a39dc763061e1cec19143ef87b20fba5b8c36916df0e741e74b6d8c26191a5b5c60f0bde19125b4ca0b013e0bc41e74b6787f6134a5b2c3250e32095a5b1c659095a16125b0c11509a92d7e24d84b896bb17dc3234b5b8ffe27025acc3f116a11cd6337873496af191c32484550b9210ca5aac4f909a52d4e227844908352d461ee841a969f0dac43c4b4d96261afc1904b4b80a2014c2d04b49861e27225a3c53f09a52d161ec83db08350ec61d783b1013d25f6216897c968711b42338646968319342c14b3f8d0a195425b4b3d87e22cee24d84ca967311dc31e4233846618742ce4b358c961a12598c6510c9e2c9a543c73506451fee30986a28e6b1cd454386848f7f03fc29184d48f27173413d478f842209c414c4231842208c413881f28f1708cc3c4c6150b391cf618883268dbb184c2ce462d8ffe1a02295c66f0d31096604081c902e101c648984dd122e1cf428688c508ee242c23e846f0bba1374038868b0a1a126c2ee890d120e20b43fc87fb0ffe20243fe87f30f261f743c587bf161612dc07580e101e20f7442f8351112e16cc10386350b060b4c326857500061ab420d87f707e21b74262852b012101c6286849b118a11dc485846f0bba13742fb862d0c622cd459887fd0f2a09643c787b710061f0c520868111e6192c329866f1502160c2c08919040e0f74352889700e20ea442f810911b9096646285dd16621ff438a850d161612dc1ee82588e7b231448989170a1a126c2ee8b390b66225c1a8885f01d62c2c3c387890f1e20243fe87b70e7a1ec4401855b14821a04291852911e6195c48c86a706e60ea457988dc967314342ee8b310ffa1ec43ee855b0c6617dc59a4b3787e2132a59ac5230a521a8c48c425992161774075885f00e2225c1038b330ffe1fcc3df85830ae224542ce84230436015412c4b338bba1a2a367c7f10d9d01c60388422966314343fd868a965f1e3c3db88030d15288e309859a8f2f15745118796965b258c33488f09657256433588f09653265c3894b2786462c964eb84b89647144c342477f8efe109a590c32313be04ba4eec2070b66097a399c4eb01d6143409b89dd0e652c7e10d8340963b) (ReplayFast.packedGroup 6 0x1a5266bc68313f618ca66ac5dd040e1a0c669c9b10641300e331821913ea13146018694986b13a428686850ffe284c51f87f907c616d456885bf199212dc2f385d70cba193c24f8b630efe30d410486aa99a326c45204bf38bd22fca667c59f0b360b1c11e4ccd89761c0e57181328b7f0f8c2da85810cb212da066c359019a052e1ab83590b7e052c381877e999703940d38acc999312742838cb10d09331e3b98744998b22e41b78886998721dc1b788ac998304645244a2189c22882659c4eb0a1a32cc3404cbf89da0f4c1ea83d1118e2bfc3be4cbd8dc61e324f7c2e313dd32ee2708b5e996f143465b4cb989d62c2a4d2c50d134932de33a81b305c628143424cb5933e1a12659c7ff147e12fa658c7ff147e12da644c945191132be49c83fb12a5272e17f89ca992b0b8c64a8634995b127c25d4c9b990e326a655c57317e532a60bb81850ab9328e1bc8ca3077d0c7e18f849f0db5329e15a82ad04ad329633a89d4994705d41ac4ca1855a181a563c317158d0e2618b81050711327e30786a2993b1dec2ba86b09937326450381a1070a0efa64cc2d107060ef264bc2390b39325664386830d160f0c1de86710ce614540d082b7140d2b56513898507d6082456a4c9395da07dc3564c91822604d2397c09105db1cbc1764c8f893a12da646c84f1262281a645c84b125a281a644c843124a281a643c2e1190b06bc1e141a38346041409a4c8380be104a640c5fb0d2d05f60be835898ff14542f1868098fb117c231855a98f70f541e884b6956b2ad44124c7988be11943194c5f8aea317a63bcc0d188e281a603c1af180d31d610c84ca8403015c1004c7386662b2c19a4c71835e1ada637c25f03c20972618c08908b50e261c483348bbf174c61885df0f3531b606e84ba95d32ba423f456788de159a635c9e318d3081c55542d985b2097a633c94d002a002c009801698cb0dcc3524c6387220e3c5764c6190121dea62fc1f90b0531761898315040a317258fc373163d31763588bfc98b7016c0d7813698b307841174c5784ae007c12e4c55986e0c5c46f4c538a0615722bcc5790b29314602380450269313e22f84650c751fd621c8437097d0c763bf86ab063a1fd2626c45f08c6157a625c79b189312e421f84ba988f0f541e884ba988b06841bc83be98870b441bb83bc988306840c28130987f127427984b8987b03ac4d54c3b82f205ec34c41bb8e1206ea61cc46508c61a5261bc3d507ae273a61ac1f90aea2d8c4e74c3389760fac3564c318ba616241f4879a985f2284005801500261e7a616c0eb040e3042615c70f045d30a62fe86610d29309e06980fa8ba7174c2b98582984b127428184b8984717ec2e9863498430fa45034c1f84ae086c2ce4c1d813602541864c1b93f218d260cca170641305e1b985f70d4930562c287c50f86278c4d783250cba1df2609c21b01fe0d025e1c90f178530462768bd4981f2aac4ef8acc8f47002c3d14c0d808e01140994c0b89da138449b4c098efa00942218078980f27f44d54c05942e0efa08dc11b09ad300e1f885f70b353006373873697ff07fc5254bfd87060e1435b4bf78ae216a42c14a3781ca143c5fb8a3697f7289c3b64bf98f1a26242c24bf78dea26145684bf59312160a5e3c8cf178d2fce101858297e303fc0994bef91ce005400580130fad2efe17181b3177e0f021f6c2190de5046e08d83ed09a52efe3af87b50eb61dbc37b8bbe97db167c19f84d697d70384078898097d31a544f584c497cf0f8c2c2447188f211c45e84a598cc629625f2c6610bfa1a5a5f1c6b70ece0fda5f0c669044a16a45ed45538212126c27587310e72086456289af0aa52f7e3b787de97bb08945edc5710b292f661fd841f00aa167c10d825a97af0fec2cf84d7043603fc19845538fd2154c25c4bd58b6a0f8c56a4bd3907a0c925e8c5250a5a281a5e7c05b036204da5e6c1370262016c5474bcb80ae096a5e4c49f09712f1e00a801300161f325e2c3e30b6a16225e1c0150026002c3e94bc18cca08843008333174f27b434b447388e6281a390c5b5174d09b6001872104d92efe0d984eb00be16dc23b8acd082e12d42b04bbd85ae0ef25ddc9f50d2d2ee61fd841c8f47005400987a2959708845654b4595e61fa4586c373160b148c3534acb843a2a3a530c3e5097d25fe23086e507f124ce5618136925f1994199492b913e22644c7492783220354090492386da020414c491d892e15ba484c2d50baa281a470c4970c91232635d87ac913718642e7487f8926030a431c30f0fe20c8c41ec9750e7d20ce1d48366903301b424a80c290130c4c18a86b0874f053c1d383628ffb0ea41af42f186d20bc417f835c8fef15cc4e747f58aea273a3f9c5dd11510d761cd835d013d1fc618783348fdf0c3c19947ed8d62179c3bd47eb853e0a642f780150016085a271c90f04ea002c487827104ea004c3e943a582f2138a04ec36d0749026604c809c8fd319ac4bf4017909a005a3f1c8450fc51f8640b87e08faf209c3eb47d3905e1f4a3e6c8230f991ede42087b68f5721243d547a390321e8a3d0c8510f411e7e40e879e8eab20dc3aa4433907a10ca1edc05307b51006234840087fb11a41fe43ff88d20ffa1fcc46107f10fde23083f687eb11841fa43f987a60fe21fbc3d307ed0fd61e983f48867))) (q (q (ReplayFast.packedGroup 6 0x236c18782250cd21b242b880eb16061cc44c98997066e16546dcc0ff07e2135a6d0cda111ed36de4588d3f11b536d6334810909ce0fcc6da84cb0cba196419b8cf30b2936d6334879d0f321d1c37383370cb616526d9c1970d4d36c60d98daf89d614342ae4dad99da2bb26d5c491083610840198073016e02e4529856d1b5313e45544da18b5e36826d3c5d703f226026d2c69713da0ce26d1c66902120fcc59d4da18d92230c2768d489837306c34b4d9f84ba283c19c4d9d8266366e06e80e90d59364e2838a0697bf18f45ef84169afb0dfc1be87470e3a096c12e820903f20b845478aed19da0cda6bbc53f09b121ee5f285fd18351b266cd88f31162236c3648905070219943378d93112a35f447b8d771186240c43d8d31848e20143424bf5844a0e0433287ef0e7e25d46964247861e1d844f18747048e0ef242ec6650b3e166c10d85f7174e1fba364cd93112a22c446d8d7d11ee1b24325866b0cd223f448083fb144635dc48146c997ea364c44a88b111b6366c42e85dd1206230c6968d310e6224044cb82250b5215c43648c170b252fd66c988951162236c6cd8d7d11ee2fd448188c310f634c41038d2d120216a435f4bf59b26225445888db11860c3c2d982071a5a335439b865317e9366e1a7885c9b3303bc1934d978b022fec2074d958d16196451d4d7d9afa22546c9c35110b936464cf8d8f8a1a1a126c6c99f1b1717745444d898a0a361e33986849b0b178c34542478666091c1904d7d90ba230c1a78d7c95eb18f457a8af70fca141428886710ec235e26c1c7c91b03261425b4d7f8cd2089455684070b2935f647988b111b623d42da83e3040e34b453c87310e6e25ec4fa89890eb61ffc2c485850bce175c2ee864d0ae2240c4808d31120a0e0429586970d0a326427986069af716d410383e314f230d26bcc3bd0786342c1be81b5140d35de45888db11860c3c66a4d7585c206d41e14d738dce1e32458c8b11185343e2918d0e9ae3194c2c040e786520c8407388089adf2bb435b86ad1012036c1914d6d8bba081c4ee871512ea289c5d0cba106412a2e2ee820715152bd657a868a9ad7194c3404b2581d62c9440287ff13c628fc5164b2581d629a434289bd0caa2c926a4c3e3182922c641488f511f20d241a2834b112a23cc42e820715561ce439b89af131230b447b8c95120621ec555897b0ffe1ce44d780eb1ad635b41668a4a90f71404286851711fe21ec6a488b09adb1a2c34285d10caa192465c849111fd35ae0ce81b311fe294c24885010ada32ec34288fd0cde14fc4824c958b6632526b4ca130ffe346a6b3ca130ffe2a226b2c2070b1229e466d4d638b66081c12b4d61949e0ca26afc383070a281a6adc5d51ab5357616a8909140e356e33886829ab318042fd8a0697570ca45d583229aaf126c58ac50d1629355624d80eb1615280650086849aa70efc56181349aa30a642e5827c997b32f420b4d2b9a561ec26a7c0c7021d35363da8405096d27fe4ff855a976b16945da4d4b95120e044d34d1b8a1a1a2a458c5010922294c2b2818f0a4622c428b887a916323ec415896f1a96191c54c8b9f145e0ae444a88b10b3a24042d48d4d0cde346a6a6c57119b9352e2fb86150c2e2404482866f0cc21a54405899f1511352641585d10bba240c2488a530c8219240e086209a8f135c269819901a204726a2c44f07dd34ce3a287410ee620346994a039406157a6a1c6d300f119e633b86789a83126c26246798cf2281a239c47d08e534fe18788c29a7b04242728af30cba132269dc6590b0d34e61578aa69a6f265c2c84c0f81d6303a69ac6490c820af43134bf7840e2fda699c4c90caa2962698c6130d4a1a8c2ce819b1a060eca281c5030a162faa07ec5a70ae203f2697c30f01d6154c4de4d2d861e26e2695c985097103f63ca8799144e1b8c3738585082609242ca40f981f2001c07e4a09866e28240994d29893612e4693c4c51a4b26143ca4d238ee61ce2690c9af0e89347e07588629a3b28cc25b4d1b8d4a241260ac0eb18292b8e0d384b915c604c2364c351112a1b244614d19939e1cc268bc4bd0cb21612652cca50c69345626483ed0261344e2d682250bfa0cdc67985929a2306a40984d0f99c21a8a343c68713f618e2686c67511b51b7e36f87fe9a170dfc684c1a5077d341e5858d0593ae0c8a652c70b0eb92be6072851715f23292681c2c5058e1a92680c3e30b6a2b4451985889267039c52583c3003e24ca0bfc0e702fe04dc37a8975130a0c94015877c99ff083c192417f803e00840bf4cfd82a20d82663caf3198e1fa254cc307153133ee1878381066933e64ba89850d39324e1028c92982b081c60a865b0cb205fe527832480f705740af817f00f61b545764cf787ea1d9c3bd4c15840e3052372c5930b22088c37283f499eb12442114cf38dce1d0a5dbc5690ade150c5db4cf18cae1a5a655c5d91955041e0838103131d33be10182db0bc22c72676c31906361ab24e1c6170a7e270c2b64b578606123c5ab479789d61e5c3f44a05940a1a2a675c0eb118533a630d86a499cf2a24672c9fb0c6932562ee820715561cdc4ba897b0e161d643ff8c9499c7148c10c89f50fd223f429f89050cde0e04332869899c317dc2c84cdf86020dbc1e74cdd97e617a466dc98910021a0a66cc6630a52) (ReplayFast.packedGroup 6 0x118c5c24b7b96f62eda5f4c66317d12f462318bd099ef118c67b4d5789ba355a545c5ad151532364a78c8c9917252c645435d86d60d72495c81b1255368e26f8da29aab13ac6aa4cc98ce633224dbc5a7136d272e1b789ca92ff012c4bf4099812a0262200c05308010ffe02983fe9cb70ef41e18377036a1ada721c9510016390a43fc08110fd39660f8823e9b5b016c02b8dac97a70c3c0758bd3066d395e5798e558e8e197a729c123088e01540398ccd01762d42571c51715c5394616083b49c9f09bc1af47198e320c826b9c57109360fcc26f83e30b2a35cc25d4e4d939e1eea725cd810ed9392613a83649c8f1ffc5204d11821213946884de38cea0dd46f14db5844a36d2722c9b10d150f9e1f3820f0b0936d62d78db49c87254400a80130f4139062ee8d64852315341ff84930ada15940e8897c80ff01fc003803f00620a44144829306c2030c22d816502ad38fe05780ad0c7133de294852519ed38f65138dfe87fb014c1fe4cbd997a12da71dc7f3151138e610685e11bf508d611a85a097b7169c5ed4e378b4e15c45f3447988f206d42b04af18b4e15c45784e358cde1a526f7c6491bde191a719c9990b2138c61d486a49c5f0dcc3534e2d947e18b2715c20d064d38a63258682967f26144cf8b3e9ad335a44db4e278bba336c6ff47c78f8e18d2712c5dd0d01388e2e68366953b2a743404e218b4a387e2fe8e169c1b13ac70641918bca2a2206ac0d50321383618880eb0a1a38324fdc5dd0a1a18d44fd868083cb15c433089970cde281c35b85d70c06171c387859703ca08aa70ec6610706181434b4e1b87de386622886489a5706b42878d2a90f719bc2ee887a9c2f17746734b2f81ca145c59784b89c2b039428b8b909c2711441f74e11935e1ffc6e64e0f8bba359c6ff4e0d97620c9a705c80b133e1a02704c5d11c0f12543244e05824e19d43444e038742380630b86a49bff17746fd4dfd8a5a1a626fdc5710b4a160a695cd2b0ab937e62e886489bef14346f6c5dd0cde37b26fac661176937ce60187f89bdb1a043308dec9be311b423586a2831f063c3534def8b92189a6f6c5fd0ff2265c2b885a50b2537ae27089109bcf379c6f4c4eb09c2254a6f3c86d09ba21aa153c1b507720d5c0f182a7131d06460c8811e9bcb14ec3534de3862e2aec54e86849bc300cc1f74bb18e7225ec4d787ff1761377e2768b249bbb145c65d4ddb995e21b46ecc8a51a9313b42da8d4880e301c44884dd7800e004410b4b238cde2c8a441c2350b391e8e44187a29bab14045934dd385c60ef25d1c3110cea2e8c19044ef80be13bc09b4dd185820b140f943db802600541ed8b470f6d373e45781ff1125240e48183369b9b2c243404dcb8ce2175c3414dc9897619642c04c9d8ae632726c3c5091b0d370610685e9064234fe32b868299d718741d086a499c70aac2b0855d0162061c35b4c0586fa1ada5cec2ad0552164a590c1fd041e202435680df81be0c8a549c3210cb61612484c1fd0d6123f6103858891eb073c47a48f98c1a2eb247bc60d0b3923d60df809e91632db42068a92905702a4055863c8d9314fc351440d8c261a8c0cd86a4824f23dc44a86c91162236c590840d0cca0d3447988c307020c3c68f812702523014191482985fa190a206c905081a338c479440d91fa22c446d8d3f11f223d441488b111b623dc2068b21015220ac6758909100a278c5ce4ceb8d9206cc1df875912ea2e7619188c292130df41bf86bb0d721cb448485050a2235743bf82eb130719c42ed868292131ae439686850d1619c43398909140e17b4175482b99d61b22206cb2111ee1b2445888db11f2260c3ab87590ebe264c4c2899f0f6a20ac47f81b309d6143451e868514d2158407481270c96195419a80ab096e0df41bf840d0d95260e36488fb11fb20ac47f48fb83660f0a415c3b70d9222c446d88fb1056230c18789bd0e62264c10c8b45130623f2590c6c91162236c47d882b1642338c4798dc91b8223f4461830f137a25ec3ad8aa1120a260e29f86a70d4613544c181971739372667188f316421b2445888db11fe06cc1e1875b0dee372447e810909ca04d26e4cce311e623fc3648b211162236c47a88f9098206cc1e1875f0f6a1d6c37b8759133e13ac2868daf034615845028685087619bc33886730d6a371e3d4853699c723dc1a68894966b0fa4659487b8b4a21ea590cdc111fa371c47f86c9118622c446d830f137a25ec3ff8731132623dc44a834d11e6338c26a80ff164206741dc8569066a140459a4dc78d92230c6e2c50d1b8713ac5924a3d933e26142868a3d1971370636488b111b6230c6dfc4e10212278618780eb13c226f26dec603140d36de17389098bc62422590c6c91162236c461830f01d62c82616c7a50a691be60d882e5026a18f438586f8843b088410e898e9207092409948f79162236c36488f7021219ac6db89031202230c27080eb16061cc44c98219066e2b9459d48f79206240436488b111b6091409188fd118603ac58187390e6e26bc4c48c2d11ee36ee1fd8a49199e134c0088da183320472690c109061e35546908336920716a44618da1120622c446d86c901d62c0c4c58a8a9b4322c446d830f1b420894334858b0d920914091882b1b7623f420081091b560cdc47f873f09ca26146aa4dbb9162)) (q (ReplayFast.packedGroup 6 0x27d467d8ec58f7e1a62311c2bd0c453b0e42f8d4912153b066a4893c977f21644658bbf11a5283e5578a0f16e926a614f82990ba207d431e825f08de26a2615cc2b17f93afe3de89189d7b25d44cf8ebb96061a0475cc0d91d6f14040b847bd8b66374c3de87589347259433789a307793a4e1b68e93138d295e007878f05f6295a75ac29f053217440fa85829d6722a410388d69d6338f448c8ea311b138f63378be51c7a202a757c8a91156383c4534ead94be0ea40e483529d572454754c8c511ba39845454ea791aa2c0c4764ea5915222ac43d88a69d47374c3ac8a2715153a863378be49d3f235c1718890924f064c51782bb013e02e40a2833d124d3a46138836d06be0d940c98e93001e296c5cf8e911d1d3a7645282e312b929663378a589d37229446988eb1a1a244a74cc8dd1d2f0c3c5794e959196238c48582e31a193a4e138800f14b60db40448081002a0e6c52f8365032602741da8dd105920a5c2e74e9184e2003c1b6821112460d946e88193013d3a3e14f85f10fd539ae15d8e6a9cef39dc745c5a90b66258273bc8a90b4a229a730c30f1cc22aea735c2f1076938362d985b51279373e42c8e4110e1370e2ee8588846f07bc0f8823712460d72686c3bd142e34b258bc05d162d2ea61c5892e974725d44cf8a69064503b6076880894b70db40a98a5a95ab03ac25c4a4581d22b523a6c0dd17911c3617282d317a1172e386822e83970e741af407787320d8a01ac8c111ce00d40e7882700ee0e6c46d8a0b11e219ec47a82c90396216c0df8a950c8617443418277900a278c61e4077806a072c0e9807704ee07d446d88c111d6383442d427780ee236c460831104ee22bc1a68dcf1a1a0c844bd87ff148909de03b88db11820c44686803503a623ac4738827037e2a5447a834d1126081c190897b0ffe09dc2e8829b8a1a1a2213bc29b0586190a03bc035104e239c03b81cf14990586323844b0c8501de01a882711ce23d40df8a9500ee0584701834d0c8623c433786151cd5058601a816302a2054c0b0882711ce23d40df8a9500ee074c47581cb033a172c5f78451069a23046e782150e9a010413b87d68e9b216c02a873280ef09bc1b1815302c61d3414f4035806a337c03b80350602370c41388e7073602040b7897102a61d362f885ef17dd01de6e1807702da00d40b8808111b623046868301104e239c66f814706220dcc0c98359013e1d343a482c112f61fe4190868303ea2ea203bcdc311b6230406c89ab12f61ffc1a6834f1126216c03b88eb14a63a0203bc50d1ced00d66e1882711ce22bc01a830900ee05b40a38e8b11e22dbc1e788db06e60d3444988c103fe2e8a735ce6b11d93a2e457834d069e230442d8dcf1d0f291c402845993c62aaa226c20b101101de460807711e222bc06c8a9e811725ec3ff8a4680ef036401a83091b86209c4738b6f079e236c6868373062226ac398874906b2051c0b78083016a19242fa85c90c8d00d64608e8711b6239c4138e8b141623c433d83c706e601dc06c8dc3062226ac398874906b2051c0b780350116116422686489d173a2c1e74e8d869e03ea745c305112622bc03b8e8711b603646e1834f1182216c6e783290e721cdc4d789891822238c52988eb1d13143473c4e8780ee22bc473882716de23c406c88c1153f17a41068a9f065101de6e1816d028e209c4738077152a0f3c1b9839b11b60d344608dcf174501de6e1817102da01dc0a7819311b622bc1e782cd060a224c4608dcf0622272439b87290bd20a1a6e1cdc311813a1604382a29cfb1a6415b86949ceb06c402d81348fb302443ec4279873209e41af4dc38a0239d41a7885b1cfa370c4754e75885a10c428f834d112614041a7885b01d63a142488aa9040e0c045558e75115d3a161a7885b069a3a0e4498e819a92238a73fc34f1b5539de41388e714822de473b88da9b9b26144cf8dcc9ceb1ce439b89af131232ec73a88e89cfb146c28e8bee9cf7261457e4e798bd2083439e4e7796de23c273ac5e91a922fdc47188f911d91cf633a873d13621a22739c26f053139c60a983608b97172c1af4e6f8dc239b637781129cd715c444988af0b523372734c5e70a221a2a384c20503ee1ac20dcc7090371399e2b88665044a16a42ca87d10f961d1c4068dad94f62aea6bec2250cd2017c6be8dac9ccb001c08e4d7f840e15c41878669044a0cdc39f8743144e1b0c3738d7f0b092b6e2d48571040e1b0c4c48bf70b0a17441ee864908460b3456d4e6387f6333a72ec5a91cb939863a387c499f7199467d4e5186c239441b24e5f8c2e190a72ec5710cd208945818c010b2936b6112866900be1d1c38e8abb06722ab412e831904120b841688a8e9adb09d42f7860d0b9d357628780ef093613745934291812e0a4223ec05b08f92b8e0728ae299ef16cc6b649c388da270a66cc3d319ed1016286866f0d0a1fe44fa8cd909ba086424d86630a5213143ff8a3f096e200c3da840514b20adc540818308ca011c2ae855b015e1adc3b383f7086e1ae43c085fd09010c761e8831c8df30b9c6ae429180a60a4223ec47d0df1338e6268ce29aff16bc6bf4d2189ca34826b4c0451b5911c623184709ab3169c6b44d3d88ca3562239c45f08e50876024821c9a2719ac69e496d8cd225b25dbc6651a25041e0238106970b) (ReplayFast.packedGroup 6 0x7d471e40299d2609c4007830d1b3e16cc01481df86da07d414c82f1040e2312014cd9f061a0db44e3837304e200a44628295122a3ac43fe8ea88053367c0078a5b002a17441b68e9304e2271c1b985b903be0bc40e58189072e00a41cd423791da38f44784029839e02840148dfb1d6a16244a388ed11aa24a442389630cb6193432983eb07d20f8c49d8ebd0e7e1c543ee880b18e626a434c886f0e1a08dc4ad40298f7627d401488d51d422362014c7c513c61eec6e188ed12c63a9c33780289b8727d44c98b751d4223c26cfc30d001e296c00a85ef0ba20db4749827106ca053c52b89c706e6245c45482f103120e5c14c8e7712c223bc0fa857111ae39842c1430d94b600542f7830d06da3a4c1388365029e295c4548d9f0ba2235c14a8e7717d5367e52d80150bde0db4749827106ca053c52b8eb3061b296c00a85ef06da3a4c1388365029e295c4e3830d183707cc14a889083e7229c0f981f51bfe22443e289e31c4e195c19041f386e609c414c81f31ba20b3412087fd1d490c362e8836d1d2609c41b2814f14ae271c1b982e3061a306c0f98dd104821ff43de8c9798763a8c43d88d89877081c46a4c1b86da17444e3837303ea1ef2186ca5b002a17bc1b68071938e0dcc007830d04e20db41af8a5f1d26296c60d8071053207cc1b283ad052a086c06080b9017a00247098c3b124e108c46549278bba0b8c2d983e3124e234c27484770c7a1f744c28a270b7d249e007816702e2115400a85c90d4614fc46889270cd6373c02f81091b3d059e0b3856e98771404286856f11a50ce62d9820907d6370a198c3390ca20cc260dc29504722302186c18904623a4c138836d183601c414c81f305720c3260dc36d0472062404b8095076a271a14ac295040e0db4138800f031208e411882951d22188c2e88beb1c1a16cc4778d2d12f61ffc3458a890a0214344b2835f12ba0eac7568b7a97d72d346b2887f8d8212d419446c18e6e25ec4c487ff1565188e749827106da0a840f7862280e307bc0384295831208c411c836d1d26225c4498e91061e08c440d8899113e09c40ef800f0fe622a414a88ab06be0dcc52f80a10d8207d4190873112f6264c3ad87ff077a0efc341868b1ab638a416a86730a2a1fc40bb8a068d830a640f982cd04360ef43ab87591326267c7148332852b0c3c33783810cca352c54487f9100a264c4fa876113c633ec199869718760ef44c38321018e0ad41738027125508e60c4823106da003c13887fd074e08e43608b9f052a167415e830d01720304764429586da09c41d3800f0d822e7c11c81f3052a07d43fe82310c4621fa4f2c66f13ca374a43fc7f3115222ac44e8d6715b91b061b68a5b04e208e41188e931d1e325c14f4071831201c211bc06d10fd06261388e9306da003c52d823105e23a3c14f823703960622014c30f0b6603640b4814702e2140414c81f5053e17443408ebd0ffe200c39f87dd142631e46e18eb507a200a432686591d9e2ad419a80c70d5608741f481850d821dfa5dfc80b0d2d2ebe075850d09d61a0440287ff13c628fc57e49df93be04c2038ce9304220db452d82710c460a547478ebb0ba22ebc2ce859f0b920fec00a844b138e09c41b6800f14b600545cc85f704223a4c7478373059201c44b7856e80e316cc03882e31d3618d43ee89fb144e194c75a4baf9d2607d4108836d001e002452d82710c460a547478ebb0ba2004460d835f06e60eac52f8ebf175e03ec0b8896f17d62efc4624baf86e607d40e4817101b23b0c5d78e951db23b5c4894ed985c63a6c76bc50d1a013b0e1fe859e9d7f2e6428f80150b921a8c2d1853f07f9306e1b68c1b1d7e2faa60dc5b31042231c46688c51d3e230446c88cb0cde19941c08add18361eec3e28a130c0217ec4fa87610e3a1ffc29583c104be1a0463f817b09e6029c5034ebf86da39ac48c88dd121619bc56e87c51426278c3ff8b030d020364280850d14e205c275dc27106da325e3fe818897d739ac7614a55869621620c4c1890b39188e1b6800f04e23a4c14f82f11d22188c52a4b418cc62342311c2710ffa07d414f8beb059a2d043118c969cd73b343de4b418ffa16cc2ee8b8d0b9e0dcc2fb8ebf0c6a19bc3ee8c1b144e2d025f5c2710ffa0b3446b891712ca325c2fb8623171a0dcc1de8a111831295610882711d260db414f800f05e23a4460e82cd1136295446b891711de0d7c5dcc3731a19226e1388e9306da0a7c0078a5b002a271c44d8e6a94ab295474881df06da09c40fa800f1d260a7c178843517d616cc2ee821106be0dcc51782bb0f7a0c3446e80b901823aec6e18add07ba242c22d8bb90a3a01c275dc5dd0f8a284c4f187ff1d752fae2d985dd0ca619cc338835f0b060dcc3e287bd13c620b4486890711ba2fac5814a558b661774138800f1d260db414f82f1059a162c0048a5b042207d446388cd11823b5c346889b06be00541b98a2f14be10d40608a550cae192c32986730ce2160c3cd87bb14261f544c987df066618d4110860a94ab0dcc76c859d0bee27ec74d851d14a93b662ee83d91196116c56e850114613b5e138800f1d260db414f82f104223a4460e8e6b138d3b562708ed09da711540b74ed1893604242654ecf8cb619341994ecd86e6271a765c9d716053b260048623085a0fbc2114ec79326)))) (q (q (q (ReplayFast.packedGroup 6 0x24da50dc9d706492526122812311d223bc0758e8107f625445248ccf11d603fc00484eb1ca5239e2d98582867f10e44ae40db9a92198432880db128e24a442389bd12f61d6c3ff8b790a2a141c6e58c9a8237286c19f8a4881b7036c33186650d1a19441038439064225ec3ad87ff1512372c2f388e712a6210c492894511d632bc64d84f10235239e5bc86631292248441f894111cd25265bc8245024625244a88935106a246c473495187f636aa4a4cb79129624b442588e78a0e326a38ccae10b09157e328871904bd036e27582070366036c277c65118320f0a21cc64b0ca2335206dc0db03661944190873912f61ed43ad89b50d22157421c855e81b70b8417182d10366198c332865106421ce44bd8ac50f6a1d6c6288c4d136a0e143488bfd0d72157c3768781090213bc02f80db1921233e1bd83be90730f8c3be461f8a5234ca236c9b7145218ca234c70f17f911761738c84885f06d411bc2e707850086234846d0042187a11ac1091a3d0086467842f046e16942b885dd046a008441c845d0cde2a2433085fd1c1e387c3fc8cd7041a265c4fa80b1173a30a45f2818705d122861f984c4846b37c44a882350702239c01083491141247e4cf86fc846b233c6f8891f11ce254411b85dd0cde08dc01088a108d211b454487f913ea2f9411a8948923f254433782370dfa199433782370ff220144c989f50ec2278c3f7869715422c1c4c382b505ce009c48f883908ba0efc3f887ef018e05dc4c7c1e1131d28462ee8e288a33178c28c868a941f087419b49a98872281a4a1c5e50d05243e1128bb481db03b419448698e122024070832288d71c243bd40218042233a165c3e30bba38b425b40218042243c4348021121e0d1421788e7061e11a423584d3128626a416589489353042411b8571176d25360f8823c90d30d3c4344021885e08dc01084f38bfa16b41718e1688cf19bc3ed87dd13ea267c34a84f30d09008611b846705c6247c41c845d0b6619bc72085dd19ee335457b894d004220240558bfc929b081c11b82e3123e20e41de87590eb625d438b8321065227746b18313062a284400e86ad0c02172a233c23705c610bc1c08d0c846f08dc4a6846708da19024d1cbfb082524be0198072924f07fc194489b80c61b3c35b487b85ae2aba3c7c3850a651c3616b88fa8c4b0894198462384263a121d3c317175108de1d3846908da08dc30fc59b129108de2e882368b9f081c12d45598ae20fcc52189b6846f233c11b842f9be225421d3c94d11420e9c17e8b4288530b7450343b5861e0e0449743a7885e10a42fa43978d1a0ed21aec2d703fe0a0a186caa113422a22165c46908da166a150c5010ac908c61038bf713162a320c4c20714ea2fda0b3ce39041a29d2038c3bd1342291a014c16704620a544488167052a0624014836d0c4617c446b80711189077e0c1813082cf0db400782711d2600a40b383a703e63b340ef421191ae21c46e2895c83e72e7c2f8829e83bf0db4749827102ce0e9c52b87fd005210d4216800f0c3e08441b681df03e6174414f82cd0542245448c887b122d0a862ee894b109624b446b89a30bae141c3bd83bd0eb225d4190832901e220220efc36d03ea3acc14c82cd061a325c0ef41f39d5e07cc3de896112ca235c11bcd6717ed08461cb821083e72454758891682cf00a4216836d001e00241388e930022059c17881cb0f1e0a7c14c8b990ba217c422581f50c3e08441b9839b039e030c0b880d901f601b40f9823711dd07ce0f98e770542235c46a88d90bfa37ec334866f17761eea150cb030e621cdc4c9898916ea16241f1893a842309c41b68e93001e0bc414c81ef00520a7c2258b9900120044165835d11ea030c0b8814101f507ce45588a7112622a4448866f0cc215c46fd830f0f761f1450989cf13c61ffc34084ab1601059e014836d001e09c474981670ab2173c51781f30422295c150814f1da507ce007855906da3a4c01481670b9e28bc1668373112e224c0f98b9f029e18940b441f386da07ca312c0d911220ef450b89868b9f09c43c7829f0be207ce0f988a88ab30db44e3430d859a2e7c752416786da059c18689c682cf059c122802906da09c4749829f053217442f881f51cee2fac46b430d82ce0914014836d04e23a4c166830d054217442f8896111de3acc58e430d859a0dcc0b381f51d22283a0b3c00f04e23a4c18681df18760b8c10388c102ce23641c0887a82cf0db4007800914b609c4749830d1876077c10388c10cd208942b8802903ea0a8422584551c2617441228629053230741718e7706be0d941b98a2f14be05c405c80d902ce3a6c2868927119610741f885950fa21f244cb87611b9a1f6c1e085590c790c361b682711d260c3414f85d11cd63b34755430d86da003c74989c7059a226c1b98a2f1d56374c3ac8975133e0c841948eb914d100a61b6800f14b609c47498015138e0d941b9814f14ae00a4150829f0b9e07d416682f1173e0aec2fb830d0e1a39dc31287fd141e26a47554a0f92c223bc50788d69353374c3ae870b0bba18d244dc8d51182177458e470d805209c41b68365029e08e444d430d84e20db40078365029e3a4c014829f173e295c4e38c1b115100a61b68e9304e2003c1b2814f14ae271c1b9830d1b3e00a444b82f10396062414c88ab114e) (ReplayFast.packedGroup 6 0x385e33288931c2e23aa595cb2b0cca198c4744e6190e6199442d411b8692046a58fc3bd163e09525f3c64d0b6a2f9a6e8c89d0fe60f8c2d88a3b1421046e06d864d0ca20d2c42a88731ba2198c435811b10ca2e247304cd399a61a12749c43910e139ae40289e3137139861f185b514ed385e286820714ad3746439866110dd370e70b88049b4303843844d678bd21afa699ca73013d341e30c85a2995f262c2c34c9b82a62cc264bc3a906812d2e0058013002a1eda598c013001600543f1464588de191252dc4810ab5290e009801500161eaa4a4c3fb14451fae18484951551188630986c8867f1b0419042618c26190206dc0db069a0cfc13087eb07fe326c5a387eb0c4225224e1cc97114d252652188a48fd7036c19f82610fd6252471c8a5d0a7e282c26986a30926270c148494981b609842008caf1cfe03ac4a48d668fd7036c1308621068a387a310c64f0ca203ac2758d06867f036c1a687ea81b7098419f83ff0c9e194406d8621168e296c6e1462196960cfe19f82610c9619446998e3901b62cc41a48dc5137a25ec3ff8e1f09221b2452e853f0aca15b4280818d0c4237e43444b319a66036c71c826116622d1c52e853f1b412ea62868ba89663048c3288b310421036e19f826101b6258c334834911e134ce19f82610692313219fc2610fd60cfc1ff8c9b168e0cfc5a54c9b84c2374219fcc9b067e1fac09183531a6638e46ed849504c219446e288a512b626f4729cadb0e6d38e6027805309ad376e1d886a70d4a15246e6c617013d326e19f8261024610046d58dc519352fae1ff84d2867f1fac130833f17d629745a3853f00a6368626a86a3032e0b24148809e97d7098465784391acd1fae13080db0ca2258c4558bb70fd637144de895f0e6e2c3e2488ada8fd7036c3288b3112c909863f5826102460d24587819917d6184c3648b4a97d7048c13087eb069206643278651137a1ce44bd89af0ffe284441c893c9697371471c893883330fec524859f09a6066408e8263000e111a587c7eb04c2036c32786511b8a26f44af873912f626bc3ff8839142224fc4b283fb0922167c13184208fd7098426080db0246192c3288b4b068a36ec5db8ceb161e288c309840d00a6167436486a30d4a2a5404f894d1bb615141e286470c86058405a85d10fd63074190897b0ffe0a6a587c12304c22d2c1a28dbb1d462c3a5dbce53127d2d2e13080db02460d4c5a58d331b8a3a525a5ce53023624fa598c9bd13622842130cb3101b6193c3288349165608cc4de873912f626bc3ff88391b42284464886130dba2d2c13088b0966339ac59883b7068a33ac6e68e9317d63242598ce6b02460d4c74886131cd6398474a812306a6192c3288b310fe62eda598cb311d4710e47604b318872255c07584e11662140428b888b1d460cec1d7859d0b3e1a84029896f0ad13a8e3528b930c3a3a864b78b7a9d2b048c1a988a508722574747c6dd0c263a3a749ca23081a014c1fe8a951161398609185511bce3982748c59d1d1f0cec3524e858d4e054c0a7854a9cd7036c327865112b222ac72984e1040e03ac49f832512921ce44b289af1b8a2cc43be895f0a020f745298cf5033a015458d4bb7976e1a0a19fcdc5067e2292730c0eb0a1a2cc2519c9b7146620e2729cd49115538f64eb88389c73193c3288a5a961f2c3c4544dd19ba232ba714c6691275389e2a284da8cdb19b435b4e1f92b619a44754e1793c627226fdc2df11f537c610d86dc907313b441c4dd19a92370a64bc669112531366268c969b9f244c1a288ea9b9b225c45183450cd6224a6e1c93b0cce24da6d0c8e30cd624da6cfc9d1113a169c45349d18b6a27426b3c9610cce255a699c53f14ba0cf426a4caf914e199c4514c9b92b6199c4a94a038366280c1df4c4d8cd2313264bc8ed0cd62552648c8ef0cd6255a628c8ef0cd22582626c66711d130761068207111d306e6d084d28053372c5034021804200a20f9c02103e50a5601082948473008411c4c1980423a3a1edc02107b522c601088b091eb008447a4a9980422a62005c0210015004e010801295df008457742f180420bc23f5c0210fd500560108014945f008451743b180420ec25b4c02116d1297e0108a5e941700845054b6f80422dba5cfc021173d2a560108a9493a700844e94a4d8042293204ec02101390e6e010839a813f008404f496f804225ba4c6c98d06412fee0cd819709a92fae07589489733022414c8b99177700ec0b84b439b962c560fe87ec94cf26242c040db8042036c33186650cc2192c3288b43104e23b44748893162a2a1c4de887912f61ffc5bc8a890a021774477878b12de15bc2b4849714cd2c563328b4301d6193c3258b1511d52d0e06d866116860d244534bb7936226f25d4ce2d19712d0e1a4866301b629a432786510236227452dc4ed14b620e258ec4eb09da24e258ac4eb16292c3e314864f0c9a227427685b10fe620e41f18b0e94d30d244514a578ca21cd639a832081b710e406d49498c9a194410385b3064a1cdc4c485dd0b05036e06d86630cc2252448a8a571221296e4eb89bc94af245c07582450246193c32882071a920c94485873912a226bc65c8912929319943308949068a23b24a4c6650cc6193c1a289489487081c327865101d6352419289390e7226bc65c4a299a92)) (q (ReplayFast.packedGroup 6 0x140e27485028d1f1d0440687430dce08942d6868f17c92a0e103830f044a2dd42d485710e7e1d0c4ba8a270dce2c0c3478b630db5203e1c085fd0d36204c40787470dce2a0a3a7c1511c92004a0bec34b10f23ac4291834b0a5223a45b0852d1182143433788e511be209434288050ec205f464c81270e9e22bc01087d7003235d4434c66f0a1a1a1440287611932278c35b8869138529463378a509d630d2c460850d0cde239446f88250d0a1fe440289f50ec239f41038d7513853abe24f8b26976708945d94ead844a0e9a654cca9036d33c6678833289b315c42d4822509822aec312831b01fe044426c86eb07e233b42ca899909f53aae223803f083d13ee10484fa9d5327d44c983fb154a03fc19883350436195c34b85f70b453a9e0558560822b03d408a4d31844a2bc25c1c9e316051bbe1c081ad0a1e1b82374c0ef130d1b864d38b78836f15740db855a822b045406b46b38cde143469840f387c626145c18ad1096e07e4104849f0d661ba40794605932e264c1c082251576315c312896d06320c6c0c2860502221bac37786e10d592c3e294850d161e2962533c78d0ca6299a6d6c333066a042c10e45a18bee086c2d044fb87d616120e1c08702e205a402084fb0385315e4c989f51b591e261c0837b11b51b8637082e118ad08ee11d87889927310c6494ea38bee1672515ca8d0e6225ec3a4875b119d029633782d7148e17a45158071100a0e141c18761078602940dc4d4d8a2e35344028b78931b195c329898c9d2b12542104e93964620146a6c76113c635320bec37b02f906f60a781bc9a9b36ec06fcd4d062a037a6ddcc991ac20efc6dd83c297e715c42d48bf29cd7001404e4dd185c21ada3a7c66f0a1a1a14402876103fe37440da89c282fb0c443b089e30e9e05f41df4e598aaa0efa629c52518a5357607b80f50fc51a3e329868f0b2534762b883e31a3a16125dfc5770c061b6c5df4a3b8a2e28ea07ec3e301f9355e0778d5d0cae355a516c975130a28b2714c2bf1cb106de05781b69c3f0ef41df82e1037106f60de81689c2f029c0dc48cf8cf60c444678c43194606e41bd80ad077907c60f88e1699cb01346724b73801a05445b9809e83e30d040f8835e9c2f0d041af82bf047d374616b83c2829b143c0778b5e819f05340674dbb85c22ff26b0c19f03561ada6a6c70901d9336e1c28d0899a714a46a04be388c22f8a653c04700962cec41f40ed81da0c820beca8d13560ef4102817c8a070f8c5138985040e16145c18bd50ae615d42814b8387c6289c4c28b8315a131463e0858897ff081c1f18d609683181c64c8991194d2cb673e86070d292a4e409880b13c6289c5494b0f8936202c40889850ee6353254bc761077929de0ff85b519ba17a432d833e94db0b5c5ff4a3b81de19bc543865d1721270e337850d0d0a20144f187f913ea0c8419480cb062603c435686b115da2ff4296852a82fb03840d240cd82fa0332348c1b30c9613ac28689a50d222802336c0db1682236206bc15101ad01862098a7f00c107560ea86a68abf002c00a866c89df03dc03381c9028910e624a8b6c83ab152404f41c3889e147a08dc1d50386027a06dc11b069e036c21c834509dd10e61a780db069a2e2442a8345087236ec43283e30b6a29da21cc0db068a10e2197ccdb0b050a9e2a286a282370a9c06d832f02360d44277c85b0cd221ba08dc32f054e046c1a8855f09de036c326886514da0f8c436853f0d46184c4388a110bba28ea336c0130fc119461be82d50779157e2778351033113be06d83510873216c335886a865f0a9c21c832f1386157c6cf84ee8abf38a4471432f88720cbc44b8651121513be1038e92865f10e408d82a7161e0cbc27788a9113a184c3648a6d114913be58784ef0abe184c36489390ca30f8c2da820714ed157e49e8e0d1d663a4a277c6511cd63a52197c4390c9a18a46e8858b040e10e41538b2d0c523834171811b161e130434686510642157c39b804500ba1b0c12b8651064225ec3ad87370e1613bc62783bd02f20cbc159866c87b7002c1ed443982360a9c1a98b0f0ca2334c4e18207064225ec3ff843918a23a5470f853f09222a5c26a4cd382360a9c587835307f6333c26b8009027a111a587ccd3161e313421c86dd1921334e5878c4d19a601445878c4d08723244681840d047a22c404f8009017203042118e1304c1334e1fe8a2308723242602c70918092c3e449866b11451de618181c90ef1295e32080c10c851fee053825c854f0d2408d82a71c2e1fec29f8117822e13523fdc7fb01b6194442a886f1712295c1908737168e2c3c1ff47fb8a7e1fec6694e1781b6385c1a58ea29d4b14042b742a78696036c325865110da2e241534ea390d6199c4374e9387c629de326865114ed39861a5885e9c2f046c7478cd38696295a153c50d19a506960d282a699cb01b404f4b2d88722272595cce50d05295e06d8e9310a9046e08d80db1cc20d4452b4a3b8b6228ea536c50d1d2a29b432783e309d212da52bc0db1cc22cac5968e1714ae22ac47882071a5a10e439b896513122f9c49f83fb0922292409e842094af385c06d8e610c9619443328893040e10e45438a57064223bc43c85010e6e0734529898917ce238a596cb2d0cc219944764e179c2e22ac4af88f11a5a26c474ac64b1b1d) (ReplayFast.packedGroup 6 0x1ffc34b83bf077a2a245bc82ad035e068422285bb0a0e3222396c843124a25142968c688c57145c370452d8cde1cc44bd89f50eb61ffc34b83bf1932321c5448b7903422bb422285bb0a0e1e6a175c0c71b8a06d202bc057026d06d6079886d036a0e041c2838310b60d242868b79100a1d8440a886110ce21546ba862a836b14345bc88030f6a1ffc51f88050ec21fe44fa866f102a2184433852b0d2e14b4434824514a20ef42df81b5055a270c57686b90e5a2a0c17548698a1a2de43fc89f50a5614b440187b5100a1d8440a886110ce215464c8a51036a18aa063c0c707020e141c1888310d223ac1a48843124a251431488a51d3a336e65681f7040a334c54488050ec2278c6438d6e99a703ac2f185d518c21d646438d6f140e25ec28387ff16f131864ba8ba30646141c6304cad8cde03ac5558a4b12f606bc3ff8b7918fe356c6c94883818e0e041c283831b8a21a6079886710c22054436885b0a1a2de4402876106922154217862b9386081443440c7910603cc06380eb0cde32b4452834911d6261c398897b13ea1d6c3ff8697077a18ac5444cad908624944a28c94910703cc6e280c790ce218440a886d0cde14345bc87f9100a264c4fa876113c61a5c34c8be51ba617dc296886f10aa220c42d8987018e2c1a226c9bd089a2aaa4b9c97305d532a61f484be8d571dfc27d86aa994325d473d480f862a203a602cc410a652c56384880906410f561ea83d10efa218221fc43f088a1622079c0f311b203cc4af850d069623c44a78931109e30143ac8975133e2e8c58386850d1603c407086710ce62c52602c0f312be0d2c4788919129e24c44278ca1100a278c583898701c230146464ca192be23c448c8d0b0a1a253c498884f1b961a1434586730bce35e45f58c8d86a222aa5f5c2e117d530166858d75180a091a4c7c9c50bd23912063c0270fe2031c4c74beb85a232325e4c0e11a0a1efa5dfca35160d2c865908b3a96bf017410e498f877a0efc3f780ad0552263a5acc76113c60f0c06f8dd096431d941fb43b58702264c4fa83b50d2e086c7514a85960e1f045448dcb0f7e332458a458f8cde0c3c1c08bbf0b1e1cc43fc8b07130e2a245bc802701c2141c28a87ed150a078432f87470769163e1878381132627d44e7858f07692c5e39887f9130e12c45bc45a18b421a5a587c3bd077e19440568ae7833e03b2045c08b138903b657686b7164203b2541c20b03f61ab252cca4f0ffd29463fc880513ea1d8472c852a81e70d440794a4f942628fc69d84b693e717dc166864692db00843e6422d83c208b2408c0f107d6293c3e0480f81c23aba0dac1b5078202c42b047c181e233fa3dfc0e119591cbe1778e7281e703cc1a588d30cde244c45288eb070224941238bf5100a204c5448b790d2e16ec22285070e5e3284686472f922622941718e9a82fb0e040be880e8de3145465046ef8e3a1812359c5dd0b661a043e088fc8b1b264c4fa8ec50fe1155613a800a82af0d7c0ab836488e319ec7628a6a836f0e047634111932627d419a87bf0a5503ce07988c501e61434337834b11ba04441c78391105a2434091830f150e11c4488852909ba126c0db87af043227d44e78cd31c6a1634601891488e303cc1a588dd061e19bc543887d02220e2c47988970a1a1bbc010827f0d660e3c1c8882d120e243409181150fa600641038555122a398c48584e90b6a0f8c28186f10e2a1db4291872f09a60fc42078b1708e208742eb80e11a011cbe12b825b00ba1cba378c4e90a061ec40db4555861e08942d485550e7e1f2419b8db917b915562d48571040e0c3c4ba8a270aaa1b6a377c8b31b861a12359c0f30696044409188c511ba225c337830f150e14341c78391105a241c48686b30a4a1a4c10385b30bba27ec34082e50ffe318c50985de8d671434337882d121a081c2d985dd0d0220143ff880313c6284c3da8b030b1212cc0db455596c62c0a088c0f30a1a0444488852909ba126c52c8b0f1016204448589850ee61ed45ac411181e60d2c462850d0cde225c46e882d120e2434091830f0222148c2928555040e1acc4ba8a27133e2c0c34080e101e2179c64e86db16c6134c2da83fb12151ace39f87f101fe13522aaca8312290446337830f150e1434416890d0a56204c40887470f6a1fc45ba87ef01fe24541108a49121613a465440f3869603cc09188910a1a19bc44983810d0a1fe440287ff132627d43b089e3147e33ec1da852b0d2e0efc66d8b07056a06d42aa81e102211a3e2d883e31c96103a088c81b113e1adc37685bf125604440788b5e8b7f03845e444d98f0e12da0c9c65509ae1a6407f88130e8e1fc2079c0f30dde064a23cc4e915cd064e23c80f282af064c0ab44798696239446f88251d2623020bec68f12da195c55d40f382fa294429486b311a21acc26c85230246208446388d501e62d9c46540f38a1a19bc1c084e901e61cfc3d884790de21a043ff8a3f142616fa378c5290a5a149423185d70bce2f443bf82210de20ccc198831b0221136629685230702048c337850d1042231c4f984030b52136439f8743133e1b9c3408bdd0bae179c66c49f38b16148c5f5496d8bfa16b45f2868f13e625b2359c3810d652d662ad84b719a611bc5ac4a5182fa0e042868a5081e713a42da80f29c930e0412388130a55))) (q (q (ReplayFast.packedGroup 6 0x20143ff88010e3a28fc385825d025a18f22b3c3d107ae1602212c425029200040af85510b1614ce2ee82e30cde1a0c40287610786321c3ff8a13147e1c741c28383070216cc62f8af7025a09740248c2a825b0114096812b0fea159a0a4c66f0292227c171830d8b660c3227bce4911c905260af85510292206c42a84f7112214cc71d85cb8cde1fe440289f50ec21a5c29583bd077e18040bd82e7037114ce33780ef0a2e2a1c4ea86e1174619741898315100a1ffc0d5819f0eb2278c51f83bd065212f416a802b125513de1c084698696224a0a4c1490849119e010817102da021c0a887cc83ef05440fb816c884b0b8c1de8d8d0eb105261c08149102a0d2c412414987020524212422f87060e0433786850e6a201418987610e3a000c1e18711014e08bc12a4425918209ae2ee820708ea16cc43f8b4c82930e141c182e30002057c2a88a55069621846a68469069616cc430858b0a6603c407081490a0e10944ba899f1ab62c543bd414982be15441358d4d070a0dec171866f0d0a1fe4402899f0ec21c7421284670786127434980a709ee31bc35781488a672184337858b0a66141c212897519160814194442582be1544135838307020b8c3ac8715084a119c1e185fb014e1e6c63785ca8a671a1440289e317120ca223ac5b31c8111a628a85e3140a06e40538cf6884b1d6438a87fb078509ae6a6866f08d21d644cf86851ab6141c6af417d80be0972000c15f0aa20edc337817d1036226444f88a9114e17f444889e5024603ac1a9832b00022f94409880b0ec2278c4cf8ba3077a0efc61e8c7f0a0e0b540d0826a800317f4337837b07060e1400082e717fa1aec3d684251b6e09ac54485150ff22c944fa84e10a6630a2135cdb705ce2bb438f82df0df21e6c3fc88050aee171c4f1826b062626f2212c0eb0a0e2ba45cb4001870a0e0c07585fd0cde000421285150bc62c945d1868709c2202c23a8705185100061c28383195a03ac3c281af07861d643ad899f19162e8c37b8d5b000224cc00f85070d6a1384736812e8f0b0e141c18cad0bfa19bc5fe86bb0f0a2ba46af85d51ab6339c40085ab0e162c7e23f863895d303ac2838685100a1ffc4f18a3f137a298c4fcc02b1011279644f8899103619bc42a834b11260e042c78be51026202c4f1899f130e12ac342417d82fa258446b8bf511de0d2c63488708e2f2fc458f44f381d619bc3428ba3100a1d644f18c87137a3174555417d8cde05f41a584f3108e251c49488d510de03ac38b852d13ca374c55585fb0eb208144cf8c7f18c11c5e1718383070a336a2b3c05b00be2ba2186cc3913f2313a0fbc51b0a3a1d3a0bec66f05c605f44768847128e24a446a8381061e091c6e989e5061a20143ac85fb0bc61a144ba8507160e0c8c6d0877a82fb0b8c0be85ad0bfa209447288df118227946738383070a07dc0be88e5104a237c6a688790bfa16b4171866f02be216c0e684670eae1d643ae89f5133e1c2c61485670d09119e1718ce70bc617546a6815f0aa20f0c23480af014e18ec3f287dd08ce1c743bd825f040a1c240708c8a8c0b32641df817b1c3d130e1c087570eb6264c4cb8c570e2e18945ee84c30c0932c62768b250a2a03ac67c83e519151bee37d81309917267c6ad8c6098d3235c075866f125a252c4258e771d660ca44bd86c10a5a1d6c3ff85d70bce0e0c1c28c870d0a141c645462b834e18aa0fbccad040a07dc66949ef93de26844ea446985c632646e983c3070a06e2115c4690455233e445894b109621c406c80f701ea0ca400b873112f600843a4875b119e049a629c5dd07c61a0c3ff8a3f14263722628c615013d296e24d84df14b52e1652385e90ffe284c4db46bd8a6214bc24d879b170a1bac53f8d4f0d7a1db2541c515170929ee52385e90406314252dc5171962275252cc49b09be2282528c5070d09159e31d85230a02159a527c5a71ae51016069836682bf1a341db80c702be234a128c1af15d9057e34683b7018e19bc0798859134a1a341db80c707022304079885902be0d244488381070a0e0c46684eb036614342028b79100a1ffc3b086c7147e321c47d874d04a227ec09a415f8d1a0edc063815e93f7011c73749eb85520ab46d249c38cde191c32485f70ba2382c34b448193d629ea02bc0e900ad057e0798481070223041a488591122057c286866f196a1ec20afc15f11ae3a7c434415f912218a41c183850a1a06cc27588cd118e20845bc88050ec235d40af44818cde03cc4d2885882bf1aec3c2850d0cde314c2b0815f140e12042eb862d87c62964340415f8bce057c31648698a1a19bc2ee85b30d0227ec40186930f6a36c2399cb3b07da04ca382c8c90a6510de1eb83d10b0d057e21b843b149d01ee1618626804b039437a86f70e0a26143ad815f097e0f0c1df8c99190e009422182d700f51cb602e825e8177111c1f780730176106a063c0f3018e217c6e289128da303ac275850d19421ec40d88ea70e6510a635d8bd10f0a296a175c6d10f0906d64c18428818f031c0da82eb0e5a0e044758869040e220a434c38111d62aac4bd875b10d2321c441c349114921a64bd87ff16f2141c544844507060e146e58c888e5b03ac39688a510d2261c1a488ea8c0719bc3ab875913ea2e8c34b85150c06083c63048698cde1cc44bd89f50eb6) (ReplayFast.packedGroup 6 0x219449a891b106a35341038881014a28ac45a812700420a541a588e3199e0e0469683fd0b831634398429592762fd41a588e28473019c061410f80020094337862902be1544087858b04720a5427b85c111be06dc3988d2c89ef118c27b45c1898219bc0af8551040e16d41f18d651526181c2f385d70a0e2d0459686b50d2e1ea43c742958cde0ff466784b111ca209446f86af1a9a081c53b8a2b115e0a5409344b18702217211cc58b0cde057c31485510696205443088671712353451580a50b6a0f8c429812710ae3594549860704720db42f385d70a0e2d0434b83731abe33f40508e6b0fc1043e00080250cde18a40af83ff096217041038d9f07c629dc0878a9318721b8435e84d28dc323a45fa89548b83009425883ff15be1702258c86f0b5e12c22e0c0250696170443546bd8a46392429588df0229181e33787350d0a196c3ff8a130b09045610383810f1223b441288af0ae235342c288791426073408a836d00421ffc3eb8b79010e03dc75b44b18cde21bc5c4857107c616143e28a1313c61ffc190832916f2197425886068d571184232846317d1043e33782071b3e0f8c6b28a930bce175c61c86ab0a561a5c298810f07ae2efc46f410f8cde081c1f18a93187235942eb85e709be126c5ff80e119921dec5a086ed07e62fd408786e08d570f8c26f849b07020e0c476882511be0fcc07e84cb0d7a1312303c86710c220545c485b507c62ffc6b28cc901e203842f385d7193a1dec2c288091c991706195886f07e616bc26f849b10ce218440a866f171234741f180fd0a2a35945498a590996175c70e86bc804b009444841e7870219bc6d1879d0f2a27a43b0899f101a0ef41df8a8916f214ac34b8e1d015a16ec541417789a6135c29180ff0a5627b4535402582be00041db81770246079c0128dab06a60fec11d816d11a107ce28d8aa882db138424d8491104619bc70a887712de294c2b685010a4637cc3424025800205dc0f38123076e0d4c41088cd1196009443b805f09da231c2c5866f02be18a40b685b507c629ec66488ad03e62fb41f884130ed61dd43b689f50ec2289c59f8697077a1704378416d90422334465802510ee13b4463866f02be0ff42cd85f70b6a0f8c53d8cc9115a05b434b881310161d844cf8b3f190e0efc64c8dcb0a2a0684503416d90460dcc1bd812706da2e3c7388bc70be2122c28e80890c92116c5cf83d9029e070401e816c8b431e744f48747101a1684198431f856a181a0f3c1770246057c00083b703ce36ac1f8805308020d4c46a866f02be16a42b88cdd115a233441088c709221c1443b81f30e3e027446187f50eae1d644cb8a27133e0c7c2ca8a8916f2372c10f85e70a0e1aaa3fac3bf0f0a067428d8a528f0b12441de83bf059a06745548a528e3f124418181d10dde270a0f9c37306f6049c1b68e7103e51c160d389d50ff220144cb87610b2227cc1e146fb8ec21b1c38e8c8718de2bb40838d9c83cf0ffc0bb81e711aa231c41088cd119623042d48d7d070236d4409870511a11a4e3a380ff0c49079e1ff817700021a4c46588d5170a22b43158877119a2084463815f03ce234438f86fb024d1c7e27683e3199216a438f805f0eae1dac3fc8c87188a326420b8b791b9626a238fc9f50e0b2e6c29546fb954607cc19e84d683cf0f8c02f84ed0b5215c446688c70cde126c1f980fd08262cec3b587750eda265c4fa89cf0ec229145788e1d03ce321c083469387fe057c1b9837b024e235441088cd119613b402f8b85115a1a4c4688aa303e6009443b41f390462e3c1b68bc70916147404485650ade15044b7826f03e5009627680248d270f8c2d4857107e603f42098a590ed61a4c69b46e181fa132a261c1a701ca1bec4ea417780021b840bb8a551182130c0af8491119a208442c85510c0a21dc22e81cd16f21bbe2808a528c0b19bc28b89d5138620141668a9689872334410882310b2057c2a884c310ee11740e68a8916f21744280856f0ad2125c291852b10261d841de8c99059a387c321817318a1130e46583e30b6a233441088c70cde275452d87f9100a1ffc46881110ec2284c32d8319063636ec27d86b082ef0004370815f14aa23544638821119a23042d484c3077a0efc0bb82cd033a232c52984910a02270a0bbc5a9098619bc0af8551077e326438286ef13aa18140bb8e1e8e0b0f8c337870482ef14ac0bb88130e8e1892377c7f90dde2012357c8e311d21abc43c470587e60ef41df8c9914b6399c170817b03711b861c08a5511811abe1f18a5a884b068463841499ba6285c555400180020524454884b129624b421288d70d5e14b47598aaa8d5f235c496894b109622a41c1838509e61454283802991ae24b44a5884b11523acc555897b0eb61ffc6438028804b069c28b802519951096496894b109622a4337815f0aa221c446b8d4d11160734212845d0d0a140444588d71296212c4548eb3014a22f44678a2b024e0db414a816d02e20544043801688bb1fe440289f50ec21814295442587020c361a588ee829305241868891084a1172343c9e3187a049a22ec89f1132206c33787f315121fe440289f50ec2278c34b83bf137a2aac30081a1035e0c4c1078d6e884b0e141c187f3151220143b089e3137a2aac1898315041e1174495430d8cde0b8c1868424825b)) (q (ReplayFast.packedGroup 6 0x134c26b852301fe05b447183811a3d05b6075866f09da0f8c5928cc919f2145439f86f5101633ec0988c0d1872387434a88df034206bc6de4111857a162c115800102be10041da8c0b0cde0a54088816d11c605de1c0823482db2c9428380eb0cde0f8c5278ad30fce01240c9830f11bd044659285070cde0a542b88937107e24842d383e3045d01c6089822b00020d440bb8349118223540b6819902be00041a488cb07c608ac27684c1104623041c0862b10ee23543c5896f119a2084463866f0c52091403888ad05fa079c4fa81110d2e14ac18b85f70a46049c0b085691ada146c5e341e789da0f8c664838102be1d5c3b587f9077e2de46e581a10a0214543cd81e70ade1d94094846f07f21042038c381148e17a403887f90ffe352c1678111147e045432e83191b3612ea0b6c15f070200043c5866f11a20c7c0b683fc863f04242cd85a10bee2e9c1c141e7870219bc0f387570eb2264c4fa899f167e0cc434b8dcb0a2a0c7a0f3c3810cde2a841df89eb03c905de08982bd02be0004460822b070218ac43b866f06a2079c0bb84910fea1d5c3ac89f5133e1a5c54485f70ba219020bbc8c10702162c0af868d076e0ffc46584d309ae05dc5c2854113e2049c456836d1ca1079e41088c70b16057c468840103ce232c1dac49108362854150c26500d6386a115c66f00020d4440a886110ce2164115886f0692216c18782a0845700041a8885910ce218440a866f057a216c1c0858f093621ac2c6822a8227044c46b866f076a0f9c15e88ee87cf03ac1c08235130e17044ab43b580020d4443842a1876a1cc43fc8987160e1f045448b791b9603840fe85070fd9044e15080010692044a1c2c4ed07c616c46e4858101ba03a464e438389361384084833115ca132a150c00102be154415082bd06a219bc2ee8a890ff227d461c8805102a218442d8381036e172a15ec34900010a86000825186a22162117c1930d3a1efc39b897b13121ffc4db83e716861612115c7310ff2261c2558b78822b06841284113822a17743378a890ff220143ff89f50ec2278c3b78a13187208ac34b852b077a0efc300862f0c62148c17381a10ace044c11782a101d62aac4c3820f03fa20946b742a18432208446088cb17c63aa476a88d084570e041c183851182209446f822a846f0c3c4de422f908e24a446a822b955626f410781fd101235bc2128236822b00041228114836f1d844f183bd077e0b9c16a8ae68287137c56941158b4a17f42ee866f1512383c7108cd70ff20b9c16a845f132e27d45da8697009207841c0822a822713b41f18c530256105a052c57105ae080c38c8aae804b148c150400182be00043378025014a045409181b7028636ac029811304760fec45184e114762c9422e88748227057c33781b70286048c6d5849101d6227c44c881b114e100426081130c5621d43fa875912ea180c5554113865619bc346837306f60e0c1c28127022620144ea8a89148e21d42e8888f171e34d2089c0eb113e226440d876113c61b1c4de8aab06260c5410788090d5a24ac21286eb0786044c054812e836f03ac4498381046a261c45181b70e61050e44e84ed164a141c28a80eb113e226440d866f0c52057c2a883e319f21bd440581430b16064c569869d12f61ffc6e586b5165a1ea460241938f2228fc4f187ff137a2aac5448dcb06260c5410787ec828722741f18cf910161db43ca8759065613b459285070a2a140451d887501d6227c44c881b0cde18a40af88a707fe367c5c28e1d111e050c4518aa303260efc1de81a103cb06bc4b9419386e60dec093836d171e30bc2f8848b0112116c2b783d90382001401f8b9f1591050e1f184ed14420fcc52c878714fe14c40f24115814a00940af800110aa0454248834b0286224c0298381057a181440288750ec21fd208ac89d113e226440d866f07c6043c449830f022a12c41fe81b70e621e1c3fc8b17150904561c0889f1132206c45383ff0b1e126c45184d30a46064a087c34b10a90296012866f02be00040878491014a048c0758dab045e04541e8820715561ce439b89af15b6288449483fb124108be61c8c6b102504561f8811507f608ba22ec96f0ddd08be10384f31556011c41f87310936138463a411582be124410384f31556394c42340a582be19bc08a80a51062218415e834b0ff2237c1878c36822b219c1a584f6814b057c1db81150b1602941a9814300a60af440289e302be15441038d2d06420ca44128313062a03c4077845d0d6221e45fe81cd05c21bbc11740a589221544346834b047620546d58b891a9a28ac052805307f6214c093885712de0db4529856d14ca146c2a7411582be12443378551076e14b41a9814300a6100408a8605057a1fe422e81b710490af62488a8916f2174428086490c82294c15e89d2822b081c248866f070223b456d85710b52200439b8cdd16f20ca425a81148287124420d8421028637845a98a528a5b12442a8834b102a36ac5c4886f1a9a014c0528a2b15b6214c42b81270eba200404e8c990fea2a245bc8dcb01420e142f38d92821f00940878d49126a246c41a84f3840e2aac4bd852d0eb61ffc1c1838509e6321c6e585151b25181e02f84ed01d62aac60787390e6e25ec1dc8ac50d861d6c38b42959282126c355410f804a19bc0af8551021e) (ReplayFast.packedGroup 6 0x13b4270864d14ba38bc3c186a5126e148c309876308020d4c18f87248df70dcc3c18a5d0d4e1a942918613189a1bec1bf81790306230432680eb0936345237dc783076e048c37d8352901323443fdca2911451e0e1b988d711de29740758e2f12ae261c291873104321fa237dc37314ba000435385230df61a0c2e8870f104e1d8e0068005001e208c3db872d81d61fa469189868e1f1a9c2a187251532238237dc37314ba1a943098c4d0d4e148c3fc8219194e1cac2638827154e17e60508724898f20144f187f904321fa411b88d0874b25bc28e899c825b0ddc212870f0772138424d8af906ea0de4402812d098e03a409586fa825b201438e85d516562bdc09685f918b20e92395c4611a822502392c6a70d4a150c6e647239ab61e24369ca070df2321231cc6e3082917b610c8382898f1efc35c8a06898b2a64396447f89fa283221ec921107e281a204c5150bd90a1615782b70efe1ddc35a86d90f021ea43fd85350e461c9410c87dd098a18e431a840908fd008e15782b709c2126c2f287f9100a1ffc40082190e5628fc3858285050618e431a8023087a01e436986d50ec61e0c205847f199228842048535024a131a3fdc2850506008c03c47f58f261a9223fc08d056e2c7a205c08d056e18e431a840b08fd1f9e49287e71261193652e88e88bdb17b434541e98c9a07a419b47f19172297445b44c38986195457147ef947a1ec46d747ed8eea372c50385150bce1a2a3f3ca5d12411f5e29187e88f7f316c5618c868f7b213c4218a5d107d1e3e4cf8775130a1a143458b3f18f619c422086b48f1314546c247758ce629423b7c8c7140d1d3e4fc8aaa8e5b01bc061471f8de216342c28da70b011c5e1888d1913551c1601087aa841707ec078820b065107ee358880903f60c82378c507191d1bbe07783288ddb11542904333801a00143f0422786660cd41148227151d19b6101887a8c9f196c2c3460581ca34aa226c3bf077a06840d782cf036a1adc40289e30899120608484e50a521202000c6050001172e10383288003172c00080db0cd90af645d8021057a1eaa302c6050c9d1bae16f88a88d232c8c0718b948cdb234c34880008cc321dc1b688ac8c9f193c33280008c9f193c2e581230d1a230408c800111ae198433688d50692254230fc49b1c7a30f2240c61f15e6120468946e19a92234a35ecaeb0651136e26d89f109fd176e2f685db0efd1ae6283849d17211abe35c878109051ab606d80c68d5717c4324447193ea264c238421f843e041a327c6050c9d1a7624585f11861039e06d80e7101234621f0c5b507c2179c6b2464f8c9e000433283491181193e2e5868d0d3a0004325864d0c9e19843328821118e233446588910cda235446083e3041207e402f84ed0b6a2fb41f884130eda2614513899f097612dc2c0811301ba141c2eb89808d3b172c34680010cc2199446588910cda2354460805f09da2fb41f883e30b6a268c5f3466385c205da320c0a704a918c6170872c80b301645af462f9a5a20f45ba462b942e037a302c0db0001180e2b88e551575180602580490b2914ce2f38580878305441ad80fb0076248a1bdc83d1605070e2708b3b026a017c02d83808233000406d8665118204640afc3491121046600082e30232049c1bd83bd0eb2267c50841198002036c2e5864b13de21dc1e0815f115a0db4010868d0cda198446a88230cca23042ee811911960fec66087cd013a01a42108eab083e124c05f803d038504662d985cb05c6198c330864d09da017c08c43c18002172c17180db119a1984434853282330f8c2c08bdf0f8a1f0c509847b0ec21dc43ef83c1082618d40d0860112fd035e08c80d68b97172c000866501b60d2c46045cb8002036c42c45c193ea264c300822119e106d616781b480ff10ac03f45ab840e1ef2296c6670a5912d633484b4829b13740a6442998fa10a22d0c66b1b5901fe04a807e8a0716d4281459b8cd6395a123c0db048d11b62d5846c8b1f0e3c5e0446786da119a2c6c3d7193915661b68b728a5b169c2ac44f78cd63482279c0db10c507de1b681f6862b0c545e444b58b522eca258c66b1a6108d6335823489571984487445d8b5e35fa1fcc667149d0f9e06d8bd2876b036c68f43838cce29621c0c04b17c50c7e0378e94857f199c57842bd86da1d3a14ac34d1cfd08be06d87f08457036c3f741e7857e25320f2c6590979064e070831506450646173817783560f0a0b6c1af05ce0f020afc2df156e0642032c0e900ca04d2022c0451c2d044e28a85e70d01044626f898713ae2b4a038c35110dd0006000811302be0d44337822b00e203ac088834902da38e411788ed02ee066427688e282ef28ec592850111da21e43c5896f0ade15a424b8541013d05b60af800104560d24075866f0c5209140b6817703260e044c3862b046a25ec442875b0fe9064e41388ed11d2126c270878b1c2a2c9422e887882db13b40b6417791c605dc49b416d8cde0a540758a9f07c633e43ac873f0f2a202c653816d07022a8467d83bf0d2e0ab408281e482db2c94283866f052a03ac46f88e903262882088c22b01d62a7c337800102be0d4434683b70b160af4088816d0922079c117c3810b82261a0f3c8af05fa192432385f10bde189c5f78097013614e42b685650a36076a0b6c58b07fe))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0a0acc001154e05644bd8c3c87b300a42a8837300021f9c52e83db0692228c4a0883f192a04b20efcba30eb105ae3ba81598eb61ffc391408382f2077a014c12d01d6036c1ed83730106297435389570a46126c27087bd164a14042838515069222a46a4893d00523acc15282ab149606745c98b7a823f050c6928382810704b407583db06e6048c6f28a5d0d4e1a9429185430c2e184c30784010816126c2708b250a2e0d246d5811f010621d45ff8880823f048c0058013002a047c3d5823f0eaa0e0c64b86870f39020e1b983db025a1384592850114ba1a94309840102460d246d586170d4e150c6f280eb091605ac44e88370e4a25bc041815908b6172c4e882070ba21b020b5c37307b62e4c1b983db025a1384592850114ba1a94309840102460d246d586170d4e150c2918de50e4a25bc04181590d3a3074555873104320e0c30388a682b30f640038009007a047c11f816b192e0562205c34914ba1a94309840102460ee66d5880882b73794411812314ba1a9c352872511a2148c309860f09c223542008bc70cce056c43b80e50a2e34a41f988cb03f30c7c6d5415b94ba234427088230e4a056c28e81d108e507b63ba8980825b231c41088cd0aa20f6c195837300022974468849b09c210d446b81ed033a069c0d081af077204b432586710ce619d40938aa7054a07e401185e50f120a12096c1ed077206bc0d081a7033a10d446b83730d4a17dc52e88d10aa2000409682a506ee049c0fc8023128507e641186a70a86027c43b8de5115a19845c68bc7091a102a096c1af0342231c41088cd07b60cac0008aa7025a1dd46ad8789140d04b61dc88c7104223342a883db10021c2c1a488910b6618d42f1812c83db10d446b837314ba234427083db0d4e148c4638821119a0cac00085c70cae192c32986710ce619d409384c307861d5c3ac875b0432267c37b8a810f1203fc0c181030d6a325c3a8821b06920e5444882af00ae26040fc81ec8b8f10d41ed88d709860f0c48f875889870d2474f443586e6297446884e10d4e148c3528de50c1e184c5e388d5086a06740d388770a3a11ce52988cb07061e543cc8a270dc611cc2e889b688e71a9430988d514ba23441f988230e4a37943078bc710ee020c28e84970e1e116c44883dd0b5e320a21ac37314ba23441ed86a50c2623542008de50c1e2f1c4118725092e02843538523104223341958001024611cc33a843503062a9c1a482ab1b560f0c46585ed0ead10d627084c3086911ce3528de50c1e2f1c4118725092e297446884e10936385421ac87703a2102e28e856e87b70dcc1ed837706f20dd44608c3d12f61ffc18880eb087a209446f88e514821dd428a840b1ab61be46038a06881723bc326849b0ec50f6e1ed843d06fe0df41b9840b0ce619c432b8123086a08442398dc5046e2514492884312f61d6c3ff85c688e719cc33888cd1042231c46981b309d6143423985610f721ec43b0899f0b8f1e2436944358d4e1a9430786170b8e371411b88450e62264c10c8b4512a615142a48b31013e10d40508c888b8f148c41188cd1042231c46981b309d614346d887970f6223444cf8b3f0a921a2c04f84411701102e1ed843d06fe0df420585c71b8a08dc4a28925108625ec3ad87ff1ab61e243ba86f9190a32222e3c3db11a606cc275850d161a2802205c3db081610f64608dc511d5102e1ed837306fa0dfc21e88d309d6102a21ec123042237141878237128a211449288430e6225ec4c982190ffe1a9c3528b450c2e254c2a4809f01421fb2205c8d3036614341fccb0514010f6e1ed83f90ce619c432a864b0cae15441b9843d1182239446f882501d626f452e86a70e621ce439b897b11d2148c10c8ac5135e1c2c3ff84e1144232ec3c487bd0cfe171c3bb86f90f02102a21ec6730ce2192c32b855106e600041be837f087a08dc398873912f6264c10c8ac5135e1d6c3ff8ab50f12171c27087e70da629744a046d38ce619c436945c78c96171c2318a5d0e55171e09183d501d619cc338878318ed10f64668821118e297446886a709c204242918a81098e1e743c486f90ec21e6c21e41e99b3633b40f486da87f30f6c1b9800107f2230447288df104a036c0758a5d0d4e1a9447485230bee126c2708b250d7214543c187bd154e0abc2e3877b0dfa175607588050ffe278c51f89bd0e9e28822e3cd5b0baa1fe440285c713c6196c4de476f964a1454075876e8f7b05e40c18d148f072c9428a80eb035e0b9c3b7c9330786322c3ac43f986e60df41bf83f88bf3356c0758b250d72145436943f98aa229743538523098e356c3c487750d060fe43f4879d0ec2278c11b88cd1042231c3cd8db7087b04541e143f980021ef43f388d1128210f46db8237035e27f21edc3f90cae192c32a86710ce61e0c1b986a51bca183c3b183db0bf11d8e52e86a50c26100430786a70a463794460864d17de23b44de84e109161cc439c8219135e0e0c3be8b5111c517e61b986a70a4629741be837f0ec617e43b743db886a14545e383db09c22c923b7c43d0fd21e744f18747046e2ad4466876e887b250421e485d81d608dc270810913bd1bee54c864887f30dcc37d82b306fa230447788270c9a03ac392849b09c22e443528e150a02184c43c88ed03a2294c1fc88e28df70edc09183730df6) (ReplayFast.packedGroup 6 0xc4e209841507be1aba140c003000219441de86bb05021eb426385350ce60c4a1aec3ff000600042a88b4706ba230446f882511ca238c47688ef11d203ac2768cb108162c943ac86f51882141c28a83bd0a6a1be42ea87a686bb000c239835d076a08dc11a8047020a25ec4a0892112ae11e6328806486bb11cc00188cd1042231c46588d511ae23446d183bf077a1e540d0899f05010a961ae82a488e71d644ba8757043208dc46588d51b46234221ac50115a90fe646a823511d90fb60ce849b0cce0fcc1c184cb082a148c092846f197614042b541818cd60602152c4eb00060a9422f846314050f6e55d8cf317c1060633a84e1093613040848317066a331c2cd873f0e8a118c1eb874b130a1dcc1ab8359194e06020dac003077e0ef40d081af036a25ca1eccd9b18650e564d3868283d7146c4ce418189ea06042e281eb0a6a1e946cd8c4a86ef0efc1de81a105010c4e1ae8003100a0c4c3b0816c86bb000c0d989a5077e195c4ca43138212138400180010ff220144c9876115e60cc41df83bd0632068415481150d76366c3d686b90a690a960018001036614344d283bf0cae192c33987570eb21d7c4c9878f0f6a0cd43d48db1020a14da140c7890eea1be20dac4090eea06d20bfc311164d056647f837511d504be2e682c30a99030624e84b8804716cc101825680070004001884f129e23644988dc512be008c1bb837906ea30f4478897b00ca25940f8895909c230f44bd87ff0eb60c4406040238002000c1b988d9120a37144af80eb01b624c4428894f109e04bc260849b09c210d40bf88f1050225943c18b2502b2140428385150a2e0a94155888d0ede25bc01188bf171e02741b680951ce2153c721848d0ad5008e15584e10936008a140c001000623640758dc512be05fc47883491156036c24d84e1086a21444a7884f164a1efc2808517154e2234152896f14a62eda0bfc0010006236406d80eb0936138421a8dc5129e213c1be830f046e042459387310e72141c10c8ac50fd204c429a81af119104be001800111b237144af8931129e213c4ac817f09da0a0409742af93321602097c003000224fc46c8dc512be25640758931129e213c478837d06fe08dc39c897b158a1d6c3ff806512ca12440008931129e213c3f681af07860b3416e80a90c92191c45f812f0b9217c407f8a9b1c8505fe000800311b237144af8931129e213c0bf828183e225941a48c95115507c6075800102460d244558bb70b9612446d583fb0e6e2b6c4b1417f8002000c46c8931129e213c478837d06fe0c3c11b897b0eb61ffc060416b891619242e885f108a222fc67a820d127e0f8c69d8838818303ac3f681af078602a458d40658ffe05aa001c00306e6019424d84e103e2036c6e280eb128a24944218435018219d41bb8c3d06221c5c398873912f62c9c10c89af0eb61ffc2838515144217e44ae86a70d4a148c3098a8112b6040c2bb831d191206bc0bf40c1800607c46e2837307b60194260849b09c223fc1a488a50d4e036c07584351086249442289450656000459287bf0a2e2a9c44382ab055e030445c809d06da0254738854a81832c9428b850701d61efc0ff80c10bb62aac36c87390e6e26bc3948c09050107c603284e100060dcc46981b30a1a07c433a83f883e3000c46983db03e2235c28681b306923a7c11fc5dd140907c61ed88c30006234c03284e109360dcc35386a50a46184c6d8860511aa1ebc3dc866704321d8454080ff069222440f8870d0cc107be6e28953108a048c10886a50c26183c3538ddb0692256c2a288a51662035c5f987f082531d64102899f0f12322a060c0eb000229b406081a1035e34e2032c00300ca371409483db025b210c4928945192a220a094c00307b601946e28953108a0dcc09182110d4a184c30786a71bb6256c2a28b310692229406b87f103fe2aac39b898917e5035e24783030d5503563708938818307fc1ae8a191555019600188d30a1a13ac0d988d1104223341ed832b0246030410880d50cea0ddc1bc8cb70d0a20143ff88030ec21b1c51f87b511f610bc3a68ce308f227ec367806515b10356093812300062344060821111a6143427581b3119a0f6c00080d5030e130c1e18759133e1e3c3ba8dc681ab14340d98db10fde1ee43d880d901ca1d844cf887711f637ec34580d7059a3a7c45686610ba2188c4b640c190460f6c1b986a70d4a376c2a2860f178e123c1b986a70a46000c4698db10f62267c3dc87610a1a23ec34582cd1bf1023e681809e8053118c3954003825a03ac06d83db06560dcc091802907b2130424d84e1164a14046f286a70d4a148c2a182850056000c04782a505660aac1bb876f024e06745c9809f01822df45bd83490246126c270802b01b603ac14280d5192a227206ac3490246126c270802b01b603ac142876f033a2c942808cb10f2a1c54540812903de035461741ef8c52383412e40d5891a15ba060c5f70c52048c2a685cd1066035464b8349047e39dc2b7801103de11bc060847f0c76248c3f28c1d08b100ae06d83d31a4e0f52001c0db01d60a1424d84e1086a130400081590e561e743ca89e3130a064c55589bd187a288418983950056000c3a9428589c2130465383ed1819056659285070f060562011c5e50046356c1424435830e1ef2205ccb10f2a)) (q (ReplayFast.packedGroup 6 0x10041fc835d0ae216946ff8581041e0f74645841b0fba039e237863280cb000c474883f1282248411b83b512f6041403240758062371407580db0256000c03a8de90626254c4a288430936039c1d48127187a0c44092817f0e6220442b885070a2a08642c6895b02062cf451140e7806201d46e2812b12a6126c00183131bd203ac06d86a70d4a148c2fb861312b615c41a488a50b52172c398808f8432265c2648c130b2501d601880eb01b604ac09180751d1e1004047849b01ce0ea4093861f024a15c4424893b03f2102a073c12b1d1e100409183491b56039c49d8d49114d039e0958e8f0802048c1a48dab0d4e148c075811f113a172c4bd875b01cd023e747812308020d241dc4075806204ac00183b7024601d407e849b046a209c08a8613081a16741a98977011d045641380eb01b6048c20083f90ae2049409383ad14be04544498dab1d01045624b88270df61744519831f11c503f6095800311d208dc39889930456086c36e812b11d2000c07e83f8820f38646f040fd8256000c31786291282248441f81b5046d01d607581230d4e1a94291861308020fe403a8235023e209c47181f90e4901d6352861307f215c46f2860f053a122c353854301b623a44a08841124208dc187862f0e4a1cc439b88a30142264c4c486fb044e174410783eb0b0d00c603a80310256000c2a888d11042233446388d70bba03f4460834911223a7c2d98dd30eb21d744cf870b0d0618d433a85f71c62049a07ec003021219ac26383bf02da06841404031806201d607e8472806304ac1db8123104600c43098a23081a0ff42488b6d1d222a641a9403182562344270815b118e233441188210c52000c00081230802235408a80e501d221dc0c088c108160ebc1d4815f0142125c0e883491b562244465803100be0ef403a8d531322041a0c0c5510246060409381eb1b5622446da88ca83d7208c52f81d1092e0eac1d686fb12ee172435083a503d5045646a812b080223442708123022a23040af83491b56224446583f302860f8c02f8afe82bf16a40af411582562344270815b118e233441188210aa2000c00083ed0302045443b81270a46297c1d58c9f074a07440f5c1eb178d041e637825d0446041a08ac66b0212138424d80030fd2331c68a879d0f2a0c6c18c8747130a0f6419882290229069e04f8a5f1c0104ae0018123034e04ac10885dd03de12e407e85ab110507be0018473087a371411b83b5020a24944a2884312f60196032875b0ca104ae0d384c1000614fc52e8b4709aa065c02986a301fe0b2404f82910b162d9c19e812b01d613cc46f882511ca23bc47183770bba13b41f185b11ae2314a095c821119a231c46088d71196177409541a7870a104c353844d0c52130400182a5097203f40f783a9124a25144ad80db01d60efc0938571098a069c0d08675187a0c4409285e70e62127424f87490295104e2268412898b03ac1a488a517ee262c2e544c38c2e1a9432183ab0ba23812226c0030c261674352821b067611cc21e8237107a08aa209c5450a9218a42608003054a12e407e8945108621144ad80db01d6376c2b880a103de0efc1de841303420b345928ba309da2c743e484950c8e0d242fb88a50b521b920f7c75912ea289c61e84c303dd104e28b88870a2a141c0508843128a24943148003077e0ef4226819d03420b3445c80810826131424a80d716d62cc2262c57101b6210c4a283df127209141f1897319f21f245ce4413908a169c2d48939114a125426242a5800611cc21e82a51b8a18bc11b8925128a210c0dac73112f6264c3ad87ff045608a40da4385824614fc31086c914ba185c26a8197009e027c5a3849707fe15b451780b7067a108c470811d08a2001c1f7437780061f1450987610ffe0dda095c4ed00060f8c2d88cc9070a1d643b683bf0ca205b40d0897f0fda104c3ff88010256262451f8dc8870b2614513899f0f120e12263c7570eb2264c4cf83350cae1bf2261c3a9024d12e66e280fc84fb09f446b4313862623aa1fcc3f912a90c4e18988d2854b256c15288ec88e7230415288d283bf077c1df445f8dea2614212c0e51bb9105604f83b10c3a1a92205c3b10e490fb624d810915c50f7e6ec8938862708d44a942ad841a2b72154c50b19510a765f78235169509f6477823512ad087e187831111b506ce2918cc6835f151426d418d831a0eca092c6750e2d03f600188d3036626941df86750ebe049c3da83a9160a36c203ac3f30b5e017c27685510002068403a898501fa088c12e87130e3608643b883ec81fb199c1f9849b09da0c4c35d876b0f5a08641c184cb0a6a049461f40758b5e1c543b6825d04460c4a018c0a10cce232c1f9849b09da224446388cd02460b3416882d7115a02045b580c300ea00c4004801904fa0a742e880fd0a5a087c26540e789c22c9428a850701b603ac142862900060efc1de81a1035e039c48d8935113a0b442128a070baa372a073c4e101b60aa4073845f08c2251c014889f0b5e1e6402f863881cf126c073898510710aa649488990b5e017c65f40e78dea000c1df81af03420ef42708b250a2a141c06d80eb050a126c22682a900be0b440998425140e040c5d585d50ce21c2439c8683135e16f43be83e501cd0aa63e480db01d60a14453897307e60ab415485710b2d) (ReplayFast.packedGroup 6 0x244424d84e1024603e414e890b122e07e448c80d9105e24340bc88dd0692225c6d5820708020ca411d873912de26bc21a8a5282f3126c270812306560c3c6df885d046a0d4c40880a702f20e3c12286ca83f3244409180db005e0364416890d120e03ec270849b018a0b540fc88f30622049459388110ae615d421341f9853a242c48b8491005e03ec06980d11222126c07c80d9105e07e446e8353061e29cc6ea8ea083f30d2474781f885ab00bc091891701f6034c06884e101b6036448982d50a1a35542918d290f0e1e441f8821913c6288c3f489ab11ba23cc1abc34903f10b5616989131aaa1e1c3c8899313c60b54353837307523a6218dcbf902850b564d588f2853b0b5446288dd053a244c06c850d15a21cec3c8431384361a941b9822a85f31b74309821b0c860b345b2429d81b2245c483829d06a2231444b80db040e16d416a88dd16061cc439c873713ea26bc4c482d7122a04e41f1814314c623f42c289110b7a179c32984d50c42148c596891885af2c0c39b89890d8616d410385711cba2ab4203858485ab0ac4462429d90be23146a48897005e03ec06880f909da036401e8911022205361a488dc807b245c1f18403105e135415884d70a8223741ff89870f161ce44b7809f135e125c75284be805f231448b802f007a05344898cf512160a7446e82b18692225c6a48e60853b0f8c06d814d122600f4017803b0032036448b882d121a241c187829d041a07f410388b3112e0bf41a8826710be03e44c3811119f2086c276873912221cfc19b8315135e03fc3588a63097e135428085150a721a743bd85b900150a7606c830f06560f8c1938739135e050c488829d0cb220e425e885f0a2e03dc43e429d81b20c9c39b8989005e00ec48b82810b0e16d42d385d10bd2225c48a88b306a20be441485991a8d0a0651a8326829b036414088b3118a05342f4820d0652056e286873912f626bc3ff86890caa0d4465c885e829b225c2a888c505a6036414088b3007a00bc0048e8911e60534063834b075203e4742815a829b225c01e802f01b223741a98b0301ee1ce443e89af02990a06017803b01b2231414088dd053a1544169891710be237413f850d00120d4c17c826704360ac427b8ad11222242c0cc8243105e025c04d8d030c2e0bcc0d382670c8623cc44b85d1040e1cf2169c6ad12310ac646e82a58f22278c11b429d807a00bc06c80f710fa05343c8829193c61ba20a6cad7029a242c4888351083e225c1f883fb1cba2452140c03d118a154401780d90692225c10380c71222126c26e8b0b0f22278c46280d90651031e48b834b10be036c4178d491216108c24a80c71bb624620f8c45f03e107a628686650cde14a424d848102121e5c3f48391071e06c43ce879515da1d1c4c28cb901d207a213ecc650c49097e17282d3140d08ce33885d70d0104be1af812f0d4908a624a8646844f0e6472741b985ce0b540dc42238bd218b20cfcd87077a0efc0cf86f8842b0c444e2421184ea0bc414f407786da23d4137807683f320cc7148c9683e3039468841ef8002000c43941eb871a0d5c1588696836b10ac21885f480470b6c01140c78d1a031c46241a1861e2a1a0c2c6950d360aac33c418181e6036c462417f85ae1baa0b6c185045d00de10a803b006e0dbc0b4416b840e097a0afc4650fb218220adc7f51065052608e8030825b11442f9412b93be261a094ca41136226aa08fc20f1211045629f84d481fb273404f407599e612d2018c54509a900a6340865311cd000e00080290062236403a8003011f23c41a488aa800703ac014800112ca24c44a7884f0006374c094814880eb08dc4bd875b00060ed4082802900022594498894f109e11e2018c029000200c44af800100cb371446c4031806200a4000812311b2036c07581f112b213841a488ab176e172c2488dab0e621ce41f88025843226bc6a08025197500c60008029000623c446c823712f61d6c01889b512bd00c61db812306a600a4000800311e2236411a8959076a03fc26a85410a7208dc39889930456086c39b89890e7226bc018885115321e2c47b809f1c86125c0b58649016e11542b74031800200a400188f111b208d44ac83b501fe135429c84d7046e25ec3ad878507fd00ae35386a50a4617dc0474029806204ac00181231b8a01d40148313025a0842014c075006203ac06d812b00ca03f424d84e1050a057c2c5834902b60864014811500560ea40938675062204940bf8c37102215cc28385150b1a1dec081876707ee2cea015c34909c2126c06d812317261a9c35285230a8618740158d41082a0fc408f8493083610846f080b716a62dea08ac4e101d6352408a88a882bf036c075812b01fa0a14270849b069239dc0ad82190052057c1d783a9024e19d4188861f024a05fc61b811f0ae2140428b88491d4222220afc4e10936036c09186a70d4a148c2fb802b02be258464a88a682bf15c4047415b81d61cc43fc85cb137a1fcc69f411f913a24f449a8c9481fb20fc4a0892112ae3254534406580ea00c407580db0256000c13e85dd0b56019424d84e1046a2cbc5928827112621e4280811511c63a8411983f901fa15c42fb81250d4a0eac09341158bba16c4588865318a503f6001812b04fa019411a88df01b603ac14288e506ee138459285150bba))) (q (q (ReplayFast.packedGroup 6 0x267c56041f982260f8c38f41ed832607b20f9c5b1004907ae4c184090eea1dea0f2c0db09a62a8c2a280f28207040c59040398072114c1f7418b821203ac18780db0f0e1e444c9821913c61b1c74b833716760c94099813101060acc481801f014e1b2c04883f30e22062a0f1c1ff05b60c9c50c8286833306645f941db87e60f6a0ccc5e9146103260f5802714fa0d6434b85c303c6032413641779ab6361c28c8a070df205da0cbc5eb050e110c2c4418b849208b20c0c33f131a196c197417d85ca09720bcc38b08e100be2b88225005d056e4d784be829315c41f185b50e322ab20a0c6131c6104e62d782bf1652096a095c3170712283a092c0e914c104462438d3481f716bc0be402f8cbe1d1c19b4025804a23141a88897069623740888d2d12f61ffc39b86c30e62081c07d8919122e20bc337812511e600bc1668aaf122a04e443e85170d1217a44598b9f038a04ac2b68195033604fe1b0828b06cd04ae1668491025504e60128351112e23141a588dd022234b439b86c3040e00bc1668aaf122a1cc407d89190cde0494479897b0ffe245c0e681390a02147428d8689178617a46b688b28273245c0128351112e23141a588dd022234b439b86c3040e0b34557891514a615bc095c90b0c7e16d460f402f81f624643378025118a0d4444b834b11ba34b44bd87ff0e6204ac43e802f148e22ca095c0fb123219bc01288c506a2225c1a588dd022234b44bd87ff0e7226bc1878917040e03bc28b86890ba21924248890b0b6a0f8c0f28280824b27d44c980fb1232044401288c501b60d4444b834b11ba245c417838b14d60e9c5ba80ff043624542ce85f70c2a167c34f89d3025500be4fa899301f624640888025118a036c1a88897069623740178917039a0494479838b14d60e9c5ba80ff043624542ce85f70b3e1a7c095c52309aa15b424883fc824b00841b681f70fa6021c0b8851d0a36138c60c40fb804a0d4444b834b11ba231407d8916822300941a88897069623744628917030203ee69687311326265c07d86a506e62dd41158df1122903ee2fb8613096a2452063c36d007a072412c80d70102147c0a98168807b297c0d386a7005706541b0402590be0094015891312162314075850d1a922b4444b87910692278c4c388dc80570094485885f122e2314158835300560ff41ff878b056223741f184ed01d620bc11b8739135e12fc280851710fa00f44b784d10ad100ae15888dd061e036c1f1885f09da03ac2a8882d121a044467c823712221cfc37a873909ae26bc07f84bf076a04ac19b81330a2e020c15980a70375009648b802b118a036c248885f01d6031c1a488971b560fc410380fb07f6244427083290e62009439c40fb840e245c248891515b61cdc19440d381b615c42d48e3317ed031e48b802b118a124442f882f11ba0d4c18780c709c224440928a990df6191c2e480d309aa045429c8919178617c404588b281a712440928353023a001c7098cf5083601bc268856d0aca07cc0ed40c7922e00ac1a988dd118a217c07580db092220bc06389110332034c15080fb153204962a084d5031615b207dc6470c92384c004803f04ce0b1c12140d3922e03ac48a857101b6031c4888491105e33d420d805500de09941f8873b0c8e1f4440985f70b2e278407f832d09aa03ec29189190cde1a7a063c4910212031c1ee8cf5083601541f88732818f126c25d8ccd0f0e015410c8b3d142900ae462802b1226217c16984eb01a624540928349112e16a460a83dd083e031c200412590be244c16980d3122e00ac41788dd06a60494307861702722a6404f8495063e381c21184011c2611440038149001504e648b81391786121c21084010a9236cc26a41398a8e1a9c1b98197006208d4488412581d6245c41786a50d46066c54c86430c8e174424a81a711e6056c61e40d3922e288c30986dd07f63a4410d891109ee2372015c917118a00ac16986130dba3a4413183528057244c462885f122e2454015849500de225c1038adb0a1a03ac27587370f1a2bf2015c02b00e60d2446e8913118a015442f8917105e0b4c07584eb0a1a034c48880fb01fe04cc51686f481f7135426b8549083234ca069c4eb01d604243818d548057244c46280db10be245c417806b00d2225c1a982d309d6376c1d889110d4a355424d86130f0e24542b885a9005500be01788c481a302e404b84951bdd00be48b829d1216034442f834b11ba0d4444b8141027200bc06c844707e22c0c72e8739122a26bc52489110936034c248891309ba2c2a069c917053a242c0a0813f005e108c1f78e13089e09842b7818081a30a744858179122e00bc09180fb01a2292448a857109aa03e406d80d9105e034c24885390a8207e404f823b0c8e1924554861105860b241638e130ade2f0c202834119ea067434e88f3043e015445981251636128c73c423b85ea0ae415d834106a507e624881d114a6147455483ef017233d2069c29d1216245c0bc802f024603ec06884d501b220bc48982d30a1a152406988f31d1219d461e88b312f62e7c3ff84c30d12382404f40d3853a242c48b8179005e048c07d80d114921354169854901a620bc0d3849503f20d5c46e41f9922e05e4017812301f6034426a82d30a92244c06c882f065608dc1a9815b0ba21bea0bcc1f905a6) (ReplayFast.packedGroup 6 0x9e44288001105e162c088883710460a44075834f102d0a461a6881d05ae01c2088c42d022109e613c8243906e121c121427980a609745118067103a15c41f1826780e2208c1038bbe84bb003c002800d069a097210bc04f1082014c5118067042e122c121883704762074007800d000a09763e9824780060d4440b424380a60134210423b80e212c43e889e31a5a208a10bc07100a6003c1a78295066620dc6da834d1039013e029804f1aed030628380c0837b017c5d241ad903a04566a4882280e30454038882e822b003c08a8003066504561a5882680e30d14413406780ce24541a781ac80cf06b403883511276019c480867511aa0c444a38929108e229c6cf89bb18761cc439b897b0e921b0c3ad87ff1946310c31887ec80e301c44ad81ad11aa019c480867506222a1c44481cd06a208ec1618a8d14a625ec2808e4680cf090c0d683510d1a0454038895b035a019c0e688d51092229c61d82b31b3e06f40fb8501123a297c39241f78bd21afc58989c8837b01c44ad81ad039a212445d82a106da09e40108169037a07dc0b88153173e1eac28e85551831045610b82c280cf045403388ed0752090a033c8d5022a0dcc1db806706e222240d6894712522124423800112c60eb452f824712c204bc15e424780e2256c0d681d710922e7c24b82f5123a2dac350853b170e290a08ac3b700ce0dc444488d5035a01c44ad8849022a091c476800106a2258c4538c3b14ba1c946f286a51a5a25540eb83030c1e1ce439b891d148626bc4c48457103224ec07784df17a9091e1a581ac822b2584161811511da0d1c0d64115911223544a38929108e045409788a7042f0d440d6412f848e374c40287591b0e356c28c897504b9045646a81150eb225d4374411586fa0dfc46a89471252211c0bb82911009019e46a81ad0002258c444851700ce22ec0428373075223b4374897b0eb6259c4b08351114e30ec08a89d11acd021635286a7010a1e4c1af4085802211fc1b040679112099c03381ad00e2256c424800112c6297c09781d7091a15b43508b5680cf06b4038895b109200044b189c7025e0d442f8848b0e4a0c0c0eb808501860a8c033821685eb075c54842678002258c038895b035a2224424812f007a075c24b891d04ce26b2179c3e31a2d04be28b8961025e2014599412f92c200044b188d5128e24a4423876113c604bc1b983a9161e23b214fc2f31cbd098e28b8a2c84bb037c3bd41ad90de06b44538003053d06b617a834504ba0cbc17a81ad11aa01c44ad88ed130e25ec3ff833f12c20a54529840103a60f341318889143e145c4e0433f848a18a4161432f90de2354280833f10de23541978c3b15550cbe038895b0a020bd40d6886f0e7225ec4d787ff197625541318689065e17442f484910c920c0445d433f9bbe24ea197c961048a21bc46a8e771876177435f8aaa863f25ec5ad41ad90de03ac46a409996261b04193407180e2026416140c9864219ec0644071835a01c2014c8030f8600a217bc9af16110b0e4b085dd05850bd6437800312290b965d88986847f067411f42d38a1a2902161c8d5114e39dc61d8180847730ec11d42b9823e1dea0c2cd3d030a18d213cc0f501ee1c120d6cdc511a903f61b7839b044e03f204cc8d50132240418882b9114e081c2868cd1064102660d68915069e0ae4453809904bb24ec46a8d4910dd02660d6891501320dac12e8279035a2454424809905a60e6c1b5825d05ee0f3c46a834511da0c3c17286490c86121c1618a4302a60d8a172c099035a245442482e50bea290c0a9807685cb06b448a82f711aa05842f886171176022c4b1425d835a245404c884905720974169839b11ea337c45d8b6f12c621bc46a88a7040e19bc2f48bae85a7212404b8309039e12545b78dee813306b448a888901320da445d85e905a50b5658986bf1b310b4e28988d50572229c0d68915068a0d3c476886f1a5a038c39c897b135e1ffc34484eb1611026644481ad122a212404c830905a600f44b14099911202644b182d391aa0ae4453820704ba1a44437425d835a0d3c48a4099857206b448a8551073a0f3c424803d03960d8404c8e030d4a1a9c05985cd09fa11fc2a580111bae09ec12e82a2857306b414fc34d1229075650581d483bf23d403b826f02c60a7a0d6c00310de0ae4444850f11aa03bc0d689471252211c1a8834b114e23b458182070342077c52586c50ce219cc1bf837d05c2308215cc8d5057224042868a41100a278c3b087f90e9219d4001886f0622251c49488471946064c19082bd058f35d46494121824213ba15cc00310de0ae415ec351114d0ae6000800310de0acc49d88d5128e24a44238d7a8567258c4248351114e04541b6877900790ac6286855b167e1ec2150c8bb06da2124043808101120af452f8e7084730c0c11c429d8ce61414340420185b60802136c38f0b81098e337826314ba258a133c4f90a41098e33a866f12020e744b1425d8bde17c452185450d4d0966577809f010235444e5424986b2276434142438002258a09ec36d00ee05ba08ac8bb12c6080c46a834b0bd223b4583830f0e6e25ec4c487ff0486256c08a83dd0b0e194c34485010a2e294c0e68888822b124467a841b027a045420042438a1a263a11dc8a706a2000c43742358bba16c42c0422d944e)) (q (ReplayFast.packedGroup 6 0x81c39b89890d861cc44c986bf0ba2345c20e88a5040e0c3c091894510860f8c1f580a905f1110628b80ef040e0bee2ee85b301310bbe17d82ef012510f63c68653131208d221cc3e3097a196411a44359c060752216c66f0341089e1b48226883f022c1b781df00ee17c42f78c9a883b107420f41b98cea2ae4124839502ea06e2045c08b11a5065e70181970109022e216808b08670d2c475442d811621b41a3c0031b9d065e1d08140811722e41a3808b032d109e22784490845022e2168427114a2d2439b86c301160dcc06d891301e619b41e0442d869e022a215c0ef0a2e2c9a213c35101170c3c43689c50e6e26241b98427114a2fcc1e0808b12bd109e001841f869a244a0cbc30f1172257420f89c50e6e26240cb441f91720d444528b490e6e25ec4c487ff117225742f281ff0b662aca20cc617054e33a430b816116610d1e20c822b04360c3c45c89c512f61d6c1a3800112ce257c4ae841d114a2aec19f441d80060d44436434792260d341a340d5861e035443643479172106418789c50e6e26244528bf3068e0d3c4364347914a0c3c06ace9712a60d1c06a4419861e22e439f897513890f0613386a4827b221c04f80810042073c1b58171027a35741e0441585e20c9c146814f0279104e28b868a881b145c71684248817099c35142bd857a190a0cdc6a50d46190c52b819b04760aec12e83b283ef0fac054412f82ca1a9a06fc12f06fe0df406f88051ab6361c28c81770c561dea06fc9e316b2037c6b0419790da08342ee8925128a03ac001840b12261ce439b89af0d861ca41a68dcf114a0c3c2d988e705b607dc0f18589195619644ee81970a0e145c257877f00b61b64604440b955621b21fcc913069a373c4698b0311490ade1a68351122e000c43841839d6622a44a5884b07f2060c6a483f4830722a41fc85711d66252c425818316020b5c398873713261b0c4c484fb0151060e4548d2d0e620adc39b40a9844a0c3c06d833716ea060c55785cf055602a444d42b79152264c5ba8997096a0adc112830f01b60cdc0c183f90ae23acc4a5884b125a1b0c4c48aaf0b9e2fdc2c28b63015216ec22089cf0cf2057a1fac2250ae20c3c06d80eb07ce2c0472e8b6502120414398873707ea265c3618769173a173c02d86ba88030fc41978ed512ad055e00480111d1903f600882710042055a002c00501f9075600281d483bf00140ef4259800a096209ec005027908460028210807b001401e4077800a01da063c005018d069e00281a687b3001437d411b800a046a1d8c00507b10e8600288f48737001454c4327800a2bba178c00505e10ace0028a2e84bb00141d8423f800a2da211dc00514bd05960028a0a828300145b74115800a2e7a088c005152902ee0028a4c813b001404e409f800a0e6a049c005013d01fe1fa857880e300141b6844908aa021c0a7816515de2e64151897104de01fc04f403591ba21e401a88ee80b3038c4c340539836135a028c5230d3d013e30b83a10d51013628b80ef00860c9c39c897b1c21010e32b865d15f5003e28685b107c617746ca82b2800b0974002400d80061f82002c053009a003c002800d00a20034002800f01261f843e6834f01b6013c07987d30f3e014c71c87b70086005c088838c8087003c002800d009e1f8c2748071106220ec17180430e7e1e5438a89690176358c4ee80e100b1010e002800d001e013c3f188311076010c2814111801e0014006804f0fc601c4418883b0086140c3e484b081773b2c0a14093801e0034002879f00a601343e68d4900a1013e12e800f001a0014027834f0fc21e7c04981150ea9024e027834f000a044402980ba809f0014007800d0f3e014c026804f00a3111c3aa404f801e003400287d30282005c17184030222024c24c80010f42013c3db805300a208ec20084330a7615942b68501047d0506007800d000a1f4c00087a1009e1edc029823b071901ee2c5807a81a3162c06840678282019a17cc2f900cd10267488066880f162c6cf44058872019a130c26100cd1006683806687ff252403343fb954a019a1fcc58b1d150fb62c58e7687b733ac03343d99162019a1dccbad00cd0ebe47c8066874b23dc0334399881a019a1c6ca2300cd0e16601806686ef333c033435d96fe019a1abcbd900cd0d1e5eb806686832db4033433f8dba019a199ca4900cd0cbe1fd80668607185403342f58c3a019a161c61900cd0af630680668483162c12042a18b16153214ac5a300cd0a462ce806684f3167c03342678c26019a123c58b0801085e2c58626835b162c1ff4111801e00140068111048e097440e8217035a0a42123c00f000a003442682670fa609e412382951039099e15081ad801e0d3c1998279022a20da088c11108961144029804d035a107441b41ad84ce09740d642b387c613a428682cb14ce12da133c817001e001400687e306a2207413c8837069e099a13cc11108961144029804d0839099e0078005001a1f4c00087a10b6a09e442684e904cd044608882a184ba2072088c111000a014c0268446822304444268295904620dc1f1847484cf0f8c23b800f001a00143e985b705c60144418883b0086208c13385030ae21db43ee8abf1091090e1ce86a48223044412e881d0b6a090a148c7d300022142088c05300a204442cf88488223) (ReplayFast.packedGroup 6 0x22c076446581161632231c08b0b4111860458d6885d3022c174445f8116396a0d2c08b0349115e0458af4843b022c10e4455811635e2066c08b0199052e045814a8727022c1c94453811630d20ddc08b0375113e0458c72889b022c631444b8116281a18ec08b0639112604585de888f022c63b444381161dda219c08b0d6910ae045879a883f022c57640918116024220ec08b15951066045877a882b022c35b43f981162a3a1e5c3cb03b90fd6077887887bf000c45943cd838e024a1bdc1cb03b200621bbc32f08350d5610280bf03bd0d1e0a38c9e867706fc32443258d1e19646cb408b8116233217fc09302220c0c323418598f20612178c08b1af50ab62d483f4805f19a401742a38cd2180a014c5dd0051092633a8248837b16bc0de426d8cca09b214bc66b0901065e1ce81968527199c450428f8bc20ab2144c5510a3d09d62a8854a803315b400c42118ad60062102c5690031077e2b2801883bb15bc00c41d783ae00620ecc1d9003107060e08018838b071400c41c7838e00620e9c5390031074628d8018839b125c00c41cb892600620dfc4910031063e2b1801882c7150400c415d8a8600620adc53d0031056629d8018828f14fc00c41418916006209ec51d003104b624280188237073400c411983a2006207cc1d30031037e0a08e030741035619782788117037c43380d501f2227c06f8867068a046447280df10ce03e444f808b08c6118406d80eb04c625042708d4117061e7208ccd491269037e1a5834f11ca2434000894f01f2227c0458d2d0e62264c18980de81f30d441a680d510cd031e51382348117031c0458351113d03ce6968c010969022e2d4808a81bf09ac4a5408b818e036c1a58571040e23940458c01160d0356001890c818f219c001890d018e0d3444f40c78006243407584611cba0d14472408b88c211942c840719c62237a020c2070b52060201fc0831bf900de1f88278803310744528945124a210c063895d0032244c0018e9d11a600dc06f803f0eb21c546e983c30ca20dfc02289dc807f25d44cf8193160e1dd43c48d5b08d500de00c8913000610cc436401991a6022c06a88ff0032257c1b4839d138e01043f18a2502aa0c9c0a381cb04de00dc4438517076e03bc5b8819d02360574436870712f600fa020c03701aa23fc00c895f073a022c1b4800700820d8c23f86a6808300dc44388d300e2035447f808b04de145c00c895f073a031c4ae841d114a2dc408d886d01f2063c0ee80b7016601040fa8077955617742d986be808301c404580d511fe09d41b480c7008204b4151407181aa23fc045826f05fe234c00c895f03aa254c24d8037110e0edc6e7834f061e379c215403781aa23fc045803700e2272c002407181aa23fc045801912be0da41ce89c719fa1f8c043803700ee01c41478b7080ef0da4178829880e30da40df83a1064e39ca01bc0d511fe00644af808b06d20e744e38cfd0fc60edc063895d083a22944a2884303ea234c2d98037052601dc3fe8a71074223ac43686e107ea0f6a01bc08b007603cc0438369083a077c0b8803700e20842079c28905e101de04580d511fe0084149829706c605440a987e316ee2eea00cc8d3018e257408c89130cde373c0d0888701aa23fc0458019082a140403b897b0ffe389203bc0c712ba046448988d3069e21b401fc0eb07f1006600c88d3018e257408c8913069e21b4075866f1b9e0684443830f01b6035447f808b06d210744528945124a0f3c1b9809f027a0284280803f160207d410289cb18e6174454e403f818e257408c891301aa23fc04f80a106e60d3c43688d31b9e0c3c06d841d114a251449287310e6e264c4c4833918e5006604580d511fe031c4ae88d30cde04646e781a1110e0084489834f10da03ac187841d114a163c1b48945124a210c0ce83cd074201dc0ef826f02a2058c2e887e3053200640fa803f064a1b841ef87390e6e16cc1fa8ac50d8626241ab8c5f1bce2f3206ac8d3062219d4063895d083a335445240c782b6221c06a808b02b223fc0108d5d11a6036c1a780c701e507de69687370d861cc44c982070ae207e42d481f7177d07e62b882070b5e0f8c5df415991a60d3c489841d114a0d540fc834b11d6056431741f9869e234c06d81f901e60be613382910d4a0e6419d83b283f30c0c1a7829101e60b141e040d582b6221c20e886d0006244c17c80d511a60d140ce83a107be23ac181885d0772254a02bc057159a03740fc40d585f2022c13f815b10da000c4898cc506021074452834511a60f3c47580eb06e60dec06a42f9811609fc0ad886d0006244c6628301110e107445288d3068a03ac47582f911fe107c1e7837316ea1cfc4ba83f885f3234c187841d114a089406d808b060226ac398899316ea0e9c19b837312be042466f895308320e82108c08b02d2084464d415b91a6107445282f910da056c58e8de7068e0cac13185a90885098e197801186ee0044029415b84c6056c17c886d08871074452894510861b8410383f5068d098e0ad80ef04c61c5417c886d083a22941ef8207182a0ca41ee873906ae26bc212895282b703bc28b841d114a081c194804d0e7215f40ad42f9869623ac37480ef01b6145c17c834f01e50be63988993083a229417c85a90627099c189833e85f310744528739135e)))) (q (q (q (ReplayFast.packedGroup 6 0x3fc095402f918e2084084849b03d207c446c88771c06037c4618675062e00bc1e083c70761028673a807f844a19a419b862506320e3c1c8844d08c23672029c8d7069a22440508345118233bc112834f10b2232c463882100a637b4062807f11b1014e02980cb11b103161128ded11b2031427584e10a66234203fc5710b5a0894334873f0f921c5425a85ff02fa136c2fb807f04f904ae1b9862481970f7c280850d0a2e13ec43b8cc3012e026c07c823e818b16b42ee8a27133e261446388210e9a0522050c34d11220d3c42c83451182235c46588c71042031446c826311a20f6c270849b0cd604242d980cb09f61404097852302ba063c3f480930f3a1e540508747130a2914212874d096e21dc09583dd024e108c1ce80b908ed0526340867309e904be1bd812e819717742d9849b09c2032c39f879512d62d141fb865706321d946cd8ba8819714344c28a27133e1d3414e84f4818b0d3c42c83451182232c062810911ae0d3444885b30cca0edc46388210cde177406584e1081a21dc07c81490a4614c410280190a0211bc34087f9100a200410c826d0d8e1c2c59d81c30c7a02b41c04149893619bc2ee840d09c204242d986650fd20e143ca89e90de61eec3fc8a45101a317c63f86810d321a5473e8507072217ec05380dd08e1032e33781090cca0a5c29484e5071e0e4423e8381099a1e543cc89e9133e1c2c4068681053a14440c240c5869a0d3c13188d080a708946fb8496804f0dcc42c805f09da16d41f18403118e20841958665019615c40d68db502922344104805309ae031407f86250e7e2614513802681970dcc42c88c7104206bc06582c9058a0a420d7c05f09da16d41f18403118e208446883fd0936042413c8ccd043603a406e83310e7e261451384b70a2a11ca065c32b06e6017c27685b5048a0f8c00883f10e42032c0508bfb0125032e3b5876d132626145138a4504b6113c25d865b0196009a0abc34d11220ad443b834f10b20d14460800f11ae100c70183a104460f140b283a3078e06bc1c68267067e0ff4153864702c208f414480b502ae05c20d7c0df1122216402f88c1080606b40de8db5048205241ef88d103ea035c0d7825904e62f1a111c3c119be06f41ef42038cde13a4286820304450bae3378787147e27d43ff87b30d2e1a042b085f70ba2191215ac34f146e2162030c48305d601820afc5710c022f6c2c882b517a218240af87d50a4e10aa249c1c1092514e608482790436131a29bc20d0b1114d610e83368a67051c1bb837b02c913ee245820503ba057427d452d894208ea0c8c37f066903b64f18761036e0644328837f01d914860a383fc83db1e246ad81ec883319c4339841884b7196424f80278a6611ca00ec01d004e096a058c635016218ca174c109098d00e601c8422816302c4174451f844a2a2c4cc8df48a3713ac0c58d548957062c41c43df87be22b41a6888f0a3635241ef834d068a22b445a851f115e12ac447451f81b622bc447851b0246098c60e88b709361384075810916060f9c398821b04322cdc13c44ab983a146c40f82ac87bf0f7c28d4497844a17742d9866f095637b44cb87cb0a021f6c40684968a37146c42b8351111e09ac456451b917a215c1a8888f115a0d2c457851b069e22cc0008d2d117e147639889930625146e42b834b115e22b440f81f68a27126c26e85290709143e10682808a17175c2f3808a8a0b1ce439b89af13123722281cc49187e082e2158c2c838b075c0e2809283d7267c10581ea859f0b3c22f44fb8396024a0c6c6a30d4e097411d82c9031912860eb83fb8396006216ec1cb03b90b3e16e82cf082907261b680f519fa08ec1d583ad03921562170c0d507f60af610d80ff098d05ae250810b099102be2ae80af0ab504c602e82e102d5029e09880a70265058e10281dd03a6058c0a081150579132e2f484ca837b080c5f98ae103790af615e8e4289ef182c31b407f8212041420a83f90ece01fa27ac23318be1a04329858109f60fa423844f38d7e34b217bc4eb0a1a03ac5d7865714362c22014c4eb0a1a03ac10385dd00520bdc5d744ef8a0232ec4ac44db84122f2a265c20d0301131e06d8b1882fb016c0be44c5837e0772261c1bf1551082e0c9820a898307ec0f541af96aa06ba25ccc170c5d12660a384d2892f17f461486330a4611bc0ef44938232024a1e6c09f06bd0afe205839904e9071e0e381630031013e0df814706f6013c1e6801884af095c59482be86f30de4684449185fa1922246c2e31ba617742d98ca48917071c0ec8092890b073400c4481837e034620d842101a224ba23cc2910bee0142015c34d068a0d3c13181bf057200640ee84f90fd62aa42a7809f079200aa028c0ff065a014426a447786d603e41e744758bd206221c3c67513650dde0a386a686472c1c39b897b13121ffc558858685ff06fc19782b906ee07742108b531bc10ae60ec81c705fd06ee06d831106461cc44c983890aa62bcc42e8dbf070e029e05381ba8117022c15c41f7811607da02bc08b00ad06e604581b88153022c05442ad81160ab2163c08b058d07a604581e883db022c0f6418b8116062a0f5c08b03d5097e045825e8257022c0954177811605da0cfc08b033d11ce045871e88e3022c4c0446b81161fb20dbc08b036d0116045804481db) (ReplayFast.packedGroup 6 0x16d427683e3118e20843b58057082e140428b846f10ee03e40ee40d78cca264c4fa8ead14d60e9c10d847880af16d427683e30f0e1eec092802784b612da002c01f10b213b401888d90cde000446288c710420d34286800f1122235c1a282b50b6a080c460887707be199401381e919be0c04468819d039e0014461838b02f20bac37987bb0ff2015a018c031003e216201bc66707e608644cb8d0f070500c6018802f02ae035c468802f006200dc46b814709da1a9c0b281d906aa0064280846f09320fc42d883e30bba0c9206bc02f006200dc46b80dd11820d3444884e71042003c06b873f01a103761a2803081af0f8c24d8985144e050c25b86f1046a03a406e851508c903461f185b10cd6042424d88c71042017c66680e901ba039443b80f901a21e1c3c8878d04321b1c3718989099204d420b823502f611ec32d853481a30f8c24d84b70a02145423987bb0f8608643b884c9082e148c2378210806f007c42c802f006e055c018403790b200dc4488003069a231201bc02f0806031442c8003006e2312063c30107bd0316133838d0a421a8a01bc345118200bc2018859035a36d424c88d08063000c462402186d20f7a00fc34b1182007c1a788c4803f00bc20183b700022364010801f118619d418b83750062235c05281ad0932234424d82a3006d02961e082f9058a0cfa018c3750cea1bf440287611ba600da00fc021005e000446c83e3014a235c2d885dd00622344057801f0a02145c2918205023621da018c00111b200c41bb401f815e145c43b811b015e145c43b85150a0e140426f85dd0b620f8c41081dd08de007c0a180d908ce0f7c16f863d15ee1f7432980c6803f19ac2ee85b10f0e1e3410c86e3131205ac20b82350b12007c23240af89be126c1f184b7087a0b2a052c02f08060294291814702ba23441fe81a70936137c1c681cd03ae0a4c0ee87950a023602052c6a7075608ec0e28484804300bc00088d907c6100c007850d09d2235c05280210a46102c35185a7035a15c433485f709a623441f9849b1b061642052c8c71042230c33a8453006f0d4444840218002236401b846f001e235c274850d07c6048c59f87590f6227dc2ae8877033a00841ef85e91ab20f041288373177a2242010c02106da07243e6803d010e08e201bc4e907c60ac2018c629000223641b98123005e09444488e9f1ba62ae43ac875d024e267c38583ab0d162ce431e8501038a11bc0ee402f805e23140018859000223641a8834b11222304018850d006e025c04d8d03014a235c74f85dd157202bc09340a5867e069c6f188c2806f00bc46280310a1a000c42c834b1182232c1a888910002236401b88c306ea378c16988050ec2374c1de88d7059a0ec201bc02f118a000c42c834b1182232c1a888910002236401b86a30d4e38bc2fb823b00da029424a8267084212d412384d50d261f42052c02f118a000446c80370d4617dc00188591c5e0d44448848d11ad00de01788c50062143400188590696232c1a8889100022364062803700da02941b986a101a2235c2ee868b1342374a068c095092a295c211864708a204542fa40a591821a942fb80a506ce13f40688bc70bba17a446b80cb81ae0f7a052c5f7012a230444881e701960d8427e8bc704ea122406a84230b520a841ee80d7014a0f7a065c0d10ba217742f488d707be125406540d191221a2c3fc8801132e1c2c25a83c111ae3a7c2d98634806f148c28688c1112208ec04986a50a9206542a385f711a20d9c1b08bc70cd613740f380d10d161fe410c89971a8212d401b40d18ba217742f488d707be121c065c28b0c91031601788c500022364062823b01261a940ca8e22818b10c4018802f118a000446c809504ea03142e885dd11ae183c52b40c5919600bc462800310b201b41a588c106a2224406588d7092a0ebc2d480c48197232c01788c5000621640368031069623041a88891118e20842d982e3018a11bc22b40c58842108c1f8832f07ba2f842b882ae806300bc462800310b20d2c46088cb06a2224400088d90062235c74f85dd1572049c05781c50196051c0ae80c519ca024c0e581dd084625f46a280070241032e29686a6818b07140ae815919ca024c5e3842705b902be2d983ab0d4a17dc17a87c7096900c601788c50002236446581bf0062014e30b864705761a92018c8cb037e00bc462800310b20d2c1a8800111b2071400c81dd028e05740ac8ce5084e10842118bc7048e35141d28009047900be4658053005e00c446c8e03025e13ec0ae81590fd6024a018c1bf068a23041a68891069e1a3401880d107e22f843e889970e8e3ab409380a10f762fcc1ef40a1837e0c0419d86470b92089c10b40318d1a06fc1a288c1069e21641a6826300560ae446888c300320c5c1c581b2805f232c029834511820d34448834f10b218a4463882109d6143401788d104c619a401888d90cde028407f810509aa135c29183f117c21f243e787cb133e1ed44068233022602bc73e8428814319bc27588c7104203141c783910196364437a80a0819719bc28684eb0e7e1d144cf8ac50f6a08cc0898e750851031633786690a1a189439f87430e82267c373880d0466044c5f08cd90a5500c670181d50612125432486470ba217242fb899b096a0f7c3e880d70e8e2f1c2a280310d4e)) (q (ReplayFast.packedGroup 6 0x1741a2834d1126206c42a804f0a36228a03ac05f1c0601d41a7807f012200c206fc68d0c5208d2048c2670bee01741db868d0c52022c11a407f89f601fc261408b8b52012c40a801c80eb091402e834511c6022c02f826700ba0d1447182250bee24dc03a834f10ca0ba4018405f8d4a05941d18111045201744df805d14721a940b283a3022208a4471824500be022c11c405f806228e402e88e3069e219441a823e80bb00c4201805f07fa07541c685b5040e0edc3468629069e037c187822508ba011c0cb886b0962076c12b8139021a1f44155805d13c60e4c10a8090832f017c6a481d481bf0d3c1a2805f01be075202fc34d068a0d3c02f889301bf352442d405f869e0f8c1a6840301160f1c08880c7079215240cb86a9024e099c2b8840701be03ac02f41d5869a0754121c3451125075645181d504830d3c42a407d80fa38da0eac81b02c3139c24d84aa81170d3c018808b102a21540b0886507fe16a470181d5003a12545ae41618116215401885b507c6037c133835d02c2090c15385d10abe049c47e81ab13162af206fc40301bd022e01880eb0482352412585710b4e022a125c26706ba058412182a7185e049c1a38e8903550906075804f1606012c28e404f81d60c3c44e804f09d6143470181d5164e12544c38655063e1922025c0eb1cba012c11fc2070559022e075830f1a9213b41f1881b11320c544c382810e7214144d785d70bce030404540df90aa2e2443282d71c6e03bc3e2885313c6037c546812682c3099c0b04239871a10141fe4235804a0d14012834d11e2009411a834f10b508d644982070246352455588e30e721cdc4d78d5511d2098c56d8495086908ce1318956844f0adc454400d802a0032111cc370f0e31ea0abc66702ad004e46e800310b50036009800b0019087624d857107c600dc26c421387c60c6a108c52f0709028605083de841312441ef416382c60f7a0cbc27f032d03f607e83de827f04fc1ef420385de0f7a0fac29f07bd021613f808483e3089c1ef41b584fe06d20f4c72f07bd079e66f83de83b3138c1ef41cf864e0f7a08ac11507bd027604e83de810302041ef41c9851a0f7a0e1c27f0be9021e04383de837b09c41ef41b384fe0c2a0d7c27f04f5022604483de835717bc1ef41a98be20f7a0d1c21307bd063e17e83de830b0dbc1ef417d86da0f7a0bdc27f06e105e602d82d882db0b24150415f8ae20f8c274850d101e3564664850b177d055e1f984dd093614341f185a7096e1e1c3c68a3f0432265c37189890ffe0e0c53f840f136e08cc21d815e8293038437f404d8bd201320a1c7c50f2203bc5ea413584de0f7a099c18702d904be14c83de825b19dc64040a987a60f5c2ca401d844a12d410387d113c61d1c38e8b03003a02a2048c09105d904ae32c84a5093e1274045828081ab15c406a4125851e262c10a4121837e0f2a082c1bf057103564db807d806e1eea02fc3110a1d015e1f88ce0805b12540368422802306fc008402b800a0354075802b04962c0439b89890e7226bc56280d50246093c110804909d6309409b813305520f540d18bcf03520404223841f043a15cc36a83eb0b0e00b42ec807c8057035412580eb160204142d985b512f61ffc39889f51326089409280db01aa015c127821b052217dc13c83f100be00ac0908e0d060619bc245805101ae08bc0938373025618fc23b83cf11020da428b80ad07bd04ae00c81dd038e074c08884770dda1922015c9f5043210040df802b0cde0ae400c81270a460e2c34f4125820a035402b824b044a03ac5808731043204942d985b512ca24fc0df82ff057200643eb8958824b1ce44d78771158a015c49880d50246093c112822106560914275855303462f3c09b813312b225fc20e8263127e04941f28557082104862da8936820b035409180570b6603760f7802481ab035406e80010b6603ee43880e9869e009206ec0d500ae16cc4b240d5844a015c126824b043618a41d280dd004a00044988873000a036c1878b070e621ce44bd8993043226bc3ad87ff05220c0c2da8279127e0fc406a8959093603a40df81c50032077429184f90a9e14042678e4302e60cb409e83bb111a06ac077846307d612f2074c221009235d4685846a81bb001406d8057043608941a7887304960cac122866f052217dc18182790b6a0fc4432826310d603740df848b00560064093852307162a34403869e81bb126c337852909ba2fa2068cda9003102b633785e90d1101fe0ac812e80af16d42d98225049e0934125821b0656015c19f82790522035400283f105860bd44ab8c9100be21c41a78025160e1cc410c807f0a46350426e81c502b205746338ce5025a109c0ee407f97721a9a02fc10901d613843994057867e24f2017c00310d5009e1978333057a09e200fc00310a900460e28018800b00bc01888d900022314002801f10b213b44638821069a0d1444888c100be015c4c9821901ba03a423780270dea1c543b6872107e2004446887e901a236d429188d705720062008c05f09da004426b822501fe03ec03f80ad0269009e2da84ed07c626145138a45004d03a602f85b509da0f8c65e84170eda26145138a4504b5037602f85b509da0f8c46388210a02145428b887701f2077423784170eda26145138a4504b631b4239405780be) (ReplayFast.packedGroup 6 0x201440180f10e921d844f187b506f22a34016818f002a19242378561034a047c22f402d86f200ca00ec629009e00940018039000e1434004803709d2148c2a4801d0736049c16988030f6a156c237802d0c9100e643080110c52013c0128007001200dc0ab802e803b0074307802d0c52013c01285450a9200340d3848f07b100b6314804f004a00440038009002a00da00ec629009e00940038009006e00440cd80158ba23562008c629009e00940038009006e099c0cd83990816174429180110736191c274850d08de27fc34540118022019c02783528023013c0524009803a00440048487092a18a40278025024e08ec00a401d80620c44008804f0c52009433a80070012121c24a801506e609741a982450006017443082d30a1a1fe440281290e921d844f180f101c20ef41df81a5151900565c586a50d4e003430b8547012500460048487092a001c314804f004a0d441a5803100220054093821f0082024c30b81f50d4a17441b9867504920e540ba8038802b08ec0d3803d17161a9c0be85470a921e8c6ab8b4a802300c40048487092a0044093823b034e2e2c353809b032a151c1b38015035d00461068a8d12f61ffc2f489788013013c004801d005a049c008835100620834546805312f606cc3ff86490ba225e2008c01d0c52013c012802d024e002400386750022000c5398031102a2184049850d1b1e05cc094880501e203843b089e3006707ec16740118c52013c0128007003a00b4093801f00221d644cf82d280230de4386881510c20044018402d801208ec1e081a70d4e1524123802d0c52013c0128b8b0a8e0034210841b0066114403982650c9100b6004823b0782069c3538549048e014c00e804f06a206cc210810708350076004801d035606a4016823b034e0f0435385470a92002c1238e13083500b60188009000e18a40278025024e00b41a8834b00a6024c020c17300730c4406d867500720b4c28687f9100a04a44c98749186e1d844f180f101c22ad45468011034a2b3c449402d824e00c4188804f003a06a40d585d101b600243148025001a19d4278897900a61fe440280930e9230dc4f181730a8e2a344d589bb0d4e07f4077800300ba0dcc0a48358803b192408a8173059a08240188009000e18a40278025005a0d2c00e8127043e00e606d82d30cea1fe4402899318aa1d8455a83bd00220dd4449401d822a08ec01e813f0d4e05f400e402d82e600c40128353003e0974001881510c20044093813f013a1a9c00ec15508fd004628682d302522014070876113c60b1c5464009812a025c0038629009e00940188009003a1a9c0088ce500de02e402f83530c920ea42e88231024d004600e86a706e6001c04a8009006218a402780250842091c26a833d005a0b340088114805b108c04a86490072384c09d8e64803b007405b80bd005a108c32386490a8a384c228860f001500760038095001200c4314804f004a007432386490bee174402083f10072034c02f40398072030a02fc095012e3394037801e8083108420d80691c2500760038095001200c4314804f004a0c1c08a80b9041a1084211824709a20f7400e814501b229ba00ec01f0bd20102008c3bd0eb225d44cf8dc08013099c1dc834104c20afc0da8114800f013c00e81bf00a600240088007028e056401681dd15520c1c05c83530842091c1338408805b02dc05e8421048e0d02003c04f003a06fc0298011012a002420586a700320acc05b833b0842108c709824709aa001c19e811c8023024c0ae818d0031002600e81bf00a60024016809302ba0042016c06d094210840a38246801300741a58351037e013c133829107820d041cc8d03047a0acc1d981a719ca00240ee802d084e0fba00ec629009e0094018805f003a0314030824506a60ea409389bb0e6e26241038e37006d018602f8031040e018403a812713761cdc4c48e3680eb18a40278025003a2e2c3538159001a013c018805f003a0ddc35286a702ba018430b8093039a17dc2d4820700fe077403a849300fa06a203fc04f0d4a185c353815d012604f4065807d82f6021203ac57101b6077424980b308b60f742c287bb0f8a265c4f1859106520fcc43580e311090186027801d0c52009401bc00310c9007602f80310696031400e803717160ddc35286a70bee185c0ac815d038a024c0e681dd00c203cc5f74061840e15c42d7813d01e60184474403780be03141a58031006e11d432b821f0476075c0e681dd0a02066201bc05f0062013c1a580c5003a06b401b80750c1e06ac0cd403786e607940ac86a30c2e071400c81cd0476049c2d78571137618bc398803711d101d61b980c50696017c0188075028218bc5f74075803a03141a5805f006201d40e282b30592191a03ac37303ba00640a385af0ae2081c31788e917de04f4030c3f504250076062834b0246017c018883511c616a425c801c80bf18a402780250006017c44e835110c9017e0628629009e009400181ad00be01841a884991145018624c886a80bf18a40278025006215c42d3807d0006083c2d383e30ae2137c1f9821d006e0354222876b14fe0184207405d902a0d4440d404f80ba0edc02f85f704ce013c1848111060a059421a86a702ba0d3c01880df0116228c6978854809f017403a89bf0062380c03f834f00ea))) (q (q (ReplayFast.packedGroup 6 0xf0c3ac8975138a0012033c1a303d10136106804c80cb046c01c4051830e02c2004c00900a207bc1a689188013002400389650b6622aa030c75b0ffe194428c817706fe067a02fc18500710026004887300a3001c4b288d904d63232004c065000624641a6805111b208dc39b89890e7226bc02f80390006246407c80eb0246001c4b2832b1156177454582071822026449f850104c62564004820480bf000c48c88d9000e25942ee804f040e0d34455405d836220ac09b40559a161052029c007044d014604788d9000e09ac4b2404f8a2e0b52020c0f9007100f633e87f68073001401c8875000e09ac445403986a20d34429800310f900ce5838193023e1052009c58311ce00362d8889c8013148c39640078c52001c0068024800f00140098dc50026001c00488730c5214341a28005006600e41a68b890e6900e61db830f043e2d3c01a40338026001c0048345000a3714439842d10b5004e0038033007a004c002804f018e01440df833b0ba206ac0d48041007201541238c2f03a602840ef80eb00a6049a020c051037e004c02780c7020a034402040558026013c0638051067600140df86470bee174401e803907e2034a029c501070d0146009804f068a001401e8033000e014c02a88ab112622741f184ed0cde017443a80f903ce0dcc06d8cf9076a1cfc40580ff0456014426b821b0bee06b4148405d81d6145c15284be80ab014c0198013000a013c07580c7068a036c0038d49040e24fc4718b010e62264c4fa866f01ae049c01081f109160f3c1b9809f045608bc0e68b5d00a1014e0198005009e03ac1a280db007a0ff43fd828500a6352410388e30096042413c821b07cd014e44981611139013e00480070c520372009c03d0066002400386290026001410681ef004a0d140758aab0e7226bc027802d127e098c2778040809f0014019820d1d0d01063148007001207bc01281050989004e01e8013000900f600480070c520d3406e40138012001c3148013068a0372009c00906a608340198007008203ac555873712f626243ff803d037e071c088833b0c8e17440da85c91552070c10b807b098a04842288097079a067407c8423024e087c02a8675070e1af450e84a3111a21d40098878808300cc1238039041a2aac39b8989007b2fcc71b889c807300240038480806718a4003800910e600040128033018e00141a68855068a216c1038d2d0e621cdc4bd89930e9226243ff801d0072214c07c81e706e618bc115822f043600ac1d2803d0d7e23f428083e3098a219201ec3730c52001c004887300020094002834510b60c3c33788610ba219240e68141013e157c09384f1019900e60048629000e21cc0008025000a0d1442d834d10aa34b44bd87ff040e1cdc4c4801d0e7226bc4f18033018e0c3c3378861102a145c0778a1d0ba2175c19d886507c616d40a1812b097900ce0048629000e21cc0008025000a0d3442a834510b619bc5a4897b0ffe17a40198a1d01f2214a019c0090c52001c4398001004a00141a2885b069a21545a4897b0ffe1cdc4c481ff0bd202b428084c5178a2192016c5e907c603ac106802d1072197432c8caf1c5500b610685e90f221e344f189890c9e38aa00ac0eb03750036004800703dd00261a88009000e18a4006834f004a00044558629069e00940008005000e213c20181231a5a1cc44c981f7004e00544ac401d8bce0fa428a8d6b0b0d005606d830f1a5a1cc44c98031093625ec3ff875b0e6e1b0c10c82071b961dd40168015003900c60868190805b179c1f48322803b24c4427842b17d6082c3b283bd07860fdc1be84cf083e0cb432040159b9624c44278d0b1cd22fac22a400d869e0032009c38b0cf60a8a006c00d000e18a401280011156001c3148025000224fc3148025000e00040028931109e0bc2006c009000e18a41a780250002213c498893f115616d40028207001a34b439887390e6e25ec1f18993135e1b0c4c487ff177e162409886590ae615d42e885e90bce004410d83a5052209e418183fd038a058c28084bd01c203c40778471111a13c409e8e4280233b3c1bf837d08d500363148025000e00040fc893e8013001c314834f004a0d2c00088f0800f00c40068123001200540038835113a0d2c10388e3160e07dc28e4007802a001c006850d0026049c00484e907c62cfc39f834b0022099c1898071104a0072008c4e90a1a0f8c59f87c901b6101c0168011015100b6274850d07c62cfc3e4857101b618040af801d85e2224a00ac3510019004e00382d3100a278c00989bb001a0d2c1a888928027001c314804f004a0b4c3fc89930a1a19d418880db0252004c25383130ae2276a009c32b0622036c33a850d05a6088c3fc801313262ad2009c50d05a61ffc51f85bf100a278c3b087f90e9219d41888375160e0b941de83bf01e20692008c899044a237a006c629009e0094006800310aa218440a8009000e00dc1788030801b002400881ad0c52013c0128007006e000c018881510c213a4286880f0072007464f802d0d4e0dcc1d6823b07520e6c00982e501b203bc0788853001a0054324400d861e036c24780bf016a00340a98e2702d203fc0be83350e7e25d44cf84c0805b00c4314804f004a000c0048037000e13a4286880f10c2205400881270cea0c4416981290ff2) (ReplayFast.packedGroup 6 0x177406c81270cea2a340638b4d014a062439887370226140428384af07ba0f8c1f584a904321b0c432803d063a0d5c102800b10d500461a780088017148c05a40098092002c008802f0692001400180710bba2054430809710b601ec0308127004e00240848355005617dc00c8105020e00dc237855f08da035a017c351001500461a88349005e000c42d881510c201c42ee8005061e01ec03080110b6202640c0402b82120fea013c097001201ac06f400b804e225c0058005000621540298007103622643f98413100a03b423440278092000c0138071000609ac42c40278016009c28b8097000a001c103826b01de00ac39887390e6e264c4d789890062011408b88ee808b02e4071403180fe0bcc05640278092009c005402b840e1bba013c005000e09ac4ab830d01de145c24d82070dde1ce44d784bd07d625ec3ff875b0e62264c13580a901420c3c018866308d60df4231401f8d9a1f54031808d015613da005c00b004e007c44b4027801601240028017800609ac038400b800a001c024800b002e05fc106812309960d2c013892d1096089c477806f1a1a00ac187871506fe0df4034804504a9009e13580751125005e265800d80fe0034113400b8092001c1a5800b112609ac477400b861e036c005840300ea24b405c8227016634b4398873712f6264c3a4821913121ffc013801d0eea372c4ab842b093600c43b2820b07ee133c07f810b002e049c33a8375029625e200bc0650136034c04180c919ca051407b80f5002d01d6201812304d6177444c881b00f6225400888a3012e002406f84a100d70b24068809280230c3c24d801103fa083c035873112f6264c3ff80310eea1e246ad843308e21c04070810b019d01ae10781fd0bba0c3c0c9811f03da1fe4402880113261d8438580310ca2105417383c3077a38fc1b980748023126c2ee830f01b62c1c0c083230e6225ec2d283e90af6264c10c89cf0ffe00c4339867108321a2c1058767095e0fdc6a0400b861e0194005892d1096089c059893d1a5a01fc1f083e30e621cdc4bd86c114f22efc4c986c30ffe175c09887750d0a004421585010442107c1028031012e255a005c30f00ca048c13585dd1132206c44e807b0b6222540c080830132228c04b800916c2037c10280190bee1e7c0448105020e11bc236806b0015026610783e30bba036c24d84df015e0c54664851508ca047c20c8098817f025c05f40cd812e0352010c02101ba033406c40cb819603e41af40bb81e202ea06cc0cb01be0f3c06c81ce81c7025c17040cd819a122a06ec0cb01b902f607580bc81ab032c06f40bd817a32ea069c0d101a9032606980c881ab026c0788360819304d41af40c392f6030a063c8050ffe278c061ca131741002604b8008818308345a640bf8192037a01cc081007102ee01c81c906c502961038a7511f9022606980c70479021e10384f280a317f43fc8801132e27d438585ff185201445f24083813606f407e80f306c901d62fb80dc8093012444b88c504d60092035c0d700120a5404b83fc80cf13846a480eb040e16cc06d87310e721cdc10c89af131203045fb88e70892040c2324049918a0094024890b07c607cc0a6835110be03ac27685dd0a0a08da02bc3f9045e020c0534049809223141a88dc510bd01260a6832b118a0094483882d00d6015c03388f300ea0e2c6c587f9100a278c0244075918a0cac035805700ce23cc01285dd000e20b41a8885f01d608dc05f83870e6224442808993004e025c08c810d01aa002202bc0250bba231406d80ef130e145c1a8873112f6217c4c989970ffe010c5448a1d1222025c3298027022a00242d2805680d72314187802501b6083419081670e62264c10c802712220d4442f81110a71019e04d806706c20d94160806b03b2022408380bb007101ae08284ff00ea0e5c0524067813603c407180f3040603f43e9806b010e019c04981090396030a08cc00902da037a08ac09709a504461978deb07e20cbc7688910821b08141aa810d012502ee08480ba80230f5c008403982de00e2086c1c10071042608c8038820f04f401c410583a200e2040c0810071021e043803881ef03dc01c40f986d600e207ac0f500710226044803881e7054c01c40f1829e00e2071c15100710026351800881bf1a9c00440dd8d4a002206cc15d0011035e161800881ab186c00440d387560022068c3ad0011033617a800881970e7400440c9873e0022063c3a9001103166238502814f303405340bf800606ea00ac003002902f6270818a810b19ac04240318cd600c2025cd49009502e615b8182816f3b0411340b58cd605aa059c2b71d6502c600382b680c3145c07786e912f61b141e8806080ab194402a40ad800e24f2054c0071095023e6e58d0b011d02960ac80088143001c496408f9cd23624047409d841a2c1c4d880ac809327d43a4831101b603244d54047808e01242638824813705f401c40998dbe1a0a04bc147001102560718926812305c401c408f88aa0b44225408b8b6621c2042c30f005603ac08484e107ce094c504407f800e383203ec00710e221542d9804e80f70c3c1ba8979037206dc402407582b6279a039c5730bb2160a038c00710e101be4ba81ea808703ac270849b00862c9a00bc007002e09ac1a8879e80db37fc113406982fe)) (q (ReplayFast.packedGroup 6 0x19bc286800b0092001406d8207000e13ac01480eb1a921b4417b8ca1014202a400685d70e7e202c00b8e7d0a4a10ac00d844d044208aa003c00b000a081c00380090a1a000c337801300e2022c00785dd0d66219414d822d07ba1fe43ff87dd14262a2c289886b07720cbc2fb80e70835003600480030cde179c59a400b80220026001800100920d3c00180010092002400e805f000a0d141a68015001614040068207003200d403b885a8033000c0008049001200741a2834d002a002c280800d000a001c00c80a900e202dc05c801e80330014187820701b6000c33785dd0d660bec28f868107d20fac1f180eb01c212cc25687f910ca20544e7826308ca0844435400d8012001400380030cde224c02987f310aa206c07580bd0d02228c3ff8a3f142610e444e82630ae20fb4028400b8082017c00683c7013e020401c800b01220d6c01d812e801b0104010800c802b000c0008049003a0d341a28005000e049c10f8019137225ec3ff8d8b00e202dc00a80b904c6009c4ab4019800a014c00c88548043017c05d81ce803b000c0008049003a001c1a68005068a224c22088ee803f02f4119401d800619bc0d0800480370d1400a40118006004c337801100a6226440d88550bba001414d84eb01d6036c3fc880510020bdc6598ba913ea1b1c385820f03fa15fc1f4849d093e00fc02e8471125604b41558c22802f13ac286866f0da2328437a87b1101600fc2144013800600041a780488023000c000834d00910026001800100920024337834d0036001410686fd100a116412040098006000400280090bd219bc02980e900e202544bd87ff143900260028053000600040128011068a000c0008025001201040038245002a2d2404e87310e6e140410c8989069e01c40098263040a1f5c4ab40118006000400880248013000c00080251b8a0d3c0384003802e0014004800304d637140384017800a005c00e4003869e000a00ec00900060d3c6e28854802f0d340014011800a001c1a28016800701240018011016201240088009000a008440a8861003a177468d880513c6064c3b0842f003d00861a88010803f2c1c08f8054803b0d2442d4017817223ba008c0110006012200ac00711dd0046008810f000a0044024834b002d00460048049000a001c00a82270fe6224c008850d0d160c3c3fc880513261d844f1822b085e19446858b070f82064c0f0892a802b001c0048049000a006c477892d1096005200dc26b00090056696897b0eb61ffc6ba808e8023226440d87f31126346c1be837f100a1d844f1842f0065002e01c8c2701210026005834d00110036020805f079d002e00a80050016002400680110036224c02680bf09c2228a00dc5e9000e110447780bf0a2e010c4ab40118016001c00483b700220902006c5e9041a001c195830f0036048c02c8737131200740368517009e010c0068263114500762f481890246001c28b8441008608cc05b401b8bd20834004834f00f9005600580090036090c0028007040e005407283290e7226bc22088ef017e145c65d8956802b001c00a401b800a001c004801b0fe6145c077834f10aa010c1c388a3019a049a00dc32b000a001c0048d2d0e7226bc00d8123003a02dc05c8263084a255a00ec32b1a5a1cc44c980470e6e262410380db0b6617746ff8b4d0ace174c21f80210a12049c2158ac70712107c12f805b19ed006e0038009002b0edc008c0fb08820012005c0110012090c002801b0022002c0048123000e08342f48aab0e6e25ec4c487ff086e2fcc00e8013068a20944778263067200ba009c5e9041a02dc00a865b0025006e00280110016002400f80230b66006a011c00910aa0d0c449401f800e0024038834311dd006e16d85e9041a031c67b80c3131a044c39382870506028c00d826900f21b5c3678063024a032c0934011800a0044003830f0016005400585e9041a0c3c4e28737131210dc39889930246001c1958009076e007c036826311461cb4579852306e6037a00fc0eb061e271439b89890e7226bc39889930bd2048c003820d06560624131801f12ae021424d84e10e5a01cc09980c4803f03ac18789c50e6e26243618739158a1cc44c985e9041a16cc0118201018214dc62f8179044212bc02b40158bd208344e28737131210dc00680b7041a271439b89890bd2030421f80730a6e1b0c075802d0a0e0fac44e844302f2350c0f140118016001c002830f041a17a400a84030022215443080711692022c04382db19de029406187370a0e33dc1f587df13121124655801e802b17a40028007001200341a7830f10aa21941f180a4801700240058015000a00ac075812300be0104003834511de224c41288df01b2177410385b3024e087c546873d0a2a02940c483eb04c600be03388e880570d1474140158016001c00280090082017c091832b01b2049c0158227015202dc0258015046500ae004804100be036409380050bba00ac04b80eb070e1404102402b800a0024020805f01b2049c1db85dd061e036c0758c3d004e0e1c39887390e6e228c490883f0a0e14544c98ac51312081c2d980a5158e0e2419c8c5f0ba612bc053810108e1009e06d80eb050a005200cc5dd04ee25e2005c00900160d3c1a2885a8017002402f8041000a036c187801110aa2e2440a80710b66) (ReplayFast.packedGroup 0 0x180010012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2264376 : (runProg 6 (evenMask 217) (s2264376,get4 s2264376 0) p2264376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h30 h42 h50 h58 h62 h64 h90 h92 h122 h123 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2264376 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,(R u1 Z5 1),(R u1 Z5 1)⟩,Z876,Z1817,Z2815⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,(R Z1097 u30 30),Z2034,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨⟨Z496,Z4060,Z496,Z496⟩,Z1223,Z2329,Z3446⟩,⟨(R u7 Z720 7),Z1560,(R (R u50 Z2562 50) u58 58),Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3903 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,Z922,(R (R Z1869 u108 108) u116 116),Z2855⟩,⟨⟨Z334,Z3989,Z334,Z334⟩,Z1127,(R u57 Z2080 57),Z3257⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2380 u106 106) u126 126),Z3524⟩,⟨Z764,Z1588,(R (R Z2645 u116 116) u123 123),Z3739⟩⟩,⟨⟨⟨Z87,Z3924,Z87,Z87⟩,Z968,(R u37 Z1911 37),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨(R u71 Z370 71),(R Z4017 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),Z2170,Z3334⟩,⟨⟨(R u92 Z586 92),Z4116,(R u92 Z586 92),(R u92 Z586 92)⟩,(R (R Z1393 u89 89) u123 123),Z2415,Z3575⟩,⟨Z788,(R (R Z1631 u28 28) u64 64),(R u37 Z2712 37),Z3780⟩⟩,⟨⟨⟨Z162,Z3946,Z162,Z162⟩,(R u92 Z1001 92),(R u37 (R u7 Z1971 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R u42 Z450 42),Z4037,(R u42 Z450 42),(R u42 Z450 42)⟩,Z1199,(R u42 Z2227 42),Z3386⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,(R (R Z1496 u89 89) u125 125),(R Z2461 u64 64),Z3619⟩,⟨(R u1 Z814 1),(R u50 Z1724 50),(R u50 Z2766 50),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u50 Z880 50),Z1824,Z2830⟩,⟨⟨Z293,Z3975,Z293,Z293⟩,Z1103,Z2050,(R u62 (R (R Z3183 u30 30) u58 58) 62)⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,Z1228,(R u62 Z2339 62),Z3469⟩,⟨(R u71 Z733 71),Z1565,(R (R u50 Z2567 50) u58 58),Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3907,(R u1 Z44 1),(R u1 Z44 1)⟩,Z935,(R u101 Z1889 101),Z2859⟩,⟨⟨(R u7 Z340 7),Z3995,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1135 7),(R u42 Z2122 42),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2388,Z3531⟩,⟨Z771,Z1592,(R u50 Z2651 50),Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z973,(R u101 Z1933 101),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4021 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),Z2193,Z3341⟩,⟨⟨(R Z620 u5 5),Z4123,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u124 (R u92 Z1429 92) 124),Z2427,Z3589⟩,⟨Z795,(R u92 Z1643 92),(R u101 Z2729 101),Z3786⟩⟩,⟨⟨⟨Z180,Z3950,Z180,Z180⟩,Z1023,(R u101 (R u71 Z1997 71) 101),(R u57 Z3014 57)⟩,⟨⟨(R u42 Z455 42),Z4042,(R u42 Z455 42),(R u42 Z455 42)⟩,Z1203,(R u42 Z2234 42),Z3417⟩,⟨Z699,Z1528,(R (R Z2484 u108 108) u128 128),Z3651⟩,⟨(R u1 Z827 1),(R u50 (R u42 Z1729 42) 50),(R u62 (R u50 Z2771 50) 62),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,Z891,Z1840,Z2836⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3981 u90 90),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1107,Z2054,Z3230⟩,⟨⟨Z515,Z4071,Z515,Z515⟩,(R u57 Z1242 57),(R u62 Z2343 62),Z3505⟩,⟨(R u71 Z742 71),Z1572,Z2615,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3913,(R u65 Z64 65),(R u65 Z64 65)⟩,Z947,(R u101 Z1901 101),Z2869⟩,⟨⟨(R u7 Z344 7),Z4001,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),(R u42 Z2130 42),Z3322⟩,⟨⟨(R Z569 u28 28),Z4101,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1362 u28 28),Z2401,Z3563⟩,⟨Z776,Z1598,(R u50 Z2659 50),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z982,(R u101 Z1937 101),(R u57 Z2922 57)⟩,⟨⟨(R u65 Z415 65),(R Z4026 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1187,Z2214,Z3359⟩,⟨⟨Z631,Z4131,Z631,Z631⟩,(R u124 (R u92 Z1440 92) 124),Z2435,Z3610⟩,⟨Z799,(R u37 (R u1 Z1666 1) 37),Z2753,Z3792⟩⟩,⟨⟨⟨Z187,Z3956,Z187,Z187⟩,Z1054,Z2022,(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨(R u42 Z460 42),Z4049,(R u42 Z460 42),(R u42 Z460 42)⟩,Z1210,Z2276,Z3430⟩,⟨Z704,(R (R Z1552 u90 90) u126 126),(R u57 (R u50 Z2490 50) 57),Z3656⟩,⟨(R u65 Z849 65),Z1765,Z2795,Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3898,Z35,Z35⟩,(R (R Z916 u90 90) u114 114),Z1851,Z2843⟩,⟨⟨(R u71 Z327 71),Z3985,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1123,Z2060,(R Z3234 u64 64)⟩,⟨⟨Z535,Z4078,Z535,Z535⟩,(R u57 Z1250 57),(R u62 Z2349 62),Z3512⟩,⟨(R u71 Z749 71),Z1581,Z2639,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3918,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,(R u37 Z1907 37),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z366 71),Z4010,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),(R (R u42 Z2140 42) u58 58),Z3327⟩,⟨⟨(R u92 Z575 92),Z4107,(R u92 Z575 92),(R u92 Z575 92)⟩,(R Z1366 u28 28),Z2409,Z3569⟩,⟨Z780,Z1614,Z2700,Z3764⟩⟩,⟨⟨⟨Z157,(R Z3942 u90 90),Z157,Z157⟩,Z993,(R u101 Z1941 101),(R u57 Z2926 57)⟩,⟨⟨Z440,(R Z4033 u90 90),Z440,Z440⟩,Z1194,(R (R Z2221 u108 108) u123 123),Z3380⟩,⟨⟨(R Z651 u69 69),Z4146,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1470 u30 30),Z2453,Z3615⟩,⟨Z804,(R u101 (R u65 Z1692 65) 101),(R u50 Z2760 50),Z3824⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3963,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1064,Z2029,(R u57 Z3117 57)⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z4054,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1219,(R u101 Z2304 101),Z3436⟩,⟨(R u7 Z713 7),Z1556,(R u57 Z2503 57),Z3663⟩,⟨(R u50 Z868 50),Z1791,Z2807,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3878,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z877 50),Z1818,Z2817⟩,⟨⟨Z288,Z3970,Z288,Z288⟩,(R Z1098 u30 30),Z2035,(R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z497,Z4061,Z497,Z497⟩,Z1224,(R u42 Z2330 42),Z3449⟩,⟨(R u7 Z722 7),Z1562,(R (R u50 Z2563 50) u58 58),Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3904 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,Z924,(R (R Z1870 u108 108) u116 116),Z2856⟩,⟨⟨(R u7 Z335 7),Z3991,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1128,(R u42 Z2118 42),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2382,Z3527⟩,⟨Z765,Z1589,(R (R Z2646 u113 113) u123 123),Z3750⟩⟩,⟨⟨⟨Z88,Z3925,Z88,Z88⟩,Z969,(R u37 Z1912 37),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z386,(R Z4018 u90 90),Z386,Z386⟩,(R u71 Z1171 71),Z2188,Z3335⟩,⟨⟨(R u92 Z589 92),Z4117,(R u92 Z589 92),(R u92 Z589 92)⟩,(R u92 Z1426 92),Z2418,Z3577⟩,⟨Z790,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u37 Z2716 37),Z3782⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,(R u92 Z1004 92),(R u37 (R u7 Z1973 7) 37),(R u57 Z3011 57)⟩,⟨⟨Z452,Z4038,Z452,Z452⟩,Z1200,Z2228,Z3388⟩,⟨⟨Z680,Z4161,Z680,Z680⟩,(R Z1497 u125 125),Z2463,Z3620⟩,⟨(R u1 Z817 1),(R u50 (R u42 Z1726 42) 50),(R u62 Z2767 62),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,Z881,Z1830,Z2832⟩,⟨⟨(R Z296 u69 69),Z3976,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1104,Z2051,(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z509,Z4067,Z509,Z509⟩,Z1229,(R u42 Z2340 42),Z3481⟩,⟨(R u71 Z736 71),Z1566,Z2594,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3908,(R u1 Z45 1),(R u1 Z45 1)⟩,Z938,(R u101 Z1891 101),Z2863⟩,⟨⟨(R u7 Z341 7),Z3998,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1137 7),(R u42 Z2124 42),Z3318⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,Z1341,Z2389,Z3534⟩,⟨Z772,Z1594,Z2653,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3931,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z974,(R u101 Z1934 101),(R u57 Z2919 57)⟩,⟨⟨(R u1 Z395 1),(R Z4022 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1177,Z2194,Z3351⟩,⟨⟨(R Z621 u5 5),Z4124,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u124 (R u92 Z1430 92) 124),Z2430,Z3591⟩,⟨Z796,(R u92 Z1644 92),(R u101 Z2736 101),Z3787⟩⟩,⟨⟨⟨Z183,Z3952,Z183,Z183⟩,(R Z1044 u5 5),(R u101 (R u71 Z1999 71) 101),(R u57 Z3015 57)⟩,⟨⟨(R u42 Z456 42),Z4043,(R u42 Z456 42),(R u42 Z456 42)⟩,Z1205,(R u42 Z2236 42),Z3424⟩,⟨Z700,Z1529,(R Z2485 u128 128),Z3652⟩,⟨(R u1 Z830 1),(R u50 (R u42 Z1732 42) 50),(R u50 Z2772 50),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,Z902,Z1842,Z2837⟩,⟨⟨(R u71 Z319 71),Z3982,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1109,Z2055,Z3231⟩,⟨⟨Z519,Z4072,Z519,Z519⟩,(R u57 Z1244 57),(R u62 Z2345 62),Z3508⟩,⟨(R u71 Z745 71),Z1577,Z2616,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3914,(R u65 Z65 65),(R u65 Z65 65)⟩,Z950,(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64)⟩,⟨⟨(R u71 Z362 71),Z4002,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1146 7),(R u42 Z2132 42),Z3323⟩,⟨⟨(R Z570 u28 28),Z4102,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1363 u28 28),Z2404,Z3564⟩,⟨Z777,Z1600,(R u50 Z2660 50),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,(R u101 Z1938 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z418 65),(R Z4027 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1189,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3372⟩,⟨⟨Z635,Z4140,Z635,Z635⟩,(R u92 (R Z1441 u90 90) 92),Z2439,Z3611⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),(R u50 Z2754 50),Z3801⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,Z1056,Z2025,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨Z461,Z4050,Z461,Z461⟩,Z1212,(R u37 Z2278 37),Z3432⟩,⟨Z705,Z1553,(R u57 (R u50 Z2493 50) 57),Z3658⟩,⟨(R (R Z859 u89 89) u113 113),Z1773,(R (R Z2800 u114 114) u126 126),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3899,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,(R (R Z1865 u108 108) u116 116),Z2847⟩,⟨⟨(R u71 Z330 71),Z3986,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,(R u57 (R u42 Z2067 42) 57),(R Z3235 u64 64)⟩,⟨⟨Z538,Z4079,Z538,Z538⟩,(R u57 Z1251 57),Z2359,Z3514⟩,⟨(R u71 Z751 71),Z1582,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3919,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,(R u37 Z1908 37),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),(R (R u42 Z2141 42) u58 58),Z3328⟩,⟨⟨(R u92 Z578 92),Z4109,(R u92 Z578 92),(R u92 Z578 92)⟩,(R u92 Z1372 92),Z2411,Z3570⟩,⟨Z782,(R (R Z1627 u28 28) u30 30),(R u37 Z2703 37),Z3775⟩⟩,⟨⟨⟨Z158,Z3943,Z158,Z158⟩,(R Z994 u28 28),Z1957,(R u57 Z2927 57)⟩,⟨⟨Z443,Z4034,Z443,Z443⟩,Z1195,(R (R Z2222 u105 105) u123 123),Z3382⟩,⟨⟨Z652,Z4148,Z652,Z652⟩,Z1487,(R Z2456 u64 64),Z3616⟩,⟨Z805,(R u101 (R u65 Z1698 65) 101),(R u62 Z2762 62),Z3826⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),Z2030,(R u57 Z3118 57)⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4055,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1220,(R u101 Z2311 101),Z3437⟩,⟨(R u7 Z714 7),Z1557,(R u50 Z2544 50),Z3665⟩,⟨Z869,Z1799,Z2808,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,Z878,Z1819,Z2824⟩,⟨⟨Z289,Z3972,Z289,Z289⟩,(R Z1100 u30 30),Z2048,(R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64)⟩,⟨⟨Z499,Z4064,Z499,Z499⟩,Z1226,(R u62 Z2332 62),Z3452⟩,⟨(R u7 Z723 7),Z1563,(R (R u50 Z2565 50) u58 58),Z3696⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3905,(R u1 Z42 1),(R u1 Z42 1)⟩,Z926,(R u37 Z1875 37),Z2857⟩,⟨⟨(R u7 Z336 7),Z3992,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1129,(R u42 Z2119 42),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z547,Z4089,Z547,Z547⟩,(R (R Z1312 u28 28) u58 58),Z2385,Z3528⟩,⟨Z768,Z1590,(R u50 Z2648 50),Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,(R u37 Z1913 37),(R Z2909 u128 128)⟩,⟨⟨Z387,(R Z4019 u90 90),Z387,Z387⟩,(R u71 Z1172 71),Z2191,Z3337⟩,⟨⟨(R Z594 u108 108),Z4118,(R Z594 u108 108),(R Z594 u108 108)⟩,(R u124 (R u92 Z1427 92) 124),Z2420,Z3578⟩,⟨Z791,(R u92 Z1633 92),(R u37 Z2719 37),Z3783⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,(R u92 Z1013 92),(R u37 (R u7 Z1974 7) 37),(R u57 Z3012 57)⟩,⟨⟨(R u42 Z453 42),Z4039,(R u42 Z453 42),(R u42 Z453 42)⟩,Z1201,Z2230,Z3390⟩,⟨⟨Z682,Z4164,Z682,Z682⟩,(R (R Z1498 u89 89) u125 125),(R (R Z2482 u108 108) u128 128),Z3644⟩,⟨(R u1 Z823 1),(R u42 Z1727 42),(R u62 Z2768 62),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u50 Z882 50),Z1831,Z2833⟩,⟨⟨(R u7 Z305 7),Z3979,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1105,Z2052,Z3211⟩,⟨⟨Z512,Z4068,Z512,Z512⟩,Z1233,(R u62 (R u42 Z2341 42) 62),Z3500⟩,⟨(R u71 Z739 71),Z1568,Z2606,Z3712⟩⟩,⟨⟨⟨Z61,Z3909,Z61,Z61⟩,Z940,(R u101 Z1892 101),Z2865⟩,⟨⟨(R u7 Z342 7),(R Z3999 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),(R u42 Z2126 42),Z3319⟩,⟨⟨Z564,Z4095,Z564,Z564⟩,Z1358,Z2392,Z3545⟩,⟨Z774,Z1595,Z2654,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3932,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z977,(R u101 Z1935 101),(R u57 Z2920 57)⟩,⟨⟨(R u1 Z398 1),(R Z4023 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1182,Z2195,Z3352⟩,⟨⟨(R Z623 u5 5),Z4125,(R Z623 u5 5),(R Z623 u5 5)⟩,(R u124 (R u92 Z1438 92) 124),Z2432,Z3593⟩,⟨Z797,(R u92 Z1649 92),(R u101 Z2742 101),Z3789⟩⟩,⟨⟨⟨Z185,Z3953,Z185,Z185⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R Z3024 u60 60)⟩,⟨⟨Z457,Z4045,Z457,Z457⟩,Z1206,(R u42 Z2238 42),Z3425⟩,⟨Z701,Z1534,(R (R Z2486 u108 108) u128 128),Z3653⟩,⟨Z833,(R (R Z1762 u106 106) u114 114),(R u62 Z2773 62),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3895,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z912 u90 90) u114 114),Z1843,Z2839⟩,⟨⟨(R u71 Z320 71),Z3983,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1115,Z2056,(R Z3232 u64 64)⟩,⟨⟨Z523,Z4074,Z523,Z523⟩,(R u57 Z1245 57),(R u62 (R u42 Z2346 42) 62),Z3509⟩,⟨(R u71 Z746 71),Z1579,Z2618,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3915,(R u65 Z66 65),(R u65 Z66 65)⟩,Z952,Z1905,(R Z2881 u64 64)⟩,⟨⟨(R u71 Z364 71),Z4005,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u7 Z1148 7),(R u42 Z2135 42),Z3324⟩,⟨⟨(R Z571 u28 28),Z4103,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1364 u28 28),Z2406,Z3566⟩,⟨Z778,Z1604,(R u50 Z2663 50),Z3762⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,(R Z991 u28 28),(R u101 Z1939 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z424 65),(R Z4029 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1191,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3373⟩,⟨⟨Z637,Z4142,Z637,Z637⟩,Z1447,Z2442,Z3613⟩,⟨Z801,(R u37 (R u1 Z1677 1) 37),(R u62 Z2755 62),Z3820⟩⟩,⟨⟨⟨Z191,Z3960,Z191,Z191⟩,Z1058,Z2027,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z467,Z4051,Z467,Z467⟩,Z1215,(R u37 Z2291 37),Z3433⟩,⟨(R u7 Z707 7),Z1554,(R u57 (R u50 Z2497 50) 57),Z3660⟩,⟨Z864,Z1787,(R (R Z2804 u114 114) u126 126),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3900,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,(R Z1866 u108 108),Z2850⟩,⟨⟨(R u71 Z331 71),Z3987,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,(R u57 (R u42 Z2070 42) 57),(R Z3236 u64 64)⟩,⟨⟨Z540,Z4080,Z540,Z540⟩,(R u57 Z1253 57),Z2370,Z3515⟩,⟨Z758,Z1583,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3920,(R u65 Z70 65),(R u65 Z70 65)⟩,Z964,(R u37 Z1909 37),(R Z2885 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),(R (R u42 Z2142 42) u58 58),Z3331⟩,⟨⟨(R u92 Z580 92),Z4110,(R u92 Z580 92),(R u92 Z580 92)⟩,(R u92 Z1373 92),Z2412,Z3572⟩,⟨Z785,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u37 Z2706 37),Z3776⟩⟩,⟨⟨⟨Z160,Z3944,Z160,Z160⟩,(R Z995 u28 28),Z1958,(R u57 Z2928 57)⟩,⟨⟨(R u42 Z444 42),Z4035,(R u42 Z444 42),(R u42 Z444 42)⟩,Z1196,(R u42 Z2224 42),Z3384⟩,⟨⟨(R Z675 u30 30),Z4149,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1494 u89 89),(R Z2458 u64 64),Z3617⟩,⟨Z806,Z1712,(R u62 (R u50 Z2764 50) 62),Z3827⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3965,(R Z271 u5 5),(R Z271 u5 5)⟩,(R Z1075 u69 69),Z2031,(R u57 Z3123 57)⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z4057,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,Z1221,(R u101 Z2317 101),Z3439⟩,⟨(R u7 Z716 7),Z1558,(R u50 Z2553 50),Z3666⟩,⟨(R u50 Z873 50),Z1813,Z2811,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u50 Z879 50),Z1822,Z2829⟩,⟨⟨Z290,Z3973,Z290,Z290⟩,(R Z1102 u30 30),Z2049,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z500,Z4065,Z500,Z500⟩,Z1227,(R u62 (R u42 Z2335 42) 62),Z3454⟩,⟨(R u7 Z725 7),Z1564,(R (R u50 Z2566 50) u58 58),Z3707⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3906,(R u1 Z43 1),(R u1 Z43 1)⟩,Z932,(R u37 (R Z1888 u5 5) 37),Z2858⟩,⟨⟨(R u7 Z339 7),Z3994,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1132 7),(R u42 Z2121 42),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z548,Z4090,Z548,Z548⟩,(R (R Z1313 u30 30) u58 58),Z2386,Z3530⟩,⟨Z770,Z1591,(R u50 Z2650 50),Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z971,(R u101 Z1932 101),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨(R u1 Z389 1),(R Z4020 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),Z2192,Z3339⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,(R u92 Z1428 92),Z2424,Z3579⟩,⟨Z794,(R u92 Z1637 92),Z2722,Z3784⟩⟩,⟨⟨⟨Z178,Z3949,Z178,Z178⟩,(R Z1019 u116 116),(R u101 (R u71 Z1988 71) 101),(R u57 Z3013 57)⟩,⟨⟨Z454,Z4040,Z454,Z454⟩,Z1202,Z2232,Z3401⟩,⟨Z685,(R (R Z1499 u89 89) u125 125),(R Z2483 u108 108),Z3645⟩,⟨(R u1 Z825 1),(R u50 Z1728 50),(R u62 (R u50 Z2770 50) 62),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u50 Z884 50),Z1839,Z2834⟩,⟨⟨(R u7 Z316 7),Z3980,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1106,Z2053,Z3225⟩,⟨⟨Z514,Z4069,Z514,Z514⟩,(R u57 Z1239 57),(R u42 Z2342 42),Z3501⟩,⟨(R u71 Z740 71),Z1571,Z2607,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3910,(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,(R u101 Z1896 101),Z2866⟩,⟨⟨(R u7 Z343 7),Z4000,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1143 7),(R u42 Z2128 42),Z3321⟩,⟨⟨(R Z567 u28 28),Z4096,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1359,Z2394,Z3550⟩,⟨Z775,Z1597,Z2657,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z980,(R u101 Z1936 101),(R u57 Z2921 57)⟩,⟨⟨Z410,(R Z4024 u90 90),Z410,Z410⟩,Z1184,Z2196,Z3353⟩,⟨⟨Z628,Z4130,Z628,Z628⟩,(R u124 (R u92 Z1439 92) 124),Z2434,Z3596⟩,⟨Z798,(R Z1656 u128 128),(R (R Z2748 u113 113) u125 125),Z3791⟩⟩,⟨⟨⟨Z186,Z3955,Z186,Z186⟩,Z1051,Z2011,(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u42 Z459 42),Z4046,(R u42 Z459 42),(R u42 Z459 42)⟩,Z1209,Z2241,Z3427⟩,⟨Z702,Z1540,(R (R Z2487 u108 108) u128 128),Z3654⟩,⟨(R u65 Z840 65),(R (R Z1763 u106 106) u114 114),Z2783,Z3853⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3896,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R Z914 u90 90) u114 114),Z1844,Z2841⟩,⟨⟨(R u71 Z321 71),Z3984,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1121,Z2057,(R Z3233 u64 64)⟩,⟨⟨Z529,Z4075,Z529,Z529⟩,(R u57 Z1248 57),(R u62 (R u42 Z2348 42) 62),Z3510⟩,⟨(R u71 Z748 71),Z1580,Z2620,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3916,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,(R u37 Z1906 37),Z2882⟩,⟨⟨(R u71 Z365 71),Z4009,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1149 7),(R (R u42 Z2138 42) u58 58),Z3325⟩,⟨⟨(R Z572 u28 28),Z4106,(R Z572 u28 28),(R Z572 u28 28)⟩,(R Z1365 u28 28),Z2408,Z3568⟩,⟨Z779,Z1606,Z2666,Z3763⟩⟩,⟨⟨⟨Z155,Z3941,Z155,Z155⟩,(R Z992 u28 28),(R u101 Z1940 101),(R u57 Z2925 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4030 u90 90),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1193,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3375⟩,⟨⟨(R Z647 u69 69),Z4143,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1469 u30 30),Z2450,Z3614⟩,⟨Z802,(R u37 (R u1 Z1678 1) 37),(R u62 (R u50 Z2758 50) 62),Z3823⟩⟩,⟨⟨⟨Z247,(R Z3962 u90 90),Z247,Z247⟩,Z1060,Z2028,(R u57 Z3116 57)⟩,⟨⟨Z477,Z4053,Z477,Z477⟩,Z1217,Z2299,Z3434⟩,⟨(R u7 Z710 7),Z1555,(R u57 Z2499 57),Z3661⟩,⟨Z866,Z1788,Z2806,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3901,(R u1 Z38 1),(R u1 Z38 1)⟩,Z921,(R (R Z1868 u108 108) u116 116),Z2853⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3988,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1126,(R u57 (R u42 Z2074 42) 57),Z3237⟩,⟨⟨Z541,Z4082,Z541,Z541⟩,(R u57 Z1254 57),(R (R Z2376 u106 106) u126 126),Z3519⟩,⟨Z761,Z1586,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,(R u65 Z71 65),(R u65 Z71 65)⟩,Z966,(R u37 Z1910 37),Z2895⟩,⟨⟨(R u71 Z369 71),Z4016,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),(R (R u42 Z2143 42) u58 58),Z3333⟩,⟨⟨(R u92 Z584 92),Z4113,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1375 92),Z2414,Z3574⟩,⟨Z787,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u37 Z2710 37),Z3778⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,(R Z996 u28 28),(R u37 (R u7 Z1962 7) 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z446,Z4036,Z446,Z446⟩,Z1197,(R u42 Z2225 42),Z3385⟩,⟨⟨(R Z678 u30 30),Z4152,(R Z678 u30 30),(R Z678 u30 30)⟩,(R (R Z1495 u89 89) u125 125),(R Z2460 u64 64),Z3618⟩,⟨Z811,(R u42 Z1723 42),(R u50 Z2765 50),Z3828⟩⟩,⟨⟨⟨Z285,Z3967,Z285,Z285⟩,Z1076,Z2033,(R u62 Z3166 62)⟩,⟨⟨Z493,Z4058,Z493,Z493⟩,Z1222,(R (R Z2325 u105 105) u125 125),Z3445⟩,⟨(R u7 Z719 7),Z1559,(R u50 Z2557 50),Z3670⟩,⟨Z875,Z1814,Z2813,Z3876⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2264376 ok2264376)
