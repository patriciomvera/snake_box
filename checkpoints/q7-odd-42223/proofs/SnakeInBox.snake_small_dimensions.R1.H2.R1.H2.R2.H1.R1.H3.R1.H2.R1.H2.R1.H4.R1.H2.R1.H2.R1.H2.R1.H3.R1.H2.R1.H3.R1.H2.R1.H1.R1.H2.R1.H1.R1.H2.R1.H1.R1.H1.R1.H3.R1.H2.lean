import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080283700) (lf 155653) (lf 155653)) (lf 56628003282983) (lf 7315529805) (lf 17248886961)) (node (node (lf 139271) (lf 15436734566) (lf 139271) (lf 139271)) (lf 1450159) (lf 9076798002144061571222) (lf 8188035132)) (node (lf 118208171548823) (lf 12282290327) (lf 53332622934048) (lf 3277117)) (node (lf 53328528744465) (lf 55531042054213) (lf 9076843046387410583718) (lf 688135))) (node (node (node (lf 2483200005) (lf 126456051843126) (lf 2483200005) (lf 2483200005)) (lf 8486322024707362447494) (lf 778319) (lf 679987)) (node (node (lf 1695903) (lf 139653278580836) (lf 1695903) (lf 1695903)) (lf 12953460911) (lf 14832853203) (lf 3162371)) (node (lf 119307817394327) (lf 864792845495894168) (lf 6913040483) (lf 3260747)) (node (lf 123705863938193) (lf 98530627489893313900199942) (lf 128108608659625) (lf 105563317338136))) (node (node (node (lf 1368199) (lf 1695811) (lf 1368199) (lf 1368199)) (lf 128105521160359) (lf 123709085524113) (lf 974935)) (node (lf 14027071633) (lf 3691405331) (lf 123709890863261) (lf 3211535)) (node (lf 14698127515) (lf 1499311) (lf 59930430971973) (lf 3244397)) (node (lf 1351717) (lf 114912455614661) (lf 1941613) (lf 1278019))) (node (node (node (lf 110511187370117) (lf 13893173320) (lf 110511187370117) (lf 110511187370117)) (lf 15906201741) (lf 46734814781461) (lf 1040507)) (node (lf 46732801155093) (lf 29140413874196) (lf 105785658228184424664121374) (lf 3277089)) (node (lf 6375596055) (lf 17248559289) (lf 1892455) (lf 11275395112)) (node (lf 12148088997) (lf 745551) (lf 13503516619794991923246) (lf 109962437656616)))) (node (node (node (node (lf 1335429) (lf 126455917625396) (lf 1335429) (lf 1335429)) (lf 88859811084653856798556166) (lf 14027432133) (lf 1153052362329948336)) (node (node (lf 253959) (lf 15033172052) (lf 253959) (lf 253959)) (lf 16040452267) (lf 123709622509769) (lf 572024230805094494)) (node (lf 6715326495144419672198) (lf 101717107974313) (lf 123709890961617) (lf 3178821)) (node (lf 10625756950164884619280) (lf 55531042021381) (lf 7047274597) (lf 15033171975))) (node (node (node (lf 11074084997) (lf 109964048269376) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 1827023) (lf 2023635)) (node (lf 2214731785) (lf 12953460881) (lf 14967070875) (lf 3227907)) (node (lf 119309428072601) (lf 137450900242586) (lf 6913024035) (lf 3211601)) (node (lf 123708011454617) (lf 7896134315035445444742) (lf 15638241481) (lf 10201194520))) (node (node (node (lf 40133852209157) (lf 1597524) (lf 40133852209157) (lf 40133852209157)) (lf 8560118005452542083208) (lf 1728595) (lf 8523800631)) (node (lf 1543675923) (lf 12148170899) (lf 123160135041180) (lf 3326223)) (node (lf 121506572230797) (lf 2089119) (lf 486445941139456068) (lf 3260783)) (node (lf 29139809902597) (lf 114912455614601) (lf 15906726117) (lf 1695900))) (node (node (node (lf 110512261177481) (lf 125357748158536) (lf 110512261177481) (lf 110512261177481)) (lf 129754184630436) (lf 46734747664404) (lf 8523833435)) (node (lf 1237015) (lf 101167217918116) (lf 123710025195679) (lf 3227941)) (node (lf 1319071) (lf 1597507) (lf 4353927054535982596166) (lf 12214919222)) (node (lf 125906229469349) (lf 1695949) (lf 17114718439) (lf 117659019165736)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 127004935774371) (lf 15906480325) (lf 974947)) (node (node (lf 647215) (lf 123159664394326) (lf 647215) (lf 647215)) (lf 1450033) (lf 123159866687688) (lf 69826908110942)) (node (lf 13745439023113) (lf 101717107875993) (lf 141302345441441) (lf 3211591)) (node (lf 123705863954589) (lf 125907571875973) (lf 7047274537) (lf 15435874311))) (node (node (node (lf 882795696314450053) (lf 117660629778496) (lf 882795696314450053) (lf 882795696314450053)) (lf 26940786647049) (lf 53331750395921) (lf 2056371)) (node (lf 5436088337) (lf 12953460905) (lf 6510321755) (lf 3293443)) (node (lf 972878685320454294) (lf 1581231) (lf 15369789603) (lf 3277149)) (node (lf 2617548835) (lf 44535120453701) (lf 1049465172316979368) (lf 123155503644696))) (node (node (node (lf 40134926016521) (lf 15033983072) (lf 40134926016521) (lf 40134926016521)) (lf 1433771) (lf 6107619411) (lf 17114783975)) (node (lf 10403111059) (lf 1466531) (lf 53332690034719) (lf 3277077)) (node (lf 120957017759898) (lf 1581121) (lf 486445941139210276) (lf 3252619)) (node (lf 10773132748219717271556) (lf 8560262142083443769540) (lf 1941733) (lf 15302099044))) (node (node (node (lf 7379454313395251101828) (lf 1695828) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129754184581260) (lf 531476438915366982) (lf 2056427)) (node (lf 47832446984211) (lf 30239992635415) (lf 140202699612375) (lf 3309867)) (node (lf 14966579355) (lf 811075) (lf 4353927053985891008550) (lf 1597447)) (node (lf 15369281669) (lf 1794255) (lf 131407411994799) (lf 139649252048936)))) (node (node (node (node (lf 1089541) (lf 12214501430) (lf 1089541) (lf 1089541)) (lf 127005875298467) (lf 8707854109071898083468) (lf 1007699)) (node (node (lf 1433745) (lf 125359358771296) (lf 1433745) (lf 1433745)) (lf 1369129474381430800) (lf 1794139) (lf 17249067201)) (node (lf 13745371906056) (lf 106115288604825) (lf 9445746397716005126304) (lf 3342663)) (node (lf 88521223381137) (lf 1026930679425286276) (lf 57731139051561) (lf 10470227992))) (node (node (node (lf 319495) (lf 139650862661696) (lf 319495) (lf 319495)) (lf 468400752277372936) (lf 15101206733) (lf 1126035161941164210)) (node (lf 14026940557) (lf 3691421747) (lf 6510321741) (lf 3211529)) (node (lf 1269787) (lf 12953510047) (lf 8634112179769926238370) (lf 3318163)) (node (lf 11208532131) (lf 360328107062231048) (lf 7449960547) (lf 11275567144))) (node (node (node (lf 79791760605864921497911300) (lf 15436636262) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11879669925) (lf 14698569875) (lf 16577781943)) (node (lf 46730922074131) (lf 29140480991253) (lf 69825364451415) (lf 3277079)) (node (lf 2214846487) (lf 4362469408) (lf 8707908163813707907236) (lf 10201653272)) (node (lf 125905424130211) (lf 8560262142083443769480) (lf 69826438324327) (lf 100066832859176))) (node (node (node (lf 13758505101) (lf 15034081376) (lf 13758505101) (lf 13758505101)) (lf 7449485359) (lf 119311441748167) (lf 8255152189)) (node (lf 84023517546408279781031942) (lf 531454995955236886) (lf 53332690051153) (lf 3260721)) (node (lf 35736342749209) (lf 1859779) (lf 135805726941351) (lf 647175)) (node (lf 25841275035683) (lf 1053962173398220994) (lf 16040960177) (lf 13087703092))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 117659824472116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 6241755205) (lf 1153052362330144976)) (node (node (lf 253969) (lf 17046683727) (lf 253969) (lf 253969)) (lf 16040468655) (lf 9076770979996205891734) (lf 67077457805372)) (node (lf 118209782161559) (lf 16577388711) (lf 53332622835744) (lf 3309885)) (node (lf 53330676293657) (lf 46734143692805) (lf 9076870068535266164902) (lf 1106004))) (node (node (node (lf 4630683653) (lf 139650191573046) (lf 4630683653) (lf 4630683653)) (lf 8486322024707295297670) (lf 909391) (lf 549504032302579762)) (node (node (lf 1695919) (lf 139653412798566) (lf 1695919) (lf 1695919)) (lf 12953460905) (lf 16846135515) (lf 3187075)) (node (lf 119307280507017) (lf 864792845361676440) (lf 7181475939) (lf 3293515)) (node (lf 123708011454621) (lf 98531217785703672605851654) (lf 15638257865) (lf 10201096216))) (node (node (node (lf 1630343) (lf 1597519) (lf 1630343) (lf 1630343)) (lf 6789194545579406164104) (lf 14027399313) (lf 974903)) (node (lf 14027202705) (lf 12282405043) (lf 123160135155916) (lf 3244303)) (node (lf 10671579283) (lf 1499295) (lf 59930430971941) (lf 3260781)) (node (lf 29139809902627) (lf 119310502125765) (lf 7315742821) (lf 1597596))) (node (node (node (lf 110512261111941) (lf 13422461000) (lf 110512261111941) (lf 110512261111941)) (lf 11879620749) (lf 51132995510293) (lf 1007723)) (node (lf 46732801122309) (lf 32988905898004) (lf 105785658223678075989245982) (lf 3293473)) (node (lf 423355959239458838) (lf 17248559281) (lf 61029942616103) (lf 12080021511)) (node (lf 11342749829) (lf 876623) (lf 13503584176538449985582) (lf 11274936360)))) (node (node (node (node (lf 1597573) (lf 139650057355316) (lf 1597573) (lf 1597573)) (lf 88859811120685952352403462) (lf 14832771277) (lf 1153052362061512880)) (node (node (lf 385031) (lf 15301640276) (lf 385031) (lf 385031)) (lf 1433767) (lf 123709622509721) (lf 69827176611950)) (node (lf 7896026205551422750854) (lf 101717107974297) (lf 141302345474265) (lf 3195205)) (node (lf 10625756967207516225552) (lf 97926681079912863791333380) (lf 57731273498697) (lf 15033491552))) (node (node (node (lf 13221568645) (lf 12885549120) (lf 13221568645) (lf 13221568645)) (lf 57727112241189) (lf 1958095) (lf 2023603)) (node (lf 3288473609) (lf 1581233) (lf 9224371956933029675162) (lf 3252619)) (node (lf 119309428007049) (lf 4362575925) (lf 106993846205060452603936802) (lf 3244369)) (node (lf 123708011454609) (lf 8486430125394151096454) (lf 15638241449) (lf 13892780056))) (node (node (node (lf 40134925950981) (lf 14362001475) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123400) (lf 5839167571) (lf 7986798679)) (node (lf 3422724115) (lf 1499315) (lf 1826911) (lf 3178773)) (node (lf 121506840682637) (lf 17114259631) (lf 486445941139456036) (lf 3285391)) (node (lf 55528894308389) (lf 128107668906183) (lf 1941739) (lf 1278036))) (node (node (node (lf 110512261243017) (lf 126457259802696) (lf 110512261243017) (lf 110512261243017)) (lf 1062946280492531852) (lf 50583239688212) (lf 17114816747)) (node (lf 30238247673875) (lf 12148162724) (lf 140202833862871) (lf 3309861)) (node (lf 14966595743) (lf 565315) (lf 4353927054535982596134) (lf 12885426183)) (node (lf 125905424130181) (lf 1679555) (lf 16040911023) (lf 123156577386536)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 100617059377319) (lf 13758931085) (lf 974931)) (node (node (lf 9961593105864873607174) (lf 125358687682646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35737416622121) (lf 123159866687640) (lf 17114718431)) (node (lf 18143619768329) (lf 106115288703145) (lf 9445746397716005191888) (lf 3227975)) (node (lf 106113677910169) (lf 125907840311429) (lf 57731273269289) (lf 15436144742))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 468400752277372964) (lf 53331750363153) (lf 1859795)) (node (lf 5436219409) (lf 11879653521) (lf 6241869909) (lf 3326211)) (node (lf 972878684850667656) (lf 1581215) (lf 15772475619) (lf 3211615)) (node (lf 2885984291) (lf 40136939708425) (lf 1925227) (lf 125354526933016))) (node (node (node (lf 40134926082057) (lf 15301640259) (lf 40134926082057) (lf 40134926082057)) (lf 1400995) (lf 5839151123) (lf 17114783959)) (node (lf 14161240211) (lf 1466515) (lf 69825498701911) (lf 3326229)) (node (lf 990879889489084556) (lf 35738221944865) (lf 130307497435301) (lf 3187075)) (node (lf 10773348921001831055364) (lf 7969930299079227113608) (lf 1941709) (lf 15436316774))) (node (node (node (lf 86321394720901) (lf 14362001487) (lf 86321394720901) (lf 86321394720901)) (lf 1433647) (lf 531476438915366934) (lf 2056411)) (node (lf 47832447049751) (lf 30239925518358) (lf 8265145767599913156766) (lf 3178801)) (node (lf 1302679) (lf 1614019) (lf 131407143526599) (lf 1105987)) (node (lf 125906229436549) (lf 1925327) (lf 9372022478413690945710) (lf 100067638165556)))) (node (node (node (node (lf 1409359877) (lf 117659958689846) (lf 1409359877) (lf 1409359877)) (lf 127005875364007) (lf 1695823) (lf 1007667)) (node (node (lf 1695889) (lf 126458870415456) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 6376104027) (lf 141304358772929)) (node (lf 17593863946248) (lf 864792845495992488) (lf 9445746397715736690848) (lf 3162443)) (node (lf 106113677893785) (lf 1026932878448541828) (lf 7047028777) (lf 92369177608216))) (node (node (node (lf 581639) (lf 13422362691) (lf 581639) (lf 581639)) (lf 468400752277356552) (lf 123709085556881) (lf 2023543)) (node (lf 10805715081) (lf 3557187619) (lf 6241820749) (lf 3227913)) (node (lf 87421711769747) (lf 17114341559) (lf 1876069) (lf 3342687)) (node (lf 11476983971) (lf 468414498119122952) (lf 16040960235) (lf 12080873524))) (node (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 11879669901) (lf 981902380672499858) (lf 16577650871)) (node (lf 46732801122323) (lf 33538661720085) (lf 69825364451359) (lf 3326231)) (node (lf 6375612447) (lf 35738154827808) (lf 1044961022799544484) (lf 1277959)) (node (lf 12148056227) (lf 8560262142083443753096) (lf 69826438324271) (lf 105564391079976))) (node (node (node (lf 10537246853) (lf 15301640271) (lf 10537246853) (lf 10537246853)) (lf 7449468967) (lf 122610110881991) (lf 7315628093)) (node (lf 100615582834835) (lf 64874877337622) (lf 53332690051105) (lf 3309873)) (node (lf 53328528793625) (lf 1613893) (lf 9076870068535266394310) (lf 1695751)) (node (lf 30239321546787) (lf 1679437) (lf 17248919785) (lf 109963242962996))))) (node (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 56628540137507) (lf 7315497029) (lf 1153052362330144944)) (node (node (lf 385041) (lf 17047347326) (lf 385041) (lf 385041)) (lf 11745452199) (lf 9076798002144061472918) (lf 7248511036)) (node (lf 118208171532435) (lf 9076626847213796245654) (lf 53332488618016) (lf 3326269)) (node (lf 53330676293649) (lf 55530236715013) (lf 9076870067985174806694) (lf 14362001415))) (node (node (node (lf 4630814725) (lf 12885450816) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1712335) (lf 2056439)) (node (lf 927837191354318982) (lf 11879653521) (lf 14832853147) (lf 3195139)) (node (lf 119309428007063) (lf 1400987) (lf 6778806307) (lf 3342667)) (node (lf 106113677861009) (lf 98531217821735768159698950) (lf 15638257833) (lf 13087473688))) (node (node (node (lf 1122313) (lf 1695939) (lf 1122313) (lf 1122313)) (lf 8560118009301034123428) (lf 15101206673) (lf 8523800679)) (node (lf 7674638256168252833928) (lf 1482931) (lf 123160135155868) (lf 3260687)) (node (lf 14698111123) (lf 2089143) (lf 57731139018789) (lf 3211631)) (node (lf 55528088969251) (lf 110514274869385) (lf 7315693645) (lf 13423050824))) (node (node (node (lf 92919001391241) (lf 117661166649416) (lf 92919001391241) (lf 92919001391241)) (lf 15906152589) (lf 50583239802948) (lf 1007707)) (node (lf 10182836929063844724740) (lf 101167217918116) (lf 123710025195735) (lf 3326241)) (node (lf 10805829787) (lf 141300197695665) (lf 61029808365607) (lf 12080701492)) (node (lf 15369314469) (lf 876635) (lf 16040943847) (lf 13892911144)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 96218610196643) (lf 15906513101) (lf 1153051262549885104)) (node (node (lf 385055) (lf 15435874388) (lf 385055) (lf 385055)) (lf 16040452263) (lf 119311441666201) (lf 69827176611934)) (node (lf 1253401) (lf 106115288719529) (lf 141302345474257) (lf 3227973)) (node (lf 88521357631641) (lf 125907840344261) (lf 57731273498665) (lf 15301640199))) (node (node (node (lf 13221601413) (lf 13893107776) (lf 13221601413) (lf 13221601413)) (lf 26940786663433) (lf 1712209) (lf 2056419)) (node (lf 5435957257) (lf 1450129) (lf 1810525) (lf 3260675)) (node (lf 828750302635278472) (lf 173727132655668) (lf 15504023779) (lf 3293521)) (node (lf 7084274890716363292816) (lf 8486466157489704943750) (lf 128108474212521) (lf 10201235480))) (node (node (node (lf 22541666230281) (lf 14362894422) (lf 22541666230281) (lf 22541666230281)) (lf 8560118009301034107016) (lf 6107603027) (lf 7986798647)) (node (lf 3422740499) (lf 12282388643) (lf 53332690034775) (lf 3195157)) (node (lf 87971467575436) (lf 17114259615) (lf 468429893160960036) (lf 3309935)) (node (lf 55528088969221) (lf 128106595147913) (lf 15906726117) (lf 14362574934))) (node (node (node (lf 6198790635083801870468) (lf 139651399532616) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 129754184630412) (lf 1761367) (lf 17114816731)) (node (lf 30238650343447) (lf 12349513892) (lf 123710025162911) (lf 3227943)) (node (lf 10671579287) (lf 581699) (lf 4353900032388126785574) (lf 12886007872)) (node (lf 12148056197) (lf 1794253) (lf 17114718383) (lf 125355600674856)))) (node (node (node (node (lf 1597603) (lf 12214460470) (lf 1597603) (lf 1597603)) (lf 127005875314855) (lf 15906611405) (lf 974899)) (node (node (lf 1187975) (lf 126458199326806) (lf 1187975) (lf 1187975)) (lf 35737416572945) (lf 119311374549144) (lf 9445881521099734106334)) (node (lf 18143619751945) (lf 106115288703129) (lf 8302034753247350751392) (lf 3260743)) (node (lf 123705863954585) (lf 1026932878649893058) (lf 7047258185) (lf 17046683655))) (node (node (node (lf 73735) (lf 125357211287616) (lf 73735) (lf 73735)) (lf 3837138962656239321096) (lf 12396576851988690042896) (lf 1859763)) (node (lf 9731940489) (lf 12953460881) (lf 53332555767885) (lf 3350935)) (node (lf 7969822190145161576584) (lf 2089153) (lf 15504007331) (lf 3244383)) (node (lf 3422904355) (lf 44535120437257) (lf 7449976939) (lf 126454038577176))) (node (node (node (lf 79790579942186610048679940) (lf 15302418532) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15771984035) (lf 14698602707) (lf 17114783927)) (node (lf 945853788618670227) (lf 1482805) (lf 53332690001951) (lf 3211543)) (node (lf 120956816408716) (lf 4362567728) (lf 1062977070778040516) (lf 3219847)) (node (lf 11342749859) (lf 8560226109437932765320) (lf 15906676941) (lf 17046929534))) (node (node (node (lf 9731940485) (lf 14362992726) (lf 9731940485) (lf 9731940485)) (lf 3288719403) (lf 531472590289027094) (lf 8255283293)) (node (lf 84022336846697872777953286) (lf 64874877435942) (lf 9371954918371161129118) (lf 3211569)) (node (lf 1826975) (lf 1630403) (lf 131407143526567) (lf 1597575)) (node (lf 8412526037914533249156) (lf 1794243) (lf 16040960233) (lf 105565196386356)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 6715398561535624495238) (lf 663631) (lf 811091)) (node (node (lf 1302663) (lf 139653010145376) (lf 1302663) (lf 1302663)) (lf 1450159) (lf 6241869907) (lf 17248821441)) (node (lf 17593863929864) (lf 864792845495992472) (lf 9445746396616225063072) (lf 3195211)) (node (lf 123705863938201) (lf 1630279) (lf 15638257893) (lf 98966247473176))) (node (node (node (lf 1122439) (lf 13423370312) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 14027432081) (lf 1040503)) (node (lf 11879456905) (lf 3557187603) (lf 12839366271999406669900) (lf 3326217)) (node (lf 10671595675) (lf 17114341551) (lf 59930162520133) (lf 3195235)) (node (lf 15235080355) (lf 468418346611163144) (lf 15906726059) (lf 12215091254))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 11476967565) (lf 51132995625029) (lf 1144050110474928310)) (node (lf 29138736029701) (lf 32988906012708) (lf 69825364418591) (lf 3178785)) (node (lf 2080595991) (lf 12953526449) (lf 1062975421309026468) (lf 1278087)) (node (lf 15369281699) (lf 647245) (lf 69826438291503) (lf 11274838056))) (node (node (node (lf 13758603405) (lf 15302516836) (lf 13758603405) (lf 13758603405)) (lf 495422350444281894) (lf 9076798002144061571270) (lf 8188166236)) (node (lf 118207768879251) (lf 12416639127) (lf 53332689952801) (lf 3195197)) (node (lf 53330676293663) (lf 46734412161093) (lf 9076870068535266394278) (lf 1105999)) (node (lf 56627600613411) (lf 5436448837) (lf 17248919761) (lf 12080242740))))) (node (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 56628540203047) (lf 7315628109) (lf 1071986469257216176)) (node (node (lf 647185) (lf 14362001492) (lf 647185) (lf 647185)) (lf 1433771) (lf 9076798001593970114710) (lf 2089087)) (node (lf 118209782145171) (lf 106115288719541) (lf 123710025212113) (lf 3350935)) (node (lf 10625612834976808763408) (lf 55531042086981) (lf 1908841) (lf 14362402902))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 26940786663461) (lf 1695943) (lf 2023651)) (node (lf 1187857) (lf 1450153) (lf 14967070931) (lf 3219847)) (node (lf 101715631349897) (lf 2056363) (lf 7181492323) (lf 3178833)) (node (lf 123705863905425) (lf 127008023060679) (lf 128108608430249) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 688195) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 8265082710607389065360) (lf 8523800663)) (node (lf 1204243) (lf 12148170915) (lf 121510666272924) (lf 3293455)) (node (lf 981871590655615122) (lf 2089135) (lf 59930162274341) (lf 3244399)) (node (lf 55528894275619) (lf 119311039013063) (lf 1639370194860933196) (lf 1278031))) (node (node (node (lf 110511187435657) (lf 123158724870216) (lf 110511187435657) (lf 110511187435657)) (lf 96768433094796) (lf 50583239802900) (lf 8523833451)) (node (lf 10182981044251920580612) (lf 12349513906) (lf 140202833862875) (lf 3178789)) (node (lf 10805829783) (lf 1153027619828400288) (lf 61029808136231) (lf 12214255623)) (node (lf 99517145063557) (lf 12175328519692063703106) (lf 17114718443) (lf 11274977320)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 100616656707747) (lf 14832738501) (lf 1007735)) (node (node (lf 647199) (lf 17046683732) (lf 647199) (lf 647199)) (lf 1958063) (lf 123709622395033) (lf 69827176546398)) (node (lf 18143619768341) (lf 106115288719513) (lf 141302345474209) (lf 3342661)) (node (lf 106113677910173) (lf 112713432342661) (lf 7047274569) (lf 15301927012))) (node (node (node (lf 13221798021) (lf 12885590080) (lf 13221798021) (lf 13221798021)) (lf 57727649128487) (lf 53331750395977) (lf 2056403)) (node (lf 3288604689) (lf 106114751733905) (lf 53332555817045) (lf 3285391)) (node (lf 972865490711134344) (lf 1581239) (lf 15772459235) (lf 3342673)) (node (lf 8265006124671624741008) (lf 1646665) (lf 15638012073) (lf 117657945423896))) (node (node (node (lf 40133852274697) (lf 15033172035) (lf 40133852274697) (lf 40133852274697)) (lf 163834346430498) (lf 5704933395) (lf 7986667575)) (node (lf 3025491222364862709779) (lf 12282388627) (lf 69825498701915) (lf 3227925)) (node (lf 990879889489084556) (lf 1144019870683611294) (lf 486444291670442020) (lf 3342703)) (node (lf 55528894275589) (lf 128107668971721) (lf 15906676941) (lf 15033663584))) (node (node (node (lf 7379382255801213173892) (lf 688207) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 129753781928076) (lf 52232641372183) (lf 2089211)) (node (lf 47832447000599) (lf 1499191) (lf 140202833862815) (lf 3309863)) (node (lf 1302683) (lf 680003) (lf 4353927054535982366758) (lf 548871)) (node (lf 15369412773) (lf 1925325) (lf 140203773485287) (lf 126455112319016)))) (node (node (node (node (lf 873787397950718084) (lf 13893025846) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338427555) (lf 14832738445) (lf 1007715)) (node (node (lf 1302673) (lf 139652339056726) (lf 1302673) (lf 1302673)) (lf 1369121227842846736) (lf 123159866572952) (lf 17249067233)) (node (lf 17593863946260) (lf 101716973658265) (lf 9445746397716005191840) (lf 3293511)) (node (lf 123708011454623) (lf 918844288368394372) (lf 7047258153) (lf 17046757502))) (node (node (node (lf 188423) (lf 126456722931776) (lf 188423) (lf 188423)) (lf 468396903785332744) (lf 14027432137) (lf 1728691)) (node (lf 10805715085) (lf 1466419) (lf 6510321749) (lf 3178761)) (node (lf 972878685320454280) (lf 12953510063) (lf 15772442787) (lf 3277151)) (node (lf 3615787041520735256611) (lf 468418346611163204) (lf 7315742819) (lf 139648178307096))) (node (node (node (lf 79791760533807327459983364) (lf 15435874371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925291) (lf 14430134419) (lf 16577781975)) (node (lf 29138736029715) (lf 33538661834773) (lf 69825498701855) (lf 3227927)) (node (lf 120957017759884) (lf 4362567712) (lf 1062977070778040484) (lf 10200743943)) (node (lf 99517145063587) (lf 8560262138234951729288) (lf 1957999) (lf 98967321215016))) (node (node (node (lf 10537279629) (lf 15033172047) (lf 10537279629) (lf 10537279629)) (lf 3288719399) (lf 531476438915268630) (lf 8255283261)) (node (lf 84023517438318590189256710) (lf 64874877435926) (lf 1843297) (lf 3244337)) (node (lf 1318945) (lf 1728707) (lf 135805726941383) (lf 13422878792)) (node (lf 1368103) (lf 1925339) (lf 17248936173) (lf 12080144436)))) (node (node (node (node (lf 4630585349) (lf 125356540198966) (lf 4630585349) (lf 4630585349)) (lf 8486285992611741450374) (lf 647239) (lf 811059)) (node (node (lf 1433735) (lf 126459138850916) (lf 1433735) (lf 1433735)) (lf 11879702697) (lf 14967087323) (lf 141304291655872)) (node (lf 101715631349911) (lf 833265998702641304) (lf 1859683) (lf 3244363)) (node (lf 106113677893777) (lf 56630687899719) (lf 128108608659657) (lf 100065759117336))) (node (node (node (lf 1237127) (lf 647235) (lf 1237127) (lf 1237127)) (lf 101716705222823) (lf 15101206729) (lf 974951)) (node (lf 11879587985) (lf 3691405347) (lf 123709890977949) (lf 3162383)) (node (lf 10537361555) (lf 17114341535) (lf 59930162520101) (lf 3178861)) (node (lf 8338730055520019054755) (lf 468418346611146760) (lf 9224444023324234498218) (lf 12886179904))) (node (node (node (lf 92919001325701) (lf 13422420040) (lf 92919001325701) (lf 92919001325701)) (lf 15906201765) (lf 51132995624981) (lf 2056315)) (node (lf 46730922074117) (lf 32988906012692) (lf 105784551419033653416149022) (lf 3244321)) (node (lf 6375596059) (lf 12953526433) (lf 1062977070777794724) (lf 11274616839)) (node (lf 125906229436579) (lf 745549) (lf 13503584176538450182222) (lf 13087604776))) (node (node (node (lf 918820095555379332) (lf 15435874383) (lf 918820095555379332) (lf 918820095555379332)) (lf 11879702695) (lf 8191327264458147414166) (lf 8188166204)) (node (lf 100615985504407) (lf 16577405111) (lf 53332622934096) (lf 3244349)) (node (lf 35736342700049) (lf 55530505183301) (lf 8781695141208057757862) (lf 1695879)) (node (lf 30239724216359) (lf 6241787981) (lf 17248886993) (lf 13893009460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1354239862105ed 0x187c17a48a581e6 0x22a6101856b114f 0x1b5c00181fb01e9) (w 0x1b0c35386ab0d4a 0x85412546a78d82 0x64405248ab8b4a 0xc9413648ad8342)) (q (w 0x7840f785b0915f 0x1bca459c2711163 0x24c14b86bf0ea6 0x29245bc0af116b) (w 0x1ad435948b98692 0xacc30548bb8006 0xa441aa48bd888a 0x1aa43a8871e917f))) (q (q (w 0xbda460c00307ce 0xae416f48c381d2 0x231e22a8486918b 0x1aae00186ab0d51) (w 0x24c35287550d81 0x116431c48c98006 0x233603b82709197 0xd5a467c4450a31)) (q (w 0x72c16e48d18306 0x23562e8855691a7 0x155a454c64d1151 0xbd246bc5d103de) (w 0x6ac05248d98406 0x6ec11148db832e 0x237e03b80c491bb 0x1ad604986b50d91)))) (q (q (q (w 0xc940a646c98e32 0x15ac30f82f891c3 0x7bc17548e38c9a 0x239e2c8886a91cb) (w 0xba2474c1a70149 0xb1417248eb83d2 0x23be25f83f891db 0x2e430648f18982)) (q (w 0x23ce2e882ad04e2 0x140247ac2030ad5 0x16842be48f789a6 0xb2417348f98a5a) (w 0x23f607480d491f7 0xf9c36087550e39 0x7a412448ff8126 0x1f6a480c5ad062e))) (q (q (w 0x292481c315062e 0xf62482c78310e2 0x212400b4907887e 0xc5c18c87f49093) (w 0x242e15382469213 0x24360f285ad048d 0x1832487c6530901 0xaac488c43f0d3a)) (q (w 0x112c23449138ba2 0x245e0d4812e922b 0xb9248cc2c705c9 0x5a4052491b83ae) (w 0x29248fc281123b 0xae417049218666 0xdcc1ba83d69247 0x16242a64925802e))))) (q (q (q (q (w 0x83412349278a42 0x24a64938834841b 0x24ae1d386570905 0xfe238ac74b0e29) (w 0x854124492d8956 0x24c6153824c925f 0x76c172493383c2 0x24de0ed82ea926b)) (q (w 0x92249cc52d0aa9 0xa1c052493b83b2 0xb4c1688016927b 0xa9c0f2824c927f) (w 0x250e12982689283 0x251619e833f0149 0x251e21f848f0a39 0x24f24a4c29b0149))) (q (q (w 0x1a324a5c32902d2 0xcc4490494d89a6 0x253e0ce812e9243 0x11aa4a8c2530651) (w 0x10fc28a4953896e 0x22e61a388b892ab 0xf9a4abc5af0495 0x14c42ab49598e3a)) (q (w 0x25760f082ea92b7 0x157a4afc3a7090d 0x258e0f289618ba2 0xd044b2c3430149) (w 0x25a630d868092cf 0x253a4b5c4490901 0x674419494f891e 0xa7c305496d8336)))) (q (q (q (w 0x186c346429f8bda 0x183c347496f8c2a 0x2d4037468f8d22 0x9141238311004e) (w 0xb7c310846880df 0xeda4b8c0e10d23 0x11ca4b9c3bb015a 0x12a427a49758896)) (q (w 0x16e42a4417182e2 0x2a41ac44a98b6a 0x18cc2c049778156 0x19fa495c3a71256) (w 0x169c1d449798cc2 0x14842a5497b875a 0x40c1d3848292fb 0x188c22e854892ff))) (q (q (w 0x1a8c38d83e69303 0x1c6c3a987088d47 0x11941f380e30716 0x1864332866308ce) (w 0xa0c05247098cfa 0x110c0524283817e 0xad415080a49307 0x172429785548543)) (q (w 0x261e0bb8356930b 0x13944c4c45508f9 0x263608084809317 0x263e0f881dd002d) (w 0x39c35087530d95 0x2fc05240e78006 0xb8a0b5c16b1323 0x164c11b499381c2)))))) (q (q (q (q (q (w 0x80c11949958406 0x185c33f49978b1a 0xe417c49998a96 0x193446c499b806e) (w 0xe9c2cf858091b3 0x4c24cec52d0cae 0x654474499f8206 0x268630b854a91d3)) (q (w 0x4624d1c3910ab5 0x80c2b649a580a6 0x26a603e8270934f 0x1abe1f386af0e41) (w 0x16bc30647218e62 0x26ae07082e08e63 0x155a4d6c0e108d1 0x16b42ab49af8b42))) (q (q (w 0x18fc45149b18c5a 0x26d6029811c9367 0x11a24dbc38108d5 0x8ca4dcc54d0c3a) (w 0x40c24149bb83ee 0x26fe2908548937b 0xf9a4e0c44b08c9 0x190c41149c38e3e)) (q (w 0x271e0838304938b 0x155a4e4c39d0af5 0x16a42aa49cb8b3a 0x112c23349cd871a) (w 0x1b063608092939f 0xef24e8c5d70c11 0xe7c2b649d388de 0x3bc32782f693ab)))) (q (q (q (w 0x19c433983f893af 0x276e0fb823893b3 0xb844eec62108cd 0xdec2e0855c93bf) (w 0x26fa4f0c46b0cfa 0x72c49149bf8702 0x3b407588c893c7 0x279e30c846693cb)) (q (w 0x14cc1fc49e193c2 0x27a61d3898b0af6 0x23024f5c4b708cd 0xf5a4f6c5270a52) (w 0x18ac17249ef80d6 0x1140e0824293e3 0x4724f9c11d05c2 0x18cc2c249f581c2))) (q (q (w 0xc14145891c93ef 0x27e621983bc923b 0xbaa4fdc2b905f1 0x1c941f349fd858a) (w 0x27fe19588388e4b 0x13d2500c31305d9 0x280e241848508aa 0x53425084170985)) (q (w 0x17a42bd4a0582a2 0xb6c4d04a078ca2 0x12dc4f586850cfa 0x1aee3a886ba9343) (w 0xbd2504c0eb0231 0x1a840014a0b84ee 0x198c1f346a18ea6 0x6640ab4a0d8cca))))) (q (q (q (q (w 0x19843464a0f80ee 0xbd430d867c9423 0x114426684709427 0x285e4b482de942b) (w 0x286615980690495 0x286e00b813f02a1 0x6fa50ec1d503c6 0x94c1334a1f84a6)) (q (w 0x277416f4a2183aa 0x288e2968a0693bb 0x1a02512c0e90901 0xfb42624a278cc2) (w 0xabc1b344c58992 0x28a64b482dc8993 0x130a515c3f70985 0x11d2516c3eb07ea))) (q (q (w 0x18642324a2f8896 0x182a519c6811463 0x4b251ac42b084a 0x1940624a37807a) (w 0x28ee08080a49473 0xd2e1a5834d0149 0x1dda1a6c2b905b9 0x1f8251ec7610b36)) (q (w 0xdd41e848e791ce 0x163c3f74a3f86e6 0x1ee2473c8e70b36 0x1a52520c7df11e2) (w 0x10c2c14a438c5e 0x23644404a458082 0x292523c8170fca 0xf4219bc339066e)))) (q (q (q (w 0x1212524c40f0816 0x141c22085f11476 0x29241ec89e907f2 0x123c32b83a71316) (w 0x27a607484728be3 0x11f24d9c63d1365 0x130c51dc4a1093e 0x123432b83a71492)) (q (w 0x66c0d484c49497 0x10542dd83f8949b 0x4b2527c60b0c1a 0xc3c4cf4a5181f6) (w 0x225c4118a4d091a 0x18f432086430f6e 0x267e2d5855e861f 0x9a446ec25111b9))) (q (q (w 0xa9c41a81e5121a 0x294e3b688370b12 0x15622f8c5f11495 0x150428f883503ca) (w 0x112c232862306f6 0x170452985f11062 0x209c25686610cfa 0x190c2c3876d105a)) (q (w 0x22e22a0c06b101a 0xa9c2f486070886 0x15662c3876d105a 0x2940cc80771471) (w 0x1a541a383490bfa 0x17a42e583f9093e 0x1db44168827054e 0x156420a86510cde))))))) (q (q (q (q (q (q (w 0x174452945598f7e 0x156441b8589106a 0xae403585411072 0x17042af4541901a) (w 0xdec41a867d0ab3 0x11ac0e085450c32 0x1e84070892308ce 0x20342c384ad0a82)) (q (w 0x152c16d84668a83 0x1a1433e86170c32 0x20d22a2c5c1095a 0x12022a2c5450ba2) (w 0x194c00b85f181fa 0xca44188253091a 0xe44232893f0896 0x209c0f2855f06f6))) (q (q (w 0x15322fec66f0eda 0x188a525c61d08c2 0x268423286770a7a 0x17f24d0c2db1496) (w 0x130c22484a5093e 0x157c1bd840f08ca 0xb722fec4ad03ca 0x294e3428a330a8e)) (q (w 0x119c2a386190cf9 0x294c4d0892308d6 0x11aa4d0c6430572 0x17f41bd87a101c2) (w 0x268441a81e50abe 0x17f625685451066 0xae43df88c3129d 0x52449f832894a7)))) (q (q (q (w 0x95c1378a5580f6 0x1efc26084bf07f2 0x20b441389230382 0x1ac5294a578eda) (w 0x295c529c0e10f42 0x190c2a2866f0bfa 0x5c0b980d48bfb 0xca41288253069e)) (q (w 0x130c49f8449094a 0xdec207839108ca 0x20d40f2855f1362 0x209c52988331342) (w 0x15042fe85450eda 0x17f64068643095a 0x20d44d8c37b0abd 0x248c0e089a108d6))) (q (q (w 0x296633883f894a7 0x20cc52b84c1097e 0x12b43df85fd14a6 0x15042a2882d104e) (w 0x29622a0c5af101a 0x128c41a855d081e 0x295c0e081cb0c5a 0x151641688271246)) (q (w 0x23ba2fec1cb05c1 0x151420a87bf0b96 0x1c3a2a2c82d104e 0x1014359838b0e0e) (w 0x113c33e86b38006 0x72423584670c32 0x20cc4d089230386 0x1dac1d784ad0a8a))))) (q (q (q (q (w 0x1acc5194545904a 0x36c07182db0386 0x1d443a085c68d67 0x188c1c585b70e1a) (w 0x4ca386c461080a 0xbe411b80e9008a 0x80c4ce88368e1f 0x20c4246870f03ee)) (q (w 0x19dc38684650896 0xebc25686b31452 0xae432188250ed6 0x151407087a101c6) (w 0x1dc45c46b3906a 0xff42828177029a 0x130c2328839094a 0x19f41fd86190cc2))) (q (q (w 0x12b441986b30e12 0x20b44158825075e 0xbda359c7bf0eda 0x1c3615c87098c86) (w 0x1d06098870f81d2 0x1efc359848f033a 0x1ace2a280e10f42 0x20cc4b6848f0e81)) (q (w 0x1efc3d086b31342 0x1516256854501c2 0x1ace2e8898f0aad 0x18942ab82590b7d) (w 0x1acc008821d0afa 0x10fc2f28607053a 0x14b42e884c307f2 0x161c20785548d67)))) (q (q (q (w 0x164441b852d0ba2 0xc6c2a28597106a 0x15043ed880d05aa 0x23be29685568e83) (w 0x209c49f88c301a9 0x7c415c86430eda 0x128425288ef131e 0x20b441387410d66)) (q (w 0x164441b85870eda 0x15142cb88350ba2 0x1f6c40682d50636 0x6ac4a245418a82) (w 0x179c2e586088a8b 0x146c247831e8d67 0x1f242d781a306ce 0x10fc1558429146a))) (q (q (w 0x168c2f4860a8e83 0x1d744a787589187 0x18e2477c03f007a 0x15e42ba8a29927e) (w 0x91c1fa84a10946 0x1dc1328075098e 0x6ac03485f3018a 0x15d620a80950132)) (q (w 0x15e651f839b07b5 0x128c2b985771451 0x10c52783ad0942 0xe6a250c60b06ea) (w 0x12841ea439b86e6 0x10542bc84890736 0x128621f85af0c1a 0x15d425080051241)))))) (q (q (q (q (q (w 0x183430589130b96 0xaac16a87410b5e 0x2482250c69d087e 0x172c2ba84a1007a) (w 0x10fc2d7860d0c16 0xb5434e87410556 0x105c03b84c68943 0x28fc52744a3818a)) (q (w 0x28443cb89208ae7 0x132c24f84a30aeb 0x2934247830f0a36 0xaac21f869d021a) (w 0x15de0d583668947 0xd9a2bcc5d30c11 0x2482514c2ab0d3a 0x15dc51481a30eba))) (q (q (w 0xaac34e82d5063e 0x19c26585748aef 0x123c251830f0a36 0x12842bb810d149a) (w 0x1a7421f83350e82 0x1dc0a644a185aa 0x15de15c82f48947 0x1e1a3a0c44311bd)) (q (w 0x24843cb878b09a6 0xc3e19a830f0aea 0x237e32086431035 0x28a61f483f10985) (w 0x434514848d061d 0x131452682ab0e82 0xae446c430f8942 0x293e5148920947f)))) (q (q (q (w 0x293a529c4150985 0x293415584c50e82 0x295c01f812e94af 0xc3e2508a4d061e) (w 0x293a52bc4d31421 0x1284187803d00ce 0x293e09e814c861f 0x1d024e2c63d1389)) (q (w 0x248a52cc2ab033e 0x1d6412380e10382 0x16bc49080410ed2 0x17442d489b094b7) (w 0x7040e5878f08d6 0x1d643b080e11246 0xaac52d89210ed2 0x296e2e0867c9363))) (q (q (w 0x9c252ec1c113bd 0x297e33e81c10b82 0x13142568a591361 0xc3e250830f1452) (w 0x5342528a53115d 0x1314155819f00ee 0x28a449084a11363 0xc3e250830f007a)) (q (w 0x1b12250c46f0ad9 0xfc426346c58e96 0xe9c2424a5387d2 0x294c4904a618cae) (w 0x2996101888094c7 0x11fe23f86290909 0x121621484250a35 0x704134861914b5))))) (q (q (q (q (w 0x299e4ef825708ce 0x1502534c2a91241 0x268441a430f861e 0x29ae2c385ab0a83) (w 0x1a7c34585d70c09 0x22bc0a64a6d9072 0xd1c052807714df 0x29c63b68a6d0692)) (q (w 0x9b2539c4c51452 0x52c0cc818d127a 0x19f42e08a730297 0x13143b68a29095a) (w 0xe044b18834927b 0x24f430c846506f6 0x20cc256864314d6 0x23642ce8836927b))) (q (q (w 0x131451485d114e2 0x171c0fd8a1294e3 0x1d4c354873f0006 0x283438f871b0ea2) (w 0x119407180db06fa 0x29c430c866313d6 0x268441a85d10296 0x28a449e87db0b36)) (q (w 0x1db441588250ed6 0x20cc25686430572 0x195c2be414b898a 0x167441885d70e3f) (w 0x2844269868b0a5a 0x20e441b81f70cc2 0xd2441a88d905ea 0x1f6c052859b1342)))) (q (q (q (w 0x52c15382ad053a 0x190c15c876d1452 0x1b720a5c833095a 0x61c49ec6bf0ea6) (w 0x41406a4a0d8126 0x94c49f8017014a 0x1dc0a4807b04a2 0x28a4516827104d2)) (q (w 0x7fc4f24105898a 0x70c4fa82390302 0xa9c3ed8053134a 0x157c2c381050522) (w 0xe0c33e88310b82 0x112430c844b06f6 0x27ac23588350382 0x1e8407089b71246))) (q (q (w 0x203441488330296 0x1dac412882b0eda 0x28da082c30f095a 0x26c417b80a501d2) (w 0x293451483330662 0x16543f0414b8572 0x2482509c9a10b2e 0x29124d8ca291362)) (q (w 0x1a2c2ce86570bae 0xcd446c87970f26 0x4bc24887610572 0x1e3c526803f007a) (w 0x52c18c878b1426 0x6da0a5c9b1095a 0xcd43cb4a1383f6 0x1da44d8814b0cc2)))))))) (q (q (q (q (q (q (q (w 0x52e082830f1362 0x120c24f865309e9 0x1124225878708fe 0x1e2c3ac80e113d6) (w 0x26c401f8043013a 0x414514814b092e 0x195c2c2414b861e 0xec423849b18a5a)) (q (w 0x24f404943b189fe 0x1a642f48604927b 0x271419a8104945b 0x7dc12541058296) (w 0x24842d582f500ca 0x292c232414b8632 0x20d42ca8381146f 0x277c0a6813f131e))) (q (q (w 0x29163b688270382 0x2914538c5cb04dd 0x67412b867114aa 0x1db441487bf11e2) (w 0xc3c2568827105a 0x544784a45820a 0x22bc13385cb03ea 0x3140a6805b064a)) (q (w 0xc64490844500ee 0x29ce155869d06ce 0x248421584250c11 0x29d61558a6f00ee) (w 0x19f453986611109 0xb5453a85c10ba2 0x293434e8335095a 0x29de2e0860894e7)))) (q (q (q (w 0x1984345867d0bae 0x29cc53187d5088a 0x1a7419a8643095a 0x14243044a638556) (w 0x1a2c2e5812f0bae 0x1d743cb88f10cc2 0x298c3ba877f007a 0x1a7419a82f701d2)) (q (w 0x190c15c8a4d0556 0x23c42e688a08a13 0x1984232885d0702 0x12b42e0867d0c32) (w 0x19c452a826c949b 0x24a531c8f104ae 0x11d407986a78d4e 0x8cc02883b303fe))) (q (q (w 0xe0c06d82db0476 0x266c22589c1139e 0x23fa539c6430572 0x230253cc4dd09b2) (w 0x7240e1844f089a 0x41253dc9df08ce 0x298a284ca450a12 0x204447887690b96)) (q (w 0x205c3b48a69102e 0x142453fc7bd14fb 0x9ba284c105148a 0x70452a861914b6) (w 0x277c12b867108ce 0x1e8407087bf11e2 0x12b4413882d0eda 0x2932522c509020a))))) (q (q (q (q (w 0x68c34e8a75066a 0x23c40708a66949b 0x12b452687750eb2 0x11ac1be8a7a949b) (w 0x1d6447880e10b66 0x1d843ba877d0ee6 0x12b452682a314d2 0x293632182b91336)) (q (w 0x2694533c5ab0fc9 0x278253ac38110fa 0x29d407484870c4e 0x21d443e85c10abe) (w 0x112c1bd83810cfa 0x11ac0e084490c32 0x1eac07089df08ce 0x12b45268429084e))) (q (q (w 0x295452e826693c3 0x29a447882570ce2 0x1e9c3bb883d01c2 0x278625689e110c2) (w 0x16ac526c31f06cd 0x94446d4a558d3a 0x157c1558a5504d2 0xe0433e87d10b82)) (q (w 0x11ac0e0861906f6 0x1d7407089df08ce 0x294c16a87990f8a 0xc3c0828a4513c2) (w 0x291453f84ad0a12 0x3844624105820a 0x1a2c22289d0861f 0x1822284c69d1242)))) (q (q (q (w 0x4124e8c2b5088a 0x30453749e1868a 0x2942eb80770c12 0x28a41a083430d16) (w 0x1704082869f0eda 0x20e4330863d0cfa 0x25924f0c4ad13c2 0x2784522c2ad053a)) (q (w 0x2786082876d1452 0x285a529c0e113bd 0x10543044a5581c2 0xcbc0824a5d8816) (w 0x209c53149e193c2 0x23c42e5876d105a 0x23c64f0882d104e 0x1436302850d0c0d))) (q (q (w 0x1db441689650209 0x23c64788281055a 0x23c24b2c10308fd 0x23c63df8105065e) (w 0x278620a841704d9 0x416082832f11e1 0x20c2478c4cb08f9 0x1464245842d13a6)) (q (w 0xfe24e9c4cb0a2e 0xc9403e82690b96 0x298e0a881570282 0x298a537ca0f0149) (w 0x1db44168827143a 0x41425b8a6392da 0x1be43a586e094eb 0x54c19282668df3)))))) (q (q (q (q (q (w 0x182c14780a494ff 0x1ac0a88447027a 0x20b40828a6b048e 0x20cc17a81f70eda) (w 0x1f403b86430572 0x209c0828a1d14fe 0x19f2535ca750eda 0x20e4147866114ee)) (q (w 0x141445c80a5085a 0x29ac0bb819902d2 0x29d43b6882d1066 0x29ac27b8a6294d7) (w 0x118c4914a63820a 0x11bc4e983b70452 0x10b441488310b36 0x145c28c848f0916))) (q (q (w 0x22e441c8a110996 0x41417a82f7141e 0xae4321876d105a 0x25b44198a630fb6) (w 0x16742a0446f896e 0x17043218a6d0b0e 0x20cc41c86610cfa 0x283c41b88b90a83)) (q (w 0x1db4416810511b2 0x11bc53187db0572 0x274c1168a7294d7 0x122c41488310b36) (w 0x28442658517091e 0x283c45c8839144e 0x41453582f505ee 0x1db4416882b104a)))) (q (q (q (w 0x1f6c08682b90c86 0x20da4e9c46f14c6 0x66445c88d90a82 0x1db441689d3033a) (w 0x11bc53187db0572 0x20dc2d2857e88df 0x112c311851f0aca 0x20b441388310752)) (q (w 0x15062eb81f70eda 0x195c24086330af9 0x11fc28a83ab0bfe 0x20b441385410916) (w 0x15062eb81f70eda 0x1d122b2c48f12a9 0xf9c2f0871d0eaa 0x167438f88308bff))) (q (q (w 0x188c41a844b0a5a 0x17fc2da85b91302 0x1f6c46c859b106e 0x9ec2b288290a82) (w 0x284434584cb0bae 0x3a445c88390cc2 0xbd417b8a0f03ee 0x20b44158825020a)) (q (w 0x11bc15c86430eda 0x25b441984bb0966 0x22e238fc80d096e 0x20b4082869f141e) (w 0x38c00149558eda 0x29ea4c0c9cf01e2 0x137c07b83df01b6 0x1aa436b87371302))))) (q (q (q (q (w 0x1d1c3a487510e96 0x1f6c46c81fb0bc2 0x9ec2da85650a82 0x19f407484cb02c2) (w 0xbd417b8a110d16 0x20ac412876b020a 0x13dc08682b90c86 0x1a322a0c8390cc2)) (q (w 0x150440647498996 0x203423789550d2e 0x22e434f45418e3e 0x20b42a0819d0332) (w 0x11be406846f0eda 0x1ec49f89d90651 0x5bc0a9807d04b6 0xab4052425b82d2))) (q (q (w 0x1db4416882704b6 0xa0623781050502 0x292237c0670e81 0x8222a0c2ad053a) (w 0xc1f381c90bb2 0x1d5435486ed0e3a 0x137c39a87330ea2 0x9ec0d884b30976)) (q (w 0xc9c12b892c8d53 0x17042248269064a 0x1aa2193c67d08ce 0x28442658327096e) (w 0x22e441c86610d16 0x70453f807d00ee 0xbdc49180ed01d6 0x1dac08289d705ea)))) (q (q (q (w 0x20b44158825104e 0x38415c86430eda 0x27cc3ed43278f42 0x27d449181f70452) (w 0x38415c864305ea 0xc9e3d0832702ee 0x414193825b0a81 0xc743b6882d104e)) (q (w 0x1efc40682d50502 0xd041a18a6e84b7 0x1db441681050f7e 0x187c170428184b6) (w 0x171a38ec54b064f 0xf9c38d87530e7e 0x1c7e03b81568e37 0x4141a08343014a))) (q (q (w 0x1efc12d876d105a 0x12dc52f8a528e7f 0x22b433080b71066 0xd141a08839014a) (w 0x1efc12d876d105a 0x1cfc0b482810f42 0xa06330867c82d3 0x9b239fc61f0a95)) (q (w 0x18b42be47418ba6 0x1db44168a44925b 0x251a0b4c16904b6 0x38416f425b8d2e) (w 0x247e05f891e927f 0x24824a3c4b713bd 0xe042a84955941e 0x274e1c083b69303))))))) (q (q (q (q (q (q (w 0x25560b4810512a9 0x19f24ecc59d0af5 0x165c4d049f3896e 0x9541344a45896e) (w 0xbdc0b08a1084ab 0x16ac4d0887c94bf 0xbd40fb82450b0e 0xae44228319143a)) (q (w 0x250a50ec643096e 0x1ec09f8017131e 0x21f42e8815702a2 0x211450e87e5148a) (w 0xe041dd498f90f2 0x291634e8518943b 0x263e2128429131e 0x25544c7832f102d))) (q (q (w 0x24824aac169020a 0x19844f9498f8e3e 0x29ae02e824294c7 0x263e0b48105131d) (w 0x1572352c6a50005 0x1ec50d4a6d8c4e 0x1704134827104a6 0x21144f5861913e6)) (q (w 0x3ac3544a1b8382 0xbd417b8a110d16 0x291443c46a993ae 0x1eac07089231436) (w 0x263c2148425102e 0x25564aa8169020a 0x25544c7c32f02d1 0xaec0e486aa92ab)))) (q (q (q (w 0xcd43ea4a1b857a 0x29be0b48955148b 0x92a539c6430f79 0x1f440fb89a10b0e) (w 0x52c17a8065096e 0xd9c34e89210f9e 0x1f4a0a5c2b90632 0x161c2ce85b511ea)) (q (w 0xdec202855f14f6 0x27cc4f5846b0c3a 0x174428487cf096e 0x248c0e081cb0fa2) (w 0x1f1c3e0875b0cc2 0x29c0ff86a68a13 0x1a9e49082f505ee 0x1a9a362c6c50125))) (q (q (w 0x1ee428480e301b6 0x1f043ad810d0296 0x1ef415c8a5f0f8e 0xe9c4f7414b94e6) (w 0x5a40a58a6e8d4f 0x52e0b4832f12aa 0x1f043ad84b70d51 0x1aa633082b90f8e)) (q (w 0xdec2a3899f0fa1 0x1aa4140846b0b82 0x1f5452f85090f72 0x248c0e082b9066a) (w 0x11ca284c79901c2 0x15ea354c44b01de 0x14224cfc657074e 0x1ef44aa81690296))))) (q (q (q (q (w 0x1f244c7895514e6 0x279c340414b92aa 0x2556290856a8a13 0xeaa0b8c42902e1) (w 0x10ac2f943ab86ea 0xea61ba83a88be7 0x13ca1d6c3750759 0xde429c44f38852)) (q (w 0xe661b983988a73 0x116a1cac3730729 0x10a427a445b86ee 0x88e020822289eb) (w 0x87a10ec0410439 0x104110421f8082 0x42601f81088443 0x111a085c03f0215))) (q (q (w 0xf40364447884a 0x1c601e807080db 0x24d21cbc373072d 0x10a40b54935858e) (w 0xa0e215828282d7 0x3e207bc03701ed 0xec1d040f9806e 0xe8e01d83a28743)) (q (w 0x1521d2c03b0749 0xd402b4055806a 0x16601a805880af 0x137a270c42109c1) (w 0x108427144df8842 0x177e21185de89c7 0xe2a2f0c4230bc1 0x107421a438b86d6)))) (q (q (q (w 0x178e21185e2886b 0x822295c3710a55 0xdc07a42098072 0x82e01c820a81eb) (w 0x244a480c06b1201 0x16ac4a049138b52 0x263e16389369283 0x25f24bdc37512f5)) (q (w 0x1f94520497d8b12 0x27be2d78a189343 0x27b2495c6571255 0x108c2ff49ed86e2) (w 0x229632788a48bff 0x15ca4f2c03713c9 0x1ab40014573946a 0xe35880028d5b))) (q (q (w 0x24a358c6c30125 0x1b1c04946bf8d7e 0xf9e39183e68127 0x1afa295c73d0a55) (w 0x1d5436646bf8ea6 0x1b1e3aa86fc8d87 0x1a92366c7550e15 0x1d544ac46a58eaa)) (q (w 0x14ae3aa852a8dfb 0x1b3a385c7510e25 0x1d4436b46cf8ea2 0x1ba63a886e88daf) (w 0x1d0a376c7510dd9 0x1d2c35647138e96 0x1c5e39c87168d5b 0x1b8a391c7390e59)))))) (q (q (q (q (q (w 0x1ce400146e38e72 0x24e39c80928007 0x1af21f3c73907cd 0x1c1c36946bd8e0e) (w 0x1b6e38386da8da7 0x1c12372c7070dc9 0xde400b47058e0e 0xdce1b9801686f3)) (q (w 0x5a1f5c3eb002d 0xda400b437786ee 0xdd61ba801686d3 0x5a1fac3f5002d) (w 0x210c00b47078ee2 0x1ce642280168e5b 0x5a39ec83d002d 0x217400b47438fbe))) (q (q (w 0x1d4642a80168e97 0x5a3a9c7c3002d 0x213400b475590b2 0x1f0e3fc80168ee3) (w 0x5a3efc827002d 0x1e9400b47f99022 0x5e42880168f4b 0xfe2009c01307f1)) (q (w 0x541fc400b8016 0xfe63ba83f8802b 0xe8a1d0c36d0741 0xdb41d243a386da) (w 0xe8620f83a0874b 0xe921d1c41f0745 0x1dfc39c43a5883e 0xeae21383aa8e73)))) (q (q (q (w 0xeb21d4c4270751 0x10446e43ad884e 0xda63b983688eeb 0x1c1a1bac04306e9) (w 0x1df439647078066 0xfe63bf83f88e5b 0x1cf2408c42712f5 0x1d843a1473d8eee)) (q (w 0x1d2e3cb874a8e87 0x1d4a3a8c78f0ea1 0x1e4c3aa47538eba 0x1d763c387708eab) (w 0x1f0a3b8c7831091 0x1db43ef47838eca 0x1f7e3b487f88f87 0x5a3d2c7590f49))) (q (q (w 0x193c35440178f16 0x95c00987c28d53 0x95c005882d04a6 0x2c0fa47f9905a) (w 0x99c2e585d1002a 0x17140e9482784da 0x1a8435586e71386 0x94c39c80a4907b)) (q (w 0x543a8484384a2 0x2212422c5d10b96 0x1dc2424c33514ae 0x95c005884d8026) (w 0xfd2428c87104a6 0x189c2c14855828a 0xb4c194457f8afe 0x215633983f510aa))))) (q (q (q (q (w 0x1f4242cc2b905ed 0xca242ec7b90396 0x19cc42a88dd85a2 0x148c3114855894a) (w 0x25ee02e80c492b3 0x286615d82bd0d55 0x290603384430189 0x297e16982d107e9)) (q (w 0x19cc0a284e50955 0xc941b1826c94df 0x12ae33984aa86c7 0x29403282a50485) (w 0x189c18280ff0682 0x94c0ea820f037e 0x1cb44644a738596 0x1ad439d4a7586d2))) (q (q (w 0x126c26f80af14ef 0xd5c1aa868102b6 0x99a53dc6611422 0x3440854a7f80ee) (w 0x165c3f5410b82da 0x17bc2bd416d9132 0x10441cb4a818ca2 0xe92541c55b0aae)) (q (w 0x11aa364c41f0d92 0x7ec4f24a858706 0x544264a8783fe 0x25ae265896a909b) (w 0x2a2600a80130ea5 0x11fa545c63308f9 0x166450e4a8d873a 0x24c3a685e0943b)))) (q (q (q (w 0x4c00587c2951f 0x2c3c14a91802a 0x119a549c0150026 0x3ac0674a95889e) (w 0x11c11b40cf889e 0x27de4fb8486952f 0x2a6602681810239 0x2a6e26784d711fd)) (q (w 0x2a762cc83811371 0x80c2c685210ad9 0x191c4a64a9f8c9a 0x10cc2178a9a9543) (w 0x2a961c0854c9547 0x2a9e06d80e31181 0x87a554c2c305c9 0x4c3ef421f8516))) (q (q (w 0x2aae40b80150016 0x2a4a556c1830f9d 0x1a8c3934a938ffe 0x175c2bd4aaf886a) (w 0xd408c4ab1873a 0x2c5444ab3806e 0x2a464168a909513 0x1b2426c00b1099)) (q (w 0x12bc2334ab580ee 0xce41504ab7889a 0x5400987429573 0x7b41764abb8016) (w 0x2aee3f28aba957b 0x2afe1b783710c45 0x2b0621184210d11 0x1a32561c93d0315))))))))) (q (q (q (q (q (q (q (q (w 0x126c2334ac582b6 0x58408b4ac7889a 0x5fc1ac4ac982f2 0x1ccc26f4acb852a) (w 0x2b3e1488232959b 0x2b461b7836b08d1 0x11a2569cac709bd 0x11aa56ac4670806)) (q (w 0x10842814ad7880a 0xde431c4ad9883a 0x11c08e4adb86ee 0xffc1fe846a95bb) (w 0xbb4161832095bf 0x10d42824ae185d6 0x2b96268850095c7 0x2b9e161830705cd))) (q (q (w 0x2ba601b80350235 0x1402575c5290ad9 0x4541ac4aed895e 0x7bc44c4aef8476) (w 0x8cc00e823895e3 0x2bd60e0823295e7 0x2bde026817f0239 0x2be6161830705c9)) (q (w 0x1c7257dc1c50a95 0x190c3f94afd8396 0x2c0621f851895ff 0x14624bac64112e9) (w 0x21c44264b038872 0x2c1603e8418909b 0x2c1e11d81b10471 0xd2a584c07b0061)))) (q (q (q (w 0x1ac2585c4eb119e 0x2a1c17b4b0d82fe 0x2ae41b34b0f85ea 0x195c4af4ab9860e) (w 0x2c4622a863892bf 0x23fa589c4890a2d 0x2c5643d88530f1a 0x2b465598ad111fd)) (q (w 0x2c5e296859f0aad 0x1d9a57dc52515f5 0xdac2324b199336 0xb243ef4b1b86de) (w 0x107421084fe963b 0x2c8602983bc963f 0x46a25ec7210979 0xd6a390c17b01da))) (q (q (w 0x23fa591c29502fe 0x1a2a592c79510b6 0x1ca421a4b278bb6 0x2cae22684649653) (w 0xa62596c2990471 0x7344dc4b2f8df6 0x8642be4b318712 0xe82599c6590a6a)) (q (w 0x270c38588ff09ba 0x2cde1498354966b 0x45e56280ed022d 0x52a59cc4b7144d) (w 0x13ac5894b3b8556 0x1d6c3e088fe9627 0x270c29286aa967b 0x179c3358694967f))))) (q (q (q (q (w 0x26940ac89b49683 0x2d1629386229687 0x17fa5a3c5230a91 0x9e41194b4984f2) (w 0x113c3114b4b84f6 0x5640b08500969b 0x2d462278468969f 0x10d2154c2a91199)) (q (w 0x12dc282846507fa 0x1a5c5854b538306 0x2d5629688d69617 0x14025abc4b70d01) (w 0x134c4f58473021e 0x2d6625b844b0c8e 0xbb25adc5b90c45 0x12cc3404b5d83de))) (q (q (w 0x152430e846496bf 0x2d8e1c0859916c3 0xd9a5b2c28d0439 0x2ac43444b678556) (w 0x1a22558c64708e2 0x1a325b4c64709a6 0x2db63308b6b8c92 0x15e25b7c2030471)) (q (w 0xbea2bcc2ad087a 0xb043524b7181de 0x10b43034b73857e 0x114422988c096eb) (w 0xb0c185830496ef 0x2dee30d868a96f3 0x15321edc43f07b5 0x1c2c4e14b7d8396)))) (q (q (q (w 0x72c1938b7c96ff 0x2df60f088ec864f 0xb82159c2b31291 0x1c441d04949839e) (w 0x112c227856d0d4a 0x5f41ab4b818c26 0x2e1629685809707 0x278a193c0e1064d)) (q (w 0x67c2644b8781c2 0x2e260c183588993 0xe5a5c5c39f0ad1 0x12d45534b8d805e) (w 0x184c5874aa7895e 0x3a423f4b8f8c42 0x2e4e33488fe9723 0x11c25cac96f05e9))) (q (q (w 0x199c5c94b978896 0x2e365c685549727 0x2e6623f81751405 0x15225cdc1c105d5) (w 0x185c33e4b9d86f6 0x2e862568680973f 0x3d25d1c39f0779 0x7dc2b74ba58192)) (q (w 0x2ea607089ea974f 0x286c16f4bab8896 0x72c2a84a1b85c6 0xc9e1c08326975b) (w 0x28625d7cb9f0a91 0xb8c16e8bb181ba 0x135426688fe9767 0xa540c2835a976b)))))) (q (q (q (q (q (w 0x2ee624d85fe976f 0x89e17a822705b9 0x19fc20384b11385 0x19943404bbb8d02) (w 0x89c1aa4bbd8962 0x19242bb42278572 0x2f065b982f8977f 0x2f0e06c80df0d49)) (q (w 0x23025e2c39f145d 0x11d25e3c5c3038a 0x2dcc3604bc98c42 0x2f3625b85009797) (w 0x8a408c4bcf8306 0x7fc0fd88c897a3 0x2f5639984e097a7 0x1a925ebc1c705b9))) (q (q (w 0x138a5ecc0dd01ae 0xa5a271c6af0e6e 0xa9c3024bdb8de6 0x2f7e0bb811c97bb) (w 0x1a0a4b8c38112e1 0x11c25f0c4650c32 0x185c3414be3873e 0x2f96101856e8d07)) (q (w 0x17a432881750d29 0x13ac34b869497cf 0x288e2ce8a2297d3 0x260e4618be71305) (w 0x14b42e881e50aad 0x26745b2899e97d7 0x63c0524bed8a5a 0x2fbe15389a8831f)))) (q (q (q (w 0x2fc615883130489 0x2fce2f28533133d 0x2d520c7c19f031d 0x71c3554b558b3a) (w 0x2fde0e5829697eb 0x2fe616e861f0a99 0x15aa5fdc61f11a5 0xaca5fec27904ee)) (q (w 0x92c09b813302ce 0x4ca5ffc311042a 0x24ba600c13702ce 0x110c4a2492f8622) (w 0xcda601c6991186 0x148c59f4c05855e 0x11a430e8548967f 0x198c2e1867e980f))) (q (q (w 0xaf406b82e09813 0x279c33e4c0b8396 0x2f465e882f8981b 0x121c23e848b0211) (w 0xdd43ae84eb0ca6 0xfe4009801506ee 0xfc32988c6981f 0x231e1fa875d06ea)) (q (w 0x3046164831505cd 0x121a48cc1df1231 0x10a421586531486 0x194c5884a43884e) (w 0xa2c0df4b118cda 0xe9c2c14c13850e 0x26422c1c6570b4e 0x1f24544499182ca))))) (q (q (q (q (w 0x7641ba85808f93 0x271a544c52d03d6 0x166419349c7859e 0x30561668374864f) (w 0xc12015c02b0735 0x161260bc2cd0432 0x93260cc57d0796 0x16ec2f94c1b80d2)) (q (w 0x10ac2148694983b 0x308616487c2983f 0x1a32611c51f0c45 0x309632486c109ae) (w 0x309e01e80410495 0x1f0a1ebc3a707ad 0x246a614c2cd059e 0x79c3a5491b858e))) (q (q (w 0x7ac1264c2b83ae 0x17743454c2d80c6 0x1a419b4c2f8c8a 0xf52613cc270496) (w 0x932618c0630722 0xa9402e8c3383c6 0x914014824a80bb 0xfc0208304986b)) (q (w 0x75c0f38376986f 0x116e22d86389873 0x182c20680c1088d 0x198434440c18c0a) (w 0x1e7419587a0888f 0x30f60ba84869877 0x11c261fc1730609 0x31062698aa10c32)))) (q (q (q (w 0xe161bf83851181 0x27525ddcc091775 0x5524eac58b0a42 0x6142824c43827e) (w 0x41c2434c458866 0x18dc23e4c4788ae 0xea602183a89893 0xcda5c2c5a11709)) (q (w 0x169c61344c98992 0x2e72602cc05042a 0x78c5354b9d8b82 0x309e1c0846894d7) (w 0x2e12157c2af1835 0x155a625c2150cb2 0x129c27a4c4d8c4e 0xcac52a44a782ea))) (q (q (w 0x4c3a54c4f896e 0x1d2a628c885002a 0x95c1944c5391f6 0x14842c58aa498ab) (w 0x3a40bb8130954b 0x1340238bca98af 0x316624783da9797 0x3146442800b18a1)) (q (w 0x54403d813f0e95 0x77412a4c5b82ae 0xeae02183aa84ab 0x20421d6c0430759) (w 0x14cc54048118086 0x2fce2d18bf29503 0x271a623c65b188d 0x115c53749c78cb6))))))) (q (q (q (q (q (q (w 0x1b2601d86c894df 0xbaa4e6c5cf1399 0x14b44e54c5d8592 0x26f632d89bc9397) (w 0x30b25f4c65317d1 0x16b46184c2d8b5a 0x26fe2c589be9863 0x952535c2a514d5)) (q (w 0xb0406742558b9a 0x2d7e3328b5e819f 0x2fba5f6c59f17d9 0x16845444bef8ba6) (w 0x25fe246897e9513 0x29ca48ecc371239 0x174c4224a738622 0x2cf63e38b3c908b))) (q (q (w 0x2dda592c8831649 0x16745f54b7786de 0x132618684c897d7 0x2a6a602c30d1809) (w 0x1c1c53a4a9b8842 0x317e323868894eb 0x2dc253cc42114f1 0xdbc5c74b718c9e)) (q (w 0x2f4e01c8bd2971f 0x31025dac4211769 0x10845514c418c8e 0xe161b583849547) (w 0x2ffa5e5c0351795 0x108459a4bff8b4a 0x2e0630e8b80966b 0x3186213842b0afd)))) (q (q (q (w 0x318e02080430afd 0x25fa067c0d9019d 0x3c539497f8cb6 0x2cd61b68b3494e7) (w 0x15525c0c36f1701 0x5042554c658c66 0x172c2f285be98cf 0x17b43024c6984ae)) (q (w 0x31b6324885898d7 0xb4429a81d5143d 0x31be4b788d8943f 0x622638c0ef0749) (w 0xcf410e493d927a 0x15fc2bd85350676 0x70c3554c738ca2 0x2ec45dd4c758392))) (q (q (w 0x2ec619582e305ba 0x31de2e284b90d09 0x72c195861b05b9 0x21bc3c081cb1762) (w 0xcac5d94bb1908e 0x1b1436c80f89767 0x17c622b85f081f3 0x99a63cc3950061)) (q (w 0x19c446e4c7b84a2 0xd44082881891bb 0x31fe0e08b4a98fb 0x32061b382b51289) (w 0x27f2641c0930e99 0x13408d4c8583da 0x27f43f94c878302 0x1c141964c8998fa))))) (q (q (q (q (w 0x203c646c7251917 0x323e2568a27102a 0x170c648c1ef103d 0x1a342678c8e9927) (w 0x324c34389c50cc2 0x1fcc256881d0502 0x32462e28c90991f 0xa046488351191d)) (q (w 0x31f43f98c89095a 0x2c761638b1c98fb 0x208a644c07b04e1 0x29f653e8c7d066a) (w 0x301a63ec13d02a1 0x32462ca8c8f8702 0x5042e985cb1555 0x248403b8153115e))) (q (q (w 0xaac53e8769102e 0x324e16282e694fb 0x1036305840d0c09 0x205c53e819f1241) (w 0x7041764a7d8ed2 0x325e5cf854b192b 0x2cc264cc0d91529 0x3842334c9b81be)) (q (w 0x19cc52f8950993b 0xfbc51549518282 0x4645ec86c09457 0x1444fc4bd9990e) (w 0x321e2ea801493f3 0x209e13685d3104d 0x304c14782650b7d 0x19c40b78967069e)))) (q (q (q (w 0x248445c853711ba 0xb4403e8077002a 0x94c007800912a2 0xd54195879c8a6f) (w 0xae44eb4c138306 0x32861958354993f 0x321a651c8051066 0x304c1ac4c878b9a)) (q (w 0x32963308aa09827 0x1fcc3eb89971011 0x9ba653cca1100e 0x152a654c1dd190e) (w 0x9b413385c10382 0x3c1598a209957 0xb4449b88269443 0x287e1088a1e926f))) (q (q (w 0x2f4a656c32b1019 0x247c0a64caf8192 0xbd2658c541027a 0x11d2659c61f0c22) (w 0x54a65ac44b01de 0x14dc49b4cb7882a 0x25441298a69143e 0x8d249bc00f0012)) (q (w 0x222a11ac27b04f2 0x209a65cc7e70b2e 0x3c00489510a6e 0x8640df81db143e) (w 0x32ee16882530a6a 0x32ea65ec32b1671 0x32ee00783430a82 0x209a65fc105105d)))))) (q (q (q (q (q (w 0x3c00489511962 0x287c16a853704a6 0x76c422826e9963 0x14dc6548011100e) (w 0x3c004895104a6 0x185417948459962 0x44c11c42f385f6 0x172c00a411385e6)) (q (w 0xbee007800912a2 0x4f417d854104d9 0x94c29b801511ba 0xbee007800912a2) (w 0x329a110c27f0441 0x265c40648dd844a 0x76c46e8835106e 0x94c29b8ca90382))) (q (q (w 0x3c148800912a2 0x329e2e9826e91bb 0xbec129853711ba 0x94c29b874091bb) (w 0x1d0246ec8dd05f6 0x94c3a04cc18a82 0x76c65087d69987 0xa443ed85d304de)) (q (w 0x94c17d88dd1986 0x4f465b48dd8a6e 0x23740ea8a2104de 0x94c29b8cc3123e) (w 0x1d0246ec2fb001e 0x94c29b88dd14d2 0x1eca3a0c2fb001e 0x330246ec88b01c2)))) (q (q (q (w 0x14dc17d87410686 0x329a3a0c00f04a6 0x170c54d4a2183b6 0x12b4260867d1946) (w 0x8ec0a98b4b12ee 0x70448f8a110d16 0x1924137813d0522 0x174c66088270cc2)) (q (w 0x201c3eb87f51016 0x28843f987630fee 0x14dc65482fb07f6 0x3c004895104a6) (w 0x32c465d8937143e 0x165c3eb49378e82 0x32a449b8a21100e 0x244a882530a6e))) (q (q (w 0x32c450f82fb001e 0xd2466049378e82 0x94c29b82fb126e 0x12dc34242fb801e) (w 0x24de31984868a6f 0x1ffa4a8c65713ed 0x287e19589f793fa 0x19bc510c651183d)) (q (w 0xcac17587fe9947 0x20b2654c67f194f 0x329c4bc4cb7865e 0xb2c1a28885196e) (w 0x1f240d185189983 0x33162d28c609987 0xb9a60fc655183d 0x33261848cc78586))))) (q (q (q (q (w 0x2fc62d581e917e1 0x8fe120823f1469 0x9064408215102d 0x205c51ac0c905f1) (w 0x71c0e783451176 0x12e416e82df0e4a 0x1a14604861b0cca 0x20b443c832b0cfe)) (q (w 0x1dec20d86990d2e 0x15dc40b4ccb9082 0xcac416832f199b 0x1704665888512f2) (w 0x332e0fb85d110fa 0x9024aec2c512b9 0x332c120c63f0c86 0x25743ff4ccb8fca))) (q (q (w 0x88a665c7e51996 0x8fc0518aa91236 0x109430585a5047a 0x333211fc2a70856) (w 0x2212120c24103ee 0x2aa632f8661183e 0x8fc3ff8cc10481 0x10ac665860b047a)) (q (w 0x1f9415385c1084a 0x8fe1958cb6847b 0x19fc11f8cc90ffd 0xd14442423f9552) (w 0xcac3ff42418cc2 0x9141868309105a 0x90433f897d0382 0xa9c2e0823f0bf6)))) (q (q (q (w 0x331444085d110fa 0x4740c089e4847f 0xc6443c87ab0232 0x15dc41682070d3a) (w 0x106c19581c705b6 0x8fc40b863f1082 0x17042908549004a 0x21f466288810b12)) (q (w 0x91c02282450ba2 0x704153823d0bf6 0xc360e089f70fca 0x16bc43089bf10e1) (w 0x10ac4be830d0c16 0x220415385c1084a 0x8f42e8887d198a 0x118c438430d8fca))) (q (q (w 0x81417a4aa9918a 0x1a8c3738aa903a2 0x152434280250806 0x19fc30d86650cc6) (w 0x1704420841b12fa 0x22042c4863f0a42 0x205c2e8887d198a 0x8f418687e5047e)) (q (w 0x8fe1958978847b 0xc3644089bb18c1 0x31840fb8b9b0465 0x148c2018b489377) (w 0x126c5cd854b0aa2 0x21044dd868d0d16 0x19fc19587ff058a 0x165c416863d0cfa)))))))) (q (q (q (q (q (q (q (w 0x8f42e8866110fa 0x25f24ddc8810b82 0x1ffc16289bb1736 0x1704330867f0656) (w 0x26ee2e8882d10fa 0x27de0e081cb13ed 0xd1410e4aa992fa 0x22045038c610a6a)) (q (w 0x28c4dd88851552 0x21f411285c1084e 0x182a4ddc23d0ba2 0x25f443e4cc18556) (w 0x10942158cc0998b 0x21f44fb8cc49983 0x2be44c7821c93ef 0x28c0e081cb0ffe))) (q (q (w 0x212443a4cc5844a 0x6f42bd86571093 0x109c051842b043a 0x6f6630863d044a) (w 0x19642bd851f0a95 0x22046308cc5037a 0x1a74442887913ee 0x165c4dd8cc10d32)) (q (w 0x109c21585d110fa 0x27f20dec23d0b82 0x2aa444049bb8382 0x27cc661887893ef) (w 0xfcc212842907d2 0x19f443884ad07e2 0x6f42e085fb0cc2 0x2aa419a88849553)))) (q (q (q (w 0x21844c088709553 0x161c4be88810b46 0x18b4180858498c3 0x205c43a8c1f1486) (w 0x190c32088851102 0x10ac31d863d0c7e 0xb146544a43884e 0x70465188850cc2)) (q (w 0x72c3ff89f718c2 0x6f42fd85c118c2 0x8f4554882d10fa 0xaac30441bd8ba2) (w 0x7b439c423d8d3a 0x7dc07489508bf7 0x236417a82f71102 0x254621384290856))) (q (q (w 0x14d44768c110bf5 0x329443a86570b0a 0x17ee213842b062a 0x121c084836111f5) (w 0x212421380a10852 0x109c21585850c66 0x21c2424c8170c86 0x212432b887516b2)) (q (w 0xcd444285fb0f56 0x10940de842b0c12 0x1c6463889f88bf7 0x1c8445d8bd317b2) (w 0x106c0298c0b01ba 0x80c0fd88410ef6 0x21c2424c9e303fe 0x21243d5819b0296))))) (q (q (q (q (w 0x21842fd87ff0f92 0x22042ce85a310fa 0xaac3bf81f70406 0xfcc1f883e90b0e) (w 0x17ee4168cb7102e 0x21c43e4819b0295 0x1dfc1f883f307d2 0xc546494849905a)) (q (w 0xaac42487ff13ef 0x2e6c11b4849905a 0x161c420841b1796 0x2182554c2b701da) (w 0x220411c85a300a6 0x1ffc55485dd04f2 0x21d434589510aee 0x198442487ab05e6))) (q (q (w 0x205c3218335110a 0x3bc2c3882d196e 0x17ec42487ab05e6 0x21e22fdccb7102e) (w 0x109421585fb047a 0x1ffa11ec82d037a 0x249c16d81c11402 0x12dc5ab8381136e)) (q (w 0x21260f08a008bf7 0x21c24a8c1e31911 0x19843f2882d0bf6 0x1a6434e888510f2) (w 0x21f444088610c12 0x16ac2d285af0562 0x10ac416823d0fca 0x15a11ec1bd084a)))) (q (q (q (w 0x7342a38239076e 0x9ec38586bb074a 0x2a6c4e18c2f1696 0x13f414085c50b86) (w 0x2a8434584cf09f6 0x1dec20d81831422 0x17ee330863d1082 0x2806162830b05cd)) (q (w 0x17ee14885fb06b1 0x1f942fd818506b1 0x27f22fdc291054e 0x16a42ce88b19162) (w 0x17ee2c385fb10fa 0x1822554c20305e5 0x10ac343869f0bf6 0x8f41a881bd084a))) (q (q (w 0x80c57a45fb89ee 0x205c44082eb15eb 0x19bc1a282c51442 0x2d6415387e496b3) (w 0x18062c382910c02 0x12dc5acc3811465 0x287e0f08a1e97b3 0x9a403d8c5d1085)) (q (w 0x1dfc050809b04e2 0x1dfe12e83288137 0x7b439c813f1886 0x28a4162809b03b6) (w 0xfcc1f4866f0f92 0x171443e409b87e2 0xa4c44088ff1446 0xd5c1aa88d9030a)))))) (q (q (q (q (q (w 0x21043bd84270836 0x61435a4a299706 0x2214300809a9817 0x26e0de84f70bf6) (w 0x10ac34b88bf0c11 0x22022fdc1bd084a 0x16a42ce88611716 0x16dc2da85c310fa)) (q (w 0x1a5c44245b78b0e 0x552300c63d1486 0x974304814d0a1e 0x6f4212842b04b2) (w 0x18bc17e80d484b3 0x1ce409f82590652 0xb0c17381ed03b6 0xc241a88ae104b3))) (q (q (w 0x1f2416182e70616 0x8f41f883f307d2 0x23fa39cc09b10f2 0x101c24d8ac5015e) (w 0x289c1ab85b504f2 0xd54346868b12f2 0x106c2fd88850cc2 0x2182521c8410ef6)) (q (w 0x1f9426f85af1746 0xa5405980ab0e6e 0x9e45a488ff0d5e 0x2214346868b0b6a) (w 0x10ac14886090d2e 0x21043bd841b084a 0x21e43008587037a 0xc5c5b787e490c3)))) (q (q (q (w 0x23fc4bb817f0f56 0x21043bd841b0bfe 0x2dc40c44b6f86b2 0x137c5b7808504f6) (w 0x1a8c35786dd0e6e 0x106c346868b0b6a 0x27f226fc3591082 0xa9c44087e515ea)) (q (w 0x1a5c33786091442 0x10ac43084df110a 0x18042c381bd084a 0x137e43c82c505ce) (w 0xc5c5108a650fc9 0xbcc3d586970cde 0x2b140ac8179110a 0x1a8c1018bda8dbb))) (q (q (w 0x5842da8b4905e6 0x1a5c442868d0d16 0x1b741ac82910c12 0x10ac26f808d0106) (w 0x6f4420841b084a 0x21e416282e70c02 0x221426d868c8107 0xd6414886090d2e)) (q (w 0x6f4212842b0dba 0x3a455485e089b7 0x122c049847f0e9a 0x287c3f28321052a) (w 0x1a2c26c827910ea 0x182434b88850d1a 0x1094214842b0522 0x6f43bd84270836))))) (q (q (q (q (w 0xb9c26d83e506a2 0x1ce440b8a43058a 0x8f404d88790c02 0x136e545858487cb) (w 0x7dc10188810cae 0x122c23f80e905e6 0x109e21384290856 0x288426fc48f1161)) (q (w 0x221434b866f090a 0xc84213887509b2 0x205c1a88a1f0fca 0xa9c26f8320884f) (w 0x19bc30484851442 0x109c50888850d2e 0x10ac1f2835902ee 0xb9c1a881bd084a))) (q (q (w 0x180439c8a43058a 0xf9604d8879047a 0x20a213c1ef13f9 0x21f433e83e50b8a) (w 0x26c39c8817084e 0x26ec6304083847a 0x290c213887d0cf6 0x8f404d88790c02)) (q (w 0x1a5c5108a4687cb 0x197c3308a1f110a 0x290c1f280830c36 0x26c43c86010e72) (w 0x289c4424083847a 0x32441e409b8bf6 0x15dc42c8a290362 0xcac420877b0836)))) (q (q (q (w 0x221416e88170042 0x25a433286630482 0x285c3428681144e 0x26e195809b10f2) (w 0xcac04d860f0d01 0x26c25b88708137 0x8f404187ff10f2 0x270c2da868a8483)) (q (w 0x28645eb86aa87cb 0x21d42db89c30e36 0x1eac0ce85150916 0x36c07084b30f92) (w 0x109421483e910e2 0x1dec20d83f107e6 0x8fc20384ad1082 0x10a619585fb110a))) (q (q (w 0x1984420841b07c9 0x106c24d868c8837 0x1dec21482df1432 0x8fc20386611082) (w 0x106e19585fb110a 0x73c0e48a6710f9 0xb8c07188708853 0x904300841b0852)) (q (w 0x20c3ff832b0136 0x18643464083847a 0xaac1a2869e8137 0x90650087fe847b) (w 0xc3220dc0fb0609 0x21f45cd8597132e 0x1f9414882c5084e 0x20b465087ff054e))))))) (q (q (q (q (q (q (w 0x8f440b82910556 0x109421586070c06 0x90211ec083037a 0x181c14883550656) (w 0x6f4301869d105a 0x1a5c1a7842b084a 0x28c050823d0d3a 0x10940de80830c06)) (q (w 0x96465340a18856 0x1f2416282e70642 0xfcc1f4832b0ffe 0x1a7441680a107e2) (w 0x20c30382a70c06 0xd540de84250856 0x180c34e882d0522 0x109421580830c0e))) (q (q (w 0x2e2441640a3837a 0x21e43d582910556 0x6f404186070146 0x20e050842b084a) (w 0x15a050c1bb0439 0x31d44e140a38d76 0x53401380708377 0x6f603d8154804f)) (q (w 0x74211ec1b11191 0x52a001c0030dd6 0x79c17642418546 0xc3645d871884b3) (w 0xc121a7c3811359 0xffc28143e98596 0x8b408d43f18a02 0x168c21f83d087e7)))) (q (q (q (w 0x109605d806c87ff 0x10a625f845518cd 0x10ae299867118d1 0x157a242c32b0f7d) (w 0x137e2ea81f10726 0x16de03e89e102ad 0xf5a2fdc1710901 0x20da031c063071e)) (q (w 0x20c456438f8656 0x29604180a487af 0x259a300c0831241 0x20c4a546dd8106) (w 0x1ce604188da8dd7 0xa823bdc08311d1 0x20c50142a18106 0x1f96041891c8f57))) (q (q (w 0x15d22a0c0830a81 0x20c2a245758106 0x1ffe04189448a8b 0xd2a40bc0831171) (w 0x20c48f434b8106 0xcde0418336905b 0x29a200ac0830029 0x20c53948418106)) (q (w 0x4e041801290c3 0x2ae2005c0830015 0x20c58548718106 0xace04182b290eb) (w 0x2ffa0c7c083031d 0x20c5cc48798106 0x2206041898290fb 0x300a264c0830991))))) (q (q (q (q (w 0x20c60748858106 0x22c60418990915b 0x209a45cc0831901 0x20c64348278106) (w 0x236e0418c049193 0x32c2474c0831975 0x20c422491d8106 0x1d060418740908b)) (q (w 0x155a041c08305f5 0x192c40d42fb8b82 0x20843278894923f 0x2484326891e9243) (w 0x24862f4857c923f 0xbea4a2c1b90439 0x2ec444542fb8382 0xd3c44c494b8fce))) (q (q (w 0x223a1a7c6131112 0x21b43f888a1064e 0x252e627894a92cf 0x227431e8c4f111d) (w 0xb7a4c1c63d1072 0x223c070899193fe 0x1cf2501c63d0c2a 0x168c5034a1f802a)) (q (w 0x2886074811a940f 0x190c514c3451959 0x291e1a288189487 0x299644383a71445) (w 0xef2533ca431405 0xd6c14885d116ea 0xe74431859b00a6 0x288c2f4859d14ca)))) (q (q (q (w 0x1854533893f111a 0x60c320863f1406 0xd143ec435b9296 0xd6e3218a0306b6) (w 0x184c1ad8ba9105d 0x252e1a2881c86b7 0xcac16f4a658c86 0x280c1ad8a6494cf)) (q (w 0xea4511889486b7 0x29a6320888694cb 0x144a539c8d31125 0x29a427584891742) (w 0xcac3078697087e 0x18545328a7294d3 0x2132545c6410c7e 0x19ac336834b0af2))) (q (q (w 0x288c2f4804317d2 0x190c31f888d1032 0x234c4454ab98d2e 0xcac5348a8b1572) (w 0x29a61ad8a030c2a 0x29a4545c32b127d 0x11041a54a698c2a 0x11fc01f86970a26)) (q (w 0x18fc41b83a70912 0x20c42758643101a 0x2ae641781050c82 0x288c0218bdf10e9) (w 0x20a40298327106a 0x20bc07081051572 0x29a441b8831101a 0x190431f835b1406)))))) (q (q (q (q (q (w 0x17a45f443278c86 0x1f6c54587e686b7 0x31ca193c615064e 0x21d61d385e90b46) (w 0x1d52534c63d111d 0x2a2e00980150016 0x2ae6193833b0f79 0x13fa57ac33b1039)) (q (w 0xcec1934b0b886a 0x29a4321832714fa 0x29a43218ab896df 0x165c4344a6996de) (w 0x27ac44e4ab98b36 0x2dbe070863d0c26 0x190c57a861313d5 0xc9c5348b6f01c2))) (q (q (w 0x2c00a80168c27 0x543ae4a698026 0xffa57ac00b0026 0x26e41d3848906f6) (w 0xffe447896701c2 0x31424b3c4890a35 0x183427285e50b9e 0xad422288cf0c16)) (q (w 0x68c3cb83370b3a 0x1a7444781050faa 0x27144d98641112e 0x184c19383510c7a) (w 0x184a5b7c327066a 0x165c0e589b307fe 0x190444b8b6f1142 0x233c3ff43ff8c7a)))) (q (q (q (w 0x237c3b484eb0e72 0x1a6c19d833d0c86 0x184e193861307fe 0x190c082833b1031) (w 0xc9c1a883ff0c26 0x190c19d87d887ff 0x18f41ff87f1064e 0xffe1678c14864f)) (q (w 0x184e4e2832f1305 0x5540b380b7035d 0xd1446f473982a2 0x160461a83fe9307) (w 0x19fa5b7c635042a 0x183c30a82dd05f6 0x2dc653e87bc85f7 0x20ba5bac3450c25))) (q (q (w 0x2dd46564b8b8656 0xd144104b758c86 0x2dd4468882e9733 0x2dd65ba8615127e) (w 0x15f4433852d069d 0x8542d285e90b06 0x2dd444d8891103a 0x18fc30983270c76)) (q (w 0x2dc21a7c6430c82 0x190c309834f0676 0x340028754869f 0x18f41a289fe8b07) (w 0x184c3218cac8c27 0x26ce1a289b28c27 0x2dd62f785330b09 0x15fa496c92d17d1))))) (q (q (q (q (w 0x15f25d0c5a50bd2 0x221a408c5851022 0x2e8e3208615127e 0x2e8c496c5a51259) (w 0x17a431d8327069e 0x184c5018327042a 0x24b62f4892c9407 0x280c321893f1031)) (q (w 0x2232501c6130c2a 0x184c501863f127e 0x13243ea46138c2a 0x27141a7869d0f2e) (w 0xcd431e83270c26 0x16642a643278c26 0x2d221a7c6110702 0x17c09944c98b6a))) (q (q (w 0x2dbc416812c8c27 0x17c1888215060a 0x2dbe0cc81369407 0x2dba5d1c0670149) (w 0x83c49d4b6f80ce 0x2ea661b834a9277 0x18125d8c2190b01 0x11ba5ebc6030186)) (q (w 0x22aa237c2ad0332 0x183c5ab48ab8566 0x22b600588ac97b7 0x2c00980150ea1) (w 0x2ffe0cc80a497bf 0x4dc08080650149 0x4c3d24c038262 0x19b42788694980b)))) (w 0x2f762d28bdc981f 0x11ee34a847b0af5 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,163423802697231364241838096388),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(19,60452489807402487522656393),(21,125358017388681),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(46,1044936279962296453),(49,574474001664461018863875989637),(54,756688309946753156),(55,4706014259377751952948559950749830),(56,900812294115631236),(65,1335453),(73,14942214005766452543494),(77,69826907979859),(80,819750801170038951),(81,14647039066893768007684),(82,95668115996806),(96,77380034150473625203245217),(103,382836206641291283),(115,207993875130454222513822023684),(122,10256632915856673923090),(123,10256777031044749778962),(124,1744480360882367976155257424183302),(130,121501739647029),(132,819742003801809042),(133,117659959255191),(137,31434100668023791245598745),(139,38387896309773456107577364),(165,6493974563559125286965),(180,105558821044277),(181,1004400035360940166),(182,1026943871617933408),(184,139653010940059),(199,869290396399935622),(221,17614096554156082120614530692296097798),(222,120956816408709),(260,10847144907794660253730),(261,10847144912193109418018),(262,70124191579785292424700040),(270,819750800968704162),(271,126455112851618),(272,1035927981732987047),(273,1035927981531652258),(275,4353724368360273518633),(282,4095645584566042001416),(286,12961311711839042777250506621497425924),(287,69826236653621),(288,58336906516552384871137333),(298,129207985635491),(300,101167217844357),(301,9408852908467798933657),(320,8523710556),(321,1076457628526428294),(335,9445881511201578803369),(336,106114751643782),(340,1062955625938657425),(343,70125113998062017867710609),(345,97318121750662),(377,3691298838),(381,8560320698768700178485),(390,12064467880474358890500),(391,382838957366747161),(403,7986389017),(411,106115154182278),(421,140200014643334),(422,32989040255012),(423,4390779999839381168164),(429,1148555359436939479),(433,1157554859559575692),(436,89070240825411),(441,887298196832829572),(442,109412279795844),(443,950348591616016516),(444,1022406185653944452),(450,2150185509078721673959301611405318),(453,11953940561512800755716),(455,1035933474257084469),(458,125358017413317),(459,112163609419908),(460,125357748953220),(461,125358017388676),(464,179226167279687),(465,179227241021511),(466,179227241136199),(468,14362935495),(469,15436677319),(470,15436792007),(472,292183169190877664491053064261),(491,1013405584475791494),(493,8560302678878136598664),(498,8032148676692631395262363811283010),(499,14942340130748496445506),(500,1107986675685179542),(501,923326993851793540),(504,53332622811168),(505,1807965588250882678806),(506,986377388634980484),(508,128657491853447),(511,109413689352324),(518,1153052362061488304),(525,74355727132375418844422291),(530,756693258285949060),(531,1876149),(532,1013431976647647389),(533,1925351),(538,1513254010118275088),(547,69826908110942),(557,75566940541931965434445970),(567,110511455936657),(573,42540468498610616471171510829913415895),(575,999917878962077846),(578,105563585749045),(592,292185285143130409415026720791),(593,87971467575441),(595,139653010940115),(596,499958389490360388),(597,999920078253867162),(606,262472305979671137239970709570),(610,15034196124),(612,33551713343930673396203569),(621,609138438938069845619039060134),(623,127558718431365),(624,12913288357932669026334),(625,2555846082063747991168796903096350),(633,1008928926708973726),(634,1144037465621479582),(644,50583239622676),(646,8781713156156256133296),(661,14499618279578013556770),(667,59380138156092),(668,1053968771944571042),(672,11879563398),(674,1148541612990931078),(684,1044961020786016365),(690,8302034753246343725209),(697,633895425966095133300089233584),(698,1144020417888829534),(699,64874877460518),(700,140753461944465),(703,1071984270166769830),(705,126454709936230),(731,923334692044013725),(751,1648386740300103782),(752,1648378493627318318),(753,1648386740300103726),(760,9076798002144061104275),(761,1144045712696983726),(765,628947897159993720095984803990),(766,454892702778335252),(767,33551602663466231138893870),(768,12953190534),(777,7969822195092963901573),(833,59380272431164),(839,8523726942),(840,382843355748802580),(848,14351864145614343290884),(849,14352044320389790793794),(850,14499438098204019703812),(851,574474001664461016664517189785),(852,423386199433338905),(853,14647012050793696116740),(854,14794586003383372529668),(855,14794766178158820032578),(856,14610172612439680614406),(857,1153061708111675568),(858,15089787958356128956422),(861,3252489),(862,3350793),(863,14351918195407746891782),(864,14462598659850004201478),(865,3219733),(866,14794640053176776130566),(867,3219773),(868,3763523139640452431888),(870,3219781),(871,3252501),(873,3350805),(875,3252503),(877,3350807),(878,12282101894),(881,3318049),(882,3350817),(884,3252517),(885,9224173766109469737094),(886,3252519),(892,2498849),(894,14499618272979467206722),(898,3350845),(899,89070240825351),(900,3691397142),(901,3252551),(902,3691421718),(903,10133889077),(905,3285357),(906,3285319),(907,3318087),(909,32947139744651717431099458),(910,3984965149811403948052),(911,120957017759889),(912,436879402505281544),(913,3318097),(914,15053020595190753755202),(918,89070240825423),(920,9445795929614049476777),(924,67707963330589116440182935),(926,900808995714924616),(927,486445941139071012),(928,15436374173),(929,756693807639068712),(932,122604070322294),(933,1144003375592931454),(936,1026909785281298532),(937,89070912028804),(938,1035916984536039526),(942,963859390498111574),(952,89070240825428),(954,126456052408487),(957,1013405584475758726),(959,1125997774451720333),(961,810737003167514676),(978,729666712316706840),(981,628947897159993720095179522198),(993,864780198695960640),(996,128657491853468),(1007,819744202422255670),(1010,74355727132375418508853392),(1020,981896881839104064),(1023,140200685731974),(1032,74357719596934553090203814),(1035,17113940102),(1043,8043591160838724321420),(1046,11879587974),(1054,148380726074083323128878091581093799051268),(1056,12953460870),(1057,6309498122223804792964),(1058,127004533039204),(1060,12953493673),(1062,128657491853396),(1064,119860459036756),(1066,995415925581725828),(1068,64874877460502),(1070,1026913084486623269),(1072,100616656674969),(1080,9445602261084834889862),(1082,9408879927316784357544),(1084,69823435900436328175698054),(1086,76775866352538295910056086),(1088,633902378359527612239668691078),(1090,9408879919619665952902),(1106,53332152868895),(1107,64877830266918),(1108,495453140528062505),(1109,69822255308815611099938950),(1110,631420150498008126055739801686),(1111,129754184507532),(1112,797232802361991302),(1113,71335220575939347564855436),(1114,23575861470592067547824134),(1115,23575861470592067749265414),(1116,9445881489759491326086),(1117,15089733908562725355524),(1118,9445804950009054306449),(1119,11878801468),(1120,2150158270771006118228631549427716),(1121,9445881510651823202480),(1122,32989040254996),(1123,77077212341178725563400278),(1124,130307497607331),(1125,9224480046622621188243),(1126,1062946280089821329),(1127,9445746397716004733073),(1128,53330676514841),(1129,454896551270432809),(1130,127558718603428),(1131,127558718603445),(1132,56628540227625),(1133,8523301091694068703366),(1134,1026904284635504661),(1135,14362787959),(1136,94018982879372),(1137,4058752127205888016406),(1138,15369412786),(1139,126457260343401),(1140,127005875265693),(1141,1031425481885761705),(1142,12349513892),(1143,123708548112408),(1144,9076770979996205891679),(1145,1153049063324942481),(1146,35667370430758769427669033),(1147,572010485164728352),(1148,9076870067985375895718),(1149,12349513875),(1150,945853788618645527),(1151,2150158270771006118235229424582662),(1152,8449514108801221181593),(1153,833265447134036008),(1154,95668115996756),(1155,8560302678878136615048),(1156,833258850064269364),(1157,1044928033423917192),(1158,8449514106052442112136),(1159,9408839395470833500310),(1160,8707908161613006905520),(1161,125909182521537),(1162,47834460618772),(1163,8302007716801951219848),(1164,125906430894243),(1165,101167217844387),(1166,127004533039157),(1167,126458199982199),(1168,9408947490659057287334),(1169,30240126828564),(1170,574469467638996418572978274436),(1171,56631627382820),(1172,8412580045369423429668),(1173,70126220906306276448059542),(1174,77078097838972098397413542),(1175,70126220757662197494259848),(1176,1044936279962452104),(1177,1044936280767799432),(1178,12349513891),(1179,9076820523440733208726),(1180,1062977070912282820),(1181,70126146975197199200444552),(1182,237708063293524588112805756934),(1183,382838957232504857),(1184,125906430795912),(1185,129754184581283),(1186,819750800968704165),(1187,436895896656183316),(1188,454892702778163205),(1189,140202765713462),(1190,572024230804987991),(1191,8301940143016331362440),(1192,1062946280425365637),(1193,53332018757652),(1194,4353927054535982620710),(1195,7416419876731041923208),(1196,4501537037571811065906),(1197,1062977070777532579),(1198,1482921),(1199,8523395679382683590806),(1200,127558718357668),(1201,127558718357673),(1202,8191327264457341984921),(1203,77379554490086765215948960),(1204,6174507059),(1205,9076770979992178516051),(1206,725165861937872960),(1207,8523595827),(1208,3726625148993857298457),(1209,468414498119122961),(1210,51682885672982),(1211,4362215433),(1212,8523710524),(1213,62870636635070970534658181),(1214,59380540940324),(1215,8523364151435908800665),(1216,3984965149813551734820),(1217,17114513527),(1218,129208187396292),(1219,10805059644),(1220,9076798003793396162758),(1221,9076811514592278274246),(1222,74357129233564152391524505),(1223,1482915),(1224,9371810749845697085460),(1225,382838957232390169),(1226,3800358072196287201288),(1227,3800484172986323378212),(1228,486445941139144740),(1229,64874877435911),(1230,1040457422434017446),(1231,8781695141208057897161),(1232,1053966022695256104),(1233,8560320698774203957381),(1234,328785314464317460),(1235,35667149065323534627561513),(1236,1062962223813787805),(1237,382835108740366361),(1238,382851052867067929),(1239,8707903660214080315556),(1240,8781690636508180562086),(1241,15436537975),(1242,328785314934104084),(1243,454914145604149268),(1244,3837377677627759034388),(1245,1482789),(1246,7969961829224420925593),(1247,486445391383535689),(1248,50583374045252),(1249,14610298737421724516418),(1250,17047142519),(1251,968375087236694163),(1252,9076870068535266394183),(1253,129757876101284),(1254,125909249663177),(1255,50583374045204),(1256,9445804952208077758609),(1257,3837377677628564643910),(1258,4353895527688249614374),(1259,47832447205401),(1260,9076870067985376362694),(1261,752158315597078536),(1262,414377898989232148),(1263,414377898519330836),(1264,121509793628330),(1265,454893802491289620),(1266,1582191373794443236556237485244420),(1267,67626139820052),(1268,680108421227929682),(1269,53332018872340),(1270,255045572327589054522597621764),(1271,905324691513983121),(1272,135802035544228),(1273,67077457846357),(1274,382835107532316680),(1275,12953493657),(1276,3837359656632314044433),(1277,531454996156563478),(1278,1482916),(1279,1144019866924589109),(1280,12282405017),(1281,4990047236498757693006849277739141),(1282,1008922325746426010),(1283,1148544913740734662),(1284,247711724743057416),(1285,531454995955327023),(1286,193137990638882247014325813254),(1287,120956816400529),(1288,8523792478),(1289,29620711947609596695445539),(1290,531478088451285062),(1291,50581561843732),(1292,14647012061241271173124),(1293,119988322837214792702394374),(1294,3726625148994528288776),(1295,70730204146716229030150216),(1296,83015275585544),(1297,140203236565190),(1298,9076798002144061571095),(1299,8523579452),(1300,1148523462189826101),(1301,15772418269),(1302,9408902454662783312048),(1303,531472590490353686),(1304,67626139820100),(1305,50583239688252),(1306,4353679326865300561939),(1307,31435797966661147397750805),(1308,62870636635070971071570060),(1309,9076793500193768792262),(1310,109962438172777),(1311,56628540252201),(1312,7416383839136856023180),(1313,1148523466082197557),(1314,12953288830),(1315,17113448502),(1316,8560284664479895593158),(1317,3837377677628765667349),(1318,633883637500336694137533497496),(1319,87971601817740),(1320,6789226065828122878088),(1321,414377898519330841),(1322,414377898989232153),(1323,69826908004439),(1324,905329638510829704),(1325,15905800284),(1326,1153052361323290800),(1327,120408536825988),(1328,8523395679932774949014),(1329,69826236915797),(1330,9408870919567705948246),(1331,35737685082132),(1332,1053965472738410592),(1333,828755251309977733),(1334,1112518865702125732),(1335,1013430877136019603),(1336,129204026114188),(1337,68916667311839967506219049),(1338,3286111874179291240596150509764612),(1339,12949965645805820968966),(1340,2576128491667288936085706539925510),(1341,2576158202530426355634464432177158),(1342,106115087179830),(1343,792727003912708241),(1344,1148547113166889158),(1345,8560320698774136848516),(1346,414377899861377029),(1347,1582191373794258791633498526580740),(1348,74357461333478982599090322),(1349,1053968771273293926),(1350,999917878961684551),(1351,274854729019061305799199555590),(1352,1053962173263904832),(1353,1053962173263806516),(1354,50583239294995),(1355,3837107435809445978117),(1356,436871705521192977),(1357,2576128492272046993798200480104454),(1358,3726625148992582090772),(1359,463926291654434857),(1360,69827176439895),(1361,2576128492272047016320048250077190),(1362,463926292661215268),(1363,17614238568164229386743450646725435398),(1364,56628540153878),(1365,1053962173263822902),(1366,1008892082800304153),(1367,262470492148165809933201719312),(1368,4990047236500343923828957760905298),(1369,1677885447),(1370,6198813157480253694084),(1371,53332421550100),(1372,125357748199465),(1373,1053962173263708200),(1374,12349513861),(1375,67078128689202),(1376,69827176611919),(1377,237708063957665923211175526406),(1378,572024230804463647),(1379,52232909922324),(1380,427877700808679444),(1381,35736879570961),(1382,14462679751585358856222),(1383,797194311400996900),(1384,17614096571487847502423012084151386128),(1385,105784551419031454325391380),(1386,46734747738132),(1387,490942942623146004),(1388,6510207008),(1389,75566940325728392431321220),(1390,184665178586120197),(1391,46734680629268),(1392,864790645533081752),(1393,101553347930352102320373776),(1394,436899747496984607),(1395,12953510069),(1396,2147688455),(1397,4353900032386247475235),(1398,436900847009046560),(1399,31434469602905265302347797),(1400,1008905833407086688),(1401,468400752277372933),(1402,1053962173935091798),(1403,292756517445337105),(1404,106115154485412),(1405,486445941138989091),(1406,3984965149811403989012),(1407,100067638698036),(1408,9445746397716005068960),(1409,9445746397716005101728),(1410,8707854109071898083485),(1411,468400752277348360),(1412,882795697455300741),(1413,101553347939368097936900112),(1414,980472087565787576298069237766),(1415,2393517471826331020040672383205380),(1416,1148542164492017842),(1417,77380661308244735919988896),(1418,564532698138107373520033136656),(1419,1062976521022021796),(1420,100063477383175),(1421,6174711875),(1422,819754649997312054),(1423,6510313551),(1424,3837283095438648746009),(1425,292766963879583761),(1426,628911625031406149845175746576),(1427,572024230805069871),(1428,1765455589251022864),(1429,50583642480708),(1430,752698978318211617057430175752),(1431,1819489437118480400),(1432,3837377677625946963973),(1433,1071984270166646947),(1434,21103644603739337658805854290623725574),(1435,35738154819625),(1436,69825498619964),(1437,7121163862065250041909),(1438,47152018080079915230937104),(1439,2048768509300306193827614299308036),(1440,1153061708850094302),(1441,328785314866995220),(1442,4501537037571945283634),(1443,486447590608248900),(1444,33551602663466231138893873),(1445,499956736397221924),(1446,4501537032622934736915),(1447,53332488216599),(1448,46733807747091),(1449,831925025987217026776547139600),(1450,15504023733),(1451,67076719550524),(1452,454914145604149308),(1453,4501537039771236974642),(1454,15369437365),(1455,6107603004),(1456,3984965149814021595204),(1457,3984951634066867298345),(1458,1076460377775333538),(1459,140750441873568),(1460,572024230268117079),(1461,69827176415287),(1462,8523595831),(1463,7969898764533234868369),(1464,12953501750),(1465,14499438109751106387972),(1466,9408947492308324499622),(1467,262469585527588075253608267780),(1468,9076622342513851834518),(1469,69826908110899),(1470,12349513897),(1471,12064648055249806393410),(1472,2109625640120602663034315274764292),(1473,53330676514847),(1474,9076838541686392299686),(1475,3726625139097782788121),(1476,53330676416537),(1477,105558753910837),(1478,71335183677961895713243301),(1479,25088088696799575236804612),(1480,999917878962077719),(1481,2576170576490284032236265043787782),(1482,572022030170775590),(1483,531476438915391558),(1484,140203168415798),(1485,12148162597),(1486,1067461420562292834),(1487,7248568412),(1488,1148544911861424294),(1489,7416374830838089588870),(1490,10256632915856673923093),(1491,6161744005855139651654),(1492,9408947464267556602000),(1493,436896998315434009),(1494,3984965149812410720297),(1495,486445941139406916),(1496,74357498236005667501957283),(1497,119988322859732790503743494),(1498,2150175607069896720337866078683142),(1499,436884902009708561),(1500,274854729019137892834475524142),(1501,119688157602319167339905084),(1502,6510305340),(1503,69822679785510),(1504,973056536625205464232729034756),(1505,118780098020886115820675078),(1506,4353895519991534002198),(1507,148379895306585960579731324446134734209028),(1508,531472589483565078),(1509,1582191373794627758048966672064521),(1510,53332622876704),(1511,436900846606229529),(1512,292170473846228521325665894420),(1513,1582191373794258791636246970105860),(1514,14462814860124271362078),(1515,1153052362330144913),(1516,454916894383218748),(1517,65427452108860),(1518,1153052362330136745),(1519,1053967671761666148),(1520,486439342995701820),(1521,4353895523839958990921),(1522,35667370430758767548620841),(1523,1153061709118496927),(1524,1148555359906701527),(1525,15504023721),(1526,69823915659915026832359586),(1527,112711284588701),(1528,1031430429688012966),(1529,129208120172745),(1530,982954919004746136508650536964),(1531,91882088771732427979923472),(1532,3837377668281373466660),(1533,454917992216961065),(1534,4353900032388126613551),(1535,6420192104062886551686),(1536,972878685253345416),(1537,534855083523274103454310801542),(1538,70730204146695338711875608),(1539,3984965149813551693844),(1540,7181475900),(1541,1012664271464551554390421651462),(1542,59379802611732),(1543,9445881518900173824215),(1544,106115020038291),(1545,810731502320492592),(1547,9076838516946373992598),(1548,74357719596934553291792550),(1549,70125113957525223174865041),(1550,1144045712898310318),(1552,7084364974254185283648),(1553,1022384193541914674),(1554,7951019038277249810684646955024390),(1555,454910297112125460),(1556,864791745782644800),(1557,9371761233896812986494),(1558,8449514110450958409861),(1559,69827176489007),(1560,8449545644995675234437),(1561,8560118009301033877637),(1563,1107986675685277831),(1564,7785341243557791547526),(1565,864790094702682136),(1566,9076766473646993825942),(1567,9076626847213796245663),(1568,69825498636358),(1569,120956816351372),(1570,436899746289295377),(1571,999917328065290387),(1572,9076798002144061472947),(1573,1040457421293019305),(1574,1112518865903722660),(1575,436895897461628953),(1576,1144042962843959422),(1577,9371774751292563423358),(1578,137454725513370),(1579,972878684849709079),(1580,8560302670631463493768),(1581,9371936870433654284414),(1582,12148048019),(1583,572024230268092503),(1585,130857454854279),(1586,1062977070777917636),(1587,999920078253867165),(1589,9445881513402212679855),(1590,69822679785494),(1591,572013783833567273),(1593,77077802695573816066187432),(1594,119988322805682997972582406),(1595,55531847393340),(1596,68916298890426031279243397),(1597,96768768639116),(1598,120957017776285),(1599,743154968391180329),(1601,13540261456164526620678),(1602,1482885),(1605,224854423347252),(1606,262470492037476332793594617908),(1607,3984965149813551734804),(1608,486444290798067732),(1609,1507509),(1610,12349513765),(1611,6789217030038277103708),(1612,50583239335955),(1613,3837377677625947004933),(1614,414377900465627161),(1615,47832447229977),(1618,8523620439),(1621,6494019602855209246818),(1622,864791188107345973),(1623,12961311734122568021084137928221917188),(1625,6644228134),(1626,4353823461296977666073),(1628,125355600715860),(1630,572010484694786101),(1631,121508920295477),(1635,12349530293),(1636,12282405033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479550 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd3a60ac067026d 0x64c052434f8396 0x103c2614193834a 0x30d636483bc983f) (w 0x21f4630c3ff0609 0x31866308b8498d3 0x271c18282cd0e95 0x18f44ff82fa859b)) (q (w 0x318217dc59d0a5a 0x271e18882151406 0xb72630c46f0db9 0x280c6344c7193fe) (w 0x72c6384c698b4a 0x18f417d88a10c2a 0x169450182cc85f7 0x40c3cb8311042a))) (q (q (w 0xb3417d87f0859b 0xc9c3db89c50c76 0xcbc31e8641112e 0xbee1a282cd938a) (w 0x280e19386430f3e 0x291e1668643148d 0x4ba4c1c9830599 0x320602d8c718332)) (q (w 0x17444e54c878dba 0x322630a82dd0382 0x207a650c32b05b9 0x32b45ed48d391a6) (w 0x190c52382fb103a 0x2f6e30a8ca0948f 0xf141ba80fb129d 0x1734599855f0722)))) (q (q (q (w 0xf162cf85ef1502 0x2bd212dc19d04b5 0x96c4a7c4bf0982 0x299446f8641078a) (w 0xb3431f8bdb0382 0xcac53986410f9a 0xd6a12dc6410c2a 0x13ac081890f0c5e)) (q (w 0x243e166825b078b 0x2a04632838d1555 0xe9c2cf898b08fa 0x185416e4a6589d6) (w 0x29944c588c894e7 0x52464c3a717da 0xeea4c5c66b0cda 0x11438c8463074a))) (q (q (w 0x36c09b88bb0d02 0x20643de82df033a 0x70c46488130b36 0x203c18d8a730392) (w 0x183c30a890f0ece 0x894320863f05aa 0x280c523825b1452 0x96e31d8643059a)) (q (w 0x28a412d890f11a5 0x280c16686430c2a 0xf14406425b948e 0x280c523825b1062) (w 0x96e16686430c82 0x207c40c834f1025 0x322452182cc869f 0xbec246834e878b))))) (q (q (q (q (w 0x96c32183c51406 0x54602425b9306 0xcec166434f8016 0x190c5b843c584b6) (w 0x262212dc3c504b6 0xf642048aab09e2 0x1ac2d386a71502 0x3521e2c48d074e)) (q (w 0x11ec60144f1827e 0x2aac3358533067a 0x169420680c1181e 0xc6434c85e90562) (w 0x1f643b483c5148e 0x18ec17d88df0f3e 0x96c1668643064e 0xa2c4c680a48183))) (q (q (w 0xd6c49688bd0c5e 0x13ac2f485a50d2e 0x1e7c3ec87690916 0x96c06082fb11be) (w 0x190c193863b059a 0x190c4d988208183 0x2ec2060c63f0182 0x17ec06a425b8a6a)) (q (w 0xb361678457020e 0x41c06a8171188d 0x6643f242fb88ae 0x5321e2c129064f) (w 0xf14502447b827e 0xb2c07d813f01aa 0xc9e09083268a67 0x17ee61f81231155)))) (q (q (q (w 0x9e04b816f004d 0x1e0a307c6a10d95 0x14cc59c805b0656 0x86c10c8027014a) (w 0x30dc1938305025a 0xb2c24881030cb2 0x8660be8500804f 0x26da30ac38308c9)) (q (w 0x2a9a350c381146e 0x1a8454e85230a4a 0x1a9e0e583810a9a 0x160212dc59d04b5) (w 0x1a8440346cb8b3a 0x103c01881c103e2 0x53451584a51526 0x12dc36e8073141e))) (q (q (w 0x1fec3c1859b000a 0xcac3eb40738656 0x22f60fb8ace9177 0x196429980731175) (w 0x4a409580831672 0x196460b4027804e 0x4ae5a4835880e7 0x198c332837d0e35)) (q (w 0x2d5c25b8a330d0a 0x21b42cd86a713fe 0x216c44187f11193 0x9e013880b0f2a) (w 0x55c469c07b0ee1 0x12b4299c0830a66 0x12440818a27078a 0x223c32c8b8b0596)))))) (q (q (q (q (q (w 0x9e0138801004e 0x17fa487c1c50d55 0x24b625884b90b6a 0x1f544c1cb390f95) (w 0x9c4c4c7bb090a 0x2b5433389c2804f 0x5f45d28aa1156e 0xff45bf498d8896)) (q (w 0x13fc33386690746 0x134c5508c411382 0xec51787849367 0x31044254a03806e) (w 0x199c5504a2986da 0x14041f884af0dfa 0x1c2c36d898d1457 0x11c41d187110e32))) (q (q (w 0x2636269844b12ea 0x2e5a521c79718c1 0x33416f4a4789a6 0x111a532cba501ea) (w 0x2cdc513823f125a 0x221c42387e709a6 0x6ec16e492d9672 0x1994539c0db080a)) (q (w 0x28cc4b486850cc6 0x223c25b8b57142e 0x1e5442d88830fe2 0x12342b0832b125a) (w 0x12bc37e492d804e 0x2002553c50107e2 0x1ff44058803131a 0xebc246892d0fee)))) (q (q (q (w 0x1584177810d004e 0x24b61958804804f 0x178406d8c750e8d 0x25bc33382df05ba) (w 0x2cdc0ad8ac50d1e 0xe9438b86ee931b 0xa541aa420b8416 0x1584086898d127a)) (q (w 0x2cdc3c4884f10ee 0x24b440287eb06ae 0x9e0138889113a 0xedc1be8b270e49) (w 0x198434684cf09fa 0x1b9438586c5074a 0x15840c386df0dc2 0x20943b5882b08da))) (q (q (w 0x11e44ec46ef8b36 0x1a3c32f85d70c72 0xb2c37784d7158a 0x20d429684910cb2) (w 0x20943b5882b0d4e 0x20cc414859b1072 0x2c1c105823888f3 0x214057805113f2)) (q (w 0x20a4236859b08f2 0x20cc2b082ef0922 0x3342fe838a8417 0x3d456a89150002) (w 0x1c6436686db174a 0x25d41d181590e22 0x20c4269844b148e 0x43410583af091a))))) (q (q (q (q (w 0x20cc41c856105de 0x10bc593871a819b 0x27cc3468505099e 0x1a9c0668661096e) (w 0x20e4412876b1056 0x82e41988290b36 0x1a2c28285b51545 0x198425b89f31422)) (q (w 0x20943b580cd0416 0x1f6c41487f51072 0x1c42105c0271066 0x134c52383a31456) (w 0x82c1d7848d1062 0x20944158561019a 0x20cc41c87db0fea 0x9e013882f004e))) (q (q (w 0xb740e481c301cd 0x336310845305be 0xb2c1f48c370bf5 0x9c18882150cb2) (w 0x18644f483e8804f 0x134c10a86591542 0x2804013420b9062 0xe2e0748974804f)) (q (w 0x1f0a23cc4d312e9 0x20422fdc1df03e6 0x150413645fd851e 0x1b6e2a082708d9b) (w 0x3409f84a30149 0x1c5e01e8ba28ddf 0xfc42818295155d 0x1b645d2471986b2)))) (q (q (q (w 0x20465c986c515aa 0x17fa496c17d030a 0xfc438c8293073e 0x24b41f8c41f06b2) (w 0x1a3c33386690bba 0xdb422584d31542 0xec23b492d883e 0xe7c3e24477806e)) (q (w 0x27660c6814c931b 0x1e5442d88831191 0x14ca464c48d197a 0x289c25682cb078a) (w 0x40c464888f1716 0x29cc34245338cb6 0x186c33186651382 0x225c5ab84b7142e))) (q (q (w 0x32f442d888313fe 0x1b5453248c99406 0x12c423985d90dfa 0x3345c18b690972) (w 0x2e2c3308a2709a6 0x2234443886f108e 0x212c2698470819b 0x33250bc36d06de)) (q (w 0x14cc46482ef021a 0x134c23b4a2b804e 0x223c2998a2b0f0a 0x1f9a299c5331192) (w 0x1fc4464c8bb1672 0x2d1447f45338a66 0x64072837d0196 0x1e0c36189eb08ca))))))) (q (q (q (q (q (q (w 0x121c62386c10892 0x284426584cf09ae 0x1fec25b8c450e82 0x40c24688010756) (w 0x1fdc3b1810d0cb6 0x20243308c2f0ffa 0x299665288029457 0x9c299880b1456)) (q (w 0x11b453d45339312 0x1984617878910ee 0x24f24c4c89b113a 0x28ae1aa8357052a) (w 0x30bc1958a1109ba 0x224443b87890cc2 0x1fac44d810d1312 0x14cc402832b113a))) (q (q (w 0x283c0524533804e 0x1f0c1a18341000a 0x41434684cb188e 0x1984246882f0756) (w 0x20c24c4c7bf0e82 0x20cc3308989129a 0x9c29987f51072 0x25361c78b388a67)) (q (w 0x1b6a10fc21f07d1 0x280429949898ba2 0x29ce27d83568a67 0x292567c39f148d) (w 0x17c0328377187a 0xbec107828b025a 0xc4461b8305064e 0x2a6a193c1030cb6)))) (q (q (q (w 0x2b563458c2f0bb2 0x112430c8749090d 0x2c1e0cc812c8e93 0x292593c0b306b1) (w 0xb3c17d4b338682 0x260e242898285f7 0x121c31b83270f76 0x196c0818a110996)) (q (w 0x14cc01383ab0922 0x2da665e8782968b 0x2ffa5bfc005001e 0xd040968ba3831a) (w 0x2dfc0358bb18622 0xc0c416895696ff 0x2dfe5bf85328607 0x3409683030789))) (q (q (w 0x1ac18882cb16fe 0x32f43dd43038a66 0x2dfe65e8802878b 0x2dfc269838b0605) (w 0xc0e5a2848d078a 0x24141c5c065160d 0x1f2c18883410686 0x11ca583c3030a66)) (q (w 0x221c04dc4d30136 0xc0c58380e90206 0xc441c586dc8607 0x2d160c680a4960f) (w 0x2f6e02f838b025a 0x12d45538b290a05 0x199c4088b4f02b2 0x1db458385329023))))) (q (q (q (q (w 0x2a9e18187bf0606 0x40c41789751061 0x2a9e1818aa701d2 0x121c31b83270f7d) (w 0x196c081848d0756 0x2a9c26584d31062 0x9e29980270606 0x9a181c311198d)) (q (w 0x79c3ae40279402 0x1dc2193c2ed03ae 0x2a9e17681d703ce 0x2c1e3e7878b160d) (w 0x172594c38b1689 0xa9400b80c5079e 0xc4443086dd00ee 0xacc1214b458f16))) (q (q (w 0x12445a287ce97ff 0x40c07d81210246 0x9e0138533160e 0x4860eb81e7002d) (w 0xd041a18c370149 0x40c188838b0596 0x2ec2091c7d50cb6 0xc0412541e78f2e)) (q (w 0x3fc03583110566 0x1ac0f387970b5e 0x92e0ea8bfe83cf 0x48c24881e70fa9) (w 0x11d2013c0270a66 0x11fa091c4530192 0x40c1d589bd094e 0x1eac0218b3283cf)))) (q (q (q (w 0x40c097818d0332 0xd0438b45338cb6 0x14ce0f385330686 0x542583c0270ac2) (w 0x5c60b884f5093e 0x1412599c4cf15d9 0x2c1c3dd4b45885a 0x2dfa583c30b197a)) (q (w 0x1a92583cb070616 0x24b25d8c6d503fa 0x291c269897508ee 0x140a5ffc10d05de) (w 0x17740bb8811164e 0x1c5c550868f025e 0x2ffc3f083430682 0x112c01382ef021a))) (q (q (w 0x25d423b846d142e 0x291c1cf841f09a6 0x134c22589e9160e 0x1c5c6384811960e) (w 0x27a61a18341014a 0x79c4148acf1061 0x1db42b0802713d2 0x20c20f3c8110f7e)) (q (w 0x79c074810308f2 0x16c3b841e79022 0x24140cc812f0dde 0xd0c01387410682) (w 0x3363c080cc88f3 0x11e60f3856108f1 0xbf423c81e70f95 0x4c405d87e483cf)))))) (q (q (q (q (q (w 0x196c08184798266 0xd0405d80a48fcb 0xffa05dc1330262 0x3343f343ff80c2) (w 0x2992066c561197a 0x33416587e51402 0xbbc08682cb0fca 0x2ea066c1e7004e)) (q (w 0x1db44ba80e90686 0x20bc16587e51062 0xb2c3f2883109a6 0x2ee066802703ce) (w 0x1f9409983ff0755 0x33632d810310fa 0x5c02d82fd18e1 0xd041a181990dde))) (q (q (w 0x5a0f3c78b0dba 0x664377813700b6 0x1b741a0834307ff 0x15843e7874103ce) (w 0x2ee01380bb0f16 0x294408c13d13b1 0x55a43ec07b1902 0x1dc4482807b031a)) (q (w 0x15324ecc8e9141e 0x12b44ec49e997f6 0xd041958cbd144e 0x9c32d82cd0a66) (w 0x285e5bf888693b3 0x1443e49d993b2 0xb341a088e90f06 0x202440186590206)))) (q (q (q (w 0x21f605d802713b2 0x129e4bf84a714c1 0x295c43e83c50f95 0xec44e0487d9402) (w 0x253444643b18896 0x115c643837691d3 0x20c41881030902 0x1a3424284cb09a6)) (q (w 0x1db401386611672 0x1fd405d88370cb2 0x280443e882f10fa 0x1b740f383fe8177) (w 0x1f3c1a183410106 0x2ee05d80270f16 0xe5a0f3c44307b1 0x25045f7896100be))) (q (q (w 0xfa21ffc1e50b56 0x33243ec03f0082 0x2dbc05249418622 0x3324a6c3410686) (w 0x4ca066c311004e 0xc44099497f807a 0xc440818c6893b3 0x17f2532c2150cb2)) (q (w 0x2a2449745fd8a6a 0x24be10a86590b42 0x2ea105ca650415 0x32f443140cd819a) (w 0x295c50b4a898ff6 0x2c1e0c68130959f 0x1dc2066c0cd159d 0xc1430982cf16d2))))) (q (q (q (q (w 0x85432c831100e6 0x184c074809a8c27 0x196443e8a65142e 0x2ec1888027019a) (w 0x250452b88308137 0x1402066c0bb004e 0x82c066461392d6 0xc44013809b0eda)) (q (w 0xffc44c409b8176 0x276402283bb0702 0x163c1cf847501d2 0x2224225831110ce) (w 0x33601380bb0136 0xc44066878b1299 0x250404d88911136 0x26c3e780270176))) (q (q (w 0xc141678016819b 0x292039c65900e6 0x3ec07f80170bfa 0xc4402f806500e6) (w 0x1ce10a86590f16 0x2994039878b10f1 0x9c04d80cd0f16 0x1ce05d83030176)) (q (w 0xe4404dc1f11611 0x33629987d48177 0x82e4e084f9076d 0x27b407a8bb10ad9) (w 0xaf406d899081eb 0x82c1be838301ea 0x28542388a2f09aa 0x220c2c8885b073e)))) (q (q (q (w 0x1f5207ac44b0f2a 0x3d4436820b9486 0xbbc3f888a3112e 0x227401380cd021a) (w 0x184c23240cd80e6 0x26c097837b02ee 0xffe422874a81eb 0x40c32c84b701ea)) (q (w 0x16c36e40f59142 0x1a9c07a83ff0f2e 0x216c3ca886d0b36 0xb3425387f11106) (w 0x3d632c889d0206 0x1b2a12dc65904b5 0x6340cc80a50436 0x96c3a580fb025e))) (q (q (w 0x12dc4e0837b0136 0x228429686590f2e 0x21b41d4859b0d4e 0x1f54441885b0f2a) (w 0x1b72105c20b112e 0x1bbc3a543ff8f2e 0x26404b819900b6 0x22843ea825b07fe)) (q (w 0x220c3ca859b0d4e 0x96e43683a910b6 0x96c033807307fd 0x1f5406680f50416) (w 0x1cc44e87f1004e 0x19c500880a80cf 0x6641ff406780e6 0x19c3ea8311026e)))))))) (q (q (q (q (q (q (q (w 0x1b12066c073004e 0x4c436c8b2904e6 0x13e42198467174a 0x28bc1de84d501d2) (w 0x21b42c7839f08e2 0x112c066804500d6 0x4344518941112e 0x220c3ca802705de)) (q (w 0x1f5403383110f2e 0x270207ac073113a 0x2e144508381096e 0x334035886d0752) (w 0x196410a8a65112e 0x22743cb802701ea 0xeaa013c06700e6 0x9c4474067879a))) (q (q (w 0xaf4073402780e6 0x115c27840738576 0xe045cd8926819b 0x82e40c881f01eb) (w 0x96e362829515e5 0x3dc36a86d916e6 0x108c2ee836d09ae 0x15b4160896f006e)) (q (w 0x236455488a91966 0x164c10583cd8406 0x82e1628027021a 0xe043a484b708c9) (w 0x109c10587e70fda 0x1f7a105c3af0756 0x2a9440f43ff89e2 0x10ce2c983cd1032)))) (q (q (q (w 0x10cc3f38aa50fd9 0x18ac17581c1084e 0x82e013810d0416 0x20d2219c5fb05d5) (w 0xb14066843301ea 0xebc248820b105e 0x3d6013831b024a 0x204c3f088e70799)) (q (w 0x129e2c883cc8417 0x82c246881b0fd2 0x1234418420b821a 0x9c07a820b1052) (w 0x77c066875481eb 0x1a8226ac2eb03e6 0xbac0e084f1896e 0x239c16284d5113e))) (q (q (w 0x2254446848d10d6 0x9c18d812501ea 0x11cc496881881eb 0x31044b7861911b2) (w 0x11de26984771542 0xbd452385670d1d 0x11da26acb6b0c36 0x13543f34533821a)) (q (w 0x14cc2fdc4d30fb2 0x1f6a299c02701ea 0x9c299880d18de 0x17fa299c0f509a6) (w 0x12d434782f503fe 0x26cc30d86670cd2 0x1fbc446882116d6 0xebc299885710fe))))) (q (q (q (q (w 0x3d423684d30922 0x115c3ef40f5804e 0xbac0f981df07fe 0x185c5cd854c87ff) (w 0xa5436045338d1a 0x1a2c37e83591696 0x185c29184b509f6 0x133c1c0854d0d42)) (q (w 0x14cc5cd85fd89ae 0x166c40a880f0ece 0x204c1ff881f0702 0x49440d8819091a) (w 0x5f40c28cae87ff 0x25bc28082f505ee 0x7b41754533963e 0xbdc06484668c27))) (q (q (w 0x2c6c3528b73089e 0x13c406687508d97 0x33439e44f18382 0x2ae430981db09e2) (w 0x3343b844f185d6 0xbac278861303b6 0xc42528c1e89e3 0x1d2603d8157029a)) (q (w 0x13c6092848d09e1 0x1aec02b801b1661 0x5f40c281ff0d62 0x165c1ac82330476) (w 0x21e61c4854c8d77 0x3dc17b861f16e6 0x1ac436080c70dae 0x7b40ed84d70eba)))) (q (q (q (w 0x1aec14a82931422 0x212c3c288730382 0x224c1d782eb0b2e 0x4342788491110e) (w 0x108c54743ff87fe 0x25bc34786671632 0x2dcc17a44f196d6 0xc6c47283fe90fb)) (q (w 0x9c18d82c5004e 0x1c4425a86fc87ff 0xe8c33386691366 0x28a45238aa1083e) (w 0x168c2bf492d88da 0x1a3c0fb839d0bae 0x186c30c82f508e2 0x24b440c84d316d6))) (q (q (w 0x15fa4a0c3af0ac2 0x119a4a6c5d703ee 0x3c45e945338a66 0x1dfa4b5c2f505ee) (w 0x4fc06a814d0c5e 0x3d401389408eff 0xffe1ff846d0922 0x250601388e50635)) (q (w 0x1a2c13d86ed0411 0x148c2928cb31386 0x153420384af0c2e 0x8261c085510d42) (w 0x8422786cf01c9 0x822376c4651386 0x1f9c3f685951736 0x25042b087e30fba)))))) (q (q (q (q (q (w 0x9c18d87d901ea 0xffc3f4848d0fc2 0x826013831b058a 0x11b449683af0921) (w 0x15841ff87e70412 0x20c3e1420981ea 0x49416280cd0c26 0xbd40ff85e087ff)) (q (w 0x2a844b7868f0cce 0xe8c385874709a6 0x20c41d78941948e 0x1f6c41783ff0922) (w 0x3d42b08209101a 0x1a9207ac0270636 0x3dc36a86d904b6 0xafc16081610bba))) (q (q (w 0x23646378aa91152 0x184c00b42098406 0x124416280cd0106 0x147c0e0854c84b7) (w 0x32cc25043ff85d6 0x80c2c88c6f1552 0x12842d1889a8943 0x6e45b248a98fd6)) (q (w 0x29e20dcc5810af6 0xa4c34585b5070e 0x186c39f854d052a 0x25bc17a8cb30466) (w 0x101c2a8499185ea 0xf0c578855a9367 0xf0e296853b0af6 0xf0e1e1862b11c9)))) (q (q (q (w 0x26464fe81c11321 0x1e24427857f03ee 0x30624ecc4a11136 0xe7451782f11846) (w 0x128444d844b13b2 0x27660fb868b0bae 0x184c041877f002d 0x26444ec862b05d6)) (q (w 0x1a2c2eb83c31132 0x226c3c4884f0cc2 0x22a43f588330942 0x49412d848d1122) (w 0x2074444831b0252 0x5b21e1c0f5004e 0x128444d83c316aa 0xc6c12d848d1122))) (q (q (w 0x9c40e87eb024a 0x32f440c40f581ea 0x407b41258fe6 0x1b0435886cb0dae) (w 0xe5a000cc45169e 0x23a4404425b83e2 0x11b408683c3879a 0x239c01381250922)) (q (w 0x82e1058894824b 0x2232365c4771259 0x123410586cb08ee 0x9c0868125075e) (w 0x82e65e87f2824b 0x1ab436bc6d101c9 0x7140e6844f0eff 0xe0435089b708ca))))) (q (q (q (q (w 0x22a616980cc912b 0x272c1fd825b1271 0x16d4403871b0b3a 0x1a2c44a85c1099e) (w 0x198425b89f31422 0x1d8c3fb87fd0ff6 0x96e092810d197a 0x185c1b88ac1167d)) (q (w 0x36c07184b5095e 0xe044f186a10a9a 0x27241db43fb8396 0x1c6c217837d0b3a) (w 0x1a2c26785d70b6a 0x1fec33089f31422 0x23a629d87f70ffa 0x96e12d859b1511))) (q (q (w 0xd645c984fd0d19 0xeec1db822d085e 0x13f66228b4f0d92 0x20644008b8b044d) (w 0x285a12dc02704b6 0x26461d78561125a 0x2642186c30d0745 0x6142784991891a)) (q (w 0x15dc452871903fe 0x134c5b586670cd2 0x2004423886f110e 0xebc24689911032) (w 0x9c092856104b6 0xe744fc8a0c824b 0x175c55189b10a0a 0x28443458b4f0b6a)))) (q (q (q (w 0x20d433084b713e6 0x1244414859b0d4e 0x20bc3b588251056 0x7dc51f883710b2) (w 0x20c212dc57703fe 0x96c1d7848d1282 0x20343fa882f147e 0x496013810d024a)) (q (w 0x33212dc4b71129 0x324c09240cd81fa 0xb4c066412581ea 0x55412888b0819b) (w 0x1ec137827102ae 0x1db406687c303e2 0x4144f985c10106 0x94441346a78cc2))) (q (q (w 0x1fa42fd892c9163 0x25063f383af091a 0x33404181ed0e85 0x124465e87d705da) (w 0x4943ed87e71282 0x89a092c0f5004e 0x23ec00b44918656 0x250617681ed03b6)) (q (w 0x1fac07a8491100a 0x4944198027103a 0x13c40c283f081eb 0x134c5b6412583fe) (w 0x26c63ec87e91323 0x272601b803905e5 0x1c624ecca310d15 0x1c665b586670cd2))))))) (q (q (q (q (q (q (w 0x1f4c521cb550fa1 0x1f142cd83cd112a 0x12dc52b87cd091a 0x1eec3ad87c10f96) (w 0x9c4c1810d0f7a 0x5f460543cd81ea 0x3d41e687b894cb 0x3d43e780f50f7e)) (q (w 0x11c41f8868e81eb 0x186433386691452 0x27521e6c4d316d6 0x18ac62443f18406) (w 0x20c30987de9513 0x32f43f982c5019a 0x9c40c87bd1036 0x18405d4a8f94ae))) (q (q (w 0x2f4c26b87188177 0x36c071829506a6 0x15dc0e589e30d76 0x217c3fd8869044e) (w 0x1dc238cc9c91076 0x324073891d0032 0x15dc06689e303f6 0x2004445888d18da)) (q (w 0x43423684a7108e 0x184099491d9392 0x3343a080e90eaa 0x136a099c80918da) (w 0x25bc34584cb0bae 0xbcc17b81f70c36 0x1b5407b44db8cae 0xf0e47383c2959f)))) (q (q (q (w 0x14b43fd859b11d1 0x4341e18657197a 0x124440043c388da 0x20244228bec91d3) (w 0x23a41e18cbd0a76 0xf0e086846d094e 0x32f43fb825b100d 0x1c664e48ab90e32)) (q (w 0x136c0748b070f55 0x1c640998657074e 0x43423684a701ea 0x9c18d83c3123a) (w 0x17fa099c8c9151e 0x19a409243c3896a 0x11dc2bb868f0cce 0x134c4528c411542))) (q (q (w 0x49651488871002 0x134c4ba8c570799 0x3d40868125142e 0x4cc54780270636) (w 0x5dc14a8358824b 0x1a3c13d83c2879b 0x199c33485770762 0x134c2fd892d16d6)) (q (w 0x1f743f387e90fae 0x2a3c0138133024a 0x2dcc3108614824b 0x311400086c105ee) (w 0x8b461a40019392 0x13ec27c8359052a 0x7fc0fd80010267 0x7b43aa40018842))))) (q (q (q (q (w 0x3a426d44f9931e 0x226dc3a714c2 0x60ff81331636 0x27e41758c7f0d89) (w 0x3dc23f86d9073a 0x186c16080e90d16 0x11b400082f505e6 0x135c21084cb1392)) (q (w 0x8e457980568003 0x2d2404281ff0d6e 0x1a2c2e185ff0d46 0x19844f984fb8b8a) (w 0x2ae4000883b10d2 0x133c210846d094e 0x27cc2cb84fa8003 0x136c42b889f0cc2))) (q (q (w 0x10842678001075e 0x129c1628a110996 0x6213810d08da 0xadc31b8a2505ed) (w 0x2a3c07a800089f7 0x129c4464001824a 0x16d42028a9a8bf7 0x1cfc0ff868b0a9a)) (q (w 0xbdc179861b0c3e 0x2a6c5c989588c2b 0x7fc09984fd06fe 0xe121bfc4d705ea) (w 0x1cfc345854d0b6a 0x186c30f82bf0582 0x1204224837e89fb 0x7fc09980e9188a)))) (q (q (q (w 0x11b427e82f505ee 0x4ce26b84cf0996 0x284426584fb11c9 0x2e6c099437f8cae) (w 0x132c26d84fb10c6 0xdfc65c888b1422 0x21bc2fd85610cae 0x4340008781108e)) (q (w 0x11b40928a8f01ea 0x4ce0e688788003 0x3a423f839d0ad9 0x14842c682031552) (w 0x13ee31584fa86ff 0x33404186130e85 0x450884cb09f6 0x60928a8f01ea))) (q (q (w 0x199c36583c30761 0xec6347868d0cd2 0x165c09983c30a65 0xbd40ff83b11126) (w 0x185c30c86670cd2 0x1a34637896f0d1e 0x31c3ae43b19452 0x1b644c781ed01ee)) (q (w 0xa5414986150d8a 0x28a40e085fd0d76 0x134c26b84211392 0x134c44989fd0b2e) (w 0x9c08684270762 0xec60008125151e 0x15345a584050bfd 0xbac23b81c10a96)))))) (q (q (q (q (q (w 0x19a465c888b058a 0x1a3c21386170cce 0x211c44384d31542 0x4092810d0762) (w 0x9c00089b1004e 0x166c44a8a428003 0x132c3e984db0f8a 0x329450887cd094e)) (q (w 0x1f2c4c183c5096e 0x43dc875b0f82 0x607a810d151e 0x22d2092c1db1285) (w 0x2dec17a43b18166 0xf1613b82790787 0x33435384330fe9 0x132c269883109f6))) (q (q (w 0x20bc013880d1422 0xfec12d44338f7e 0xdfc41b84db1052 0x284426584d31062) (w 0x43421988350b2e 0x9c406876b104a 0x80c4aa425b905e 0x1f6c07a825a86ff)) (q (w 0xe745c840018002 0x80c2c8856f11c6 0x4fc62a801281eb 0x166444a425b85a6) (w 0x51e0b7814687f7 0x2a520b7c0610061 0x113c07b443381b6 0xe442af44778896)))) (q (q (q (w 0x289c5398b6a894f 0x10c435a44fb8cc2 0x159c2f085ff0e9e 0x11c4347850304f6) (w 0x199c33482f5114a 0x134c5b5861b0c32 0x13f64c888028863 0x2afa0a3c1470651)) (q (w 0x128410445038cc2 0x66437542098b22 0x76c00b80d3140a 0x18dc31782eb03da) (w 0x124440287cf0f16 0x97442a84c281a7 0x14ce0a6815100fa 0x5c09f80d5023e))) (q (q (w 0xb1404189fd03da 0x20143e7878b1282 0x9c40e80d30922 0x600088330fd6) (w 0x1fcc069c3171925 0xa6e14d8c7a8bf7 0x17f621184210d1d 0x9c230ac0db16a1)) (q (w 0x8c4ec46a7854e 0x1b0c36280e504f6 0x32407b86d50db2 0x9ec36246b78bfa) (w 0x186423b868b0db2 0x11de2fe86b708ce 0x1eea35bc31711d5 0x135449646bb81a6))))) (q (q (q (q (w 0x23ec19344d589a6 0x9643e14327862e 0x24243fa891b11f6 0xc5c47d8aa684b3) (w 0x38c4a446c39002 0xd6405985048d97 0x9ec2784719830a 0x291c3478185073e)) (q (w 0x134c21884d5114a 0xb7a218c5fd1392 0x9e41d844d581b6 0x8621d8c3590a0a) (w 0xe243bf421989ae 0x188415f846708ca 0xbd423b82f689e3 0x134c2188b9488ef))) (q (q (w 0x1c6410c84768863 0x10c41b589c088ef 0x1a8223bc9c908ee 0xc5c105468f8b2a) (w 0x32f45be87f28417 0x201a105c80d0416 0x13c41bd805f0136 0x33404184650f06)) (q (w 0x12dc23b86210582 0x4343dd87630fee 0x1a9a23bcb7d0137 0x1f0c353c07b03c6) (w 0x1a342698831019a 0x1efc4f985c10106 0xc5c23b44d38cc2 0x26e1058cbd0136)))) (q (q (q (w 0x28a42188327142d 0x9c269820b0136 0x3004052409b8002 0xcac361420b96de) (w 0x26c40c882f09f6 0x24f204dc001004e 0xd5c13b80af02b2 0xb24174432786aa)) (q (w 0x23ec09082ec8863 0x11de40283170243 0xcac42c8327177d 0x21dc0868477064f) (w 0x9c40e80010f12 0xe8a000c09b1066 0x9dc11e409b8e22 0xd541ab8577015e))) (q (q (w 0x1460288bd2847b 0xbb204dc09b145d 0x134e18b88fb1856 0xd345c180e30479) (w 0x27fc15c84d513ba 0x12dc441885b0f2a 0x19dc31144d59072 0x1b443568afb0a4a)) (q (w 0x273c4e0802301ca 0x33427888970896 0x22843a58597018e 0x20c17588e503da) (w 0x216c3ca810d0faa 0x202c26987f1058a 0xd541498b2489e3 0x1a143318665080a))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c5198bb71706 0x12dc26987f109e2 0x227444784d51016 0x441c80271046) (w 0x2164064823c8003 0x133c34640278042 0x26ca269c669047b 0x26b43d144d58806)) (q (w 0xdbe1b7836b108e 0x1bbc0ab807b0f49 0x13ee46887ac89e3 0xf921d8c3b10d15) (w 0x26b411f80251432 0x188425984bb05c6 0x38416f866114aa 0x1ec443b884f0f12))) (q (q (w 0xf96000832b197a 0x1eb44448b8b11a1 0x1cba1f2c00107ca 0xed421a80590d7a) (w 0x141408e80ad15be 0x1cbc585405988d6 0x251a1dac6b51536 0x441987a101c2)) (q (w 0x2adc64c81ba8cd3 0xeac47841bb81c2 0x16742d48447092e 0x1c6c2af8a6d0b6a) (w 0xdec2a38405106a 0x27ac23588310892 0x27cc2e08bab156e 0x198407088251056)))) (q (q (q (w 0x20cc3d0882f096e 0xf9441786690382 0x7bc57043e58002 0x19a656a87b4888f) (w 0x1a82356c2890be5 0x16a430346bd8b32 0xefc2c783a48e5f 0x2dcc58743b98772)) (q (w 0xf2c1e386068e7f 0x196c17d82cd092e 0xbee1908c92859b 0x1a2c6098ad50991) (w 0x1d8c28284010e32 0x134c50886610fee 0xec21e5c79d0306 0xf2c4f943b18432))) (q (q (w 0x1d3e33084b70797 0x1a3c2e28b4b0769 0x16d447287b30b2e 0xb1434587190432) (w 0x1e6c33084b713e6 0x1eae3d487a30eae 0x27cc2e08b450c11 0x198434585d7096e)) (q (w 0x1eac5c482910306 0x41f2869f0e9e 0x1fa62e2867c8f57 0x19a241dc5c30cf9) (w 0x23943d98bdd0b8a 0x284434587190bae 0x12dc4f985c1058a 0x19a63d187570cc2))))) (q (q (q (q (w 0x12dc34684210761 0x19a40c18ae90cc2 0x1a7c3a787ab044a 0x12021d8c00107ca) (w 0x1832240c457020e 0x7c44c446698ba2 0x1eae06f8adc8e9f 0x2116472863511ad)) (q (w 0xec207cc03701f1 0x11aa1d8c68706a2 0x26ec1d846ed8dda 0x215601683968763) (w 0x198425b83b10795 0x1a1c1a883e50002 0xf2e1f982f28763 0x1f4317845904b5))) (q (q (w 0x4fc39c8c4301aa 0x1ce60ef895a87e7 0xa541668a791121 0x14cc0bb83590522) (w 0x7b45a58017027e 0x17142da8ae10382 0x1e2c34383510b82 0x20c2eb884f0f12)) (q (w 0x109c44c822502da 0x15e42e58a6882db 0x5040d780bf04e2 0x1ec0de8157027a) (w 0xd441f9801703da 0xb9a05fc083058a 0x12b4140816d0642 0x1a7c11282c5017e)))) (q (q (q (w 0x1a2c2eb868706a2 0x201433087cf1422 0x1a1c00083b107ca 0x5fc36040bf86a2) (w 0x2fc4ae87ea82db 0x1a1c1a883e5100a 0x76c3a140bf8762 0x2f8a0d7c1e103da)) (q (w 0x16bc48342cd8896 0xfce1c384648763 0x4c409b80ff0e2d 0x622098c48f0ef6) (w 0x306c0524085810a 0x91209bc5af0566 0x16bc15981370426 0x216623182e2826f))) (q (q (w 0x2cdc1ab815b1455 0x22460ac802690f3 0x96e12d86710025 0x96a44ac4bf0982) (w 0x1dc37588c98ce6 0x310c0a888e380fa 0x7b43aa813f112a 0x160e3a0858313fa)) (q (w 0x5423a0c0530471 0x1e0a474c13f112a 0x55c0a8807b027e 0xf5c0a948eb8106) (w 0xdac1b8854891e3 0x24260bc8b0c920f 0x150248dc15b1279 0x1ec413814d027a)))))) (q (q (q (q (q (w 0x2254549878304ae 0x67447584bf0982 0x24763b287bb0106 0x160e16285830fa5) (w 0x24b6621807d04b5 0x7b43ef893d912a 0x25063de808313fa 0x12fc0a881a10dd5)) (q (w 0xb144a086730282 0x24f40d749418ed2 0x319a49ec7b913fa 0x24f40d784bf08b2) (w 0x317a49ec7b913fa 0x3124a1c4230842 0x250c439495980b6 0x4c0058a1e9287))) (q (q (w 0x5b60bc816c92b7 0x232a4c1c5c10c05 0x19cc3b2878314be 0x1fa625d87e89197) (w 0x262647584c11525 0x26c60ab807b0e85 0x13c243cc8790d19 0x2b1c56844f198fa)) (q (w 0x9e445b49b39592 0x1a2c1aa835709ba 0x29ea45bc6611422 0x13dc45b835504f2) (w 0x22de330868b017e 0xd5c46288910699 0x2dcc17b489198da 0xaf615e82de93b3)))) (q (q (q (w 0xb0c58e49dd81b6 0x28614280a0940b 0x303a142c65116e9 0x196c2404a178ca6) (w 0x15de06085768903 0x27524e8c69d13a1 0x192c16649d58c96 0x287e18588fa859b)) (q (w 0x27ea45cc6991171 0x169c03149fb8182 0x169e1888ba880c7 0xfc2125c00f0495) (w 0x16341bf43f18c9e 0x16360028bda86ff 0x316a3a7c0050e9d 0x16844e34a258106))) (q (q (w 0x28a61b88b3e938f 0x89a521c03b1669 0x30424842278182 0x128632384a0948f) (w 0x25aa26dc64909b5 0x2c7c1da46478c9e 0x169e32a85a6876b 0x271a1bfc64d06fd)) (q (w 0x16544c0496b8cb2 0x13c604184f09303 0x3d24a0c9410f79 0xb6c01340f58c9a) (w 0xd54057891a804f 0x25bc17b464d86ae 0xbda0aec15f02ba 0x57e0ac8ac50c36))))) (q (q (q (q (w 0x2b6a48dc1071151 0x1c7a4b7c00b002a 0x2dec4eb471f87ae 0x17142a449c78c92) (w 0xec01c856c94d3 0x1f0453c87cc94db 0x163c2c4886894e7 0x2a3e0f982e894f7)) (q (w 0x2a028c04b00a1 0xdca54ac4bf0982 0x25341794aa1805e 0xbaa4a6c0ef138e) (w 0x174c58249c78c6a 0x2f244eb4aa78872 0x31d406b8a1a957f 0x109c4014a1b9766))) (q (q (w 0x2b7606083e495ab 0x15a255fc0ef157d 0x286a56fc5b50a4e 0x29fa484c9090656) (w 0x23c2470c07711c2 0x101c25e4a1b80fa 0x101c24d84c895c3 0x157a264c979144e)) (q (w 0x3a449b4af18b9e 0x151c5a549378996 0x2c1e25d871a960b 0x1c6a584c1e10641) (w 0x8144f24b0b8b6a 0x81e17a82f7040e 0x2c363dd819d11d5 0x1a324f4c1cb13d1)))) (q (q (q (w 0x2b3656086fd159a 0x21660e5885913d1 0xd4400080bf0f59 0x1e9258ec63d0d0e) (w 0x22ba592c00d000a 0x1dc256814d14b6 0x15041eb80a509e2 0x20c1a08343164a)) (q (w 0x13c63cc8661163a 0x198431e8879116d 0x13c2593c32b14b7 0x1ec63c4b299402) (w 0xd04098805f03c6 0x130444a83110f06 0x1eec586891d0106 0x13c458e8b290eca))) (q (q (w 0xcac42c8a268263 0x1be40c444f18b2e 0x9e40578ac5052e 0x626345835506ae) (w 0x13c431e86610656 0x1be658e84f70262 0x4c2326c2790c99 0x1be43c6887b164e)) (q (w 0x301a098cb1d09ee 0xe042ca898105b6 0x1244649879c85b7 0xd4411283210c7a) (w 0x2342ff44918f3e 0x25743ce46f9959a 0x18f427b83270f36 0x1e7c24887a90eae))))))) (q (q (q (q (q (q (w 0x32143ef4327963a 0x6743f9808311d2 0x28aa248c7bd09e2 0x18f459b835702be) (w 0x2a7a0afc9c90bfa 0x13c631e820906da 0x17fc370808506b1 0x136426e86af1692)) (q (w 0x12cc59540858bfa 0x1a2c04286f88dc3 0x19ec48346f98c7a 0x12a437086f91636) (w 0x1a2c3f48a110702 0x55a37cc63d0cc2 0x10ac39e807b152a 0x21ac0ce808311d2))) (q (q (w 0xf343604a2b8f8a 0x188c2568b730aca 0x148c2ed867d0266 0x112c26e80850b86) (w 0x132c330868b0fd2 0x13c437c8a2b1422 0x165c0af85fd1392 0x15921e6c4f70c7a)) (q (w 0x1f340ce842b129e 0x24742c184db079a 0x123c50884cb044a 0x13c452386f91456) (w 0x165c0af85fd1392 0x212a1e6c4f70c7a 0x241c26d867b1382 0x123c1e6836b10ae)))) (q (q (q (w 0x284426586f91456 0x272427884f702be 0x124431e85970bfa 0x17ea0afc327163a) (w 0x18f41a888b7195a 0xc9c3ec8767102a 0xd521e6c13102be 0x17f4508868b0c9a)) (q (w 0x13dc330863d1392 0x19ec58d86ec8923 0xe044df8aa50dc2 0x13c649e87d689bb) (w 0x242a2b2c0d30ff5 0x15b449381f70382 0xec462c839d06f6 0x159424785af00d6))) (q (q (w 0x14842ec84dd09e2 0x198431e87e90656 0x16bc18b89328763 0x10ac57a44dd80d6) (w 0x21425f84c109b6 0x1fdc3dd8b0d1012 0x31641bd84a909ba 0x13c424785af00d6)) (q (w 0x132c1d886f91456 0x17f4508868b0fd2 0xcac330863d09ee 0x10ac54940858922) (w 0x2c3440484bf0982 0xec619584dd0f76 0x20c4d088e91361 0x1fbc3dc842b033a))))) (q (q (q (q (w 0x16242ca8a2b0762 0xc9c58e8491010a 0x2161e6813102be 0x55c25f84c117bd) (w 0x10ac474875100f6 0x1ecc3e8819d0106 0x214c104889f163a 0x1e3443d8131103e)) (q (w 0x201a0afc0850c7a 0x1ecc248832b01a6 0x21440f815f0fda 0x1dc2042cb1d0262) (w 0x200404188e9190a 0xd4433088791716 0x6743c0886f09ee 0x18f458e87ad0f96))) (q (q (w 0x18f40c44131810a 0x4c458e84f702bf 0x2e2c36141898cc2 0x1f9c3d683510312) (w 0x2bc2042c0850262 0x13dc52d4131871a 0x6263d48757163a 0x8261a884271875)) (q (w 0x57a0c4c0850312 0x57e58e84f70cc2 0x25e2193c63d1581 0x21e43b7868b1616) (w 0x21429d8b1d09ee 0x12ec25986610c7a 0x57c3308327144e 0xc9e5c6855682bf)))) (q (q (q (w 0x23c21d8c41310a9 0x1cba1e6c263053a 0x273c5694413887e 0x1b144d987370976) (w 0x2fc27b8af71592 0x124631e86611582 0x684375807d1191 0x4fc44a88eb1886)) (q (w 0x53226dc76505a6 0x1d3c09e84f18322 0x20c26d878300f6 0x109c05f832b0f76) (w 0x176424845658c7a 0x19843458a11185e 0xf5c52745fb8c7a 0x1ec138829d0a82))) (q (q (w 0x1d9405f84db0f06 0x23c2326c63d0106 0x232c194807b050e 0x1bb631986370c52) (w 0x12b40a0867318ce 0x172c2e9867d1526 0x2844265864d0b82 0x1d94330863d017e)) (q (w 0x1504458464d8106 0x5540c883d70282 0x1fca37cc76511d6 0xa4415689970dba) (w 0x95c21588271012 0x1be425f84c11526 0x19340e081f500f6 0x201c3dd87650106)))))) (q (q (q (q (q (w 0x18f411280bf0656 0x136c3c1464d8aca 0x136e04182a712a2 0x50404187650dd9) (w 0x132c50846ed8ce6 0x2a4c25686ed18ce 0x17042e585d30cfa 0x18f43dd866109b6)) (q (w 0x18f405f88bb0656 0x7b436d44db8c9a 0x210a326c00500f6 0xbea36dc2510e3e) (w 0x1b6c13680770dba 0x193411283510a82 0x153217dc13f027a 0x12a451489c3121e))) (q (q (w 0xa5411d46f98dc2 0x2d2c3ae8a79009a 0xf4c2e185470912 0x118c39e8281087e) (w 0xf437c837b0702 0x2b0405f810d05f6 0x37c06c868b1422 0x1fa42cb836906ea)) (q (w 0x136c09e864d0ea2 0x19842b2813f0106 0x4fc32687070c7a 0x1c7e04184db027a) (w 0x10fc1e985110c11 0x1fa437c83810e7a 0x1d441b482910b2e 0x1b4574835906ea)))) (q (q (q (w 0x1dc0bb825b0736 0x5540de815100fa 0x159405f810d0e3e 0x175c56082250106) (w 0x36431e86610d16 0x974175451181be 0x50433981550652 0x144626d82c50a22)) (q (w 0x318c55385a30731 0x10ac17d871f87f2 0x4f409f864d0eaa 0x175c04180bf0282) (w 0xbee31e86610d16 0x6840c888430d99 0x168c39e46cd82a6 0x18940e0857b153a))) (q (q (w 0x18961ba832904d2 0xc8410e89f10b09 0xdd4128825d0dba 0x1cbe03b808306f2) (w 0x150417283430641 0x1b34397862504c6 0x89404182c506f2 0x1d54215871f037a)) (q (w 0x24b40de80830ea2 0xdd4020858484c7 0x18a422c83770b06 0x6f41318c670c66) (w 0x144455985fb05f6 0x284434584cb0bae 0x18f405f8351021a 0x198404184db0aca))))) (q (q (q (q (w 0x323c33d846a84c7 0x23a217dc5950702 0xb140068c4311c6 0x14440d782ea8a23) (w 0xb1431e80bf0bf7 0x95c1fc88428c4b 0x2fbc1538269119a 0x4fc32681af0e86)) (q (w 0x98c3128141027a 0xf4a131c08309b6 0x143c285814d156a 0x10fc57782910c12) (w 0xe045a5873d0922 0x1a2c2eb86f90a8e 0x326c3f485c31422 0x1c1c1ba87510b2e))) (q (q (w 0x20c2b2810d0736 0x2c6c05f88950982 0x12b414082251932 0x189631e86611582) (w 0x189403d84f10c99 0x13c626d863d017e 0xf4c23f80451441 0x182453c850b0eba)) (q (w 0x2bbc148829506a6 0x2d2c39e8491087e 0x175c37c85470702 0x170c508868b0996) (w 0x1d442cb8c9b0fd2 0x19341cd870706ea 0xa0456084f1027a 0x20c26d85650cc2)))) (q (q (q (w 0x2c6c05f88950982 0xe6e31e84ad1932 0x27f2278c07b04dd 0x2fc44a8625835e) (w 0x136c131839b0c7a 0xfe436e832084c7 0x1dc194867305ca 0x554162826504c2)) (q (w 0x89426d8351021a 0x9862e08281095a 0x4aa132c26513f9 0x32ac0bb85230a42) (w 0x20c1b486db02ae 0x165c2a0868b04ca 0x4fc0058bdf07f2 0x12ec1308141027a))) (q (q (w 0x198414084ad0966 0x136c2b2863d017e 0x4ae2e985cb0b82 0x170414084ad0bf5) (w 0x18f405f84db058a 0x98409f862484c3 0x4ae26d82630256 0x3152130c98f0ea5)) (q (w 0x321426d42638ce2 0x15b414a8a4284cb 0x12442ff81fd15de 0x151c4e18b4b0d56) (w 0xe04256867d0b86 0x116451486f90956 0x132c1328261018e 0x1f2424c8a110d16)))))))) (q (q (q (q (q (q (w 0x1fa43ad87c10f8e 0x1f442cb8c9b0cc2 0xb14131863d0aca 0xbf4190439b89b6) (w 0xca43178c9301aa 0xb141a889fd04ba 0x136c1328261044a 0x2f1c2a440d5821a)) (q (w 0x9763708a290a9a 0x1f4c3de88fd1551 0x168c28584570902 0xa54286860914e6) (w 0x2d2c2488aef0522 0x284434584cb0bae 0x12b433e85c30a8e 0xdec1c084190f8a))) (q (q (w 0x98406380d504ba 0x2fc1cd843904ca 0x1f043e384db058a 0x326c33087e90eb6) (w 0x18f42b287d10b2e 0x29cc244851481ab 0x1f4c5088c2f0996 0x29c05b85b30856)) (q (w 0x18f403f87c9098e 0x1fe21f86610eb6 0x1f4c24484a10f99 0x181c26585a30a2a) (w 0xd041478a110f7a 0x105c03c81ad014a 0x150431e835100fe 0x11fa03fc43f001a)))) (q (q (q (w 0x142c2d180c500ce 0x29743038a730a1e 0x1a2c26585d71696 0x12b433e85c31422) (w 0x2943e480a70832 0x9b40e0825104ae 0x1f1421f807f04e2 0x9742a0837b0702)) (q (w 0x31c0688143028a 0x3541328261001a 0x2fc08685971936 0x1d6c3e087c709b6) (w 0x19842b287d10fd2 0x136a033c63d0256 0x4ac03387b912ba 0xca412f82ea80cf))) (q (q (w 0x1f2433984db058a 0x98203fc5cb0ba6 0x1fc26d814504ca 0x19c2e585d30f92) (w 0x75c17540678256 0x346184813680ff 0x153206ac0690189 0x1984560412b9452)) (q (w 0x38447587ba826f 0x254436d82688287 0xa4445a81af0066 0x165c12e4145844a) (w 0x2c543a183690e0e 0x514092842700f6 0x55c0a8813d027e 0x2cf406c80df08c6))))) (q (q (q (q (w 0x170413c85b515a2 0x1a2c25684b30976 0x2fc3308a2712f2 0xd540578291026e) (w 0x18f41ab817902ee 0x50c568414580ce 0x12cc25d82790b6a 0x289c4bc868b095a)) (q (w 0xd5405781370cc2 0x18f41ab817902ee 0x28ca033c14500ce 0x23020a1c4bb070e) (w 0x5165af8969036e 0x23fa0d6c4cb0d51 0x50e5af8c090286 0x6de425878511fd))) (q (q (w 0x75e6498b0905d5 0x2e5a12fc5d30c99 0x60c56c42618c82 0x35213cc87704cb) (w 0x2e5c43940d58566 0x233a159c41f052b 0x6da17ec3d70982 0x313c40e41b790e6)) (q (w 0x2d7c460439b8fe6 0x12ae1eb89888923 0x2ba226dc4210565 0x25ba285c7890306) (w 0x1134233450d8026 0x14361fc850c8a1f 0xbf42b2c5e71159 0xbf61eb88cf097e)))) (q (q (q (w 0x14342fdc4c11605 0x10a42ffc6950bce 0x5dc162865309d6 0x22540a9462586ae) (w 0x184c03b875d115e 0x18943c388170106 0xa441ab8177058a 0x22bc299415386aa)) (q (w 0x14ce3098077119a 0xb140a9878b102e 0xa441ab818302ee 0xbf434a415386aa) (w 0x122445942fd89d6 0x183428c851b082e 0x239429c44178872 0x179c20b88ad1622))) (q (q (w 0x13ac34a82c506b6 0x1f3455681250ca6 0xd540bb829102a6 0xbf20a9c34906ae) (w 0x206c32987bd0ed2 0x105e468881c85fb 0xd540bb82910a65 0x23443c5881706ae)) (q (w 0x2ab41ab4533858a 0x54e0a986970a66 0x205c2dd843b0a19 0x1df434a85190852) (w 0x6dc568865309d6 0xbd40878277167a 0x12ec30d866305ee 0x5dc0bc817f095a)))))) (q (q (q (q (w 0xd545af86850cfe 0x1704162864306ae 0x1da417e88168a67 0xbf61a383490a66) (w 0x186c3318a0b11fd 0x19fc05381790976 0xd5c1aa8b5f0d0a 0x2344427878b102e)) (q (w 0x105c28582790c86 0xbf62e082fd04f3 0x170417e869704f1 0x29da0a9c66f02a6) (w 0xbcc20f84e104ee 0x280c0778abf0d52 0x125428b427988da 0x250440e42fd9602))) (q (q (w 0x5e40bf818304f2 0x19041ab835516be 0x1f420a9c15300ce 0xd140a9441791ca) (w 0x4fc44a851082a7 0x2fa41a4856489c3 0x13ac236866f0852 0xd5c0bb85fb0853)) (q (w 0x206a285c69709d6 0x2082288c803061e 0x3272299c809193e 0x2afc28b87f3095a) (w 0x112c1cf82610996 0x1fec64f88128a73 0xd5c0bb85330a72 0x43424a891f0a22)))) (q (w 0x1eec18787bc8a67 0x207a285c50b0a73 0x9e43f9881312e2 0xd545af817902fe) (w 0x14cc51188df06ae 0x1a5c28583a90a22 0x285c4f700ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,163423802697231364241838096388),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,1008895386771816544),(19,19607695129204326215243715266788630534),(21,125358017388681),(40,1582208708279871308746537518120969),(42,9740061028098951421956),(43,9740205143287027277828),(44,240188176051341563911030865924),(46,1044936279962296453),(49,69823436044571310682349701),(51,69824693149721),(54,756688309946753156),(55,4706014259377751952948559950749830),(56,900812294115631236),(57,207993875831552096154192756740),(63,99517749076131),(65,1335453),(66,125352848924696),(73,14942214005766452543494),(77,118479084213250051027828758),(80,100067035119783),(81,14647039066893768007684),(82,95668115996806),(93,1031434826123780229),(95,1008876143438897217),(96,974901),(102,118208037331091),(103,382836206641291283),(104,60755274759210546018631814),(105,12148088985),(106,515043811100873989199422914694),(115,207993875130454222513822023684),(122,67103352950386161659338793),(123,10256777031044749778962),(124,212949262803023434589264822288),(130,121501739647029),(132,819742003801809042),(133,117659959255191),(137,31434100668023791245598745),(139,38387896309773456107577364),(144,1008907483748835424),(145,531472589483319315),(146,129754520223907),(149,17282012691426659095524608977703845892),(152,1044961021390299300),(153,3837377684775725506565),(155,8523792463),(161,2048733843351985950409672221655046),(162,79327569584701403055800749858026997611026917022023684),(163,9224353919441487233170),(165,6493974563559125286965),(169,9408654675858032132121),(174,572022027553333275),(175,572003886282801176),(180,105558821044277),(181,1004400035360940166),(182,118477608307068424572575750),(183,7416473913328426647685),(184,9371954918367268421789),(196,684616968053465112),(199,869290396399935622),(201,869290396399902854),(214,1004350551364132889),(215,99516876472360),(219,529870376669163829950157144080),(220,609136625549358428175966994597),(221,1182071540368334500109677942478795286432129030),(222,120956816408709),(235,864791196161425560),(243,8560262138234951311496),(259,2393579372455478598790872412848132),(260,1031407881914130456),(261,534850852282905445654659661958),(262,70124191579785292424700040),(268,572010485164548127),(270,819750800968704162),(271,74357424237336548663902358),(272,1035927981732987047),(273,1035927981531652258),(275,292766964819337257),(282,4095645584566042001416),(286,572024230804987995),(287,69826236653621),(288,58336906516552384871137333),(293,6789163018732545753224),(298,129207985635491),(300,864784047455862836),(301,119860458922131),(302,141574247866755143292279379746247659274244),(303,923337440017752197),(304,51682885673030),(305,15772041370),(306,53331616079897),(316,171521920988424990549570633283803006836752),(320,8523710556),(321,1076457628526428294),(322,1148547113099509926),(330,7895737939986469216326),(333,96218610172044),(335,9445881511201578803369),(336,106114751643782),(340,1062955625938657425),(343,70125113998062017867710609),(345,963835197752254543),(350,32988905766931),(358,463922444504834121),(365,3984951630217771196469),(377,3691298838),(381,454910296508047380),(382,77379554490089514397335704),(385,100617462030489),(390,252561531298705554139634515972),(391,382838957366747161),(403,8707908163813707972808),(411,106115154182278),(421,140200014643334),(422,32989040255012),(423,1053962173263577112),(429,1148555359436939479),(433,1157554859559575692),(436,89070240825411),(439,10201096245),(441,887298196832829572),(442,109412279795844),(443,950348591616016516),(444,1022406185653944452),(447,495452590638030889),(450,2150185509078721673959301611405318),(453,6789163013784072274065),(455,1035933474257084469),(458,125358017413317),(459,112163609419908),(460,125357748953220),(461,67706561323956730593722393),(464,179226167279687),(465,179227241021511),(466,179227241136199),(468,14362935495),(469,15436677319),(470,15436792007),(472,13423386765),(474,172881056634402425068398018199786461724678),(476,12027664489611946131464),(481,572022031244517414),(482,572022027553480751),(485,2029362547031927889942),(486,68010194717943177571156102),(491,1013405584475791494),(493,8560302678878136598664),(498,9371954901322623270965),(499,14942340130748496445506),(500,1107986675685179542),(501,923326993851793540),(504,3800484190580187258921),(505,454914145604223053),(506,986377388634980484),(508,128657491853447),(509,2048751176628414411501050836221958),(511,8375637058860205514820),(518,1153052362061488304),(521,8781713154506988527792),(523,99517748969572),(525,74355727132375418844422291),(530,756693258285949060),(531,1876149),(532,9408852905719221371037),(533,1925351),(536,101167217803411),(537,50583239565331),(538,1513254010118275088),(547,1031429879932190872),(557,75566940541931965434445970),(567,110511455936657),(571,1008899235531980852),(572,74356907728502485467472022),(573,87971467518092),(575,999917878962077846),(576,999917878961954963),(578,105563585749045),(584,17613995142108063862293932303865397252),(592,572013783363805225),(593,87971467575441),(595,8707908163812029923461),(596,499958389490360388),(597,579423948506502451282207359028),(606,262472305979671137239970709570),(610,15034196124),(612,38387490409368233041166385),(617,69826908004443),(618,468429892825489444),(621,117655663714383),(622,110513066680473),(623,127558718431365),(624,123707206115475),(625,2555846082063747991168796903096350),(632,1062942981554937989),(633,1008928926708973726),(634,1144037465621479582),(636,1035927431171686502),(637,684600475311939644),(638,7896017181306113155124),(641,69826907758642),(644,50583239622676),(645,5172571582401860785499209229369369),(646,9224480051020600803506),(647,50583642480660),(661,14499618279578013556770),(667,59380138156092),(668,6715425576530815189017),(672,11879563398),(674,1148541612990931078),(684,1044961020786016365),(697,633895425966095133300089233584),(698,1144020417888829534),(699,3691421734),(700,140753461944465),(703,1071984270166769830),(705,126458938171494),(710,55617007930405251917725829),(723,9408663734191557648528),(731,923334692044013725),(751,1648386740300103782),(752,1648378493627318318),(753,1648386740300103726),(760,9076798002144061104275),(761,1144045712696983726),(766,1040463),(767,42540468498610615991511121767144095901),(768,12953190534),(775,10219793473103403728900),(777,12148162693),(778,46733808017427),(803,1764762774113129236898307928883204),(806,1062949028466237573),(820,1153049063325302960),(833,59380272431164),(839,454914145604149284),(840,382843355748802580),(848,3837377681477190885412),(849,14352044320389790793794),(850,14499438098204019703812),(851,129753714761861),(852,423386199433338905),(853,14647012050793696116740),(854,1144045712696983723),(855,14794766178158820032578),(856,14610172612439680614406),(857,1153061708111675568),(858,15089787958356128956422),(859,1031423832416919705),(861,92919202783284),(862,3726656680789190975524),(863,14351918195407746891782),(864,14462598659850004201478),(865,92919000891444),(866,14794640053176776130566),(867,3219773),(868,3763523139640452431888),(869,454910295165779973),(871,3252501),(873,3350805),(875,14757629459343813525508),(878,12282101894),(880,6107603012),(881,3318049),(882,3350817),(884,3252517),(885,9224173766109469737094),(886,68010194907119652231684148),(887,783714306697175187),(894,14499618272979467206722),(898,3350845),(899,89070240825351),(900,3691397142),(901,3252551),(902,3691421718),(903,10133889077),(905,3285357),(906,3285319),(907,905319193217540233),(908,53332488495121),(909,32947139744651717431099458),(910,3984965149811403948052),(912,436879402505281544),(913,3318097),(914,15053020595190753755202),(918,89070240825423),(920,9445795929614049476777),(924,1062977070777671843),(926,900808995714924616),(927,65300718810405818587379021315311714308),(928,3837251556495415623705),(932,8264880023332235313285),(933,1144003375592931454),(935,125904685727877),(936,1026909785281298532),(937,89070912028804),(938,1035916984536039526),(942,963859390498111574),(952,89070240825428),(954,126456052408487),(957,1013405584475758726),(959,163423802475811881415342080004),(961,810737003167514676),(978,729666712316706840),(981,382828510462550021),(993,864780198695960640),(996,128657491853468),(1007,819744202422255670),(1010,7969961814929763090585),(1012,67076987985997),(1020,981896881839104064),(1023,140200685731974),(1032,87421711753356),(1035,17113940102),(1043,8043591160838724321420),(1046,11879587974),(1053,67077390770268),(1054,148380726074083323128878091581093799051268),(1056,12953460870),(1058,15571132597),(1060,12953493673),(1062,128657491853396),(1064,119860459036756),(1068,31435797971164746488389673),(1070,1026913084486623269),(1072,100616656674969),(1080,9445602261084834889862),(1082,9408879927316784357544),(1084,21103969179240051355144997085563256838),(1086,118781315506006526395465732),(1088,633902378359527612239668691078),(1090,9408879919619665952902),(1096,2576158197089522239056140493561862),(1098,123709890470035),(1106,53332152868895),(1107,64877830266918),(1108,118208037306515),(1109,69822255308815611099938950),(1111,129754184507532),(1114,23575861470592067547824134),(1116,1148524020200898694),(1117,810740296265998376),(1118,797228950245154852),(1119,11878801468),(1120,2150158270771006118228631549427716),(1121,9445881510651823202480),(1122,32989040254996),(1123,77077212341178725563400278),(1126,1062946280089821329),(1127,9445746397716004733073),(1128,53330676514841),(1129,729669461095850068),(1130,127558718603428),(1131,127558718603445),(1132,56628540227625),(1133,8523301091694068703366),(1134,1026904284635504661),(1136,792723705109389457),(1138,15369412786),(1139,126457260343401),(1140,123705796829331),(1141,990890884806713396),(1142,12349513892),(1143,123708548112408),(1145,1153049063324942481),(1146,35667370430758769427669033),(1147,572010485164728352),(1148,9076870067985375895718),(1149,12349513875),(1151,2150158270771006118235229424582662),(1152,8449514108801221181593),(1153,833265447134036008),(1154,95668115996756),(1155,59380608049219),(1156,1582191376817016094061834648363014),(1158,8449514106052442112136),(1160,8707908161613006905520),(1161,125909182521537),(1162,47834460618772),(1163,8302007716801951219848),(1164,125906430894243),(1165,118209782194323),(1168,9408947490659057287334),(1169,30240126828564),(1170,574469467638996418572978274436),(1171,56631627382820),(1172,8412580045369423429668),(1173,70126220906306276448059542),(1174,120960910074003),(1175,69823915515782244624121992),(1176,1044936279962452104),(1178,12349513891),(1179,9076820519591300816919),(1180,1062977070912282820),(1181,70126146975197199200444552),(1183,382838957232504857),(1185,117656267997263),(1186,819750800968704165),(1187,436895896656183316),(1188,454892702778163205),(1189,140202765713462),(1190,70126220825193096992448537),(1192,1062946280425365637),(1193,53332018757652),(1194,4353927054535982620710),(1195,7416419876731041923208),(1196,62870636594534725597626501),(1197,1053962173263970376),(1198,1482921),(1199,8523395679382683590806),(1200,127558718357668),(1201,127558718357673),(1202,8191327264457341984921),(1203,77379554490086765215948960),(1204,6174507059),(1205,69823915515782244624154758),(1206,725165861937872960),(1208,3726625148993857298457),(1209,468414498119122961),(1210,51682885672982),(1211,4362215433),(1212,8523710524),(1213,62870636635070970534658181),(1214,59380540940324),(1215,972878684850667655),(1216,486444290798067748),(1217,1153052362061512813),(1218,129208187396292),(1219,10805059644),(1221,140204578537635),(1222,900805694293991495),(1223,1482915),(1224,69825498636343),(1225,382838957232390169),(1226,3800358072196287201288),(1227,3800484172986323378212),(1228,486445941139144740),(1229,64874877435911),(1230,1040457422434017446),(1231,8781695141208057897161),(1233,8560320698774203957381),(1234,328785314464317460),(1235,35667149065323534627561513),(1236,1062962223813787805),(1237,382835108740366361),(1238,382851052867067929),(1239,8707903660214080315556),(1241,17614197983535865760860709009420877840),(1242,328785314934104084),(1243,454914145604149268),(1244,3837377677627759034388),(1245,1482789),(1246,7969961829224420925593),(1247,486445391383535689),(1248,50583374045252),(1249,14610298737421724516418),(1250,17047142519),(1251,15235195044),(1253,129757876101284),(1254,125909249663177),(1255,50583374045204),(1256,1071986468787331217),(1257,3837377677628564643910),(1258,463926292795432998),(1259,47832447205401),(1260,118781315506006525321723908),(1261,752158315597078536),(1262,46733271146515),(1263,414377898519330836),(1264,121509793628330),(1265,454893802491289620),(1266,1582191373794443236556237485244420),(1267,67626139820052),(1268,3837377668281373466665),(1269,53332018872340),(1270,255045572327589054522597621764),(1271,905324691513983121),(1273,67077457846357),(1274,382835107532316680),(1275,12953493657),(1276,3837359656632314044433),(1277,30240126844950),(1278,1482916),(1279,1144019866924589109),(1280,12282405017),(1281,117655663714311),(1282,99517815881782),(1283,1148544913740734662),(1284,247711724743057416),(1286,193137990638882247014325813254),(1287,120956816400529),(1288,8523792478),(1289,29620711947609596695445539),(1290,531478088451285062),(1291,1153061708313092311),(1292,14647012061241271173124),(1293,68010194844048914939854982),(1294,3726625148994528288776),(1295,100617461899411),(1297,140203236565190),(1298,1144035262369865854),(1299,8523579452),(1300,250093812170447533423001124868),(1302,9408902454662783312048),(1303,531472590490353686),(1304,67626139820100),(1305,50583239688252),(1306,4353679326865300561939),(1307,31435797966661147397750805),(1308,62870636635070971071570060),(1309,9076793500193768792262),(1310,109962438172777),(1311,56628540252201),(1312,7416383839136856023180),(1314,12953288830),(1315,35737819324457),(1316,8560284664479895593158),(1317,3837377677628765667349),(1318,633883637500336694137533497496),(1320,6789226065828122878088),(1321,414377898519330841),(1322,414377898989232153),(1323,69826908004439),(1324,905329638510829704),(1326,1153052361323290800),(1327,120408536825988),(1328,8523395679932774949014),(1329,69826236915797),(1330,123616244075262640916799494),(1331,35737685082132),(1332,468429893161033796),(1333,828755251309977733),(1334,531481937547378695),(1335,1013430877136019603),(1336,129204026114188),(1338,3286111874179291240596150509764612),(1340,2576128491667288936085706539925510),(1341,125357748199527),(1342,106115087179830),(1343,792727003912708241),(1344,1148547113166889158),(1345,8560320698774136848516),(1346,414377899861377029),(1347,1582191373794258791633498526580740),(1348,999917878962077875),(1349,1053968771273293926),(1350,999917878961684551),(1351,1031425481885761669),(1352,1053962173263904832),(1353,1053962173263806516),(1355,3837107435809445978117),(1356,436871705521192977),(1357,2576128492272046993798200480104454),(1359,463926291654434857),(1360,887299847174111366),(1361,2576128492272047016320048250077190),(1362,463926292661215268),(1363,1013430876196339869),(1364,56628540153878),(1365,1053962173263822902),(1367,262470492148165809933201719312),(1368,4990047236500343923828957760905298),(1369,1677885447),(1371,53332421550100),(1372,125357748199465),(1373,1053962173263708200),(1374,12349513861),(1375,531472589483597849),(1377,237708063957665923211175526406),(1378,572024230804463647),(1379,52232909922324),(1381,35736879570961),(1383,14462634679850527547410),(1385,105784551419031454325391380),(1386,125908443381812),(1387,490942942623146004),(1389,75566940325728392431321220),(1390,1144037463540359221),(1391,4353922552585689817158),(1392,269902968640626434002379194434),(1393,101553347930352102320373776),(1394,436899747496984607),(1395,12953510069),(1396,2147688455),(1397,4353900032386247475235),(1398,436900847009046560),(1401,468400752277372933),(1402,1053962173935091798),(1404,106115154485412),(1405,486445941138989091),(1406,3984965149811403989012),(1407,100067638698036),(1408,9445746397716005068960),(1410,33551713352943919494979625),(1411,269902968788200386592122716226),(1412,7084382990303237546136),(1415,2393517471826331020040672383205380),(1416,1148542164492017842),(1417,77380661308244735919988896),(1418,564532698138107373520033136656),(1419,1062976521022021796),(1420,100063477383175),(1421,6174711875),(1422,123153825669144),(1423,6510313551),(1424,3837283095438648746009),(1425,292766963879583761),(1426,89070643503128),(1430,752698978318211617057430175752),(1431,1819489437118480400),(1433,572010485097603104),(1436,69825498619964),(1437,7121163862065250041909),(1438,47152018080079915230937104),(1440,1153061708850094302),(1441,328785314866995220),(1443,486447590608248900),(1445,499956736397221924),(1446,4501537032622934736915),(1447,53332488216599),(1449,831925025987217026776547139600),(1450,15504023733),(1452,454914145604149308),(1453,4501537039771236974642),(1454,15369437365),(1455,6107603004),(1456,3984965149814021595204),(1457,3984951634066867298345),(1459,140750441873568),(1461,69827176415287),(1462,8523595831),(1464,12953501750),(1465,14499438109751106387972),(1467,262469585527588075253608267780),(1468,9076622342513851834518),(1472,2109625640120602663034315274764292),(1473,53330676514847),(1475,3726625139097782788121),(1476,53330676416537),(1477,105558753910837),(1479,25088088696799575236804612),(1484,140203168415798),(1486,1067461420562292834),(1487,7248568412),(1488,1148544911861424294),(1489,783714856385847430),(1491,6161744005855139651654),(1494,3984965149812410720297),(1495,486445941139406916),(1497,119988322859732790503743494),(1498,2150175607069896720337866078683142),(1500,274854729019137892834475524142),(1501,119688157602319167339905084),(1502,6510305340),(1504,973056536625205464232729034756),(1505,118780098020886115820675078),(1506,4353895519991534002198),(1509,1582191373794627758048966672064521),(1510,53332622876704),(1511,436900846606229529),(1512,292170473846228521325665894420),(1513,1582191373794258791636246970105860),(1514,14462814860124271362078),(1515,1153052362330144913),(1516,454916894383218748),(1519,1053967671761666148),(1520,486439342995701820),(1522,35667370430758767548620841),(1523,1153061709118496927),(1525,15504023721),(1526,69823915659915026832359586),(1527,112711284588701),(1528,1031430429688012966),(1529,129208120172745),(1530,982954919004746136508650536964),(1531,91882088771732427979923472),(1532,3837377668281373466660),(1534,4353900032388126613551),(1540,7181475900),(1542,59379802611732),(1544,106115020038291),(1545,810731502320492592),(1546,7969898764533436194961),(1550,1144045712898310318),(1552,7084364974254185283648),(1554,7951019038277249810684646955024390),(1555,454910297112125460),(1556,864791745782644800),(1558,8449514110450958409861),(1559,69827176489007),(1560,8449545644995675234437),(1561,8560118009301033877637),(1564,7785341243557791547526),(1567,9076626847213796245663),(1571,999917328065290387),(1573,1040457421293019305),(1574,1112518865903722660),(1576,1144042962843959422),(1577,9371774751292563423358),(1582,12148048019),(1585,130857454854279),(1587,999920078253867165),(1589,9445881513402212679855),(1591,572013783833567273),(1593,77077802695573816066187432),(1594,119988322805682997972582406),(1595,55531847393340),(1596,68916298890426031279243397),(1601,13540261456164526620678),(1605,224854423347252),(1606,262470492037476332793594617908),(1607,3984965149813551734804),(1608,486444290798067732),(1609,1507509),(1610,12349513765),(1611,6789217030038277103708),(1612,50583239335955),(1613,3837377677625947004933),(1614,414377900465627161),(1618,8523620439),(1622,864791188107345973),(1625,6644228134),(1626,4353823461296977666073),(1628,125355600715860),(1631,121508920295477),(1635,12349530293),(1636,12282405033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479550 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6e402830f0735 0x200c21484c11625 0x19c321830f04f2 0x2d7c1aa869709ee) (w 0xd5c0bf817902ee 0x1acc2738aaa84f3 0x12b41bd8b01154e 0x1fcc0708a550d22)) (q (w 0xd540bb829104f2 0x14e421f869706ae 0xe6e468839a84f3 0x54c1cd82790a15) (w 0x1a04583867e82a7 0x2d7c30b85210a4e 0xe6e26582cc84f3 0x1a5c21f84eb12cd))) (q (q (w 0x142e26589748853 0x2afa0a9c34502a5 0x110c39845118c9e 0x184c62e874a8a4f) (w 0x1f5416281e10106 0x14e60a980670a67 0x7042e088cd0149 0x264c33f82730686)) (q (w 0x5e40bf8823116a 0xd5c30d82b90522 0x14e4405893f06aa 0x1e5c4418795044a) (w 0x5fe0a980670faa 0xb14041861318a5 0x1f541a8810d0642 0x14e60bf815300ce)))) (q (q (q (w 0xa4c0a188e51141 0xd5c1aa8b2302f2 0x1fc442d88830f2a 0xb0c0a9806702fe) (w 0xa4c48441438a72 0x50c405835506ae 0x220c3ca817f0fe2 0x50e033815310b6)) (q (w 0x139c25f86ed18cd 0x96c1a38a1a82a7 0x152a0bfc13f112a 0x2dc0a84539973e) (w 0xd1419040b782aa 0xd44086895d05ce 0x10ec5494565858a 0x23344bd8a7f0b7a))) (q (q (w 0x205c0f1807b054a 0x1ec0f1829b07ae 0x20c3b2817f0f06 0x94412b84aa8877) (w 0x150445744ab8eca 0x12b430d867d0b82 0xf5c05388eb161e 0xca41a38349102e)) (q (w 0x1ec00c87f70ffa 0xd1425587f30c86 0x20c3b2817f0f06 0x2b2c58782b702a6) (w 0x22ec1a287f30c86 0x5fc3c180190876 0x1fdc3fe876502a6 0x54e2b281430106))))) (q (q (q (q (w 0x11ac08e801f00b1 0x1bd414b401f896e 0x190c17989d904ee 0x29ac2d2822282ff) (w 0x200c454878300ba 0x37c0bf80e901de 0x1fcc0538c13003e 0xd1c1a28817063a)) (q (w 0x1d943b18351021a 0x8940c180830fee 0x7e2b28153100a 0xff421a80530e41) (w 0x1cfc23287290d82 0x1eac2828293171e 0x1fcc3218c131596 0x1fdc3fe8763021a))) (q (q (w 0x22ec1a28183096e 0x15940a98805003e 0xa94470401f8286 0xfe202ec0a507ae) (w 0x7a0a9c4c1097e 0x2c3a00fc1430656 0x2d3c07c417f9596 0x13442e186fc81f3)) (q (w 0xe1c35586bf15f6 0x119439587290e4e 0x8c40298a4b16a6 0xa4c25b8c99179e) (w 0x12bc231812a8463 0x27941e5412b896a 0xa5e56583590526 0x5e41a98bd30225)))) (q (q (q (w 0x5fc16082bf052e 0x2b2c3e885971936 0x43419087b916ba 0x1f1c3e0814306a2) (w 0x1eec4ae87bd0c86 0xd4400f8485068a 0x27f200fc66f0286 0x1d2a089cc931612)) (q (w 0x20c16284e10c26 0x4341a8811282f3 0x2f0c3948b528227 0x19f457d8b630c32) (w 0x7c42d8795181a 0x5fe2cb84b700ce 0x2ed411880f90235 0x5fc2e185c51366))) (q (q (w 0x2b2c64c8bcf0526 0x1fc42cb8c9b1712 0x12dc21388a11992 0xbbc0bc889d0306) (w 0x216c44187950226 0x19c3ea8067003e 0x73c5fa40f9803e 0x3e44ff880a8227)) (q (w 0x19c00f814306a2 0x19e10a8ba0803f 0x2a02ec1e300b9 0x2dc37540f98b96) (w 0x108c64185e28237 0x5fe0e5823a82f3 0x19041cf858f0ad9 0x69c0c980008463)))))) (q (q (q (q (q (w 0xa962f48584852f 0xa921a9c03f12fd 0x4ac35042a58ca2 0x16544dc80db01c6) (w 0x32c311412b8702 0xff62d586688797 0xc32107c20f0495 0x112c4ba847101e2)) (q (w 0x3c41d184748497 0x13644e188c10e16 0x2482125c44b0496 0x10ee2d2830d8ca2) (w 0x63a238c9ef0695 0x210413644ab8662 0x2b7c38d44b584ae 0x134633f8681080e))) (q (q (w 0xd520c4c1890f59 0x18f4508868b0992 0x198c41d44c98cc2 0x159656e883889c3) (w 0x175c2f4837f106d 0x164e2c987408b7b 0xf522fdc0df1509 0x7044984625817a)) (q (w 0xe8c0788a2e8c53 0x17542e68a908c67 0x30432088028bab 0x19a619587648c9f) (w 0xe1453446a18eda 0xe16229845116ee 0x11461b381a50c01 0x3f622b80fd0905)))) (q (q (q (w 0xf5a229c5ad094d 0xf340a58413051e 0xf5e2e88105027e 0x1e84209c05313e9) (w 0x20a40a58177033a 0x1f0c09f83d7079a 0x4143b681dd03e2 0x14b44d743cd8f7e)) (q (w 0x1fe427887c287af 0x188a253c08304b6 0x4fc3e1449d893a 0x20c0ab815100f6) (w 0x2359ccbf09e3 0x1acc0ce8ba3068e 0x1c72366c0c10eda 0x3844c98a530cf6))) (q (q (w 0x165c36687a1105e 0x25b435946cd8396 0x117c31146b389ee 0x12464ee849088bf) (w 0xaf2359c6b30f41 0xf344b040d781ae 0x1f0c53784a6857b 0xb840e080830ba2)) (q (w 0x24544d688310c42 0x3841bd838d0722 0x20d465f85a9057a 0xaf6359882f0d9a) (w 0x20a44da817709e1 0x1acc41780e1057a 0x4fc08d42bd997e 0x1e8450788168237))))) (q (q (q (q (w 0xb863b681c114a6 0x106208dc2d30235 0x5042ea84a70726 0x46c3e1807b02aa) (w 0x13c40bb8505085a 0x19bc17080830eda 0x20bc2b28105096e 0xaf441986cd106a)) (q (w 0x80c65982308237 0x1fa41c0825c82ab 0x18f40008446857b 0x8ea170c4f71072) (w 0x60402685050166 0x2a6c0bd8bcc8727 0x1a2a1dac4b7076a 0xe4c1da83cd9696))) (q (q (w 0x138415e825d0a8e 0x20d42cb8c9b0fd2 0x43d08c9905c2 0x209441c863d0cc2) (w 0x1fd4112876b1056 0x20bc25b84f70236 0x1cac08a8ae285c3 0x7e446086ab156e)) (q (w 0xe4c64c82330476 0x2adc4e784e283f3 0xed627f8505022a 0x1ca4363832d0289) (w 0x9dc11b83b5086a 0x326404681f904ea 0x2b8a046c4b70726 0x1bec35f872302f6)))) (q (q (q (w 0x5ec1da41458de6 0x45457241f98a0a 0x2abc3938ab70d7e 0xa6411d81f9086a) (w 0x151c1c9808d028a 0x165c64c825d0a7a 0x111c41a408d896e 0x20ac41287a1011a)) (q (w 0x1fd441782250ed6 0x23617086870236 0x1d220a2c5a91089 0x1840f6864d031a) (w 0x46c4c787f483f3 0x8dc05186de8477 0x56c0578bd3030e 0x181c21684ff0a0a))) (q (q (w 0xa4441588250b7a 0xe9c50a883084eb 0x20dc2bf88c1073a 0x8cc4cb81f703f6) (w 0x203432185bd04ea 0x31c12e8547143e 0x20ac412823b0f86 0x43417084b70ed6)) (q (w 0x165c27b85c103f2 0x1fd44148145106a 0x1d1a0fcc82f0236 0x8dc2f180ab0146) (w 0x28e10189971696 0x7142a38b8108c9 0x28e1bf82030146 0x20da11dc76d0695))))))) (q (q (q (q (q (q (w 0x20340fc85a30146 0x51441a85970476 0x1dac046810d08de 0x46c3fa882f096e) (w 0x23641482e10d0e 0x26e2051c1451069 0x12dc1c481cd146e 0x2320fcc597105e)) (q (w 0x28c2e181f90b8a 0x236414811b0fea 0x28e08d84270fe9 0x7e625b810d07f5) (w 0x326c33b8c990579 0x20d40fc87a117b2 0x2094046859b0146 0x12dc08d876b1056))) (q (q (w 0xe1c646408d905e 0x198c33284650d0a 0x20ac41289f30c32 0x20bc25b808d0236) (w 0x2342138834811b 0x1fa046c11b0fea 0x44c5d9407f858e 0x17242e7800a8147)) (q (w 0x19cc3388a8a8237 0x50e0a1815e8477 0x223213acb83004d 0x20dc50087b5003e) (w 0xed62c1889a85c3 0x228a170cae705c1 0x10a21fdc661066a 0x170414044358a8a)))) (q (q (q (w 0x2744271c4ad094f 0x175c1af8601119e 0x228c508868b0996 0x190c3c983fb066a) (w 0x1a7464982e11042 0x159625b888c8a8b 0x226a2c1c9f31119 0x19f22dec5450aca)) (q (w 0x16f62e085bd07f6 0xaac13686ad0c11 0x17561f7842d00fa 0xa1c0a6813b0ddd) (w 0xaac4d4826d09f2 0x5dc3e985bd00fa 0x15942a2889b0a0a 0x16f42a2889b0baa))) (q (q (w 0x324a09dc3350fa6 0x70411a426d86ba 0xef41bd86c90aba 0x16c402983bf0a5e) (w 0x161c216844310d6 0x135c2eb86050c12 0x29c508868b194a 0xfec19a86011146)) (q (w 0x226c18987ef0f26 0x190c18a87b50a8a 0x16f417088211926 0x109c2d8423584da) (w 0x1ab430286090886 0x50419a83290c02 0x8ec13682351516 0x324c1898793058a))))) (q (q (q (q (w 0xd843e9813b0b7a 0xa4062413b9926 0x1994258867c846b 0x21ac23788168477) (w 0x1ed418b87ef03f2 0x1e4405f801f1146 0x190c16a88570f26 0x324c27b82e11042)) (q (w 0x20dc3e988e5113e 0xed444682c50276 0xb7c013834c817f 0x30443f88570f22) (w 0x2fc4048b830572 0xf9209dc8a31732 0x13dc060813b0d0e 0x4ee05f880906a2))) (q (q (w 0xd4405f838f1011 0x11ec3aa413b8276 0x12ac041827103e2 0x1e4c41b85d10556) (w 0xb8603b860084db 0x20dc3c987d304da 0x149a136c89f0276 0x2642d7860b183a)) (q (w 0xccc37743b58886 0x20dc3c984ab0662 0x17042c143e58fa6 0x20c1f287550d4e) (w 0x1a6445186610fa6 0x11421f2c13b106e 0x12dc4db43fb8632 0xfec3da888d01c2)))) (q (q (q (w 0x20dc1f2826d0562 0x2fc40487930276 0xcd41da860087f7 0xf9415883fb10d6) (w 0xed63c9813b106e 0x1f4c3c9846f0c01 0xc7a1f2c13b106e 0xad40cf8367065e)) (q (w 0x1e4c1f28601017e 0x4ec41b87d3076a 0x4ae095888c856b 0x9b40e5887f0f22) (w 0xad443580bf1012 0x296215ac3b50fde 0x180415481f50052 0x1f4c041853b0f26))) (q (q (w 0x9b41da813b106e 0x12ac0a84029817e 0x19f454584ad0282 0xa42e085cb0ba6) (w 0x1a6445186610f26 0x4ec41b82b50fa6 0xa4095886a8053 0x9b41da87ef0396)) (q (w 0x2fc404887f0f22 0x4ae08989c28053 0x4ee03583190499 0x38c348802505c5) (w 0x9b63c982e083eb 0x25c2154c0a90779 0x55a15ac0e105f6 0x68c082826d84da)))))) (q (q (q (q (q (w 0x226c05f88090fa6 0x1ed400f88370052 0xa7463542e1911a 0x89c02e87ee85f7) (w 0x20844088793068e 0x4340af88a3068a 0x2fc404838f111a 0x23a43aa807b06a2)) (q (w 0x226c170819d0106 0x1a0202ec7d30052 0x57e16e861b10b2 0x17441b81a904d9) (w 0x1f4c014889b05c2 0x2024446805d020a 0x343a94029817e 0x241202ec00f000a))) (q (q (w 0x176457040bf803e 0x1a34345823f09b2 0x1df41958143144e 0x19843c3863b0ee6) (w 0xb9c3b2422789ee 0x5a113c029044e 0xbfc3e18227194a 0x196432d8787065e)) (q (w 0xb2c0078005001a 0x89e3b483450f2e 0x27404a80bf1649 0x1419787c3013e) (w 0x1d8205fc00f001a 0xc4427b86a110f2 0x2fc086800116f2 0xfa43be80330cc2)))) (q (q (q (w 0x1419787c30c7a 0xd143cb800f001a 0x1da4113803f0082 0x89e2ce8c62817f) (w 0x1e1a11fc68b0bae 0xf4c23f837b1382 0x14143bb84cb085a 0xfc25b81f90a02)) (q (w 0x10c01e87730066 0xb541a983170ec2 0x9b6213878e83f3 0x5c3b8817703f2) (w 0x4bc0078005001a 0x5a0fcc03d007e 0x340028771096e 0x16ac4b142e1801e))) (q (q (w 0x1ddc1c0878f06cf 0xc6c4e0837b07a6 0x1d4c23f819b0f0e 0x140428284cb085a) (w 0xfc0bb835305c2 0x5c1778043007a 0x34002877103f2 0xfc09780bf001e)) (q (w 0x1bfc19641f9807a 0xcc15f89690d56 0xc6e4eb80bf0ee6 0x38400f80d901be) (w 0x2c9417080bf139e 0x25221a9c00f03f2 0xd4c482438f81ba 0xd4e04f809d012a))))) (q (q (q (q (w 0xf4c5e98a3d046d 0xdec01181150ec2 0x119423383130382 0x112464c82e705d6) (w 0x194c24187710c6e 0xf43b9877d02e2 0x5ec0c08177013a 0x60c3b684ff085a)) (q (w 0x11fc26585010ea6 0x2fc1708043007e 0x3c00b81f9164a 0x327208ac005001a) (w 0x3424187710892 0x10c0078005007e 0xed43298170876b 0x5dc3a981150eca))) (q (q (w 0x1e1c23f84cb0a02 0x274021803f06a6 0x2c94002800d002e 0x456170800f03f2) (w 0x5c64be80250a91 0x7e608a846d0925 0x2a1a170c709017d 0x2fc3b9877d0392)) (q (w 0xed6158824686a7 0xf963c7899d0f25 0x10401e85af0769 0x125c2bb83530ec2) (w 0x2fc08a89230382 0x5c0c1876d0302 0xb840878005001a 0x255a170c00f164a)))) (q (q (q (w 0x10401e83130562 0x165c2c883e486a7 0x236405f43b58082 0x1e3c64d8b0e87cb) (w 0xed41f28793133a 0x1df43b883530ec2 0x1e1c32180410ee6 0x60c3b6818103f2)) (q (w 0x2fc002800d002e 0xb843b2800f164a 0x1e3a0c0c115092e 0xdec51483d50b52) (w 0x119c232862301be 0x10c01e877d0066 0x23643b042e19932 0x1e3a1a9c0bf0b5e))) (q (q (w 0xbac0e08927028a 0x18ac1a983d506f6 0x11244af84870052 0xa04267840105c2) (w 0x10c01e803f0cc2 0x132c25b80bf0c86 0xe4c5874145885a 0x70418985870ec2)) (q (w 0xdec17582e707aa 0x1124233846501be 0x1d2c32984870c6e 0x1414265842d028a) (w 0x1df401f84b7179a 0x1e1c021803d0ee6 0x45424b818103f2 0x190c3b8801f0eda)))))))) (q (q (q (q (q (q (q (w 0x3400b8b25017e 0xa20a2c00f000a 0x2b4224895f040e 0x1df401f8505193a) (w 0x12dc26580bf0ee6 0x27d4491801d179a 0x125c0a2876501c2 0x3400b81810ee2)) (q (w 0x3c5928115000a 0x7e43c380bf0c86 0xe4c1e68a74815b 0xc4c3b083b5096e) (w 0x37c17582e70382 0x7c24b876d13d6 0x1e1c3218b25022a 0xafc310861b056e))) (q (q (w 0x2b415c87650582 0x3400b84d7017e 0x24140fc800f000a 0x1a3404e8095013e) (w 0x2fc056861b0c86 0x7c19a876c815b 0x2b43a58b250ee2 0x2b60078005001a)) (q (w 0x5440a0807d07f1 0x2ac11b414582ae 0xc5409640ab8466 0x66c01e803f0eca) (w 0xb7c13a82dc8303 0x1df401982b90656 0x3400287c30ee6 0x7e605f8643001e)))) (q (q (q (w 0x5c0fc89bb0ec9 0x81e002800d001e 0x119c23280230efd 0xcc31082bf0582) (w 0x1d8213ac0bf0ee6 0x32415bcbd301a6 0x1d9405f87730efa 0x27ac22782b685c3)) (q (w 0x2fc3b9877d05c2 0xe2413642b78eca 0x1af43c742e188d6 0x34c21387770ec2) (w 0x4544e08787091a 0x1d943b884b7015a 0x14006801703f2 0xb82103c207001e))) (q (q (w 0x81c5a782b70046 0x1d9413a82f705ea 0x2b4086871903f2 0x5c3e18771096e) (w 0x190c0078005001a 0x2a41dc41f9817e 0x1b14551837d0a0a 0x16d43bb86fd0e2a)) (q (w 0x123436a86d904f6 0x133c3c380f70d16 0x2d3c65286610502 0x1c342bb87970aea) (w 0x7e40c08433066a 0x1df40198753096e 0x2fc32180950ee6 0x2b40868115002e))))) (q (q (q (q (w 0x3c00680050ee2 0x37c18d80be815b 0x2c942568c99139e 0x1400687530302) (w 0x45616a8351001e 0x132c23682fd0159 0x2fc0078b250d52 0x60408a81a30d3a)) (q (w 0x34007875305aa 0x23ba08ac0ad000a 0x23640144181803e 0x7e605f80431446) (w 0xa430f839f134d 0x1ddc0218a2303f2 0x1d8405f86430302 0x2b40ce812d062e))) (q (q (w 0x1d643a9803d007e 0x343a587c3003e 0xffa0fcc00f000a 0xfc43c982a5058a) (w 0x1040fc878f0702 0x1d840c087770086 0x2b40ce812d062e 0x2fc3a9803d007e)) (q (w 0x4543e1801f0eb2 0x3c002800d0e96 0x81e213808483f3 0x28f40fc8275803e) (w 0x1d4c0ce812d062e 0x2b401e803f0302 0x4543e1801f0eb2 0x456007800d000a)))) (q (q (q (w 0xf401f848b122d 0x6a418a81348303 0x4d601e803f0916 0x1e3c2ec82270f25) (w 0xee41be83810dfa 0x1df4027811d0162 0x1ddc2eb8ac70ee6 0xfc265847f0912)) (q (w 0x1ccc05687870086 0x21f2027c7350e16 0x1b1408e827b0092 0x1cec372804f0316) (w 0xcc56987330e6e 0x198405f86430d16 0x1ddc27b877d0ee6 0xfc265847f0912))) (q (q (w 0x45c05687870086 0x2c9432186611422 0x2b408a8787026a 0x1263b6800f017e) (w 0x121c31b862f0bfd 0x13ac329869b118e 0xfc024804f8e96 0x68c08a87870086)) (q (w 0x340078753015a 0x13a024c76d000a 0x3c002803f001a 0x13e0d187870086) (w 0x1ddc51e82bd04d9 0xcc01f847f0912 0x36402187730efa 0xc4c3b0866101be)))))) (q (q (q (q (q (w 0x2c9402782c505ce 0x2b408a8787026a 0x14006800f0ea6 0x15d2024c76d0092) (w 0x1a1c04a80490996 0x140068753009e 0x2b408a876d001e 0x1e5a024c0bf0c86)) (q (w 0x11fc26584eb1422 0x12400f87590916 0x10c01f81150f0e 0x241405680bf0c86) (w 0x12604f809d012a 0x8fa027c15906ad 0x2cc1df40df8cc2 0x1b2c1c0817f17a6))) (q (q (w 0x1443c980df0f1e 0x28fc3cb80f101e6 0x1df419a870d0aee 0x1243b282b90ee6) (w 0x1e1c3bb80bf0c86 0xc6451e87610302 0xf401f8759025a 0x2b4477876d0346)) (q (w 0x12ec259812a807b 0x17042e68c0d0f1e 0x16cc3b9877d0066 0xcd4569857480a3) (w 0x31d407780ed0e6a 0x9a4151876117a2 0x33c1fc825700a2 0x55c09c814100fa)))) (q (q (q (w 0x1dcc019810502a2 0x68c15c84f7012a 0x248c0e080ad0eda 0x1243b2803d01c2) (w 0x143a01ec0bf0c86 0xf448240518966 0x1d4c04f809d012a 0xf60078005001a)) (q (w 0x56c01340b386ae 0xc3c4778777059a 0x2b43b9877d0066 0xb7c32182dd007a) (w 0x2fc02487650572 0x27404a80b3120a 0xd4402486a1013e 0x1041428029007a))) (q (q (w 0x122c3ac40418086 0x13ac3b8847f061e 0x3433480410f0e 0x10c0078005007e) (w 0x2fc0248765015a 0x1a844484005807a 0x1df401980050f2e 0x190c02487650ee6)) (q (w 0x1601e8351017e 0x12401e8669130d 0x1740028153028a 0x17243014005815a) (w 0x3e2b0865c801b 0xeaa019c59d0051 0x15842f9403d8ac2 0x1062b083ac807f))))) (q (q (q (q (w 0xa2021c52d0051 0x15ec01440498bd2 0x2562c0802880bb 0xa204ec57d0051) (w 0x1614014409f8afe 0x2ce2b08222815b 0xa205fc5610ee9 0x167c01440cf8b46)) (q (w 0x3c632c802881bf 0xa208ac5610b61 0x169401441178b42 0x4e632b8028826b) (w 0xa20a2c6510051 0x14d40144153842a 0x5fe2f2802882b7 0xa20c0c5ef0051))) (q (q (w 0xe9c014418b8bd6 0x846108802883f3 0xa210ac21b0051 0x26740144217842e) (w 0x88e49580288437 0x239a113c8c30051 0x2a04014423f8ac2 0xa16516802884db)) (q (w 0xa2152cb170051 0x288c01442b79562 0xbf65f3802885c3 0xa2187c9cb0051) (w 0x2fb4014431997e6 0xd4e49c80288637 0xa21d3c99f0051 0x2fac01443ab9102)))) (q (q (q (w 0xed65aa8028875b 0xa21dcc8850051 0x31cc01443cd8856 0xfc646d802887cb) (w 0xa21fcca610051 0x1584110406380c6 0xfee4b580288443 0xa21adc35b0051)) (q (w 0x281c01443ff90ea 0x10ce45580288857 0xa2224c8f90051 0x24bc01441b98372) (w 0x87e2b0821e88a3 0xa2235cc4b0051 0x19c014447b929a 0xc36186802880cf))) (q (q (w 0xa221dc43b0051 0x7c3b8402987ae 0x281432a8ada87af 0x1402241c0050fbe) (w 0x2032249c4d7158a 0xe84575449796e2 0x29600280a48963 0x1b7227cc0050c01)) (q (w 0x14375450f800a 0x14b6002877a8a4f 0x1ba0b5c00502d5 0x14150406f800a) (w 0xa0e00282828543 0x1ffa29ac0050a81 0x1440b4541800a 0xd2e002834a8a8b))))))) (q (q (q (q (q (q (w 0xcda2b0c0051059 0x140a54337800a 0xfae00283ea8297 0xdda2b2c0051081) (w 0x144924377800a 0xfd600283f48aeb 0xdca1bcc00506f1 0x1452f4373800a)) (q (w 0x15f600288708af7 0xeaa0c7c005031d 0x141dc43ab800a 0x15fe0028c388773) (w 0xfc22c0c0051171 0x141fd43f1800a 0x10ce002843287f7 0x82a0c9c0050325))) (q (q (w 0x14068420b800a 0x35600280d481a3 0x2a82120c0050481 0x142384583800a) (w 0x16160028ba288e3 0x12d2255c0050955 0x1414b44b5800a 0x10d60028434852f)) (q (w 0x51a002c0051675 0x51e00882530106 0x167630a80e31451 0x1512013c04f004d) (w 0x167e024804f97ae 0x13e0248135009d 0x48208bc11706a5 0x12434a41218626)))) (q (q (q (w 0xc2c1618a8e8b43 0x169600f88888b47 0x13e403b819f02ad 0x7b441345b18f9e) (w 0x129400b8a7f03c6 0x16c40a686ef064a 0xccc198808300ee 0x16c63e784f9033e)) (q (w 0x16ce01980430619 0xea22dec53106f1 0xc44033843300d6 0xbf415083aa80cf) (w 0x6942a042fd867a 0x16b44d141a58b02 0x56c108843a8757 0x95c2e6826e8867))) (q (q (w 0x9be167841a84af 0x1f3c387838b0a89 0xd442d287b10002 0x1ec4000894b0182) (w 0xb3e06083510b4a 0xd3416f802705ed 0x1e24013c2b90182 0x20741958877109e)) (q (w 0x16943d882cf0622 0xb3e2d287b108ee 0x2de05b852702a1 0xa8c255814b1111) (w 0x20cc09088051066 0x692090c7cf059e 0x236440e41a5862a 0xb3e09087eb068a))))) (q (q (q (q (w 0x5340f6813f002d 0x20c2e9807d1352 0x10ee03b84f88837 0x5340ab81410985) (w 0x14402841b0876 0xaac3e788890956 0x22243d8801f1066 0x26d406c82bc8837)) (q (w 0xcbc000443b8f56 0x207223bc63f068a 0x1fac20d8477147e 0xaf443344778242) (w 0xb3c237861b0582 0x226429081330a8a 0x1e241a28427103a 0x18fc0008877109e))) (q (q (w 0x609087eb0b22 0x415ec2ab0b61 0x1f3c4448477100a 0x11bc2a240018836) (w 0x1fac2cd8867059f 0x20443a744778242 0x33400b858180f6 0x20c17082cf0752)) (q (w 0x22640e5815e859f 0x1fac1958477059e 0x16c3a441218242 0x1614377801703da) (w 0x20c1a483470a8a 0x2c7444e8121100a 0x415e8833021a 0x620d87cf1112)))) (q (q (q (w 0x2a7a00bc3151579 0x48649389950766 0x1412095c12b0e35 0x15a20afc42f0972) (w 0x146a15ec41f0846 0xbec29a852d09de 0x10fc24785a90c1a 0xaf2167c6970ba2)) (q (w 0x21ba170c0c10b22 0x14b421442fb803e 0xa7e21f8697053e 0xece437832b0285) (w 0xac448885530275 0xa7c44183b31056 0x10fc1ed83d90082 0xa7e2d5848f00d6))) (q (q (w 0xece153806b1219 0x99441583351105 0x99600083b30f52 0x7c26d84351055) (w 0x99414f87a910de 0x20aa132c0c11106 0x4dc132429f85f6 0x15c42c781f710be)) (q (w 0x108c20f80c1057a 0xaf2132c2e10fc6 0x304132887b0b12 0x108c060868884cb) (w 0xb8613286170842 0xbee19583351055 0x1a9411486b900a9 0x24fc4ee83bd0042)))))) (q (q (q (q (q (w 0x21bc16e856f05be 0x1074060885f0b1e 0x21c3bc8423083e 0xbec294861f107e) (w 0x15613282e11106 0xb3c489829f0f51 0x21ec170888300aa 0x13fa02ac2650a42)) (q (w 0x12dc4374229896e 0x996210841d09fe 0x274a02ac0550002 0xa7e20f841d0b16) (w 0xd6a167c59b1641 0x30409b88830cde 0x12dc58f42e180aa 0x136c170800105f7))) (q (q (w 0x274a170c0c110de 0x10741db435b8b2a 0x2521d9c37b083e 0x220a1dec13903f2) (w 0x2c39643db8bfa 0x220dc0150026 0x1a6c00041a38346 0x10be34e80008853)) (q (w 0x20d0c1a10001 0x1a5c000419d833a 0x11de2608000886b 0x221cc4390001) (w 0x139c00044b989d6 0x139e27480008983 0x2274c4ef0001 0x141c00044eb89da)))) (q (q (q (w 0x10fe21f800089db 0x2220c4410001 0x123c0004445888a 0x12262448000891f) (w 0x2245c48b0001 0x12fc00041a98352 0x13962728000897f 0x20cbc1970001)) (q (w 0x6440004195832a 0x6ae0d580008323 0x20d3c1a70001 0x144c00044ef8a3a) (w 0x144e28b80008a0f 0x228bc5190001 0x146c00045158a2a 0x131627b84c48003))) (q (q (w 0x13d2279c4f709e5 0x13dc26144f589ee 0x13de27b869e8987 0x35204cc099052d) (w 0x19240ae40d5812e 0x9061a8824082bb 0x13ba14bc3510009 0x21ca28cc48f0352)) (q (w 0x1476244851b84c2 0x294150818b0c15 0x108420f82608a53 0x107c20e835a8a5b) (w 0x20ac00f87a88aa7 0xb9457c830b0adf 0x10fc30642e58586 0x14b6296886e8ae3))))) (q (q (q (q (w 0x15022d2c1371105 0x18fc15e45b1888a 0x1cb22e6c5890a42 0x107416741df83be) (w 0x148415e45d5883e 0x16922f2c589057b 0x1f922f4c265086a 0x7c3d4848b0616)) (q (w 0x205421482c31056 0x19043218883036e 0x1ff413285e90c7a 0x244047808705c2) (w 0x21bc1f183e107ba 0xf6411484408853 0xfe408080a50e2e 0x7e44378421083a))) (q (q (w 0x11041ec4229891a 0x123427580a50e2e 0xa34114826507f3 0x7e410d8043074e) (w 0x108420f851b01be 0xffc415422990de 0x6dc112886f003e 0xf8411487a90a5a)) (q (w 0x21c048808f07ba 0x4da146c3db07c6 0x18c20d44eb8c86 0x11f422a845706ee) (w 0x13ac441826d0972 0x84440a82650912 0x4e40fc821b07e2 0x23c043852d036e)))) (q (q (q (w 0xf8c1f083dd0122 0x1ea400f882b01be 0xa343f1886f0452 0x77e0f981de80c7) (w 0x17c40ef80330ab5 0xedc24584b906f6 0x220c3d4814509b6 0x190c27585d504ca)) (q (w 0x21bc021841f083a 0x1f8c2cd82e10ffa 0x846031885f075a 0x2a0c2d18af90add) (w 0x8a617087fd10de 0xeb43f1859b0765 0xf6a136c06310be 0x106c22c86390cda))) (q (q (w 0x9b44c285550b9e 0xb0c019822903be 0x1ff4108881501e2 0x18e021806305c2) (w 0xf42108c55310dd 0xacc114c1f90912 0x10fc067886f0842 0x1894206426d84ca)) (q (w 0x285c20d834b086e 0x205402481f90632 0x19043218883036e 0x24404780870c7a) (w 0x10a41f183e107ba 0x5ac283428d819e 0x154c42f848909de 0x62c44186611286))))))))) (q (q (q (q (q (q (q (q (w 0x1044301860d0092 0x21ec214886f081e 0x7e428d416b80c6 0x21bc210841f07b2) (w 0x5ac1ca802b0a3a 0x18c4378421083e 0x33c108885e82d7 0x21ec132816b0567)) (q (w 0xacc43d416b80c6 0x260c2a442b380c6 0x217c02485950702 0x184431e828d1106) (w 0x18c43d842910de 0x21ea146c2b302d6 0x217a108c0630422 0x5ac146821104da))) (q (q (w 0x21bc17d843e82d7 0xd6c42f416b82d6 0x21bc20f841d02d6 0xba2031c06310f6) (w 0xb94437411f823e 0x5ae03180550ffa 0x47e0b3811f0211 0x115c08f843f0001)) (q (w 0x18c02a87fd0852 0x5ac2448a8908fe 0x11f432985a4823f 0x1224031863f023e) (w 0x21ec2cb82bc823f 0x115c2bf81df0fc6 0x4dc441865308fa 0x18c02a87fd0c7e)))) (q (q (q (w 0x77c2f2887a826f 0x122409b811e82cf 0x1ff431f8166823f 0x18a09bc06300aa) (w 0x4dc17241678b9a 0x18c02a87fd10de 0x209bc4890902 0x2f920b5c4410356)) (q (w 0x108c20f81df8b22 0x1692108c0630c7e 0x18fc214816b0a82 0x1ff20b5c48900c6) (w 0x7c0318055040e 0x131c283420790de 0x2c442ad838d0782 0x2cc10582c70a62))) (q (q (w 0x16b4480824d04fe 0x47c244842903d2 0x1f8c18b806b026e 0x1ff4437801f0f52) (w 0x81c441806300aa 0x2c540ef816b1056 0x107c09b881502ce 0x24404780870846)) (q (w 0x18fc1f183e107ba 0x1adc3f140b380c6 0x2594544881501ea 0x108c00f87a90916) (w 0x217c14f8b15007a 0xf84047886f0166 0xf8c043809107ba 0x3d603180550ffa))))) (q (q (q (q (w 0x108c20f8ba717e1 0x2c542c780550ffa 0x21bc031863f053e 0x2441ee83e1011e) (w 0x259202ac3e3010e 0x8443d488150916 0x20ac02a87e30baa 0x2cc42f803d01ea)) (q (w 0x12e42d2405580c6 0xa54031863f00aa 0x18fc4378421083e 0x9c202ac26500c6) (w 0x276c18240638a6a 0x46408e80e9015e 0x139c28a404d809a 0x187c1788230810f))) (q (q (w 0x187c178856c811f 0x2ce0a984488123 0x27b207ac05513c9 0x15441e411d80aa) (w 0x4de02a86b0823f 0x24a0b3c0551385 0x154360409380aa 0x77e02a86b482d7)) (q (w 0x1bf20f4c0550e49 0x154357420780aa 0x84602a86a28417 0x12f2118c05507cd) (w 0x15438d424d80aa 0x9b602a88fe84cb 0x2b0a13fc055161d 0x1545c7428d80aa)))) (q (q (q (w 0xa7e02a8bd2852b 0x2eea159c0551849 0x1545e542bd80aa 0xb8602a8a0c858f) (w 0x191a172c05514c9 0x15451442e980aa 0x6ee02a81ba85f7 0x23020b6c05502d9)) (q (w 0x15412e430580aa 0x9e602a827884bb 0x13421adc055155d 0x15424843b380aa) (w 0x92e02a824a8783 0x16721c2c0550709 0x15401343db80aa 0xf7602a843a804f))) (q (q (w 0x1dc202ac0550255 0x7b4538412b8c26 0x214413183d70292 0xb14426808304b6) (w 0xf8e213880087c3 0x321f3c1450b41 0x65c294400d82fe 0xaa0bfc42f0356)) (q (w 0x8a427783d91492 0x33c24481f902fe 0x68c2be402b887e 0x28ec0ca80868347) (w 0xe3410b80150e2e 0x8a410d831b07b2 0x10fc18c813903f2 0xfe2043c0cf091e)))))) (q (q (q (q (q (w 0x86c0fc847f042a 0x21c10ac48f0206 0x424f8af4810f 0x2b52006c00d09de) (w 0x62c30342178656 0xfc642384c88633 0xfe633886731099 0xfc62c883f1105d)) (q (w 0xfc419583b51001 0x89465c8591105e 0x11dc25f83e087e3 0x19cc0a080b687c3) (w 0x101c2da8264816f 0x55c09f88d2880f 0x1932207c08302a2 0x6f40b2825f01f2))) (q (q (w 0x2dc207892d0ee2 0x2ca05bc083058a 0x6ac27c40b381e2 0x596153860a81f3) (w 0x15c2034c069048d 0x172c42641bd8b5e 0x1114000440f8ba6 0x106e21f83d88823)) (q (w 0x2e2a20ec8d1097d 0x129c326441f86a2 0x23dc443891b0ee2 0x12b40a681770342) (w 0x1dc20f8801016e 0xd141a0888f014a 0x75a20fc0830686 0x6640a641d786a2)))) (q (q (q (w 0x214447854500ee 0xb1421381d7021a 0x2e2c400441f883e 0x4aa20fc351083e) (w 0xb1420f813f0106 0x9c220ec41d0843 0x103c031442383da 0x1dc409f87ca80c7)) (q (w 0x10a64fe81db03da 0x65e0cb81ab0149 0x2da21bc0b70f95 0x10da21dc7cb095a) (w 0x1f2a220c4f5093e 0x1822224c8d1083e 0x128c3e544598a6a 0x10a40ba84410a8a))) (q (q (w 0x127c52e84c288ff 0x1104349847f0ac2 0x284221bc43702ea 0x132c44784418c7a) (w 0x21342bc854488ff 0x10dc23f86930982 0x10a6162842904c6 0x34c031841d0f59)) (q (w 0xcd4417834903c2 0x18e2a28077016e 0xc8419285850945 0x13ea20ec2ed14fe) (w 0x1dc437781a10332 0x1084031841d03da 0xd142a283470106 0xcd441783490a6a))))) (q (q (q (q (w 0xbfc17340638f96 0x18c236800f058a 0x5841638236801f 0x31bc55488d9185e) (w 0x21465c87e70406 0x27f40e081ef03c2 0x221c32d88190cc2 0x18c4478847001e)) (q (w 0x115c0a3812a801f 0xe74243862f08aa 0x2aa4443809101d2 0xb1440c84a111b2) (w 0x1f9c1a883f10c7a 0x311c244803c858f 0x29e454d88870902 0x2144be8acb0b8a))) (q (q (w 0x7bc0ed87711116 0xb1c4fe81c103da 0x211c220868b0bb2 0x1f9c617863d0f02) (w 0x3c214895d0cc2 0x12fa007c063111e 0x2fbc42681410892 0x32e40f087cb016e)) (q (w 0x223c1da83cd010a 0x2a6a163c00f00c6 0x7041c98b890526 0xf840c1850113fa) (w 0x13842e2895d0fce 0x211c05b84ad0cfa 0xb1c3e586610f02 0x223c1da888b010a)))) (q (q (q (w 0x1dc2007c00f00c6 0xccc198864d0dde 0x12b433e85c10956 0x223c3308083016e) (w 0x3e007882f00c6 0x18e22285d708b1 0xccc27c82c78d16 0x3e00787ca85ff)) (q (w 0x9121c9c2a70e61 0xc240a98135054e 0x7fc5dc43e183c2 0x18f417a868b1422) (w 0x13041f3441d8cc2 0x155420486028843 0x10a60d080a48813 0xfee1fd80fb08a1))) (q (q (w 0x32e41f885b3111d 0x15416e43f1844a 0x1a144b48663080a 0x27745af86811466) (w 0x9401182e280ab 0x9ec2548178804b 0x27542b4897302c2 0x14841c082cd145e)) (q (w 0x16dc6284179873e 0xa840a683250282 0x1dc198818f0666 0x172c25a418f89f2) (w 0xa86021809c84f7 0x23ec55e89350e95 0x10de0e68a96864b 0x96c3a5807b04f5))))))) (q (q (q (q (q (q (w 0x20c0c783ef07ee 0x4cc1c38304831f 0x2bec33e86170a92 0xafc509427b89c2) (w 0x112635582fb038a 0x6d4228c1fb05e9 0x17140b383050892 0x1a920dac4e104f6)) (q (w 0x276417a80eb03f6 0x2d41ea40eb96e6 0x1c2c25840b58172 0x3bc076813701ea) (w 0x72406e89228173 0x3d60c787d481bb 0x13fa09bc439072d 0x16d42f0418f8162))) (q (q (w 0x9ee02185568393 0xeaa0c7c18f0a01 0x1c2c0b343ab83d6 0x23604687be8893) (w 0x180a22ac4f10f7d 0x10e41934457887e 0xcc2e88603087e 0x2514626447f8086)) (q (w 0x1206021809f00ba 0x175c217899108fd 0x1214264447f9322 0x11fe3e0847f0f7e) (w 0x722248c66716b5 0x92c35589810e8e 0x13541f941c98c86 0x36c24884510392)))) (q (q (q (w 0x2d2c3e5844b0d96 0x1f4442e859713c6 0x1d6c3e0864308fe 0xae446c82250572) (w 0x726330868a81b7 0x36e06d824b8c86 0xfce0d482410f95 0xfcc3df8485004d)) (q (w 0x1f044c880db0f72 0x2d9c3df40db8eb6 0xc540d48351085e 0xfce06d87bb1322) (w 0x1ee425083b50109 0xfcc3df8c93062e 0x36e06d87bb021a 0x19842e0842f05fd))) (q (q (w 0x136423942ff8f7e 0x135430e85230416 0x190c2cb89bb0a96 0x21243dc43f381de) (w 0x109c3e883f308ff 0x19fc140832d0e02 0x1f044c8864305fe 0x1e643df866105aa)) (q (w 0xb1417781d701b6 0x1c343dd41d781b6 0x36c3cc80ef03ae 0xbfe22284f883af) (w 0x145c289843f0929 0x158c09c82a087e7 0xa860fb85870bae 0xd1c1a481990ddd))))) (q (q (q (q (w 0x12dc02a44958a8a 0x69c0ca80a4893f 0x101420083b6832b 0x128610980a4876f) (w 0x30ca251c58d0f89 0x78c39e44a780be 0xc4425144a983aa 0xa9c12182130602)) (q (w 0x84e254831100be 0x84e10988610e79 0x221a04cc0990259 0xcac418412d8286) (w 0x225c1818803025a 0x30c2096c32f1062 0x4b2061cc2d0186 0xe2c3dd412d868a))) (q (q (w 0x90c06080988487 0xd040528065068a 0x331c18881030686 0x29204cc12d0622) (w 0xd0418883430486 0x1fec5e2846a8207 0x4b6320846d0752 0x7ac06184a10491)) (q (w 0xfec49d80410f06 0xc44096806b0b5a 0x3ec074809908da 0x162c0bc40c381fe) (w 0xc4423880670426 0x3fc07d876308da 0x26406188070c82 0x214180880b0206)))) (q (q (q (w 0x2004081810d0186 0x1ac247841a80cf 0x3fe1038bd48187 0x40e18582c308f1) (w 0xc2c161848b0fc9 0x84e1d480ac825b 0x352061c5af0185 0xdec2ac40d58886)) (q (w 0x92608981668487 0x54a180c435044d 0xd52181c1f712aa 0xefa1c5c52117fa) (w 0x3052200c4050802 0x12ec56b441b891e 0x11c61608b4c8887 0x11e6321859111e9))) (q (q (w 0x188c07282bf0c1d 0x8c29e867708e2 0x11c412e446188c2 0x14842a481330cea) (w 0xb0451a44a18976 0x6c01082368947 0x12a6534825c8037 0x59a258c61d089e)) (q (w 0x13ca25ac6630cca 0x17140f4417582ea 0x9fa25ec4e10cfa 0x21213fc4f9014e) (w 0x10fc30444c7803e 0x57426b81628993 0x18741c240ed81da 0xa9c2d7860482bb)))))) (q (q (q (q (q (w 0xe84075871082c7 0x3b2075c643153e 0x13f43f940ed82f6 0xe16265851682f7) (w 0x134644389911031 0x10a209bc43f026d 0x90c4a944298322 0x12dc4a381c1181a)) (q (w 0x5d60ba8b408487 0x1194227844d0609 0x12be257846489ab 0x5ae0be818502d5) (w 0x8a2033c0670f39 0x209a0bec43f019e 0x7c3ce41858a6a 0x119226bc8010453))) (q (q (w 0x16641c08c9b0962 0x12dc11e84bc89b3 0x8c072423d8c7a 0x226dc9cf1382) (w 0x123c26b44e7832a 0x2c605882a889af 0xaa61f583f50985 0xfd63d7801f110d)) (q (w 0x225c450821b10d9 0x7e4024809e89d7 0x161c2d988691126 0xa8434544f38b36) (w 0x7c3d942a18cc2 0x2c009837489eb 0x160c13d44fb802a 0x9ee39c8c1106a6)))) (q (q (q (w 0x1f0a27ec43f0a31 0x20c25f847704b6 0x46212dc19d09e2 0x10c46b411981de) (w 0x13aa278c2030b0e 0x175c2cd84f30496 0x165c44981f9013e 0x161c10184f11572)) (q (w 0x7e444944f183ee 0x248a280c5971572 0x434115880711ba 0x175c34545078b2e) (w 0x141c021809d0a33 0x13ac32185870cc2 0x80c2cd859709e6 0x221a283c4f103ee))) (q (q (w 0x4e4401892301c2 0x80c11584f10a0e 0x9ec2fb8b668457 0x13c60c58193062a) (w 0x13c43fd829710c5 0x1e9c04e818b0326 0x80c02185870456 0x86c09c81f70b36)) (q (w 0x86c414820303ee 0x13c6101859b03ee 0x1f32283c297110d 0x141e283819b8336) (w 0x10bc247843f0019 0x27cc2e0827a801b 0x2734443819b001a 0x1ebc43285071006))))) (q (q (q (q (w 0x8ac2c384f11062 0x165c27984eb0cc2 0x80c2cd81f70086 0xa8410b8354801b) (w 0x13ac321822f001a 0x80c2cd859709e6 0x79c052400d83ee 0x62c3a8810100c2)) (q (w 0x27c07e822302b6 0x14042468139077a 0x161c55c87b31126 0x7dc115800d0b2e) (w 0x175c125400d8406 0x166c1d4886d013e 0x161c186800d08da 0x186101804303ee))) (q (q (w 0x10fc080c99101e9 0x56e15585d10c1a 0x26e0778bc30135 0x12442f0852b0e89) (w 0x190c178868b0c46 0x56c006419b8cc2 0x10c0fb8587061a 0x10ba030c0610406)) (q (w 0xc3400680610202 0x80c02181f70b0e 0xe7428c809e80c3 0x7dc330819b145e) (w 0x161c10181fb03fe 0x3422585970c86 0x291c1da880a8203 0x161c18681011072)))) (q (q (q (w 0x184101804303ee 0x80c0fb806107e2 0xba401189c080c3 0xbc407984b713d6) (w 0x15145178435014e 0x112c13084cb07ce 0x165c429800d0c86 0x27c1ce830d0c5a)) (q (w 0x161c10180610092 0x1841128cb903ee 0x40634c82fc81e7 0x228411284c71971) (w 0x56e2cb806101e6 0x145c3d981ad1971 0x2644217843f09fa 0x1704155860c8337))) (q (q (w 0x12b44c8842f0502 0x56c41a817f0336 0x3cc4508991087e 0x165c00680611572) (w 0x3610182250b0e 0x1862b284ab0295 0x3ce2d681e50275 0x1fa209dc43f09cd)) (q (w 0x11820adc3871462 0x12e41f3419b8c86 0x173c20441ad886a 0x10fc067817e83cf) (w 0x7ee0c487a082ff 0xe9c0fb85d70785 0x2560fc8139012a 0x236210bc2c911c9)))))))) (q (q (q (q (q (q (w 0xf02111c4790c3e 0xa442c9422b8976 0x24e0498b2e845f 0x92e45083351069) (w 0x2002130c2970f95 0x16a4306427b801e 0xdc42b642a1887e 0x2bc11c42e986da)) (q (w 0x27fa054c2e10152 0x7402c42e181ea 0x3844a384b713ea 0x1662458512803b) (w 0xbc6288839d08f5 0x1c4408c80470d49 0xafc16083a30136 0x26e07789d7145e))) (q (q (w 0x128208cc0d91411 0xa6217ec4d90702 0x15ac05582331696 0x81c18286f503fa) (w 0x254a0fec63f0b22 0x242186c4b7146e 0x236455480e9151a 0xdb627a88348123)) (q (w 0x4c00583d70f49 0xdb61b6888a874f 0xef640c801f0f3d 0x66c55b43c3901a) (w 0x28043ef8471036a 0xda408682d50d02 0xc3429e83890e0e 0x1dc40e084b70a72)))) (q (q (q (w 0x7bc3a881af0b2e 0x6d410184a287af 0x1d2c241842b07e3 0x197c332866113ce) (w 0xde4186838907ae 0x12dc383836906ea 0x6bc2cb81c10ee2 0x1f7a0d7c1ef0ea2)) (q (w 0x1904321875d137a 0xdd41bb89fd035e 0x19040d789fc86ef 0x6be1bb848d0eba) (w 0x43416a820b0dad 0x119c58d815b018e 0x112c232838909c2 0x66c11d4377896e))) (q (q (w 0x119c232837716be 0xb5425b8a031636 0x1cf21bbc44b021a 0xe0412e41af835e) (w 0x14d445743898b2e 0xb141318149027a 0xf5e2c483e0827b 0x1824204c4450a89)) (q (w 0xcac2f388bf0b96 0xe9e00a83a68857 0x39c1c5816d06ad 0xaec06583c10d4a) (w 0xb742e2836b004a 0x29b44be892705c6 0x16241958c090a42 0x2bc5fb40258182))))) (q (q (q (q (w 0x1bdc1aa835717fa 0x16240608a6d1432 0x5d2057c1cf0a42 0x7c43140e787ee) (w 0x10f4261416d8f4e 0x12ec341854e82eb 0x12d21c5c5c5070e 0x125a15ec2bd18ee)) (q (w 0xaf2230c3510572 0x20e2051c0d70146 0x94413440f581ea 0x223c00f80f4857b) (w 0x3ac101843681eb 0xcc14240eb8b2e 0x2e45e086f4850b 0x8cc01a80470532))) (q (q (w 0xba45a582370156 0x11e2c882030c86 0x15d2055c33501e9 0xf1c1e4800b0026) (w 0x1034073866d1316 0xffc080822707ca 0x5140248699019e 0x39e19881928173)) (q (w 0x28fc3de410184c2 0x65a0c9c7b9065e 0x4043cc8331003a 0x64c112824102ee) (w 0x76c60887528327 0x64c3dd801705da 0x175c21784c8802f 0x7f4330868b09a6)))) (q (q (q (w 0x2a943a987c5018e 0x7040f681db1936 0xaac42482ed0f72 0x162429085c30b8a) (w 0xd4431f87c10eb6 0x170452281930f76 0x1d4a0cbc0170f32 0xbb417381f30592)) (q (w 0x65c0f9c7d11232 0x188a0cbc1930f76 0x3ac22e8003057e 0x26fc2a4847102e2) (w 0x18fc2c4852112fa 0x1ef40eb828103e6 0x1f043ad8799065e 0x291433081930f76))) (q (q (w 0x7a2001c017032e 0x12cc00bc32d0e0a 0x1984140867f0976 0x12f421387d0832f) (w 0xe0407541f38f82 0x7cc1ef86e10b8e 0xcb438087050e26 0x65c0eb86610cf6)) (q (w 0x1ee43ad82230bb2 0x1ef418a87990626 0x291400187bb060e 0x7ce3e083510326) (w 0x2d7c20382fd01d5 0x17640cb81f30d02 0x1e642c8822303ae 0xc1c18a87b90f7a)))))) (q (q (q (q (q (w 0x291433080030626 0x1d6c1a881930f76 0x178a001c63f0f82 0x81c3a284a1160a) (w 0x101c25d84b30b6a 0x50c31f85910446 0x47422f40eb8966 0x7d415c89dd118a)) (q (w 0x3ac3dc86bb0c7e 0x7c3cc87c10eb6 0x12cc25d80030f7e 0xd143ea40eb8cea) (w 0xc08ec7bf0286 0x1ee2075c0eb0f7a 0x2d6410187c509ba 0x1ef43e880c905f2))) (q (q (w 0xd14368842701ca 0x1424202820b0046 0x28cc30d86650cc6 0x18fc3e082d50d02) (w 0x50c3ea801f0f32 0x39607580030f7e 0x3ac07280550f75 0x142072c7c10eb6)) (q (w 0x11c40da84a90336 0x19dc31f85210266 0x1ef2028c5910cf6 0x131c02887d5068a) (w 0x1f043ad84270fa2 0xcac3dd80d30f72 0x1efc00f879901ca 0x18fc04840518006)))) (q (q (q (w 0x1f52072c5910123 0x3ae26584b916da 0x3ac07280d30f71 0x1efc00f87990916) (w 0x28043de40e58006 0x1efc00f879901ca 0x3fa072c7bb0006 0x2d7c0b084bb0cc6)) (q (w 0xb3451786850cfe 0x18fc3e087c5131a 0xc3df814300a2 0x7c500879881d7) (w 0x3fe3dd80030f7e 0x2d743e88c9512f9 0xf4a0c9c0510f76 0x10d421f84ef024e))) (q (q (w 0x123c028867d095a 0xc3df801f0f32 0x279c2518304832f 0x65c33286630cf2) (w 0x2bec3e2837b070e 0x14844df854902e2 0x14431f87c10eb6 0x1ee420b82030b22)) (q (w 0xb140208193062e 0x1ef406d87d50f76 0x1e6407287cd01fe 0x36e00187bf003e) (w 0x186c46c80c30f71 0x1ef406d80eb0cfe 0x3943e6804101fe 0xc3df801f0f32))))) (q (q (q (w 0x28043dd40db80a2 0xc5c1f887b881cb 0x23943e88589192e 0x199460684650046) (w 0x3943de89f30c32 0x1eec06d84b7058a 0x1e6431f87c10eb6 0x14400187bf003e)) (q (w 0x6c431f82f481b7 0x31d416f80e303a6 0x12ec25a81130dd2 0x1d6c3e089dd0d0a) (w 0x14433f861b05ba 0x36c00187bf0656 0x65420d80ea81ff 0xc441a080990b4e))) (q (q (w 0x1ee407f87bd0596 0x186c25a82dd18ea 0x2774342867f0976 0xcac0a185370faa) (w 0x1f043ad805101b6 0xc3df801f0f32 0x70c15d82dc8007 0x36e1858a5080a3)) (q (w 0x2bb2075c2a70379 0x55407b40ff899a 0xd644bb815900ae 0x1ae41608aa9003e) (w 0x8e446c8b730daa 0x15e101859115e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9445732883617782431840),(1,10469826645),(2,869282694717505589),(5,128657491853445),(6,57728051781671),(7,17181352020),(9,128657491853459),(10,128657491853475),(11,32039854976030800708345908),(13,468396903785209861),(14,3579051185407722258457),(15,5704785945),(18,463926291318874148),(19,2435262984694480150534),(20,1062975417483559014),(21,77379665139018312492826720),(25,15638241382),(30,13423403111),(31,1144045712696524903),(32,14362927207),(33,15369789542),(35,274853821217828904958502928409),(36,17114718310),(38,4989928379747691700888614950043665),(39,1153061708178464870),(40,32988905938979),(42,3394583751818794672134),(43,255041340201718129444413317126),(44,77379443800615120482279520),(46,9076870068534930620518),(48,869281045450063925),(49,9445795902122500153440),(51,6752319071823717629976),(52,70125113921492577663877265),(54,756688309946753156),(55,574464631271698236443916009613),(56,900812294115631236),(57,207993875831552096154192756740),(63,12148088995),(65,1335453),(66,125352848924696),(67,574473397164594652662899458144),(70,105559626350633),(71,3800421132487614685207),(72,67103352950382863124455465),(73,2361403943107344596998),(74,574472490470229919148681248823),(76,100616656592982),(77,19608181959034340761665789890079694854),(78,9076870068534930358374),(79,1071984267951915110),(80,100067035119783),(81,250093206822035454981455421446),(82,11678236816),(84,2109529069008961982502910709399558),(85,12953042969),(86,9076870065234516426854),(87,255046175904996590710226837541),(88,468414498118836241),(89,1071982617677865062),(90,8560194582591139094669),(91,120958427045972),(92,77076437460841737508143201),(93,1031434826123780229),(95,100067035111527),(96,974901),(97,905332388095271008),(102,118208037331091),(103,15638012006),(104,7416415375880193605790),(105,12148088985),(106,905316444572622988),(107,32988905807891),(109,6752323570481449033864),(110,247727119315181573),(111,128108474212454),(114,100615784177716),(115,12953329817),(117,1153051260469190752),(118,572010482681241625),(120,16577388646),(121,8449514115398760734873),(122,17046683673),(124,12953329760),(126,9076770979995400216723),(127,436899197473169440),(128,106113342316597),(129,9076770962402073321622),(130,121501739647029),(132,819742003801809042),(133,117659959255191),(138,1049464070926041191),(139,1062975419295539302),(140,382836206574133256),(141,130307497607301),(142,864791744238755900),(143,18112881600836621668677578244063543300),(144,3800484182882397790244),(145,531472589483319315),(146,129754520223907),(149,815249399961763924),(150,968374537346556000),(152,1044961021390299300),(153,3837377684775725506565),(154,15637749862),(155,114912186630240),(156,16577650790),(157,77379443782593026330927200),(158,1062978719508242589),(161,69824693149756),(162,17114783846),(163,137453584662691),(165,792721501052207157),(169,100616656707686),(170,463918595274367017),(173,55531511914573),(174,2150192940043835476612703305383940),(175,53331481927712),(177,1153052362329890985),(178,1153052362061512873),(179,1783483732595408962),(180,105558821044277),(181,14462684238689358585862),(182,109961363914817),(183,7416473913328426647685),(186,995415378443247713),(188,2555875795345253617333169390428166),(189,7896026217644439642164),(190,968384433957421152),(191,905329638778912864),(192,140203773485158),(194,8043591157540055138444),(196,83571407069208),(197,16040452198),(199,53332622934033),(200,88521357631584),(206,88521223381088),(208,88521223315552),(209,9445602261084834865248),(210,140200686035097),(211,88520954880096),(212,106113677860960),(213,106113677795424),(214,1148555358362189920),(215,54709870771772868245856328),(219,529870376669163829950157144080),(220,609136625364764877852272533606),(221,144295842330118956928087767470562292736006),(228,8523792494),(239,1841997538375368710),(243,9445804950009323208909),(244,1837526928123854914),(250,46733271146501),(252,118210990497894),(253,105563317854232),(259,1769972933713297474),(260,1031407881914130456),(261,1806001730732261442),(262,70124191579785292424700040),(263,6789226070776596381832),(264,1751958535203815490),(265,74357719574409956944035942),(266,574473397164594660909236666464),(267,15369412755),(268,572010485164548127),(269,1031442525658071142),(270,819750800968704162),(271,74355727132369921017823335),(272,819752450236145767),(273,60480052191273),(276,810731501515186228),(277,2150165700526493052943256478859268),(279,6530611312989726621721),(280,1824016129241743426),(282,62870636617056572025176197),(285,7248552027),(286,123315119623181584432799810),(287,109962437927015),(289,8560320627847918428180),(292,2150185509078647855449013489909766),(293,125352782102592),(294,32040076413534074370097218),(298,129207985635491),(299,129207985537164),(300,864784047455862836),(301,7084256873567463669824),(302,17282012679046653944604089284296753156),(303,923337440017752197),(305,15772041370),(306,4021867644610805334082),(310,262470491963644309505084358662),(311,9076626847212990832787),(314,99514325835841),(316,463925193149530172),(317,17180557364),(319,477880520911053360871424335876),(320,8523710556),(321,131403519107230),(322,9408902453010965594214),(326,29016581061176261829853190),(330,3062407236756957167620),(331,106113610194997),(333,96218610172044),(335,163424709428498568361369796612),(336,9445795941158921568352),(338,1062975419631042662),(340,995384587889705057),(343,70125113998062017867710609),(345,970583378695953333385852747782),(346,454910296507981849),(347,4990047234985534171455083548172370),(350,129754184671396),(355,633896632567296182935022911584),(358,463922444504834121),(359,360328107062009881),(365,3984951630217771196469),(368,139646432944181),(370,15089873537195483340806),(376,8559861263434839941145),(377,3691298838),(381,30529029805961730265759748),(383,14027333728),(384,9408776336827094974560),(385,55314591999032214910992485),(386,262470491963644302907209203716),(390,3837377684225969913892),(391,129757741351014),(396,8707908152265480200294),(397,69218936178212807294337126),(402,139650326241406),(403,8707908163813707972808),(411,12953510032),(421,17114259600),(422,32989040255012),(423,1053962173263577112),(425,1062977070777794662),(429,32039854998554296940249104),(433,1157554859559575692),(435,15369535657),(436,89070240825411),(438,125357211713636),(439,10201096245),(441,108312768168068),(442,109412279795844),(443,35560520382238844951607293346256166967),(444,124805442584708),(447,495452590638030889),(450,9445723872017259429983),(452,2048733842747781322038237747789828),(453,454910296776474660),(455,454892702778204165),(457,1153051260939215017),(458,125358017413317),(459,112163609419908),(460,125357748953220),(461,1004359347591618633),(464,179226167279687),(465,179227241021511),(466,179227241136199),(467,1053962173263577153),(468,14362935495),(469,1031448572972048517),(470,15369314406),(472,13423386765),(473,2474746156930646931135429018665020),(474,15369412710),(475,490949539156009030),(476,1148528418851520614),(478,100065759207478),(480,2150145890765781392725942449782788),(481,105565331324982),(482,572022027553480751),(485,4501537032622733172755),(486,1925222),(491,824258248953372773),(493,2048768509300564448245748093591558),(494,20272836556408327138342669462131646470),(496,100617462030438),(497,15368618036),(499,1153061709118423142),(500,1107986675685179542),(501,112710814679172),(505,77379443800614570726457440),(506,117657945423937),(508,16845996116),(509,8449433037409784758374),(510,1153047412648313001),(512,490949539156008968),(515,4095668131704727093314),(516,17114472544),(519,15906586708),(520,9445732883614561083488),(521,3136275284443231682585),(526,2576128493783130481340192714539049),(527,707149809530183741),(528,9445881521097921052768),(529,1062949029674057861),(530,756693258285949060),(531,1876149),(532,95668317429856),(533,9445881512843329151029),(535,17248559200),(536,101167217803411),(537,140199075274854),(538,17249067104),(540,14027432032),(541,12147466324),(543,14027399264),(544,1040478),(545,59929088598036),(546,14026940512),(547,1031429879932190872),(548,1472735358306844738),(552,531454995955261475),(553,8707894637617837539461),(554,120959165268032),(555,9445804952208547586144),(556,1153052362329948318),(557,75566940541931965434445970),(560,106115086327859),(565,1031433178601300070),(567,110511455936657),(568,4501537032622934777875),(571,121509793472608),(575,106115020062760),(576,4827797863493787298636242756108390),(578,105563585749045),(580,119311441666144),(581,119311441272928),(583,119310501748832),(585,4686022498754461663263),(586,140198269886611),(587,12214337590),(590,4501537032623471943730),(591,3579051192555890188294),(593,531454995149791251),(595,8560118009301034016901),(596,17282012711235815049118109347317071876),(599,436899197338927172),(600,2109620688360445503514210801336324),(602,217711557312578),(604,140202699579488),(606,15053092658833045274690),(607,121510732996704),(608,140202699612256),(609,121510666272865),(610,14832336993),(611,125352849088577),(616,963870384339034196),(617,69826908004443),(618,2150163224646783453100124716187652),(619,8006792250477536354356),(620,250091696365773243590698541062),(621,83419276146178875927494674),(623,127558718431365),(624,7181475932),(625,15906611327),(626,122610245099616),(628,140202699120736),(630,122610379268192),(631,9445723876418527690848),(635,141304291393633),(636,1581200),(637,128657491853511),(640,8412611571668608532521),(641,69826907758642),(645,122601385664534),(646,9224480051020600803506),(647,1499280),(649,9445732885817342558304),(650,8191345279406278180960),(651,9445732885816805687392),(652,131400163344502),(659,1125997774183284880),(665,139650124816510),(666,1450142),(667,59380138156092),(672,17114341520),(674,2089104),(697,633895425966095133300089233584),(698,70125667436400930001584260),(699,3691421734),(700,140753461944465),(701,14698307716),(702,1153027619761332384),(704,125904618725509),(706,95668317429913),(713,3800358068347996520473),(719,1153061708178980966),(728,140201759875168),(734,125909316288644),(751,1648386740300103782),(765,414377899861417989),(777,12148162693),(788,1044936279962222629),(793,807172572689274221733289058323),(807,14362771575),(839,454914145604149284),(851,129753714761861),(853,14647012050793696116740),(861,92919202783284),(865,92919000891444),(867,3219773),(871,3252501),(873,3350805),(880,6107603012),(881,3318049),(898,3350845),(899,89070240825351),(901,3252551),(902,3691421718),(907,905319193217540233),(908,53332488495121),(924,1062977070777671843),(935,125904685727877),(936,1026909785281298532),(937,89070912028804),(952,89070240825428),(961,810737003167514676),(993,864780198695960640),(996,128657491853468),(1007,819744202422255670),(1012,67076987985997),(1032,87421711753356),(1062,128657491853396),(1070,1026913084486623269),(1072,100616656674969),(1086,118781315506006526395465732),(1106,53332152868895),(1107,64877830266918),(1111,129754184507532),(1117,810740296265998376),(1118,797228950245154852),(1119,11878801468),(1128,53330676514841),(1130,127558718603428),(1131,127558718603445),(1132,56628540227625),(1138,15369412786),(1141,990890884806713396),(1142,12349513892),(1145,1153049063324942481),(1153,833265447134036008),(1155,59380608049219),(1162,47834460618772),(1169,30240126828564),(1172,8412580045369423429668),(1179,9076820519591300816919),(1192,1062946280425365637),(1196,62870636594534725597626501),(1197,1053962173263970376),(1198,1482921),(1200,127558718357668),(1204,6174507059),(1212,8523710524),(1214,59380540940324),(1216,486444290798067748),(1223,1482915),(1224,69825498636343),(1225,382838957232390169),(1228,486445941139144740),(1229,64874877435911),(1234,328785314464317460),(1237,382835108740366361),(1238,382851052867067929),(1242,328785314934104084),(1247,486445391383535689),(1248,50583374045252),(1250,17047142519),(1251,15235195044),(1255,50583374045204),(1261,752158315597078536),(1262,46733271146515),(1263,414377898519330836),(1264,121509793628330),(1268,3837377668281373466665),(1269,53332018872340),(1273,67077457846357),(1274,382835107532316680),(1275,12953493657),(1276,3837359656632314044433),(1277,30240126844950),(1280,12282405017),(1288,8523792478),(1294,3726625148994528288776),(1298,1144035262369865854),(1299,8523579452),(1303,531472590490353686),(1304,67626139820100),(1305,50583239688252),(1308,62870636635070971071570060),(1311,56628540252201),(1312,7416383839136856023180),(1314,12953288830),(1318,633883637500336694137533497496),(1323,69826908004439),(1329,69826236915797),(1331,35737685082132),(1333,828755251309977733),(1334,531481937547378695),(1341,125357748199527),(1342,106115087179830),(1345,8560320698774136848516),(1352,1053962173263904832),(1353,1053962173263806516),(1356,436871705521192977),(1357,2576128492272046993798200480104454),(1362,463926292661215268),(1365,1053962173263822902),(1369,1677885447),(1371,53332421550100),(1372,125357748199465),(1373,1053962173263708200),(1374,12349513861),(1383,14462634679850527547410),(1396,2147688455),(1402,1053962173935091798),(1405,486445941138989091),(1406,3984965149811403989012),(1407,100067638698036),(1420,100063477383175),(1421,6174711875),(1430,752698978318211617057430175752),(1433,572010485097603104),(1436,69825498619964),(1438,47152018080079915230937104),(1441,328785314866995220),(1443,486447590608248900),(1447,53332488216599),(1455,6107603004),(1456,3984965149814021595204),(1459,140750441873568),(1461,69827176415287),(1465,14499438109751106387972),(1475,3726625139097782788121),(1477,105558753910837),(1486,1067461420562292834),(1494,3984965149812410720297),(1495,486445941139406916),(1502,6510305340),(1516,454916894383218748),(1519,1053967671761666148),(1520,486439342995701820),(1532,3837377668281373466660),(1540,7181475900),(1552,7084364974254185283648),(1555,454910297112125460),(1556,864791745782644800),(1567,9076626847213796245663),(1576,1144042962843959422),(1596,68916298890426031279243397),(1605,224854423347252),(1607,3984965149813551734804),(1608,486444290798067732),(1609,1507509),(1611,6789217030038277103708),(1612,50583239335955),(1613,3837377677625947004933),(1614,414377900465627161),(1622,864791188107345973),(1626,4353823461296977666073),(1631,121508920295477),(1636,12282405033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479550 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x264c57e867b13bd 0xb5c34040f781c2 0x40424241138c36 0x2fe4231811282b3) (w 0x1e640ac82dd05c6 0x8943e8885d01ee 0x564197811c8227 0xd4a08ec2b90f7a)) (q (w 0x1e644d6837b0ba2 0xc0198621023a 0xb740ac8798823b 0x52a08ec11d1356) (w 0xa143ea8b390352 0x174400183510556 0x10d42cf417182b2 0x1efc0a1849f0faa))) (q (q (w 0x1f043ad815902e2 0x5c62e880030066 0xcc08e81c111a9 0x44e00181130086) (w 0x1f3404d832f0f79 0x5fc21f84ef0912 0x1efc0828243085e 0x1f043ad801f01c2)) (q (w 0x4763e280c10006 0x1f4408e81710f31 0x44c2c385970b36 0x47600183b48227) (w 0x151426085790f91 0xf34024843507ce 0x7fc25141718cde 0x22944e784db04da)))) (q (q (q (w 0x59c3678643003e 0x8cc0d9824e8327 0x65614981ff04fa 0xd6c179822d1439) (w 0x2cf41ac8505169e 0x64c1d2819502d6 0x1bc43a687190bbe 0x59c11882070e16)) (q (w 0x1ef43e0875b0932 0x56c00f879901ca 0x165c0b884b709c2 0x1f4400184c70faa) (w 0x44c3dd87bf023a 0x33c017839881cb 0x1e4303841904e2 0x15142e982ad087a))) (q (q (w 0x5c426280e50f92 0x131c3ea8049079a 0x1eec00187bf023a 0x13643e2402f8226) (w 0x1d6c0d280b90f32 0x12dc11280030f82 0x322c11e40798556 0x1f5405cc661144e)) (q (w 0x12dc1a887c100f2 0x1e608987bb005e 0xe043ea83b90f89 0xc33e8baf0cc2) (w 0x5c63308a4481cb 0x10bc02485b10c11 0xbfc30441938556 0x5c4217868b0bae))))) (q (q (q (q (w 0x17040c987d50c7a 0x1e42cb82ab01ca 0x2842072c003005e 0x13e43ea8445070a) (w 0x15f43de8643066a 0x19841ee4171885e 0x1e642a087c50faa 0x5dc0d481ab02fe)) (q (w 0x1e407284ad02e2 0x1eec00187c10eb6 0xbe2cb802f0226 0x1eec017811d0fa1) (w 0xbfc305402f8226 0x198428c4079885e 0x4d403c863d01cb 0xbc3dc82b10006))) (q (q (w 0x740bb814a80f3 0x1eec017847e803b 0xac41a88079003a 0x1aea03cc02f0f72) (w 0x1e6401787b90202 0x1d4a03cca4500f2 0xa9c25381e10862 0xc5c00181350866)) (q (w 0x1e43df801f0f32 0x9d43ea802f0f72 0x182a080c0790f7e 0x10d415380490812) (w 0x5640a1849f0faa 0x7c3cc81010f76 0x1ee409a80790f7e 0xc3e0875b005e)))) (q (q (q (w 0xbe15180f28007 0x1f2a03cc5d1061d 0x126c20340038006 0x25e4330868b0882) (w 0x1114024860a81e7 0x1eda080c5870b12 0xddc44b411381ea 0xebc30981af019a)) (q (w 0x27140018083058a 0x7c3db8a011046 0x172c09e411d911e 0x289423b84bf18a2) (w 0xc00f87b7033a 0x2284447811d02b3 0x1edc18a8324823b 0x47441c80f581ea))) (q (q (w 0x11940e684b0823b 0x20e20b8c4b7061a 0xe040b880f502b2 0x22842cb811d10da) (w 0x1e5442d85330fe2 0x27a207ac427111e 0x674001411d8b2e 0x12b402a888e82b3)) (q (w 0x1e54001819d144a 0x3d440582e110b6 0x127c44741138226 0x216c3ca811305c2) (w 0x83207ac0f51016 0x29c27c411383b2 0x2ee05d825a82ff 0xc020c9c42101e9)))))) (q (q (q (q (q (w 0x7c3f34195887e 0xcac41a41978fb6 0x67604687da8337 0x6120d2c0c115fd) (w 0x32fc3fa418584a2 0x6be1fa88308357 0xa0d8c16d1051 0xdd406141b38852)) (q (w 0x2c00983a71576 0x16443f640c3802a 0x131c44541b58b12 0x64400141bd906a) (w 0x6860d080028323 0x70e4038c8f0ff5 0x74e29a83190149 0x25417989370d19))) (q (q (w 0x264444981390cc2 0x29f204ac63d103e 0x10bc00181a30136 0x68e25f80028137) (w 0x18400141d78a2e 0x10a429a814a80c3 0xae440683410686 0xab4287880c83b3)) (q (w 0x175c2dc8607083a 0x1984412863d0d16 0x18f425d81d90c46 0xc2e88661087e) (w 0x327405d87a083b3 0x20c4225800303b2 0x145205dc7f5105e 0xe442128a9109ca)))) (q (q (q (w 0x21c0be83d9071a 0xf3405d81f90912 0x21e112843f0356 0xaa05dc0a10b7d) (w 0xa2c04f402b885e 0x55c001409f8316 0x20d40cd80268317 0x1820cdc78d10a6)) (q (w 0xcd407a406186a2 0x66e030819a83b3 0xd5a0f9c4b901e9 0xcac533870d021e) (w 0x1274126410f8572 0x1a0433f85c50a7e 0x11d40db41fd9812 0x2240458a6d035a))) (q (q (w 0x47c01b803b0102 0x72c06085c50a86 0x143c409403b838e 0x10d40ca8101021e) (w 0x15242ca8589117e 0xec342824d0806 0x1864330866501ea 0xe3c0fe865f0c2e)) (q (w 0x302406b801f05ba 0x2aea01dc32b0182 0x10ac45f86090872 0x10d40578049009e) (w 0x186c33f81cb0b82 0x110407a404f8656 0x47c24c849b009e 0x72c0e782d91566))))) (q (q (q (q (w 0x25a415d8c0901ae 0x13e195861b0cfe 0x182421c83cd074d 0x9421a8049117e) (w 0x126424d844101ea 0x17042e2804f049a 0x43430d89690cfe 0xec1958c09003e)) (q (w 0x28a012c10d06de 0x94195818315d2 0x3d2012c01f108e 0x4f41d3403b886a) (w 0xc05b84bf08ee 0x212027c801021a 0x10d407a804f11ca 0x13e40082c504f6))) (q (q (w 0x13c2e0843b0cf9 0x10d407a86611002 0x13e13d84f704f6 0x13a044c32b07c5) (w 0x1a02027c3510d0e 0x14ec330863d01e6 0x13a044c8470112 0x2244458085004a)) (q (w 0x129420788ae809f 0x23441568077083e 0x10d400180b70a8a 0x9ec400804f01ea) (w 0x1dc2012c88b004a 0x25c0328a6b041e 0xc440a9834b04de 0x2e2c0134065828a)))) (q (q (q (w 0x216423878106a2 0x3d403288190d86 0x19601287ad009e 0x13c07a84950005) (w 0x25e04180028113 0x1ec4a88b9d0061 0x20c3b8805f03c6 0x148404482a70006)) (q (w 0x943d680650b12 0x97c63c40659116 0x16c03d81ed08de 0x20c3b885450692) (w 0xb72044c801092a 0x645c582e300e6 0x20c04487710396 0x211c3c08351092a))) (q (q (w 0x943d6804f01ea 0xc03287e71116 0x9633780f48033 0x3d2024c04901e9) (w 0x13e0278065868a 0x2062039c0bf04d5 0x13e400804f010a 0x6602784270031)) (q (w 0x266c17a827702d5 0x1f5c03387f2809f 0x7c0b58293093e 0x19c1a28b1880cf) (w 0xd5c1aa8207009e 0x186c331836b080a 0x1a045de85371466 0x640a180f5096e))))))) (q (q (q (q (q (q (w 0x5040ba8958809f 0x20440a680a50a6a 0x200a033c58500f6 0xc06380cd09b6) (w 0x9cc03340858f3a 0x1b4c04287830f3a 0x7c25b8b1b03d2 0xc041832b0032)) (q (w 0x25640524089809e 0xa4407a83470b0a 0x14141ac8219085a 0x1ec38c82e503be) (w 0x2242c281568147 0x1ec40880a304e6 0x7a436980850f06 0x20c3b184b71636))) (q (q (w 0x6400f832b0f3a 0x1e72042c04f0006 0x201c001801f0b02 0xcac00c84b702b6) (w 0x295c07a4089809e 0xc06684951006 0x1d3c40340a38f3a 0x23aa057c4b709c2)) (q (w 0x20440c2858500ce 0x8ec2e086a700f6 0x204405780850932 0x28c3c1807b0112) (w 0xcac001879d0106 0x13e00c801f009e 0x13c31e80650349 0x19e2a280f4809f)))) (q (q (q (w 0xdc01c89fb0ecd 0x20e00f8018806f 0xea2042c4c101e9 0x22604c846b08da) (w 0x6204cc019105d 0x131c00c40a38286 0x2de0f58452815f 0xd32060c5a90261)) (q (w 0xa9c1fe40cd8656 0x3ce168814681af 0x852080c5910a01 0x113425740df81be) (w 0x47e247813a821f 0x9e2098c4bb02b5 0x96c242413b86e2 0x50e3258178827b))) (q (q (w 0x3d20a3cb1b09a9 0x194c07a41578caa 0x5ae33580f482b7 0x3d20bac66d01e9) (w 0x179c07a4145828a 0x60e2f680f482f3 0x3d20c2c33b01e9 0xcfc07a4195867a)) (q (w 0x6de1a480f4835b 0x3d20e7c34701e9 0x13a407a41818302 0x3d634a80f483bf) (w 0x13da01fc687007d 0x4fc00141e38d0e 0x5260a48002827f 0xa0a0c1410005))))) (q (q (q (q (w 0x664001407d80fa 0x67e0cf80028333 0xa03dc07b0005 0x634001407780ee) (w 0x7ae23b8002831b 0xa0a8c1510005 0x534001414f829e 0xec02486028007)) (q (w 0x7f62e58458829b 0x7fe0f9839b1061 0x2920ebc1a103ad 0x32d4418420d8322) (w 0x1a2107c39d03f2 0x2fc0db80a5054e 0x8560128329050e 0x3120dfc62d037d))) (q (q (w 0xaec18240c580ee 0x86617182dd01c6 0x277a113c13f04c5 0x1f0a0ddc0e10376) (w 0x132c07a422d827e 0x3cc0a083288463 0x19410e40f384a6 0x33c22b4233839e)) (q (w 0x145c0c88534847b 0x6840e942418c1a 0x1dc0c541d38322 0xd0c126c0a50487) (w 0x28bc077880d0682 0x74c28a84891062 0x289c34684ad0996 0x10fc1d1814d0cc2)))) (q (q (q (w 0x30240b3870b019e 0x20a4412838b16be 0xdec0be40ef8132 0x1844320854d1062) (w 0x53a077c82901de 0x6fc079414d80ee 0x13ec02e414f84a6 0x514316817502d6)) (q (w 0x6fe0ab80f482cf 0x93e0ba816b17bd 0x6fa12dc3a71521 0x13b40b241bf8076) (w 0x59609a814501ea 0x6560d681950149 0x2bc3cd837f0091 0x1220d6c5d7003e))) (q (q (w 0x68c12d425f8502 0x97a130c5bb082a 0x2aea12fc5c1095a 0x97c0d18aab0446) (w 0x97e2dd85d7082a 0x324c13083170616 0xc4c183825e84c3 0x2b212fcc9304c2)) (q (w 0x13ec00a801306f2 0x138c0ec42618016 0x7cc0ad80f484db 0x9be0d1840e81eb) (w 0x9ce2e084ad16c2 0x9be139838104dd 0x9bc20a81a312b5 0x5943f0426f8b96)))))) (q (q (q (q (q (w 0x165455c804902ce 0x1054137858714f6 0x172c5ef41658076 0x9be01d84150326) (w 0x81435584b50cf9 0x6fc40f808f05ea 0xe7c26584750246 0x8c1be826f059a)) (q (w 0x19044e7844b1382 0x170425680f51126 0x21a4429878d0076 0x10540b2824f1116) (w 0x16ec0d18bde8047 0x174420a81650046 0x96c0c281088047 0x11f4243848b02e6))) (q (q (w 0x4c27d81f302b6 0x2f40ca825a811f 0xdcc1e883d5091e 0x13ec00a80130c16) (w 0x10542e485a90236 0x2f6011843f0076 0xf44155848f04b5 0xdcc27d843f0c16)) (q (w 0x42600a80130016 0x564064850b0001 0xe1c33289cf060a 0x152433e84e1001e) (w 0x72c0e281cd1526 0x12b412d848f12fa 0x541b487070b82 0x148420a800b0026)))) (q (q (q (w 0x33c2d78abb04da 0x10545ef81090b0e 0x2f4011843f0076 0x172c57a400b8b96) (w 0x2e0d184150016 0x18bc0ba816b011d 0xec20a800b01ea 0x21341d381048017)) (q (w 0x10542b98a93091e 0x17d4011843f0076 0x2c12f85f90b76 0x20c0c4400b8346) (w 0x2e271800a801f 0x13e2009c13f02a1 0x1ec0c5402380ee 0x102c11a8270811f))) (q (q (w 0xea203ac075082a 0x2b205ec05d01ea 0x5140c0816b0176 0xb4c1688782815b) (w 0x41600f80988177 0x148423980490461 0x18c4315854902ba 0xe9426784488213)) (q (w 0x1c4208dc2cf09fe 0x229c2b6412390fa 0x80c00d81230742 0x174c549401b8b22) (w 0x1d41ca41238b96 0x1d440f6805b0062 0xc0c58a41027e 0x14d405280770332))))) (q (q (q (q (w 0xb140e780f3036e 0xd440de836d004a 0xa02dc24b0063 0x88c024415d827e) (w 0x11c11141658bae 0x6061e2809282e7 0x62654c829513d5 0x60614f81810471)) (q (w 0x60414f811105e5 0x100408d41118312 0x214c434811500a6 0x244067411b8fda) (w 0x1814216811b079e 0x27cc2e085b50c12 0xc4c3f6888b096e 0x2644449835d06c2))) (q (q (w 0x1a3426581c90bae 0xc1c40f86430cc2 0x16c01888351926 0x145c00586088123) (w 0xd741b0811b85fe 0x7242eb809106be 0x16c330868d0996 0x324c183881f0c86)) (q (w 0x222a02dc031106a 0x1e3401588930136 0x166c55c864310a6 0x6d4183881f0fda) (w 0x20d4649831300b6 0x40404a402b8062 0x3455c85871322 0xc4c02d81b50fda)))) (q (q (q (w 0x324c183881f0056 0x20d40558031106a 0x27dc3d9400d8062 0x360188835001a) (w 0x28e2015c2d101e5 0x66c40f4031888a 0x64006880700ca 0x13e200cc351037a)) (q (w 0x94c154405b8486 0x4fc26189e100ea 0x1dc0c580030282 0x34030880680eb) (w 0x3600c88351116 0xa7429a81df023d 0xa3c0db80a48033 0x2560b480988123))) (q (q (w 0x13841c38665002d 0x1f0a00bcbaf0cfa 0x2af417680fb03b6 0x26e18581570206) (w 0x187c17d80c905ed 0x26046488549039a 0x2ae32183810b2e 0x187422781330951)) (q (w 0x12ec33d80aa81e7 0x165c37080f308ca 0x19ec4c040fb8702 0xbb441881c11382) (w 0x3ec406830b025a 0x3ee1c088250ed6 0x2f8437084bb0155 0x7044c040ab8702)))))))) (q (q (q (q (q (q (q (w 0x2ac406830b05da 0x42a055c0fb0ed6 0x3ee289812f03e6 0x2b454881750325) (w 0x165c090854d0a3e 0x2b6177803b0fb6 0x14fc0e684710951 0x3ec24583a9015a)) (q (w 0x1dc03e807b00e2 0x12b433a818b02a2 0xbbc32180f308ca 0x165c412876b02b2) (w 0x20a41c0803b0fb6 0x1dc03840ad8b82 0x1f0c25680db0316 0xbb441881db1382))) (q (q (w 0x2034185812d157a 0x20a41c080ab015a 0x1162038c7db02b2 0x203400581df02ca) (w 0x10fc04d84ef0002 0x26401d8071091e 0x56400680950fea 0x73c12640718fb6)) (q (w 0x940154095836e 0x3344c087fa8137 0x324084845a8157 0x64c401851f018e) (w 0x1524098825d028a 0xe044df80f5168e 0x1d8c3fd81c3004a 0x2bec05581cb039a)))) (q (q (q (w 0x165c3218165120e 0x2662055c03b001a 0x1943f9881305b6 0x31e03287f2815b) (w 0x165c05580ad0396 0x87410940ab801a 0xac0e7851f01ea 0x4842a68145004a)) (q (w 0xec06687fb0702 0x2b62cb816505de 0xe242388675028d 0x7143fb87630ff6) (w 0x72c2a3853f039a 0x17142e18643015a 0x4742318968815b 0x31c19582dd05c6))) (q (q (w 0x193c0f98058818f 0x32c25686750c46 0x3cc12e8147184e 0x7143fb87630ff6) (w 0x72c2a3853f039a 0x170c2e280ad018e 0x342cb81590156 0x15e413040598076)) (q (w 0xf34033821d0326 0x73c012802b00ca 0x2ae02481450076 0xab430640ad92fa) (w 0x2ac0338115088a 0x2b4063c5c10076 0xab430540ad801a 0x2ac0338115088a))))) (q (q (q (q (w 0x2aa064c1650076 0x340648813137e 0x704176830b018e 0x29202cc059015a) (w 0x11640c18717018a 0x400581df0a6a 0x164247843f09de 0x16603881590076)) (q (w 0xf6c10886e703a1 0x15245a380210a4a 0xe042ca8c910aa2 0x4c437080c70043) (w 0x1f7400687e10702 0x1162055c0590ebe 0x7ac00580c302f2 0x427781df010a))) (q (q (w 0x2ac247803b087e 0x264038815900b2 0x5e00b86848003 0x20a421f81b708b1) (w 0x3d441889c10702 0x2c12d816b02f2 0xec25681a303d6 0x6840e780a480b3)) (q (w 0x164038c0950322 0x166000800d0132 0xa440df80570785 0x8f40fe860903be) (w 0x27041c0816d087e 0x5ac0bc80f507ea 0x68c0f5800b074e 0xec3ab87a3095a)))) (q (q (q (w 0x16404c8071003e 0x1e6a02bc001001a 0x15c0008059832e 0x15e2e984188003) (w 0x145a038c15908a9 0x2a4404281d7041a 0x2162e585d30306 0x16bc21f80eb0c16)) (q (w 0x1c43d082b51052 0xa9c04c87f50356 0x2b648182ec8157 0x2d8437084bb0041) (w 0x11a2010c3810b2a 0x1dc03340c381b2 0x842e080c584e2 0x8940f088250ed6))) (q (q (w 0x2c04240c78132 0x16bc21f80eb0c16 0xa9c05580c71052 0x2e01d8001001a) (w 0x216012809101e9 0xa9c0ac80770061 0x2d7c124403180ce 0xcac06689dd1812)) (q (w 0x5b42e080208123 0x68403b80d504e2 0x78411282a700ce 0x1e7c09880910f3a) (w 0x26400f87a30eae 0x8640e383048123 0x12ec4ee81f51812 0x1e7419580550966)))))) (q (q (q (q (q (w 0x2ae00f87570f46 0x30fc30585d70605 0x5b406885af087e 0xc241eb83e10286) (w 0xa9c05581e10586 0xfd404881570c82 0x26400f80310eae 0x69c20840318076)) (q (w 0xec0f9848b010a 0x34000800b0062 0x9e19580268063 0xc40488cc90155) (w 0x2c04c8001001a 0x2e1558a4c8003 0x672000c1d90001 0xab403a4031809e))) (q (q (w 0x674000409180ce 0x31e04880008157 0x19a064c0771481 0x6c06740cb8332) (w 0x5b430380ff156e 0xab41c085c106b6 0x190c0b88c97014e 0x1d5c19081ad00ce)) (q (w 0x141421680cb0786 0x165c0988b1b09c2 0x26400084b7009e 0x2ac0638177001a) (w 0x32c3cd40d180ca 0x2aa063c0c701a2 0x252055c0c7020a 0x32c0a540958196)))) (q (q (q (w 0x2b2063c2a70fea 0x26411280c703c2 0x308417540ad8f42 0x1704138807b00fe) (w 0x78425b8825002e 0x264153801d0fea 0x271c02e4017844a 0x1244148643041e)) (q (w 0x16242ca880d028a 0x78400b858707ae 0x264153801d0fea 0x400680ab044a) (w 0x325a00bc0ab015a 0x26402784b7062e 0x5dc1ad850480bb 0x19c048807f814e))) (q (q (w 0x4c4010823b09c2 0x89402e87a30eae 0x1fa010c099096e 0x198c03380910262) (w 0x34c3d189f30cca 0x842ca84b7009e 0xa9c06240218132 0x13c01085c103c2)) (q (w 0x5c0558001001a 0x292000c017020a 0x89a00bc199031a 0x764000402185a6) (w 0x17607380048003 0xfa03ac07509f1 0x10b41c9407f8512 0x414085050b82))))) (q (q (q (q (w 0x5dc00081e3096e 0x5e15e80168123 0x1a3c4f981c10b82 0x340a580911052) (w 0x96425b80010cc2 0x170407281628123 0x12dc000863d0502 0x405781e31052)) (q (w 0x2ae64584bc814b 0x2941c08bd9021e 0xa9c04881fb003a 0x3405787db104a) (w 0x24625b80010cc2 0x2052c4d30155 0x3425b8b1b0172 0x4057809100c2))) (q (q (w 0x54403d822c8123 0xafc22840ab8316 0x18cc000863d0d56 0x2b6000863d0e16) (w 0x28442eb84cb0235 0x3e4155842f0392 0x1f6a05cc0010c7a 0x2e400080af12ba)) (q (w 0xc743148922818f 0x1141a087f50786 0xad441485af13ea 0x5640d981fb01c2) (w 0x34153814b02ee 0x2bc05c87f50fb6 0x2bf2022c001018e 0x31e2cb8bad08c6)))) (q (q (q (w 0x32e1c480d91369 0x34621f80cf03a5 0xd040e480470785 0x94413480d10382) (w 0x4c40bb80cb1052 0x18f414e876b1936 0x20940fd800d0b2e 0x2e400080af008a)) (q (w 0xb1429340cb8366 0x31c0a086730fea 0x174c2e5828104b6 0x340d080cb0b82) (w 0x2e400080af008a 0x14c08c8388818f 0xcb405686fe8197 0x151c0be80ef1062))) (q (q (w 0x20a45c385c106f6 0x165c64d81310196 0x114412876b03f6 0x2e400080af001a) (w 0x3cc061825c815b 0x2b2061c5971936 0x30c2a3838102e6 0x20943b581fb0262)) (q (w 0x402280af0172 0x22f40a740ad801a 0x32e16281db024a 0x1f0c0a485350845) (w 0x96c11382630686 0x32c05581eb0346 0x1fd416280ad101a 0x31c2e0854701ee))))))) (q (q (q (q (q (q (w 0x7ec2cb81310186 0x2bc05c88250ed6 0x2b60068001008a 0x19c412d807d00ad) (w 0x12b4055802b0ce6 0x20a421f80ad0502 0x31c061837b0702 0x3402281fb0262)) (q (w 0x2bc05c876b104a 0xf2c23440578002 0x14fc2a380f304ba 0x5ba056c597039a) (w 0x524414837b03da 0x98c55289290f86 0x68c54883cd044e 0x2b406580ab03d6))) (q (q (w 0x5643b588250b2e 0x198431e80450fd2 0xb1402b800d0b82 0x2e400080af0fea) (w 0x405780b902d2 0xa042568454808b 0x56405c80af008a 0x99a022c00100ae)) (q (w 0xfe4476807d06ca 0x2640ed82530056 0x262015c27b1002 0x61a022c0450172) (w 0x1b8c2678b33031e 0x2bc38087030416 0xcb402284b70002 0xa042e285c3015e)))) (q (q (q (w 0x12dc2498b1b0d02 0x431e800d0cc2 0x2440224057808a 0x15e03080568123) (w 0x1a0405781bb0149 0xa042e285c30cc2 0x34000863d1636 0x2960488045096e)) (q (w 0x151c37a810f040d 0x2040458237165a 0x15c05280350072 0xa042e285c3015e) (w 0x40488b1b0b2e 0x67402284b7001a 0x89400080af008a 0xaac03a40018122))) (q (q (w 0x67c27c400d808a 0x722006c00d006b 0x3404c40398bb6 0x12c1dd40018002) (w 0x94c0ea8268801b 0x15e29d8000808b 0x203ac3b50001 0x111c0004081884e)) (q (w 0x2461d680008117 0x2052c5ad0001 0x23cc00040ad871a 0x2e62d58000815f) (w 0x2061c5d10001 0x14bc00040c791ae 0x34629880008197 0x2069c55f0001))))) (q (q (q (q (w 0x155c00040d58aba 0x36e1c8800081b3 0x2075c5a90001 0x258400040ef8ab6) (w 0x3de02b826481e7 0x207dc2550001 0x2a0c00040ff89be 0x40e39c80008203)) (q (w 0x2082c2090001 0xd9c0004109864e 0x35e06b80008217 0x2087c0570765) (w 0xcc00040b7816e 0x45610d80008067 0x208cc31b0001 0x10c000411b854a))) (q (q (w 0xa601480008087 0x208ec3ab0001 0xfec000411f84ae 0x49624080008243) (w 0x202bc057080d 0x2cc00040df81be 0x4b60f380008167 0x2097c1dd0001)) (q (w 0x45c00041318542 0x4ce0f78000822f 0x2017c02f0001 0x7c4000414383ca) (w 0x44e0898000828f 0x20a4c2170001 0x224000407980f2 0x21e04380008113)))) (q (q (q (w 0x2060c0c10001 0x12405940018b7a 0xa60a1802882af 0x33c0fc81b90235) (w 0x42208dc1390086 0xaba084c0430066 0x50c27c80af06c2 0xa8c08b82710762)) (q (w 0x9a2057c1350286 0x4540dc80a10556 0x28602180cf03f2 0x3cc08ac3b104e1) (w 0x58e531880081e7 0x2bc05083ed0211 0xe40f440a18272 0xe944fc83b70566))) (q (q (w 0x1bfc36387050e16 0x19842cd8163065a 0x1d8c3fd87d71672 0x18f440087f30fee) (w 0x5ec03084d08073 0x28606180a1015f 0x45a08dc0290235 0x4560a182a3022a)) (q (w 0xe408884cf031d 0x32642fd80ed0b36 0x1d8c3fd87d7096e 0x20043ce87f30fee) (w 0x37413f40398c7a 0x20643d687e70572 0xd4401c836f00c2 0x11b408d81150c7a)))))) (q (q (q (q (q (w 0xa0425b884c8073 0x3762e085d30b96 0xfaa01cc0a10072 0x3cc03e812f02ba) (w 0xcc155810901fe 0x2bc01c811b01ce 0x35201cc0a101ba 0x20401c407d86e6)) (q (w 0x27cc2e080288073 0x264027819d0cc2 0xe601c80750053 0x2b406940a183b2) (w 0x12dc51889f2815b 0x3bc06c837b0b82 0x67409a8143015f 0x28402780990086))) (q (q (w 0x26402180ae81bb 0x374050813503c2 0x3be4c782328143 0x10c02480330139) (w 0x37401c80ef028a 0x4bc03c40398142 0x8c00140798232 0x4bc08040038282)) (q (w 0x28619580a28047 0x1fd2051c2a70295 0xec05e40dd8452 0x2f60a280430092) (w 0x12401d812d02cd 0x183205ec0bd0086 0x10bc21f82ab0186 0x3fe067803901df)))) (q (q (q (w 0x4060d181eb1525 0xf345b584cb0a2a 0x3743308159087e 0x2643fa87f309ae) (w 0xbc403881fa8213 0x20340d580791062 0x33c07f81090142 0x2a038c0910072)) (q (w 0xe0c006400b885e 0x8e0218022801b 0x1e61c180e31229 0xaac06182ff0c19) (w 0x38e01c8033085e 0x10b4092829d0c0d 0x12c00683bf073a 0x3606180330706))) (q (q (w 0xb045b98161159d 0x2740fb82f505e6 0x1fdc02188030272 0x27c092404b8ec6) (w 0x34025846d0752 0x30c5b5868b0bae 0x7c330859b0066 0x1fd43f987fb0fae)) (q (w 0x7ea006c099034a 0x7e0bb81590826 0x6ac41487db08aa 0x38c04c800d0142) (w 0x36048803900e2 0x12401d80c30479 0x12401980bc8093 0x3601c800d0093))))) (q (q (q (q (w 0x3201cc0c301e5 0xd8c0a6400d80ea 0x12e5b384f900ee 0xa4038c32f0019) (w 0x36c0a380d280ef 0x18f407280b28123 0x21c3ed409d801a 0x21e00780cf013a)) (q (w 0x6cc141806f0535 0x4d405181430322 0xfa2037c1530166 0x52c074829113b6) (w 0x166c029801f134a 0x20a403787db0646 0x1fd40fd80e1010e 0x3407880710132))) (q (q (w 0x614029c077001e 0x55c0ce406f801a 0x1bc029800d009e 0xada029c0530092) (w 0x200c28a844b0996 0x10c26b80df087e 0x1e0a021c03301e2 0x23c02180230026)) (q (w 0x56401983cd0202 0x2643fa86610052 0x11540ce81588027 0x22403581208047) (w 0x2840d580228053 0x14c01480710026 0xc40244013801a 0x34029802900e2)))) (q (q (q (w 0x1432006c0750026 0x4e31686350196 0x16a011ca3f0019 0x174c0564029806a) (w 0x852019c143014a 0x3642bd85c10502 0x340a180a5023a 0x13e405f80688087)) (q (w 0x10c31a80498652 0xa425684c3094a 0xa8c0a1803307f2 0x200401187e7014a) (w 0x8e197800d1032 0xb540a4802b0255 0x122011c023058a 0x18b431a80130282))) (q (q (w 0x3405280af0c4e 0x4e15181430066 0x48c02580c10985 0x70402340038006) (w 0x1f5c11180350006 0xebc1a887f30f3a 0x340118013063e 0xe197802300c2)) (q (w 0x40c069809106e5 0x4e09980c301d6 0x18d4068861306f1 0x52400940238292) (w 0x28fc3f340038006 0xd4424b88010027 0xa6197800d005e 0x161a880050fad))))))))) (q (q (q (q (q (q (w 0x134c00d844301ed 0x7642ec89910502 0xa5c24b87630446 0x12dc002863f06a2) (w 0xbc25b8b1b001a 0x161d780e70052 0x39c15580c9066d 0x27dc00180050006)) (q (w 0x3ac07740038006 0x2fc12240038006 0x34061814304d2 0x50c05c8038800b) (w 0xa600182a30037 0x17742c9817f0125 0x1e74111820301da 0x1d8c3eb87f30ff6))) (q (q (w 0xae006800306a2 0x17642b383b71535 0x29c14087e10bba 0x28fc0e485771422) (w 0xd402584f9095a 0x34001823f0c8a 0xdc1a884970186 0x3432284610a06)) (q (w 0xae014831f0056 0xa440080131031 0x362009c32f001a 0x52017c0d1025e) (w 0xcbc015401581f6 0x2a40af80f68057 0x198425b849309a6 0x17742ec800d0c8a)))) (q (q (q (w 0x1fdc3f982230406 0x12dc2c782810ec6 0xa4197800d0fae 0xc3fd810d06a2) (w 0xc1a8805c8007 0xe0ec80130056 0x2a009c0290fad 0xc07c8029065e)) (q (w 0x6a414b87e68017 0xc00580130052 0xce416383368017 0x88a009c0c3085e) (w 0x1fcc27c833300c6 0x3421780c3065e 0x118446c84968053 0xa400683510026))) (q (q (w 0xc00686610c7e 0xe04081d90016 0x12005c2a70039 0x162002c0b9054e) (w 0xf0c18e8005147e 0xc006809901ba 0xa6001819c8027 0xc014808d0015)) (q (w 0x9a412881b28017 0x30c0a182a70296 0x1f0c083821e8053 0x30c0758091005e) (w 0xae001800d0cb6 0xa340a58201045d 0x3844da8b43003e 0x7e001800d0ed6))))) (q (q (q (q (w 0x13400f802b0361 0xc8c00982cb0cb6 0x38401480590b22 0x3c06e81fb0016) (w 0x4e00680030132 0x1b421280b50315 0x10fc075809107aa 0x2c400f402b8186)) (q (w 0xac0d889b5073e 0x6bc020891506f6 0xa402c85910026 0x374070800b0356) (w 0x340fd8099001e 0x3e4ae800b8006 0xc007808b0015 0x3e01180c68017))) (q (q (w 0xa2009c0030115 0xa9c00787f5003a 0x1e8404c82250172 0x77c29a400f8006) (w 0x3ac21f81310482 0x21200ec03b0186 0x5dc0a583f3055a 0x740d889b503fe)) (q (w 0xec3fa81ab01c2 0x3c3ed819d0026 0x3400587a10132 0x1941de400f8006) (w 0x7ac0bc834e8027 0x7407586030346 0x2c01d80c3087e 0x7e153801a803b)))) (q (q (q (w 0x19fc02b82230025 0x1e6c02883c10cc6 0x12cc25d81f5003e 0x1e8c005801d00aa) (w 0x26406e81050eae 0x34007804f0106 0x43a005c0810006 0x34407881b073e)) (q (w 0x4e0aa800c801f 0x15d200ec0030131 0x1140948127016e 0x6ac22a801b000a) (w 0xa9c05c80c3009e 0x91a002c0030016 0x50c02f802d00e6 0x44a00dc00b001a))) (q (q (w 0xfdc1cb803f00d6 0x7e006800b07da 0xe5c13583ef00fd 0x52011c00d0762) (w 0xec00f80230066 0xdcc09b80d70c0e 0xa9c08580050036 0x1606180b90286)) (q (w 0x203200ac0030061 0x343fa87db147e 0x564055401b8006 0x2c00180150356) (w 0x23c08f8100803f 0x1e0c011c15900f6 0x1400a801f0142 0x403e40298016)))))) (q (q (q (q (w 0x30c07580908057 0x154256808e805b 0x1f7445d802f82b2 0x2c00a87d70ebe) (w 0x9407a4031803a 0xec3fd80131006 0x3451f801382ca 0x203c656802e804b)) (q (w 0xc401287f30ece 0xa4015802d0036 0x7400280150186 0x1e0a014c0030016) (w 0x51c3e187df019a 0xa600180290382 0x94c0a7822104d1 0x30c00d80a10176))) (q (q (w 0x26006812f0012 0x9421f80eb0c05 0x6e01d80c302ca 0x1401480090135) (w 0x21842538372800b 0x2e4153810b0622 0x56404740098016 0x7dc0a740258016)) (q (w 0x12cc09d80570ad6 0x209431f8a2712f2 0x740068003025e 0x1f0c09e8c29012a) (w 0x1fd43ed8591004a 0x1400480150356 0x960058003001a 0xdcc00080c301a9)))) (q (q (q (w 0x25a425680948003 0xcac00081c105ba 0x2c01287830142 0x51c05080228003) (w 0xab403340238016 0x51c01180c3018a 0x1400480150002 0x640984001804a)) (q (w 0x16005803b0186 0x5a000c0970001 0x11540618143054e 0xe001800b0356) (w 0xc0008011003d 0x56408081508007 0x2c050813f0042 0x42c09b80d68013))) (q (q (w 0x1fcc00987d68023 0x1f740134013809e 0x56c07e40158fb2 0x8aa005c00b0916) (w 0x1e402880550cc6 0x203c409881b001e 0x18fc5af80150036 0x4c01b832b047e)) (q (w 0x2c003803b0022 0x13c0048005007a 0x3400e80010006 0x40048064800b) (w 0x2040028003009e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h14 h22 h28 h44 h56 h58 h60 h62 h64 h74 h86 h93 h94 h95 h106 h120 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u31 := (R u95 Z1553 95)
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
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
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
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4025 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z924,(R u37 Z1908 37),(R u120 Z2903 120)⟩,⟨⟨(R u7 Z303 7),Z4123,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u95 (R u71 Z1163 71) 95),Z2219,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z526,(R u95 Z1384 95),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z776,Z1726,Z2644,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,Z968,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z331 71),Z4157,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u120 Z1217 120),(R u101 Z2307 101),Z3317⟩,⟨Z579,(R Z1445 u124 124),(R u57 Z2490 57),Z3666⟩,⟨Z799,Z1787,Z2677,Z3945⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4082,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1005,Z2055,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z369 71),(R u57 Z1251 57),Z2370,Z3384⟩,⟨(R u93 Z635 93),(R u95 (R u93 Z1590 93) 95),Z2553,Z3813⟩,⟨Z864,Z1845,Z2753,(R Z3966 u14 14)⟩⟩,⟨⟨⟨Z182,Z4104,Z182,Z182⟩,(R u86 Z1112 86),Z2126,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z456,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2406,Z3472⟩,⟨(R u7 Z723 7),(R u95 Z1639 95),Z2594,Z3900⟩,⟨(R u86 Z901 86),(R u37 Z1879 37),(R Z2829 u56 56),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4029,(R u65 Z22 65),(R u65 Z22 65)⟩,Z940,(R u101 Z1932 101),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z311 7),(R Z4133 u106 106),(R u7 Z311 7),(R u7 Z311 7)⟩,(R u71 Z1171 71),Z2254,(R (R Z3232 u64 64) u191 191)⟩,⟨Z540,Z1422,Z2472,Z3632⟩,⟨(R Z780 u14 14),Z1732,(R u60 Z2649 60),Z3925⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4067,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121)⟩,⟨(R u7 Z339 7),(R u86 Z1222 86),(R u101 Z2317 101),Z3321⟩,⟨Z591,(R (R u93 Z1498 93) u94 94),(R u57 Z2503 57),Z3690⟩,⟨Z803,Z1813,(R u120 Z2685 120),Z3949⟩⟩,⟨⟨⟨Z156,(R Z4086 u106 106),Z156,Z156⟩,Z1020,Z2064,(R u57 Z3012 57)⟩,⟨(R u1 Z389 1),(R u121 Z1271 121),(R (R Z2381 u106 106) u126 126),Z3390⟩,⟨Z687,(R u95 (R u93 Z1595 93) 95),(R (R Z2562 u58 58) u178 178),Z3822⟩,⟨Z878,Z1851,(R u120 Z2780 120),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z186,Z4108,Z186,Z186⟩,(R (R u86 Z1124 86) u94 94),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨Z493,(R (R Z1338 u74 74) u122 122),Z2412,Z3491⟩,⟨(R u95 (R u71 Z739 71) 95),Z1659,(R Z2615 u179 179),Z3906⟩,⟨Z905,(R u101 Z1889 101),(R u120 Z2837 120),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,Z947,(R u101 Z1937 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z316 7),Z4140,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R (R Z2270 u106 106) u124 124),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨Z548,Z1428,Z2480,Z3644⟩,⟨Z788,Z1754,(R u60 Z2656 60),Z3929⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4071,(R Z87 u74 74),(R Z87 u74 74)⟩,Z982,Z2026,(R u121 Z2941 121)⟩,⟨(R u7 Z343 7),(R u120 Z1226 120),(R u62 Z2332 62),Z3325⟩,⟨(R Z595 u74 74),(R u95 (R u93 Z1581 93) 95),(R u121 Z2523 121),Z3746⟩,⟨(R u1 Z814 1),Z1819,(R Z2697 u124 124),Z3953⟩⟩,⟨⟨⟨Z160,Z4090,Z160,Z160⟩,(R u93 (R u86 Z1051 86) 93),(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),Z2386,Z3417⟩,⟨(R (R Z701 u74 74) u94 94),Z1606,(R (R Z2567 u58 58) u178 178),Z3854⟩,⟨(R Z885 u22 22),Z1865,(R u120 (R u86 Z2792 86) 120),(R Z3974 u14 14)⟩⟩,⟨⟨⟨Z190,(R Z4115 u106 106),Z190,Z190⟩,(R (R u86 Z1128 86) u94 94),(R (R Z2191 u44 44) u171 171),(R u121 (R u93 Z3149 93) 121)⟩,⟨Z509,Z1355,Z2420,Z3524⟩,⟨(R u71 Z746 71),(R u37 (R u1 Z1678 1) 37),(R Z2620 u179 179),Z3912⟩,⟨(R u86 Z909 86),(R u101 Z1895 101),Z2845,Z3998⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4041 u106 106),Z35,Z35⟩,Z958,Z1957,(R u57 Z2924 57)⟩,⟨⟨(R u71 Z321 71),Z4147,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1206 u22 22) u56 56),Z2276,(R u120 Z3299 120)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1437,Z2485,Z3651⟩,⟨Z795,(R Z1762 u106 106),Z2663,(R Z3939 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4078,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z995 u28 28) u148 148),(R u120 Z2051 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z364 71),(R u57 Z1239 57),(R u62 Z2343 62),Z3352⟩,⟨Z599,(R u95 Z1585 95),Z2537,Z3756⟩,⟨(R u65 Z840 65),(R (R Z1840 u44 44) u164 164),(R u37 Z2712 37),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z164,Z4094,Z164,Z164⟩,(R u86 Z1103 86),(R u121 Z2109 121),(R u121 Z3040 121)⟩,⟨Z444,Z1296,Z2394,Z3427⟩,⟨(R u7 Z710 7),(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2590,Z3896⟩,⟨Z894,Z1869,Z2817,Z3982⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4119,(R u86 Z289 86),(R u86 Z289 86)⟩,(R u7 Z1139 7),Z2198,(R u62 Z3168 62)⟩,⟨Z519,(R (R Z1365 u28 28) u155 155),Z2437,Z3548⟩,⟨Z764,(R u101 (R u65 Z1704 65) 101),Z2638,Z3917⟩,⟨Z918,(R u101 (R Z1904 u69 69) 101),(R u120 Z2889 120),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4026,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,(R u37 Z1910 37),(R u120 Z2906 120)⟩,⟨⟨(R u7 Z304 7),Z4130,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1165 71),Z2220,(R (R u62 (R Z3183 u58 58) 62) u190 190)⟩,⟨Z529,(R u95 Z1385 95),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z777,Z1727,Z2645,(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4049,(R u1 Z44 1),(R u1 Z44 1)⟩,Z969,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z332 71),Z4161,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u86 Z1219 86),(R u101 Z2310 101),Z3318⟩,⟨Z581,(R Z1446 u124 124),(R u57 Z2493 57),Z3668⟩,⟨Z800,Z1788,(R u120 Z2679 120),Z3946⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4083,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1017,(R u120 Z2056 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z370 71),(R u121 Z1265 121),(R (R Z2376 u106 106) u126 126),Z3385⟩,⟨(R u93 Z637 93),(R u95 (R u93 Z1591 93) 95),Z2554,Z3814⟩,⟨Z866,Z1846,(R u62 Z2758 62),(R Z3967 u14 14)⟩⟩,⟨⟨⟨Z183,(R Z4105 u106 106),Z183,Z183⟩,(R u86 Z1114 86),Z2135,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z460,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2408,Z3473⟩,⟨(R (R Z728 u31 31) u143 143),(R u95 Z1641 95),Z2601,Z3903⟩,⟨(R u86 Z902 86),(R u37 Z1880 37),(R Z2830 u56 56),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,Z943,(R u101 Z1933 101),(R u120 Z2910 120)⟩,⟨⟨(R u7 Z312 7),(R Z4134 u106 106),(R u7 Z312 7),(R u7 Z312 7)⟩,(R u95 (R u71 Z1172 71) 95),Z2256,(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨Z545,Z1423,Z2473,Z3633⟩,⟨(R Z782 u14 14),Z1735,Z2650,Z3926⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4068,(R u65 Z65 65),(R u65 Z65 65)⟩,Z974,(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121)⟩,⟨(R u7 Z340 7),(R u120 (R u86 Z1223 86) 120),Z2325,Z3322⟩,⟨Z592,(R u62 Z1513 62),Z2511,Z3691⟩,⟨Z804,Z1814,(R u120 Z2686 120),Z3950⟩⟩,⟨⟨⟨Z157,Z4087,Z157,Z157⟩,Z1021,(R u57 Z2067 57),(R u57 Z3013 57)⟩,⟨(R u1 Z395 1),(R u121 (R u93 Z1274 93) 121),Z2382,Z3412⟩,⟨Z693,(R u95 Z1597 95),(R (R Z2563 u58 58) u178 178),Z3823⟩,⟨Z879,Z1852,(R u120 (R u86 Z2783 86) 120),(R (R Z3971 u14 14) u106 106)⟩⟩,⟨⟨⟨Z187,Z4109,Z187,Z187⟩,(R u86 Z1125 86),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3142 121)⟩,⟨Z496,(R (R (R Z1339 u74 74) u94 94) u122 122),Z2414,Z3495⟩,⟨(R u71 Z740 71),(R u37 (R u1 Z1666 1) 37),(R Z2616 u179 179),Z3909⟩,⟨Z906,(R u101 Z1890 101),(R u120 Z2839 120),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,Z948,(R u101 Z1938 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4141,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1187,(R (R Z2272 u106 106) u124 124),(R u95 Z3257 95)⟩,⟨Z551,Z1431,Z2482,Z3645⟩,⟨Z790,Z1757,Z2657,Z3930⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,(R (R Z992 u28 28) u148 148),Z2029,(R u121 Z2942 121)⟩,⟨(R u7 Z344 7),(R u120 Z1227 120),(R u62 Z2335 62),Z3327⟩,⟨(R Z596 u74 74),(R u95 (R u93 Z1582 93) 95),(R u121 Z2525 121),Z3752⟩,⟨(R u1 Z817 1),Z1822,Z2700,Z3954⟩⟩,⟨⟨⟨Z161,Z4091,Z161,Z161⟩,(R u93 (R u86 Z1054 86) 93),(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨(R u65 Z431 65),(R u121 (R u93 Z1280 93) 121),Z2388,Z3420⟩,⟨(R Z702 u94 94),Z1620,Z2586,Z3866⟩,⟨(R Z887 u22 22),Z1866,(R u120 (R u86 Z2795 86) 120),(R Z3975 u14 14)⟩⟩,⟨⟨⟨Z284,Z4116,Z284,Z284⟩,Z1129,(R (R Z2193 u44 44) u171 171),(R u121 (R u93 Z3150 93) 121)⟩,⟨Z512,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2430,Z3545⟩,⟨(R u95 (R u71 Z748 71) 95),(R u101 (R u65 Z1692 65) 101),Z2632,Z3913⟩,⟨Z910,(R u101 Z1896 101),Z2858,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,Z961,Z1958,(R u57 Z2925 57)⟩,⟨⟨(R u71 Z322 71),Z4148,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u86 Z1209 86),(R u37 Z2278 37),Z3300⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z1442 u124 124),Z2486,Z3661⟩,⟨Z796,(R Z1763 u106 106),(R u60 Z2667 60),Z3940⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4079,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z996 u28 28) u148 148),Z2052,Z2999⟩,⟨(R u71 Z365 71),(R u57 Z1244 57),(R u62 Z2346 62),Z3353⟩,⟨Z626,(R u95 Z1586 95),Z2541,Z3757⟩,⟨(R u65 Z849 65),(R (R Z1842 u44 44) u164 164),(R u101 Z2729 101),(R Z3962 u14 14)⟩⟩,⟨⟨⟨Z178,Z4101,Z178,Z178⟩,(R u86 Z1105 86),(R Z2112 u106 106),(R u121 Z3041 121)⟩,⟨Z450,Z1305,Z2398,Z3430⟩,⟨(R u7 Z714 7),(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2591 u122 122),(R Z3897 u14 14)⟩,⟨(R u86 Z895 86),Z1870,Z2821,Z3984⟩⟩,⟨⟨⟨(R u86 Z290 86),Z4120,(R u86 Z290 86),(R u86 Z290 86)⟩,(R u7 Z1148 7),Z2201,(R u62 Z3178 62)⟩,⟨Z522,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2439,Z3550⟩,⟨Z765,Z1712,Z2641,Z3918⟩,⟨Z919,Z1905,(R u120 Z2896 120),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4027,(R u65 Z19 65),(R u65 Z19 65)⟩,Z932,(R u37 Z1911 37),(R u120 Z2907 120)⟩,⟨⟨(R u7 Z305 7),Z4131,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1167 71),Z2221,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z532,Z1391,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨Z778,Z1728,Z2646,Z3923⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4065,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u86 Z1220 86),(R u101 Z2311 101),Z3319⟩,⟨Z582,(R u95 (R u93 Z1487 93) 95),(R u57 Z2497 57),Z3670⟩,⟨Z801,Z1791,(R u120 Z2680 120),Z3947⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,Z1018,(R u120 Z2057 120),(R u57 Z3010 57)⟩,⟨Z386,(R u121 (R u93 Z1268 93) 121),(R (R Z2378 u106 106) u126 126),Z3386⟩,⟨(R u93 Z644 93),(R u95 (R u93 Z1592 93) 95),Z2557,Z3820⟩,⟨Z868,Z1848,(R u62 Z2770 62),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z184,Z4106,Z184,Z184⟩,(R u86 Z1121 86),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z461 u14 14),(R (R Z1336 u94 94) u122 122),Z2409,Z3475⟩,⟨(R u71 Z733 71),Z1650,Z2607,Z3904⟩,⟨(R u86 Z903 86),(R u37 Z1885 37),(R u120 Z2833 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z944,(R u101 Z1934 101),(R u120 Z2911 120)⟩,⟨⟨(R u7 Z314 7),(R Z4135 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1174 71),Z2258,(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨Z546,Z1425,Z2475,Z3635⟩,⟨Z785,Z1750,Z2651,Z3927⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,Z976,Z2011,(R u121 Z2939 121)⟩,⟨(R u7 Z341 7),(R u120 (R u86 Z1224 86) 120),Z2329,Z3323⟩,⟨(R Z593 u74 74),(R (R (R Z1521 u14 14) u22 22) u29 29),(R u121 Z2516 121),Z3694⟩,⟨Z805,Z1817,Z2689,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z1022,(R u57 Z2070 57),(R u57 Z3014 57)⟩,⟨(R u1 Z401 1),(R u121 Z1276 121),Z2383,Z3413⟩,⟨(R (R Z699 u74 74) u94 94),(R u95 Z1598 95),(R (R Z2565 u58 58) u178 178),Z3824⟩,⟨Z880,Z1854,(R u86 Z2786 86),(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z188,Z4113,Z188,Z188⟩,(R (R u86 Z1126 86) u94 94),Z2170,(R u121 Z3143 121)⟩,⟨Z499,(R (R (R Z1340 u74 74) u94 94) u122 122),Z2415,Z3501⟩,⟨(R u71 Z742 71),(R u37 (R u1 Z1672 1) 37),(R Z2618 u179 179),Z3910⟩,⟨(R u86 Z907 86),(R u101 Z1891 101),(R u120 Z2841 120),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4039,(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,(R u101 Z1939 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z319 71),Z4142,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1199,(R (R Z2273 u106 106) u124 124),Z3258⟩,⟨Z557,Z1432,Z2483,Z3647⟩,⟨Z791,(R Z1759 u106 106),(R u60 Z2661 60),Z3937⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4073,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z993 u148 148),(R Z2034 u56 56),(R u121 Z2943 121)⟩,⟨(R u71 Z361 71),(R u120 Z1228 120),Z2340,Z3328⟩,⟨Z597,(R u95 (R u93 Z1583 93) 95),(R u121 Z2529 121),Z3753⟩,⟨(R u1 Z828 1),Z1831,(R u37 Z2703 37),Z3955⟩⟩,⟨⟨⟨Z162,Z4092,Z162,Z162⟩,(R u86 Z1056 86),(R u121 Z2102 121),(R u121 Z3038 121)⟩,⟨(R Z436 u74 74),Z1288,Z2389,Z3424⟩,⟨(R (R Z703 u74 74) u94 94),(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2588 u122 122),Z3868⟩,⟨(R u86 Z891 86),Z1867,(R u86 Z2798 86),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u86 Z285 86),Z4117,(R u86 Z285 86),(R u86 Z285 86)⟩,(R u7 Z1132 7),(R (R Z2194 u44 44) u171 171),(R u62 Z3166 62)⟩,⟨Z514,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2432,Z3546⟩,⟨(R u95 (R u71 Z751 71) 95),(R u101 (R u65 Z1698 65) 101),Z2633,Z3914⟩,⟨Z914,(R u101 Z1898 101),(R u120 Z2886 120),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,Z964,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z327 71),Z4152,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u120 (R u86 Z1212 86) 120),(R u37 Z2281 37),(R u120 Z3310 120)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R Z1443 u124 124),Z2487,Z3663⟩,⟨Z797,Z1765,(R u120 Z2674 120),Z3942⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4080,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u120 Z2053 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z366 71),(R u57 Z1245 57),(R Z2351 u14 14),Z3359⟩,⟨(R u93 Z628 93),(R u95 Z1588 95),Z2547,Z3767⟩,⟨(R u65 Z853 65),(R (R Z1843 u44 44) u164 164),(R u101 Z2736 101),(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,(R u86 Z1108 86),Z2122,(R Z3050 u124 124)⟩,⟨Z454,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2401,Z3469⟩,⟨(R u7 Z716 7),(R u95 Z1637 95),(R Z2592 u122 122),(R Z3898 u14 14)⟩,⟨(R u86 Z897 86),(R u37 Z1873 37),Z2824,Z3985⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4121,(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R Z1151 u31 31) u151 151),Z2217,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z523,(R u95 Z1373 95),Z2444,Z3599⟩,⟨Z768,Z1723,Z2642,Z3919⟩,⟨Z921,(R u37 Z1906 37),(R u120 Z2899 120),Z4023⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4028,(R u65 Z21 65),(R u65 Z21 65)⟩,Z935,(R u37 Z1913 37),(R u120 Z2908 120)⟩,⟨⟨(R u7 Z306 7),(R Z4132 u106 106),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u95 (R u71 Z1169 71) 95),Z2222,Z3211⟩,⟨Z535,Z1421,Z2463,Z3613⟩,⟨(R Z779 u14 14),Z1729,Z2647,Z3924⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,Z971,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121)⟩,⟨Z334,(R u120 (R u86 Z1221 86) 120),(R u101 Z2313 101),Z3320⟩,⟨Z589,(R u95 (R u93 Z1488 93) 95),(R u57 Z2499 57),Z3689⟩,⟨Z802,Z1799,Z2683,Z3948⟩⟩,⟨⟨⟨Z155,(R Z4085 u106 106),Z155,Z155⟩,Z1019,Z2059,(R u57 Z3011 57)⟩,⟨Z387,(R u121 Z1270 121),(R (R Z2380 u106 106) u126 126),Z3388⟩,⟨(R Z647 u69 69),(R u95 (R u93 Z1594 93) 95),Z2560,Z3821⟩,⟨Z873,Z1849,(R (R Z2776 u22 22) u56 56),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z185,Z4107,Z185,Z185⟩,(R (R u86 Z1123 86) u94 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3116 57)⟩,⟨(R Z462 u14 14),(R (R (R Z1337 u74 74) u94 94) u122 122),Z2411,Z3488⟩,⟨(R u71 Z736 71),(R Z1658 u94 94),Z2613,Z3905⟩,⟨Z904,(R u37 (R Z1888 u5 5) 37),(R u120 Z2834 120),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z945,(R u101 Z1936 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z315 7),(R Z4139 u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u95 (R u71 Z1175 71) 95),Z2267,(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨Z547,Z1426,Z2477,Z3641⟩,⟨Z787,Z1751,(R u60 Z2655 60),Z3928⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4070 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,Z977,Z2022,(R u121 Z2940 121)⟩,⟨(R u7 Z342 7),Z1225,Z2330,Z3324⟩,⟨(R Z594 u74 74),(R u95 (R u93 Z1580 93) 95),(R u121 Z2519 121),Z3696⟩,⟨Z809,Z1818,(R u120 Z2692 120),Z3952⟩⟩,⟨⟨⟨Z159,Z4089,Z159,Z159⟩,(R (R (R Z1048 u5 5) u22 22) u29 29),(R u57 Z2074 57),(R u57 Z3015 57)⟩,⟨(R Z410 u137 137),(R u121 Z1277 121),Z2385,Z3415⟩,⟨(R Z700 u74 74),(R u95 Z1604 95),(R (R Z2566 u58 58) u178 178),Z3825⟩,⟨Z884,Z1861,(R u120 Z2791 120),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z189,(R Z4114 u106 106),Z189,Z189⟩,(R (R u86 Z1127 86) u94 94),Z2188,(R u121 (R u93 Z3144 93) 121)⟩,⟨Z503,Z1341,Z2418,Z3505⟩,⟨(R u95 (R u71 Z745 71) 95),(R u37 (R u1 Z1677 1) 37),(R Z2619 u179 179),Z3911⟩,⟨(R u86 Z908 86),(R u101 Z1892 101),Z2843,Z3994⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z956,(R u101 Z1940 101),(R u57 Z2923 57)⟩,⟨⟨(R u71 Z320 71),Z4146,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1205 u22 22) u56 56),(R (R Z2275 u106 106) u124 124),(R u120 Z3298 120)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1434,Z2484,Z3649⟩,⟨Z794,(R Z1760 u106 106),(R u60 Z2662 60),Z3938⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4074,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z994 u28 28) u148 148),(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨(R u71 Z362 71),Z1235,(R u62 Z2341 62),Z3351⟩,⟨(R Z598 u74 74),(R u95 Z1584 95),(R u121 Z2532 121),Z3754⟩,⟨(R Z833 u145 145),(R (R Z1839 u44 44) u164 164),(R u37 Z2706 37),Z3959⟩⟩,⟨⟨⟨Z163,Z4093,Z163,Z163⟩,(R u93 (R u86 Z1058 86) 93),(R u121 Z2106 121),(R u121 Z3039 121)⟩,⟨Z443,Z1294,Z2392,Z3425⟩,⟨(R (R Z704 u74 74) u94 94),(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),(R Z2589 u122 122),Z3895⟩,⟨Z892,Z1868,Z2806,Z3981⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4118,(R u86 Z287 86),(R u86 Z287 86)⟩,(R u7 Z1135 7),(R (R Z2195 u44 44) u171 171),(R u62 Z3167 62)⟩,⟨Z515,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2435,Z3547⟩,⟨Z758,(R u101 (R u65 Z1703 65) 101),Z2637,Z3916⟩,⟨Z917,(R u101 Z1901 101),(R u120 Z2887 120),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,Z966,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z328 71),Z4153,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u120 Z1215 120),(R u101 Z2304 101),(R (R Z3313 u124 124) u126 126)⟩,⟨Z578,(R Z1444 u124 124),Z2488,Z3665⟩,⟨Z798,Z1773,Z2676,Z3943⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4081,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1001,(R u120 Z2054 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z368 71),(R u57 Z1250 57),Z2359,Z3382⟩,⟨(R u93 Z631 93),(R u95 Z1589 95),Z2548,Z3810⟩,⟨Z859,(R (R Z1844 u44 44) u164 164),Z2748,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z181,Z4103,Z181,Z181⟩,(R u86 Z1109 86),Z2124,Z3105⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2404,Z3471⟩,⟨(R u7 Z720 7),(R u95 Z1638 95),(R Z2593 u122 122),Z3899⟩,⟨Z899,(R u37 Z1875 37),(R Z2827 u56 56),Z3986⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4122,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1161 71),Z2218,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z525,(R u95 Z1374 95),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z775,Z1724,Z2643,Z3920⟩,⟨Z922,(R u37 Z1907 37),(R u120 Z2902 120),Z4024⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
