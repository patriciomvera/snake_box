import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2245447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131956831289446) (lf 57349) (lf 57349)) (lf 132504104607913) (lf 139103053717661) (lf 3318163)) (node (lf 46730922074131) (lf 140200686117047) (lf 132506789159081) (lf 14228185172)) (node (lf 14966579351) (lf 745551) (lf 1085497268139327664) (lf 126455112319016)) (node (lf 1333091880732508168) (lf 1540282755446259734) (lf 3375385) (lf 109964048269376))) (node (node (lf 1122439) (lf 12752183462) (lf 140202699612375) (lf 3441009)) (node (lf 47830836387863) (lf 1441187619047604256) (lf 68727060930667) (lf 92369177608216)) (node (lf 123708011454623) (lf 14027432133) (lf 2072701) (lf 15436447846)) (node (lf 1053937981860438178) (lf 123709622509721) (lf 3326251) (lf 16107044931))) (node (node (lf 900812294652502150) (lf 103916399665325) (lf 1013431976714764448) (lf 3187075)) (node (lf 88520954929289) (lf 4899512325) (lf 62129856929895) (lf 138548666662936)) (node (lf 1351843) (lf 1712209) (lf 1720444884026638398) (lf 131953475846196)) (node (lf 7449468967) (lf 1794139) (lf 3440961) (lf 14362001487))) (node (node (lf 2214731785) (lf 7084401006900703232156) (lf 6912794663) (lf 1409031)) (node (lf 8117414157133615939732) (lf 1477220814650114056) (lf 8855513644349823500462) (lf 16107405424)) (node (lf 98967590576290) (lf 8855378520966094717072) (lf 3449251) (lf 16912924796)) (node (lf 62125695639569) (lf 12839366271999406669900) (lf 3195211) (lf 126458065109076)))) (node (node (node (node (lf 9518817198302440767492) (lf 136355548954736) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 20669964324) (lf 9298167940976811278492) (lf 3490145)) (node (lf 46732801155093) (lf 140200551866551) (lf 1117020816129196200) (lf 15033491552)) (node (lf 53328528793625) (lf 1695949) (lf 1040487) (lf 139649252048936)) (node (lf 792726454291169416) (lf 122609976533143) (lf 3490073) (lf 117660629778496))) (node (node (lf 1122313) (lf 104465886920854) (lf 1843297) (lf 3539313)) (node (lf 118209782210711) (lf 106115691421857) (lf 68727060930637) (lf 102264782405656)) (node (lf 123705863938193) (lf 13758931085) (lf 208915598770268) (lf 17047060606)) (node (lf 130304812916909) (lf 123709622493385) (lf 3375413) (lf 13422420040))) (node (node (lf 112711552868493) (lf 139100906021037) (lf 1925351) (lf 3416479)) (node (lf 972865490711134344) (lf 117111747322053) (lf 62129856897071) (lf 12080873524)) (node (lf 1351717) (lf 62128917192721) (lf 17114579134) (lf 12483739706)) (node (lf 11745452199) (lf 14967087323) (lf 3547567) (lf 15435874383))) (node (node (lf 82209907429036952849055752) (lf 35738356244527) (lf 128108608413863) (lf 1490951)) (node (lf 2214846491) (lf 110514274869385) (lf 1657386792662171728) (lf 11544100904)) (node (lf 100616656707747) (lf 186923151433748) (lf 3178761) (lf 109963645616186)) (node (lf 97318524526761) (lf 123709890977949) (lf 3211601) (lf 139652204838996)))) (node (node (node (node (lf 4630585349) (lf 139654620758136) (lf 4630585349) (lf 4630585349)) (lf 169328347742228) (lf 69825498701915) (lf 3424613)) (node (lf 117108525703317) (lf 140200551833759) (lf 7315742763) (lf 16107233392)) (node (lf 53330676293657) (lf 1925327) (lf 2039929) (lf 12886310976)) (node (lf 1044931881915957384) (lf 999917878962077846) (lf 3211559) (lf 136352327729216))) (node (node (lf 40133852274697) (lf 172627285327898) (lf 1585320401457348640) (lf 3342711)) (node (lf 18143619751945) (lf 869299194305052832) (lf 139104127639725) (lf 10201194520)) (node (lf 123708011454609) (lf 663631) (lf 16980345020) (lf 12080144436)) (node (lf 8707709974640019669132) (lf 136903762026649) (lf 3506485) (lf 123158724870216))) (node (node (lf 647199) (lf 139101174472885) (lf 7315431461) (lf 3539325)) (node (lf 102815008792731) (lf 56630687899719) (lf 132507192090855) (lf 1278019)) (node (lf 29139809902597) (lf 123709085556937) (lf 3195139) (lf 1491023)) (node (lf 16040583343) (lf 1810525) (lf 3260743) (lf 16643981391))) (node (node (lf 14026940553) (lf 69823350956063) (lf 136905372803303) (lf 12885426183)) (node (lf 4228112407) (lf 119310502125705) (lf 1657386792527724592) (lf 105564391079976)) (node (lf 127005875298467) (lf 120960776315076) (lf 3260687) (lf 117660227125306)) (node (lf 132503030849705) (lf 123709890928845) (lf 3473749) (lf 136353804124246)))) (node (node (node (lf 73735) (lf 12617949332) (lf 123710025195735) (lf 3285391)) (node (lf 116558702772373) (lf 35738356162593) (lf 1958123) (lf 16912539772)) (node (lf 106113677910173) (lf 6241787981) (lf 2040024) (lf 1695916)) (node (lf 102816082665643) (lf 136903762043093) (lf 3457321) (lf 14227767363))) (node (node (lf 92919001391241) (lf 104466222637210) (lf 123710025179297) (lf 3449251)) (node (lf 1261021641035644936) (lf 581699) (lf 139104127393965) (lf 123155503644696)) (node (lf 2617548835) (lf 1712335) (lf 2089087) (lf 116560312827956)) (node (lf 3288719399) (lf 136903761928345) (lf 3326271) (lf 138551887888456))) (node (node (lf 1433745) (lf 103915996946589) (lf 23891312676) (lf 10201653272)) (node (lf 121506572230805) (lf 1035941177416278150) (lf 140203907735727) (lf 14228357204)) (node (lf 95119098552483) (lf 123709085524113) (lf 3293443) (lf 15033876576)) (node (lf 62125695688745) (lf 53332555767885) (lf 3424585) (lf 17046683727))) (node (node (lf 1812111379) (lf 106115691405471) (lf 136904835915945) (lf 13422878792)) (node (lf 12819112095) (lf 8560262138234951729288) (lf 1085498367919587536) (lf 13892911144)) (node (lf 1384489) (lf 120960574849172) (lf 3277077) (lf 136351925076026)) (node (lf 106114751766673) (lf 123709890863261) (lf 3391835) (lf 131956428636256))))) (node (node (node (node (node (lf 155655) (lf 136354877866086) (lf 155655) (lf 155655)) (lf 132503030800529) (lf 139103053652125) (lf 3342687)) (node (lf 46732801122323) (lf 140200686117039) (lf 136904835670185) (lf 14362001415)) (node (lf 14966841503) (lf 876623) (lf 1040505) (lf 131952670539816)) (node (lf 1333091880732491784) (lf 122610110881991) (lf 3408153) (lf 12885549120))) (node (node (lf 1237127) (lf 12752183446) (lf 140202699579551) (lf 3457393)) (node (lf 10256777031044682629126) (lf 1441187619047604256) (lf 8389501035) (lf 11543969816)) (node (lf 88521223381137) (lf 15906513101) (lf 208915598770268) (lf 16107536496)) (node (lf 1053944579064422562) (lf 136903762043081) (lf 3178801) (lf 16643981379))) (node (node (lf 1155085) (lf 103916399665309) (lf 1013431976714698912) (lf 3219847)) (node (lf 119307817394327) (lf 5704884293) (lf 69826572574827) (lf 139648178307096)) (node (lf 11476983971) (lf 53331750395977) (lf 140203773386943) (lf 136351522422836)) (node (lf 7449600047) (lf 6376104027) (lf 3473729) (lf 14362992726))) (node (node (lf 3288473609) (lf 9298023808194401632412) (lf 15638257831) (lf 1409159)) (node (lf 8117414157133615939724) (lf 1477224663142154248) (lf 9372026984762365821102) (lf 16644276344)) (node (lf 1368103) (lf 1744981) (lf 3482023) (lf 17047142526)) (node (lf 62126769446929) (lf 12839492374438441861196) (lf 3244363) (lf 131955623329876)))) (node (node (node (node (lf 1335431) (lf 138554572243056) (lf 1335431) (lf 1335431)) (lf 20669964308) (lf 9298167940976408625308) (lf 3514795)) (node (lf 46732801122309) (lf 140200551866543) (lf 1117024664621220008) (lf 15435874311)) (node (lf 53330676293663) (lf 1794253) (lf 1040471) (lf 12081004596)) (node (lf 1044931881915957412) (lf 122060287959238) (lf 3522841) (lf 123158187999296))) (node (node (lf 22541666164741) (lf 1531963) (lf 53332689952801) (lf 3228023)) (node (lf 819742003801809030) (lf 869299194305052832) (lf 8389501005) (lf 105563317338136)) (node (lf 123708011454621) (lf 15906611405) (lf 208915598770268) (lf 12215287860)) (node (lf 6936768500368374268044) (lf 136904298930389) (lf 3391797) (lf 13893173320))) (node (node (lf 112711552966797) (lf 139100906021021) (lf 1892515) (lf 3441021)) (node (lf 972865490711117960) (lf 13691846853) (lf 69826572574767) (lf 1491100)) (node (lf 29139809902627) (lf 101553310987325458780586000) (lf 140203706269886) (lf 12886392896)) (node (lf 16040452267) (lf 14832853147) (lf 3227973) (lf 15436734566))) (node (node (lf 11879456909) (lf 35738356244511) (lf 16040911047) (lf 1491079)) (node (lf 2214846487) (lf 119311039013063) (lf 1657386792662171696) (lf 98967321215016)) (node (lf 100617059377319) (lf 186922681532436) (lf 3162383) (lf 12482895930)) (node (lf 106114751783085) (lf 139103053766869) (lf 3342673) (lf 123159664394326)))) (node (node (node (node (lf 4630683653) (lf 139654889193596) (lf 4630683653) (lf 4630683653)) (lf 103915996881045) (lf 53332690001951) (lf 3457381)) (node (lf 117110136316053) (lf 7084410014100092207262) (lf 16040960235) (lf 16643981319)) (node (lf 53330676293649) (lf 1925339) (lf 3080313) (lf 1409091)) (node (lf 1044931881915941000) (lf 122060220711062) (lf 3227943) (lf 138551351017536))) (node (node (lf 40134926082057) (lf 1414164371814563866) (lf 12986944728738600452128) (lf 3375481)) (node (lf 10330320810210796666888) (lf 106115624206496) (lf 139104396091597) (lf 13892780056)) (node (lf 8265006124671624773784) (lf 647239) (lf 139104060407996) (lf 109963242962996)) (node (lf 8707709976289488437388) (lf 136904298930377) (lf 3522869) (lf 126457259802696))) (node (node (lf 647215) (lf 106115557073053) (lf 23891640388) (lf 3359103)) (node (lf 120409073885339) (lf 98531217821735768159698950) (lf 140203907735787) (lf 13423050824)) (node (lf 3557105701) (lf 114912724066449) (lf 3227907) (lf 1695926)) (node (lf 8781505959783715651750) (lf 53332555817045) (lf 3342663) (lf 16644694136))) (node (node (lf 11879587985) (lf 11732696719070832476190) (lf 132506789404873) (lf 12886007872)) (node (lf 6375596055) (lf 128107668906181) (lf 132507192107241) (lf 11274838056)) (node (lf 127005875364007) (lf 990910679573102740) (lf 3293455) (lf 123157785346106)) (node (lf 132504104607919) (lf 139103322218709) (lf 3490133) (lf 138552827412566)))) (node (node (node (lf 188423) (lf 12148048020) (lf 140202833862875) (lf 3309935)) (node (lf 116560313417877) (lf 1441187619047604256) (lf 16040943787) (lf 17046683655)) (node (lf 123705863954589) (lf 6241755205) (lf 16712007896) (lf 14228488276)) (node (lf 102815948431523) (lf 119311441764505) (lf 3506473) (lf 14362001475))) (node (node (lf 110511187435657) (lf 855787295844155546) (lf 123710025113761) (lf 3473785)) (node (lf 1261025489527685128) (lf 1613893) (lf 1135039063399416012) (lf 126454038577176)) (node (lf 2885984291) (lf 1695943) (lf 8523735103) (lf 117659824472116)) (node (lf 4228259887) (lf 8265118743802991411352) (lf 3350935) (lf 139651399532616))) (node (node (lf 1433759) (lf 139100905971885) (lf 195720318058532) (lf 1277959)) (node (lf 103914654638229) (lf 1035945575865442438) (lf 140203773485287) (lf 14362574934)) (node (lf 99517145063587) (lf 132505178546321) (lf 3326211) (lf 15436529766)) (node (lf 62126769446959) (lf 68725987057749) (lf 3457353) (lf 17047347326))) (node (node (lf 1812127763) (lf 140200686117051) (lf 128108608430249) (lf 1105999)) (node (lf 10671579287) (lf 8560262142083443769480) (lf 1085498367919587504) (lf 116559507521576)) (node (lf 10920688686960707141640) (lf 1761367) (lf 3211543) (lf 138550948364346)) (node (lf 132504104607917) (lf 139103322218653) (lf 3178845) (lf 136354475212896))))) (node (node (node (node (node (lf 286727) (lf 138553901154406) (lf 286727) (lf 286727)) (lf 132504104607889) (lf 8265136760400524181660) (lf 3408225)) (node (lf 29138736029701) (lf 140200686117023) (lf 1117024664621465800) (lf 14362402902)) (node (lf 1318945) (lf 876635) (lf 991335) (lf 136350717116456)) (node (lf 92919941079177) (lf 122610110881943) (lf 3424537) (lf 13893107776))) (node (node (lf 1368199) (lf 12282282134) (lf 8265145767599913156766) (lf 3482023)) (node (lf 100615985504407) (lf 175926222913568) (lf 8389533805) (lf 98966247473176)) (node (lf 123705863938201) (lf 14832738501) (lf 25502392428) (lf 16644407416)) (node (lf 97318390243469) (lf 119311441666201) (lf 3309873) (lf 16912449603))) (node (node (lf 95118293082253) (lf 139100906021045) (lf 1013431976446263456) (lf 3375485)) (node (lf 972865490711134356) (lf 5704818693) (lf 62129856929839) (lf 11275567144)) (node (lf 1368227) (lf 62128917192781) (lf 17114710238) (lf 138550545711156)) (node (lf 12819243183) (lf 6241869851) (lf 3506497) (lf 15033172047))) (node (node (lf 5436088337) (lf 9298010295745849426076) (lf 131407277777095) (lf 12080021511)) (node (lf 8117414157133615890572) (lf 1477224663142137864) (lf 1974385) (lf 16912711804)) (node (lf 56628003282983) (lf 51132995510293) (lf 3514795) (lf 105565599039546)) (node (lf 11216124826914795094032) (lf 123709890978005) (lf 3342667) (lf 136353669906516)))) (node (node (node (node (lf 1327238) (lf 139654083887216) (lf 1327238) (lf 1327238)) (lf 169328347742228) (lf 1826911) (lf 3539297)) (node (lf 10182836929063844724740) (lf 140200551866527) (lf 1925227) (lf 15436144742)) (node (lf 35736342700049) (lf 1925325) (lf 843863) (lf 1491116)) (node (lf 8560081976655523119240) (lf 122060287959190) (lf 3195163) (lf 126456722931776))) (node (node (lf 40133852209157) (lf 172627486793770) (lf 53332555735073) (lf 3252619)) (node (lf 963857191877664902) (lf 106115624304816) (lf 139104396091627) (lf 10201096216)) (node (lf 106113677861009) (lf 8707854109071898083468) (lf 16980476124) (lf 102266661453876)) (node (lf 8707709976289488486564) (lf 123709622493337) (lf 3424565) (lf 116561655005256))) (node (node (lf 253969) (lf 106115557138605) (lf 1925283) (lf 3473789)) (node (lf 1269787) (lf 14228750533) (lf 110620845065368920025317422) (lf 12483526714)) (node (lf 2751766563) (lf 101553901283135817486237712) (lf 140203706269886) (lf 1491011)) (node (lf 12819226791) (lf 14967070875) (lf 3211591) (lf 16107044943))) (node (node (lf 10805715081) (lf 69823350956091) (lf 131407143297191) (lf 12482723847)) (node (lf 4228128799) (lf 128107132035271) (lf 13577312605488510795824) (lf 12215189544)) (node (lf 127005875314855) (lf 1531274456545656852) (lf 3211535) (lf 13893058618)) (node (lf 132503030849709) (lf 121510733455517) (lf 3391829) (lf 126458199326806)))) (node (node (node (lf 4630814725) (lf 103366241058964) (lf 69825498701855) (lf 3506533)) (node (lf 117110136348821) (lf 9371810785588751483038) (lf 1941739) (lf 16644104312)) (node (lf 10625756950164884619280) (lf 128657491869900) (lf 16712007896) (lf 13423181896)) (node (lf 1400875) (lf 123709622509781) (lf 3408169) (lf 139650862661696))) (node (node (lf 79791760533807327459983364) (lf 855787295844155546) (lf 1585320401457250336) (lf 3408249)) (node (lf 10330320810210796666888) (lf 106115489988768) (lf 139104396091565) (lf 116558433779736)) (node (lf 8265006124671490523280) (lf 778319) (lf 139104060407996) (lf 12080242740)) (node (lf 1433647) (lf 123709622395033) (lf 3359035) (lf 131954818023496))) (node (node (lf 9961593105864873607174) (lf 139101174472877) (lf 23891640356) (lf 3383707)) (node (lf 119859250970779) (lf 127008023060679) (lf 140203907735783) (lf 1278031)) (node (lf 2751766533) (lf 132506252353741) (lf 3252619) (lf 14228570196)) (node (lf 1450033) (lf 68725987057755) (lf 3375433) (lf 16912449615))) (node (node (lf 14027071633) (lf 106115691405495) (lf 132506789404841) (lf 1105987)) (node (lf 6375858207) (lf 8560262142083443769540) (lf 132507192074449) (lf 109962437656616)) (node (lf 6715398561535624495238) (lf 120960776315028) (lf 3326223) (lf 126456320278586)) (node (lf 97318390276241) (lf 123709890928797) (lf 3539285) (lf 139652339056726)))) (node (node (node (lf 319495) (lf 103366241058964) (lf 140202833862871) (lf 3342703)) (node (lf 1237015) (lf 175926223028272) (lf 1941613) (lf 17046757502)) (node (lf 106113677910169) (lf 7315497029) (lf 16712007896) (lf 14362706006)) (node (lf 129204227498147) (lf 123709622509769) (lf 3522857) (lf 15033172035))) (node (node (lf 110512261243017) (lf 103366643761306) (lf 123709622460577) (lf 3506553)) (node (lf 1261025489527668744) (lf 5167980613) (lf 1080994218401956012) (lf 131951596797976)) (node (lf 11208532131) (lf 1827023) (lf 8523604031) (lf 123157382692916)) (node (lf 4228243499) (lf 9150562459341049888920) (lf 3375425) (lf 14227767375))) (node (node (lf 927837191354318982) (lf 139100905971869) (lf 1892455) (lf 11274616839)) (node (lf 121506572181645) (lf 1646665) (lf 140203773452463) (lf 15033663584)) (node (lf 99517413499043) (lf 132506252353681) (lf 3350935) (lf 16107618416)) (node (lf 35737416572945) (lf 68725987057741) (lf 3490121) (lf 117661971955796))) (node (node (lf 1220629) (lf 106115691372719) (lf 136905372803273) (lf 1695879)) (node (lf 12819095707) (lf 647245) (lf 1085498367919390896) (lf 117659019165736)) (node (lf 1333091880732508196) (lf 6376054807) (lf 3227927) (lf 139650460008506)) (node (lf 132503030833297) (lf 139103053717709) (lf 3342685) (lf 138553498501216))))) (node (node (node (node (node (lf 286739) (lf 139653412798566) (lf 286739) (lf 286739)) (lf 1482805) (lf 9298167940976811344028) (lf 3440993)) (node (lf 46730922074117) (lf 105015911309471) (lf 1080992019110232232) (lf 15033171975)) (node (lf 35736342749209) (lf 12175328519692063703106) (lf 991319) (lf 138549740404776)) (node (lf 128104984289445) (lf 119311441649815) (lf 3473689) (lf 116561118134336))) (node (node (lf 1630343) (lf 104465886920854) (lf 9371954918371161129118) (lf 3506545)) (node (lf 118209782161559) (lf 106115691421873) (lf 7584194637) (lf 12215058456)) (node (lf 106113677893777) (lf 15906480325) (lf 25502392412) (lf 16912842876)) (node (lf 130304007577765) (lf 136903762043033) (lf 3326257) (lf 17046683715))) (node (node (lf 112710479126669) (lf 103916399599773) (lf 1013430876934635680) (lf 3391869)) (node (lf 972861642219094152) (lf 97926090784102505085681668) (lf 69826572574823) (lf 1409180)) (node (lf 1400995) (lf 62128917192777) (lf 17114710206) (lf 139650057355316)) (node (lf 16040468655) (lf 1558297154291458074) (lf 3522881) (lf 15034081376))) (node (node (lf 5436219409) (lf 1564735) (lf 131407277777063) (lf 12080701492)) (node (lf 1302559) (lf 119310502125765) (lf 62129722499121) (lf 17046929534)) (node (lf 10847144907794593103878) (lf 186923151433796) (lf 3547567) (lf 12482797626)) (node (lf 11216124835161333678096) (lf 139103322218715) (lf 3178833) (lf 138552693194836)))) (node (node (node (node (lf 2483101701) (lf 138555109113976) (lf 2483101701) (lf 2483101701)) (lf 169328347742228) (lf 53332690034775) (lf 3391845)) (node (lf 99516339658901) (lf 140200551833775) (lf 7449976939) (lf 16107044871)) (node (lf 53328528744465) (lf 1794255) (lf 1684415537923014742) (lf 12483657786)) (node (lf 1044928033423917192) (lf 118761685827734) (lf 3178785) (lf 131954281152576))) (node (node (lf 22541666230281) (lf 172627486793754) (lf 1585320401457348688) (lf 3277175)) (node (lf 1253401) (lf 106115624304800) (lf 132507057873069) (lf 109961363914776)) (node (lf 123705863905425) (lf 1695823) (lf 16980476092) (lf 105565196386356)) (node (lf 8707709976289488486540) (lf 136903762026697) (lf 3473717) (lf 117661166649416))) (node (node (lf 647185) (lf 106115557138589) (lf 15705358498) (lf 3506557)) (node (lf 1270064574955216914) (lf 1630279) (lf 110621361574202983892762670) (lf 12886179904)) (node (lf 3557072931) (lf 101553901350691461298487312) (lf 3187075) (lf 13423263816)) (node (lf 16040452263) (lf 122060556427418) (lf 3227975) (lf 16107823216))) (node (node (lf 11879456905) (lf 69823350956079) (lf 1071984270166769830) (lf 12483354682)) (node (lf 2080595991) (lf 128107668906183) (lf 1657386792661942320) (lf 102265856147496)) (node (lf 100617059360931) (lf 121510599237781) (lf 3244303) (lf 116560715481146)) (node (lf 106114751783081) (lf 139103053766813) (lf 3424597) (lf 131955757547606)))) (node (node (node (lf 1105927) (lf 12617949348) (lf 105785658223678075989245982) (lf 3539301)) (node (lf 98966516727957) (lf 1581121) (lf 15906726059) (lf 16912449543)) (node (lf 88521357631641) (lf 5436448837) (lf 2040040) (lf 1409103)) (node (lf 1342130966160039970) (lf 119311441764553) (lf 3424553) (lf 1695811))) (node (node (lf 79791760605864921497911300) (lf 104466222637226) (lf 1585320401323032608) (lf 3424633)) (node (lf 1261025489527685140) (lf 565315) (lf 132507057627309) (lf 117657945423896)) (node (lf 1335331) (lf 909391) (lf 139104060407996) (lf 13893009460)) (node (lf 3288719403) (lf 136904298930329) (lf 3277119) (lf 136352864600136))) (node (node (lf 1302673) (lf 139101174472861) (lf 195720318058532) (lf 10200743943)) (node (lf 88521223397525) (lf 963883583378350214) (lf 132507192058031) (lf 1695900)) (node (lf 3557072901) (lf 132506252353737) (lf 3260675) (lf 14362787926)) (node (lf 35737416622121) (lf 68725718605909) (lf 3408201) (lf 16913129596))) (node (node (lf 7674638256168252833928) (lf 106115691405487) (lf 136904835915977) (lf 13422362631)) (node (lf 10805829783) (lf 7969930299079227113608) (lf 132507192074417) (lf 11274936360)) (node (lf 8486285992611741450374) (lf 118761551593620) (lf 3490065) (lf 131953878499386)) (node (lf 132503030833321) (lf 139103322218701) (lf 3359063) (lf 126458870415456)))) (node (node (node (lf 581639) (lf 104465886920854) (lf 140202833862815) (lf 3408241)) (node (lf 47830433718291) (lf 175926223028256) (lf 7584194667) (lf 10470227992)) (node (lf 123705863954585) (lf 7315628109) (lf 16712007896) (lf 15033794656)) (node (lf 129205167038635) (lf 136904298930391) (lf 3309867) (lf 15435874371))) (node (node (lf 900803498022609030) (lf 106115557187757) (lf 1013431976714764496) (lf 3539321)) (node (lf 119307280507029) (lf 5704851525) (lf 1957999) (lf 136349643374616)) (node (lf 11476967587) (lf 1958095) (lf 69826438225983) (lf 126455917625396)) (node (lf 4228243495) (lf 9150593986187708924056) (lf 3408193) (lf 14228774996))) (node (node (lf 1187857) (lf 139100905906333) (lf 7449927719) (lf 11275395112)) (node (lf 8117288054694580748428) (lf 1477224663142154308) (lf 9372026984762366017742) (lf 15436316774)) (node (lf 99517413531813) (lf 8265082710607389065360) (lf 3416479) (lf 16644489336)) (node (lf 62126769446953) (lf 68725718556749) (lf 3539273) (lf 123159530176596))) (node (node (lf 29138736029715) (lf 106115691372703) (lf 136905372803241) (lf 14227767303)) (node (lf 12819095703) (lf 745549) (lf 1085498367650955440) (lf 123156577386536)) (node (lf 1333088032240467976) (lf 5839052823) (lf 3277079) (lf 12885450816)) (node (lf 106114751733905) (lf 121510330736797) (lf 3277151) (lf 139653010145376))))))
set_option maxRecDepth 524288 in
private def p2245447 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2242c449d182c608a24e7c0bb12c20a924e6c1530305162605e85890c1616c410549cb87ea0ea41b940f9844a088c0e680f8939312944e3c8270a250ba61748376938b099c11448c7868e144c46386369387093c10a49c1813a25aa309c61308a926fe46d8452937b00f417c44c1898220c24ddc3db06d126e623e851d876614724dbc2bf08a526d612c821691a3027420683928b3323442cc493392660da24d9c39f0a3126c6292887f09e122560b48894846b034411a49af83f207ac02e49ad8a4a2396229861391ca184a2c5c4a50a49161631c85848acf159c2c5456d8ada01524d5c095043126a623b8514934f012c0d848ed91da16624d2c3b30a31157e2af85be93470ee428c45638ac616624d0c0550bce19042b5460f82da08822afc55f0c1d20964128454908321040c145978c72165a2b0c5610a25244e04e8912933f060c15188419082165a4cec34702220b94151899b908217624ccc347086d265e22c88db06d5178e2f18306932b0efc1c7499383be00cc0c180bd10e3166431285868bdb21c42f64991919a16524c7c0a7071d263615f845a9317058c0be49898052060a4c3c111016d26160ef82a493070afc1b54981857e0db24bfc3a70a3125f601980bc92f70edc28c497984aa14ca4bbc505100d25d6053822292e702241b5497184aa1ca2060c0c1031125be0b48220907320e4289496d813a23aa0d9c04b036525a6019851312d202e24b5c513016e25a631e89678c1616224b2c225044202741338963816e0a6c4b0c8410b0904be2b1861308a9047e08f812e92bf0d1c171495d814e0892307c60f08a9214e08888530a49208e2898823041117de1f583788b1f0224108454f8caa17da08ac12d03fe0aca032c06502fa060c0df80550ad6153c2c785e7022a00cc1a5495b80aa09cc2b886190b6d209e413852492b310641c54957883615124aac1f100b9254e225800c92a30a0444041f3840a07cc02e494f8506151a4a6c4ad1291252e1ad805c929312cc18a4947814e0e324a2c2d50715250e03981c700b9250605388ea927f078c1a484f0826b18e432541338266015c09a493d8112082a49dc459127320f4104493782a61d0a49ac4d903e213fa499c64b0bdf18e42f74931833608da497c49d0a6924b616a83929257120c28b45e18bc20c1a494c0951209249e24e852c924b10742a4492382b20622490c0d1047909e60cd823c84ef09dc13c491f83d2017248ec08f04310a2e1458236923711f428a491987f614c248bc3fb122b0974298491384ce088a488c401121f095c298490d855e242e141828500b9064e0c8813d03252426436836a920f092c11c490588020dd2481c44d06292406436820e91ff12d42c648fd84aa14c247dc25b02ba087247cc5050a0e1c0416a86fc91ef0574459453784b612d429b48f5893a0f442964325864e0c9429648f382da063a478c15f116523be26c805c910313542a345ab910216aa2e8c6190ba123b62b1863a91d70b541c748e9917218ea2b0c6370ac2170415248818abe2202473c28104452396312864c91c70ebc28d48e190e6083246fc2810a8d23760b4800c84f309e402e48db8c2618942f848d382d6234a46cc60b0c9d235e0e280f981f2017246ac1690449234e13e821e91a3158c2d74825904a183a467c1ef00b92336324860e9197056c10b48c9877222c2166c2fb05f20c8416648c7886e158430348c5896a14ba461c41d0719210e42182a28b1b0954297457b8af6190c2c646918d220032460c6950019220e44185ec917f0f441ba48bb9176083245ec1590ccf199c00648bb8b5e22e62b1861308b122de41085be8cc7198c00648b5849a085a459c25b042d22c6241851e915f0d5c17d48ad8d021efc02e48ab8ce60032308c6390c2122a6337800c914f094429848a587720e943f848a3801a22860a0821c913f0c94165489d8732146244dc141042d226609e800c89931324260889780aa0c1c2b686430bc12256110822501fe02b2449c3f506e922462008530911f099c446c40d0a91222e1f9837490a7214c15248898b8a18263058608910f10c4442c6471107192430248818b7e0a9243fc8510c3d194e32a865290fb099c231822090f718e431b487981f602aa43bc4c709d5138e0b6822108de11240e884e290eb127429748738ace16ca438c6490b0521be140854890db15942d8412f825e0172435c029017500de02a80370ad619042b44869812a0872433c19b001915d62e9855d80aa15742ba4865808a01da431c1fb05612186090813100b9217e03e821890bb054c104485b82220a7a42cc82b0c9515962b285f2834706cc0d7813f0345215e429829e90ab044414f852710a716fc428c6490c8d213e1d88518909b0d74221484b82ba0032424c141089d211e23f8516908b0a7c421c637108318e42e04555801201542a886430ad9154e00485550aa520fe22a883d8b5e20ee3128612907318d42af85ab0415171e2b385c6906f0fac1fe8314906b19242f6483380fa0872418c009060e154c31685e2905f0fcc296482d84a214ba415c5610b5920a61ae820309fd156e004855d0ab5209e32388258c9218d2411c635104319242d545a380aa07942b586410b45207e0af8216903b04a408d805c90371da43b78819857e0d9a40bc13f001920561f784030629) (ReplayFast.packedGroup 6 0x1ff40a98a69134a1ee2570c429011216c42d789670ac629ac4e6815312da142c0198a050fe61ee40b28a63100925b63fe80890faa1e9434b8153041a16c42d789670aca20ec2858adb08b229d456e87f305861ee418383a30a121574402810912d92b7e12a872495bb127c22a4adb87a60da256cc4c3093e13aa56bc25b0e492b5628587f095a7112c4604a4d949a2b32568c8b704112b36566871a959f099c25f8546959b14c412f86d8954316fc410885c949b29345504acb82fe02e40b1809d04492b0e15a82af04fe26ba526cac314992b261c38224958f1e1418a4ac58eee11f43b44ac382a62a142c74ab9841609b455c4ac18036006405c4abf82a6115255ec25f0a612aee2d5820a957322dc14f4a8f951e0e3a4fdc16313f52ade12f86cc951709bc13885588b2b2a2c2ca4ab5919a175a45cc8b90be12ace2ce8567154d2ac612e86cc954314c45558aa0955f097c3854aad8e6e0c52555c5311553096c12e86c6954f060c0c0814902c6086c112807d013a02e2552c49309c12a8e110822501fe02b2550c70b153f097c3644a9d857e0b9254dc45d090d2a6608886dc952f096c3864a958ea60c52549c1df022229441514a4f844608940e6813d02ed189e1a384ef0c5218843138567149d2a464978454951f02a4213838a951b0d1c15f82e50bae2a2e466845894a3171430485c10bb216145284a898a161d5a543c2bb08b129365268a2f04122a162d7883b124f249c22a4a8387a60f641834a81945e0822526c6a5149a1a8a53fc25b0d4529f615d82cf05bd29ee23e8a6094f317643104a7782a629d615f845894e721cc538c153041929be03e86e5049e0862536c8fd0e4929ae017810f017929a6019818292931c644a4872294cf11c4532c39f0a29298e23b8a61874614524cec03303be267252cc55914b2154a52fc63914bb057410b4a5b8aee161a52cc1370c71295e35d8a55889618c2527c5d90c12293a06ac0d501c5294e238851694a30444527c033068e25f41728365086d17e622585f890670524419496d92da02da526c25b0a61292e019895e8aeb0ccc2ba82d2940311dc36f49db88e21452344c251043119f637b86f30aa919e60ed84a1112d17862ae8602850f17843058554847f0cac193837884770344143823a846b0a2411b41eb847e07ac0fc823484ef1294381423584ee08d402e465f82a61b12324c19b0c59190e2a984ab0bc503b60d784af0629019607680648c831a2400646398d320032318c659001918be335800c8c5b1a04006462b8d0a0032312c69d0019188e32f800c8c3319e4006460b8cf60032300c017001917e6013800c8bc319d400642db86760b6a16bc33b05ad0b6619d82d88b7719f400642d386660ae416945b98b7616e22d3c5bb0b4d16862dd85a080ab180402a40098c0200222abc6190aad143e316850e8b2718b42c9457d8c5a15f22e7c62d0b9d172632185e08aa3190c2a8456b8c8215aa2cec5c90b39176631c85d8878f19241e340698c1601a22eec60b0bb9176e31286228aef18942ed450f8c56143a2b9c6310a1d15be317850e878f17e41e340698aee01a202ac57300a915ae2b580548ab315bc02a40098ab200222abc5570011019619880648c6f18dc5004037803200da0b3c01d02cd0d36198834c899b0cdc26644cf866e133a20bc335082d0b1e15b82c6806b006401a42d3803e0b4a1a5c33106950d3e198834e8147006c0514943867e250a01fc021007d0d8619c836086bf0ce41af40ad804602b2055c023015505de012817689c30cfc2704175804a05d2213c33d084d137e19f84de884b0cf42124041804201020e5c1cb13b521e60118878943f242c20f854b143e110a524c41d0881291e14082b2937b0b544de45718ae20152522c64b14430f6c2934655944213ba0d6c1ad033a00322a8c551001116d632a85b491af01cc46b4a4388361522461c3a11185191e1ed864694830e7421f4a3f864601da51ec1fd03da017251dc1410019219601d886494730f242a449339266149a51bc023146b009410f45b38b9216cc42e4a3389261512518c9c90f1d28be0a986a0945b0a041134a2b811220e2514c4d508dd289e2818794944b124c2a3427b84f608da511c40d144312fc2a64a1f8682287625f84ee94370cf419c844487230b541c849dd8112277250cc3d10c8d15c630c85708c8f191c2934a178a061d8a50ac1fb04a60ac2509c3cb04712846283875690cb0d6c4324a0f847e09ec1584a0d88e6135427f4a0b89a612bc27e4a09921601740f582b0833f067c11b4a07907e0832502c20d0b3205f2501c33f067611ba346c68d0019280627f85010656124c18a49ff87920e2a4bbc50312ed27f613389fb813a089a4fcc27f04fa01724fbc025004e11ba4fac41d071527ce0ff88ce928f0e844a349f18a9227be147829100b9251e20e894691b3029c0644637867e0ce427f45f38be623642954135826a18da323c6470c9218d428949ed844627ae011800c93d30d1c27845ad8b5a0822205c64b0a4d101e205830b080d279e110816b00ba029411149e582da089a4f1c0a713c305b411249df8046009c1c949dd841616b62d68135826a149a4edc49b034127660ac819b0355172e31685ca93af082c43683688a3f11fc28f49d58b8e0a7a2f2c40106f10c1e2f2830693a7)) (q (ReplayFast.packedGroup 6 0x144c31a883515b6204c2628792808702d403286c10fce144c31f85c70ef6010c0348af902e6140c40941738d82021c04084e50a2618fc31e86090c6a23342e386990fae1f543d286970a0e14143f98761100a13540e087fd022205cc0ee81d70ad615642f38553029a065422c4173964e0a8a034c0b500ca1f9c02186c10a2618fc3bd85670b8e18cc2da806901ce09ac0838b3f0a0625f44b581d510261ee407786990fae14144028a0d06b605cc02e4069816a01943f380430d82144c034877a858700cc54e41c3883e106c02e804501a901a631a88350c7e159c34c87d70a06141c282831b10261fcc3b0880509aa01a44be81110ffa070620e884d13de152a034c81309aa1fcc31f8567163e139431a88350faa1a5c2a2841d0ffa044456d81c280871b04289863f10e624f43a286e515d21b043bd86e5038201f4040808701ca144c28387f30a06204c021880b0dca1c9c025804500d21ff420e844308820e741b0406983be0f8c31f85c70c7a1f543d2869700d22c1452c41c18a061b043bd81c11015055601581550305070640985130c7e159c58f81df07c618ec2ed859d0faa1a5c28387f305861ff420e844308820d041ce84ef09e21ee4247803303820602161c7610a2618fc28288050ace04444c38843013a099c11481710c7108ce289863f10e624f42f587448273060c09c8180832b0b0c15f8365161905ce34c87d70a06141411988130ec220140ca89ef09b205cc0e94b3f84d6041c1514b3d82220a92582c11116092cee0b381808c3724f43a244c58a2618fc2ce84c502fa058c3b084cf85020882262c5130c76176c31a88350faa1e9434b8155029a129c27883490a2618ec2ed8635106a1f543d2869709d613c41a284c501020da4216896b0ec2027447344a7894e127c22883070ab602041b541c18382015430d8505099d26864d0834a959b1f5c18a406580ca2b3259cc15310452cde1368b3583be0a7253fc7bf0629019605a806514fd2a0612f869e94ff14c4289863f10e629fc54086a480cb02d403285310a262ac431f872d10e6054c2c74b33958e12cc3c74b2d86aa110a595c4b509722bf63e7831494930e74524406580ca2aac57e852c961f0d5c2214afd8a2618fc439893d0e8212d438540658a06144c31d85db0c7e21cc032808915fa2aac3a38b2b0a612bf658786c90a62095c57e872e961f14c457e8b0e80cb144c31d85db0c7e21cc0328531127a2cb43a38b2b8a5a24f4595872f04aa1c2a598c4bf165f237c3954b2d8a2618fc4398afd165a095449e870a965b24f43974b2b893a077c49e84f10e7a0d04221841b0e1612e42588aac964f099c2a340658a62094412d8b29164e1c442898635106a18fc2b38b1f00c92c9e12e8429164e2c3a594c1df0e212c9e54c8560964b053422a4b2382122c86078896a93a3099c4e84b1f805e043405e4b1d827a08820d9c15d03660c5258dc63f0b8e0a7258cc17d001e0602262c5510aa615b426285e2962f00cc0bf4b1587a610c2589c01b003202ea588c14904392c3e128825d0d9d2c361a6843680cb077c289863b0bb60f8c03285fb86620cdc27743e384d6041c421431786320c5c1b640658a2618fc2b38ac10c76176c2ce85c703be14141b4836b06362bec14e81df04d215ac02a85fb0c360f8c18284cf09d613bc22880649087077c42185129617181c43dc87b0a252c1e4b3863d0a25070e31f863d0b8e1824583856b0ae2179c2ff834d082e10d20dfc1d9037e070c0be845109d52c260ec84ef09e20704228817c960f075c582c26905452c0e198833508692c061a283d9085d0c6e1b4831b06d52bfe15b836a95fb044457dc1df0ac12be6083826b053d2bde0eb826905392bd608380f3016d2bce1e1836880d3043c034445f90e624f2034c02f03c20d2403440b5816a117c3834ab98df20c52546c089157129be375853104b61ba2526c6e911ee188a4b6c15708b1117e362853104be1ba205aca4d0ec21f9c360880f08be202c5468745016a1e4c4b287b90a2e1464238880512da1ff41cf850d0fe525b6372896d00fa2ba410c496d82220afc01980bd0b0620d41b540b58d321f5c53785170a3211f423887b9100a25b415f803308b2185c30a85670bba159417282e106da0b443f9839f0ffa10b405a86e5013a093c11182b515db09fc0f94a8d901624f42d7883b02a629d43dc896588fa145a22fc7610d821f9c22f8519151a1e4c0ef89650f7200cc55985f515d929460ef811114a20a92576c2bf15da0daa4b2c3b312c92a363f386c1151a204c14085eb055d2bc60ea85eb05692a3628c851712da2a343fe839f15df142c3f94a8d951a11dc284880492cb1ff43c9896515db01f4575cae704312ba612c872692cb077c08882a50b82165c4b2816302fa052410b8ae78e4e09643724ae58e4e2aee0ae8638951b1ee40198a8c940b04f431c496d8292085c2f5c24d0e4d117e3b0877b0d821f5434b87e70e8a02244b6879303be082c55d85af10420444083810d0ac620ec2ed85bf053a09b4134855d0bd6187422f49fb830227ec05c445f8112054c5348add140a1164161834b09de117c267496d8d8202244b6881305020acc0ea8153140a2b860b1822092db24f42d7883b15c207640f08509100a054c4b68a750f722b8e1d989a895c324f42d7856315c2) (q (ReplayFast.packedGroup 6 0x20d4106801512e5003e00780111211287e0a181a092ab080c4aa4a098a2a11c423e82d893e30e7c4fa49c782be090410b49c3904224f24d6c10101592426484820c894f053425348ef82a622ea454c1cf09c121fe165837090c70fc41aa8446813f028404f855490ab01ac06a445f88be17d2421c2bf08a62ad417247978a4a21fc27543c5878a085a3b3c259042e0574316464d9076193429247138a4a21fc27446ad894a1a060a9852510b2082233dc0bb017a027403e82250436058c0a4817a8ceb0f6c293864b0bde20622f6c36b0bda02e2339c61b0e3e085c0ae86408cb30f5c0dec1bd0a4d02d612680b48caf1b24129870a8b3f15dc2f844c984b2167a1a4c4f109d60d241a284c88b3f085c0ae88aa83f307e415a452393f20aba1dec73308ee1cfa197c2170637057434841ed894a079e15f89ac83870f6c42a41bd8c9617bc1b341a586ae0e7422340618f620b543f5405f80be1dbc354806115821cb2030c05f00c2069412786cc834b1c3c3b6866f15861d22030c05f0d9a018412c870e80c3017c387805f00ca1dbc35485130c6a214429383db0ee60f7c1eb85250c7e171c3b2876b0ece19b4251816f0efa01844e4877682df1f5c2cf406180be1b343a488a90eda19bc030884d13e101863b6866f083a107c0e180ad051e05bc114405f80ca017c03086590d6a1ab432b86b10d661a94289863f0c6a21cc428820b0412149c29280830116052c1ed83d707be154c35c85030a0e14142f186c30d4e1adc35d84a103da1af2030c05f00ca01840d2867f0f321ef439c81e70fc6144c3198635037a16d442885250e360c6c12986d883cf1ef43cc867f0a2618d40de88510383128429241a580ca017c03085130c7e21cc49e86c913921d04385825303f60ad205ac2af056a07e4485406180c219fc3cc87bd03ce1ce2030c5130c7e18d42e3887310a224f429385250cca1cc439a872f07ae0f7c3eb8af715f2128c44b405f80ca02d402f86b30cb21a8c1268ac30d4d017e35a86ab0a2618d4428852707be0f5c1ed85250c7e16742e386330b6a272435e84a301d21ac435686b915ee195c44b805f03ba0a9414e806104ce09b40c086c302c61a9c35986590452141c35b81c1015223ba074c26b01d20a7a05ac065016a06944e4832f049a1c6a197c7e30d021efc0b9875486371244116871b04ce218a0d2c0b500ca27243c387e30a2618fc2e38af90fae2bdc31a88510a4a149c33f87bd063e1e64251889707aa1f7c34087bf0a06141c28287e90fba1d540f687e0816b019405a89c7094a0692161c1b9143d0696289863510a20b0c4e3863d0bba149c26284ab09460f6c1eb8365065e131403e81a50b92173418d42c38a2618d441a836907b60b0a197c32f0cf61f340b98750858713142898635106a140c161431b898a141c2828a0905a60654291831a81d303a411742c393060b0c3ae86cb0e1a1d8c3ac866b0ea61d3c431828303862c3a161c195056a1ca40fd880c834b1e5c33a87130da206943a640b58a2618d44288065016a149a0d9c4d30a8902d603283bd016a289c16184a303650b0e28187d88367144c31f85c715f22bdc3eb83df07ae140c4e140b580ca0f6c1de84a50a2618d446680b50f1e1b3c3c5871104b2210c16140b587be0f5c289863f0b8e1f5c57b8af9016a06cc12c86d509462ba205ac3df07ae128c05a41b38a2618d431f85c70fae2bdc57c867307be0f5c25288cd094606cc421c07d06ca210a574c65b0da2225a421cb1108b106ce2898635106a18fc2b382330f9a1b5424e85130c6a20d40d941ed89aa07020d9c67b065e182c4c187a906ae110c574841b038607b40d9467387be0f5c1ed87c50946210a1dec5130c6a21442928064858719cc3c285130c7a17741de8ae906820d5c161878095d3110c50581ed03850ef6289863d0bba1444574844308820d041ab83bd0f0200cc4b482e3013a0b3c1c94ae98836107c563804b01a92b06044851314e618fa54ec0cd01c1167e1378897020e09c414f426f83ae09bc14e43c582ba22a20dec6330c7e18d42da887310a2082c10485270a4a01fc042814b063e00242a9859f0bc60f14118822f037a065a0f3c78703ce18fc28941e78b8e21cc57b8af90fae082c104856d00fe02140a5855080ab15b402a85510b4a079c09c4a6f814602ea52cc4a30a49287e02a85a503cd28262818a170d3a1f6c3738729034b069407249c38d361e9c44b468f8d1e1e8444b48438d0e1e7444b47d783ba043415247178dc20964391461b8dba096438f45eb90a2162a0d2c04513f20692291c03305c11316127824d0d8d12a601982e2834b270c0d282aa87c70f7c254852286c30cc419a842e8637284450b875914921d3a119cac115fe225a05ac7170cc21c4c44b4065816a010c032406985022492032c6fb0d421c1c289863f10e624f45374043816a019436087e70a2618fc439804300d2186c3c986990fae1d842f58173856a2bb415740698a061e4c36087e7102601a404487450dca093c0b940698fce1b043c986990fae01a407382330e4e26bc15a4173832a1d82034c6c10fce144c31f887300d2186c578879280d31f9c360880b1026144c31d85db0c7e21cc034861b0ffa202c0b98792832b0a0415741738d321f5c393824d02e607e415882810ec105ce50f8a0880d3) (ReplayFast.packedGroup 6 0x63a564c16d15922dea36bc6d70629220e441842e90ff0e541f9887e929b1f4c4a64bad88f60b542374bab867e0cf42a2486984b221a20ffc1ff03de27e402e8227814a089a5d4c0a707360e3a5d3c49d105d253e208842e863b13744a742c788b2115418e82c691770dd41b8807d057622ea2c9c5930ab127f64fe829e974b08443bc85070ee2278c3a44ba3829e154a5d0c15308b52e7e1fa8378973b100c2598534973713545ca4b99824e046402e4b97872e0e2a506c35709fd252e5068b931295250e14082af055a03dc4a14b4d879228e45a68544972b10742a24b9389aa15140818546972307dc27d4b8f87320dd25c6c1050565016641a89ba807f016401f4b8b90e6053c10448bf841622fc293417588e205d25c4c4a508a52e1e0888b8587b610c20bac4d5110211bc22581cd02e920c61cc80aa829b128c0a68830970702e404080870aa12d9625289b6956b02544494aa18b820a72108c2110e9124ae2298ab505bd239625282bf07b6236e472852a8eeb236c4db476982be26d23b2c4790a3519be1ea85268bc7149c292831f07aa178a2c7c83506cd103e0ee892a878b104c2078896842308441e2872c89d70a0446f82a988ce0882108c21109d61dda108c2110efa163c3b782a908e214541cc850b0ee10aa6108877d0a121dd2108c58f0ede227427587710eee211c3778777042211c45b242118b1e1dbc42786a905521d9428a83ab0ee6084408882670b072a8414f42118b1e1dbc3bb891b0ed20aa43b281110cde00cc5c184710eea0b640a9850d0ee20e641c7838b013a103405d85830b0a20843038211086222fe03e88be9707163c3b7851507321dc44408b6496cf2084104491b875e246a582c15310812af62b6855100fe082a4eec5bf119a26fe2528abe89d70aa43b2858f0ede146444e884f075e0eac3b886a90ed21dcc1a384eb03be26fa275c11109d61dec15285c30bb6129427842a98eda19bc154870f1586094c36644f789ee237a154c70f0b1e1dbc44e884f13ba0aa407b8a77815a088a4eec76d0cde206c36640f781ee088a40dc127023227e455e45f387b627722c7c58f0eee1464275877b094a206c3b483b907661aa43b98b8307b617ca40dc4eb0ef6163c3bb851914ee0e7c40d877294ef163c3bb84eb0ef614643b8881b0ee60edc3548b59137f2d9c377481b857e0b74252836307b626fc40d458f8a32163c35483a70ee2143452987748b1f13ac3bd89dd0b1e022453b8769057e2c141b5458f88fe163a562c549070a088a53bc4eb0ef60f6c28e87728b1f1bbc275877b02a6163c2d7883b08aa29dc2528ac491c7054c0be46798906238a265c6790a49130e26584c3112d2e0e04489ba910f221c2934b818b8e159c14f89fd01752dfe439820896fb0a7c4b080ba910b22142934b7b88f211ba1e2c6cd078a1c3a5bcca5902dd167e2cf82e496ef12944d848b1874622c25bac08913ad2dce16882e2878b09641e24b7186160f2443f4985822226125b7c20b16db01f41ba4b6b86ea0f442934b5182e208a20cac1950502046455ec9af05592ade1a3843481570e3c1c581010155222644484349387078c152488391060d9a4c0c1530e5924ae08982a491c3177c03e88e0906f096c297458d87a22602275c4eb0eee1c3c25a8ab70a5d13ae27586ef16d214643ba858d0d520e9c28687708b1b13ac377870f0b1a23c4396458d8e1e16343b78ab7106d16362c6876516a21dcc088892b0ed20d1c38789c30c0a10dc1e88abd0d992da623c851696c715142a3840d04ce10d45adc889054524ae275892b0ddd2d3e1a384ee96870ebc4d44909865614c2477c61f119f23344db44eb969e21d428b858d0eca077c5a887730e1e13ac3548519109e0ee43b78769068e1b342788abd0c3e0f445ad44eb8e1e16343b281df16a21dcc08888ef0ed211dc3ba8b4109d612fc263877d0a8e099c45385bf119a11540a48153119d23be08881df068e2d0a453c11105451636484858d106e1c3a2c6c8a716a2163428b88ef0dde2d8624183bb0a312d7e1e8853091df16343b789090d5223bc29883d106d217c441d887516c52d3614184e08b1b2da43778b4d0be220ec5b08455093a16343874b4d8a320ec43b783b9169a0f445af4b69914e1dc45b3c51708f22d96286877496c711545b0c14902a61c3c467c8b30e59229e453897f0d51229e45386ef0e92233c484c2550e1d233e3b6866f0d9a148e484852313f2046446782ac9213049c0ff82b4914f14641d183990ed21dbc45388ef81122d8439648a78d9a095c15f88ef0e5a085c453814907a214bc24e890896c3094442f4b5f921e1b325aec3990a292d6e41a8b4c96b30afc5a94b51969e2d442984b5789620c525aac6170b3a29a25a9c08911dd2d461fd86cc969f1b3412f870e969b0d8c40d4b4b8756146241bc52f0a6212c441b45878222077c0198347017a161c2c285db0b82181c27782a30a7e10d241bc76d106d2d262e0829a968f12642a34b4583be29a25a1c4f116832bc4152489f913e0dd259fc32505952c9e18582ca908321041524b1182160a7a587c0c9018e048c04d4b0d93762c16436820a95ff04444e942a1854213c4578c5db0b852bb62648710944f0e641c54a1f839a073c2a34909857e260446d845a802b072450f4011810a003c05e85831042)))) (q (q (ReplayFast.packedGroup 6 0xb5a071c44b048e002c0cd889f04f2038c11d81a717fa03b20d5c7e30e821af42f987f8834f28f425b81ae81db091c44f819b01c608ec48f823504f20c340d3800b09be03b452e8247038a06ac24e81af03aa07ac3c685090f2907ae252874103a72b4414e41c597ee071411e89d88357148419381ab0abe1a043a040ed84ea03b20d5c78d14d21e3a071c2470336038c13d892081db066c123889f001607ac0d5813d03a5038e13c82470016066c44f89091206235c0768159123e06c406880e281db03b4376490383362fc2076c90301da1d72481c24714ba240c0a9872a9207091c498872b04ce1d2c5688b3484f309e448149d9848e05240d581eb02a61cba490c75b0a121d8a11ec877047a14243a3487782a61cfa2cdc5650b3521c6019818110e202e2107c08907b6083a150c50b0e75069e44f819b04f2091c0d389dd0541069e123819b113e2fc412382790336227c4ec89a7093a069c43b892081c70cac071487783aa202c1238877042e1d1243bc19b02a611543088621089620145fd887710252ff6133893097f708d43b04bf996b21eea4eec9a7095d27660cd889f048e0a82490c7071242247a06cc44b048e0364498491f801627640fa891e81b303644ee4bf78e06054c3a04bf39012129440749dd93ba0a243af8b578a0a1d6a4eec97713b9157e2af8b3494d314243ca823d0e8d2776408850910050c9e383864d0e05036606c83af064d071638485090e0103660e283ab01b108f64ee8b34838b07141d880d881fb1d040ef86ea81db066c1238237047a03f444f800b04f228f407641c5848e071449846298dfe077c3fc41c5848e227c0cd81c5054305040d841c597e6002c5fb80fd147a071402e81f5033607ac0ea826717f629a413c8247093a18a411a82a116ae2fe4226807d047e0c525fccbf5053a16fc2e088510b0a149438387b917621b025fac7ff0a161faa314c00b093a2fcc5fb80fd147a071402e81f5033607ac0ea826717ea01f43148bf90eb118a6314878a97f70e641934bf9853a17042e185850bb62fe44f4874e97f31c0c35e8bb10f6918a6314875c97ef066c123823c97eb002c5f988d7113e09e412380e507fe240a314c74f068e13c431485c7053a1d2a150c7eb0d6e1fbc3d782a10f112fce44f819b048e2fc60a081aa913f09e444f4b578a161e52534c279048e100429a89a789722d5a44fc04b120503b60d784b701d921a60ae8868864f09e406c88ed120503660cd8247113e0c9c1b880d904790c9e0cd824705960c9c0a089a69213091c49848ed85920ffc1b84825921214ba13cc24701a609e2175c08906d10816040836883f7144c4768a6883e7209428940758cd61d4c0fd811902562e6409381f305d6242c0e681d10ec608143af80750a121d6a175c1fb0ea619ac08c81f3055908163358753040a285a03ac47108de13fc03a82eb0a292fbe5ac875486db0f6c1b64bd389a6152a42cc3c90a8908165e98205023207ca087c10f005e02ea102c2b5055e081448541fb856a07ec386420f841e21642944bed81a608e25f5c5710afe028a5f4c4ab07ba14aa324c15304ce1e643de867f16ce16fc59e87d703ae1c6c42e882b0c962964292852709560f5436c889704d61dbc1238649046d2d361ea889695d300944a9415182a2052c2a94ac9883a0e84220498d93222632419c5f50c2e0dac4198458895f12dc2578acc94130fac296481b896a1ca22fdc4791591132e0f184ca869317ec1a4460186262d32261c25310350f1619b84c2866b0cd41e2409f8036027a007c08b001d0a1e3008286832b094c0ca468f8f9a1a3a44ac6d515d1010e0bc80428cfb197433e40f9804a03e22bac00b112903de14880f6804f009c504432f84b20cba00fc01f0ae9252659589488caf131432b4be7811e18c2595c4b116551db63b6831497cb1f4c18a42db804e0b6a16cc02705b11de6108877897c7050c0bb4be183be05f22ccc5990411163e2c785d694b70b8c52d80ba92db12c429742c1858225b2530c7db06290e263b18483071229843fa4389815e1a741bd88950c4901ce1ae8445087e01cc31b42f787120e1417b4bdf92de23025eecad310052f6e0b488c0964f0f444974a7d85ba0e645938a7d06e12c9e1cc8a8f164e0dc25ecc023004e0e3a16bc02705ad2f5e13a822096e3092c29a459f8b3e0d9a299c4030a65148e12b852296bb2d741cc847905b2289c5b88a8e95932b2428d4bd594b2178a1afc25913550c8e11280ff044101d627d84ff064601d41af4bd3856a0ab41418b9897a315242a281d109c20c3418984930a5a14bc12e8404979f101429648dd91ba08924d6c223135a1522150c111068e0a825e6c8cb0c712f2e36582530e192f264288526978f052432648db86ee0dd415d83d111b5227e44f8376804b008c0128224978b05ac14782209787052410d4bc181f6088a5dfc96f0ccd15562aa8224977b088446ec02511b91476241851c9777232c3204797894a1e5a5dcc15b0cc52ede12282389767056c31748bd97660882326c4a50c9a2ed2155c8bd0e15074e15581d317312ed62528454976705a431c421584b208522aac1690ccd04ee0898299045a04ec0db8554976304444be40fb81f602b2016c085005a02f2445c39511152ebe3088454831f018435c87df16b21bfa037c18b00de) (ReplayFast.packedGroup 6 0x8342d8856505d60f442d7883b031e2a4440740cf8336038c460407b80f6033c2bd80a2831f140c044893d0b6215944dd87fb1056192c290850b0fe201843c885250a4e1b8c1e8812b17e62d640d287b682f705c446040618a06063c03087d10f461a4c0bd84af0fc905ee138850300c21fec0bd83f50dc505ee285850300c21fc413887fb072a063c5b7882b0c96149c285850300c21fc413887fb072a1424401818f0a42149418f830516da05ea182c395005200cc3db82d517e611cc457417b841620ac2e085b112ce140c030875f02f60a7c48980b282f7063c41585c10fae09bc2d785630b52194c281806104e20d8c3af82070a121a4c3e881070aba17f430e83e1060a0f0c49b86ad099a1504133829915c205ea192c6ad0ff1018619280610756102c415885c881701840c7864b0a4e0f441e0c15311750c96030818f04e2142c3f5816f8732054c10488bb10560f44205406180c209c40b78b590fbd05be19280610066063c0a986ad16b2082441f87bd0cfe1e643f185991056127425184ab08e207542e0816f09f614041e084d106aa29fa192c0610a122d643f04061831e09c428480610fee0c943d944af927a20ac2e0864b0a4e0f7c1eb8b78864b26e4356880080c3063c138850b0a72054c356820910561704325852514b212ac19287eb0d0e1e743e287590f6201840b783a307822a3a192c5270a160c943cd86830f821fbc3d7816f12360f5c3ee432594ce112c348418f84e2142c281818f101e16ec28c418f8b361eac284850b031e0c940a98a8504190c9603e80890b25063e13881790a1602bc192875313b60dc425787df0c5202240c7815316b208343d885af08ee0be42b18988895f0c9428582710ea614541b889db14c6142428181530f8e1acc3d68089041a1b4c2d7882b1076170422a8b37093a12bc3bc47c782a600cc5ac87e303be166228ac9db0a161fbc0ef851508ee054c3d780330b311d4e3a987c6864b09c419287cb0ea70e7c3a947cb8a161f1e3f583ab07661f0e3ee8b590f5d0c9615d850b13b60c943f7851508ee054c22c87af13222d12192c2bb16a6276c15d82710f7e298c19287e30f5a077c01981530b2a2732192c32510fd1efe22586408f5714242818bdc8f0b11cc1ab82f4838b077c0e2473793a22cd22cdc2710a16140c1e8859b0b761cdc3fd83f316ea1f9239bc2710a161cdc3f5875387320e8c3ef8b590f611cde1e883ab073e2dd43ee45bb901e1ff41cf87f28b3714242cd85bb100a1b941fc83e908922b322ddc3d107ee0f9c1f983fb0a12140c2dd88030e3311245f245bb8a2a16ec50086d28d67145435987b313722002359c9db08ee1ed22ddc0330d66276c2dd81df0df32d643f146b396ea1f822ddc59902f2197a2ccc5990305166e13881790a1614242818539015e1fdc3f587fb0ffa1d644ed86290b3600cc2dd86dd08021fac0c78a8e8b770f241f7838d153202744e7459b84e21d6428587eb0a121fdc29c806113fe2a3a138c15304e1164e3f68b8f0fc114fe44385270a7a215a138c11104e20c6656882a484e30c64138434d8fca1b8c200880e8633044410485b1105618242e0885b0a7a10c418c843484e307740ef81d70222142c10485b11056259c30485c116262c0c42d82710a7a2a2c2b584350afa179c1a6897d006601fc53744df8fce1b941ff83ed1599116e20083eb07fa1b5a221c44b072e27ac47541af90061fb4241889d0f661f840d4c2bf12e5066e0d787d3033614240d4433f82220cf64228512867723bc274427584ea0a8a19cc14f157907ae08989c283531f2c0d4833b067e07ac5bd41a983521be20cbc19704610c4612c891c861f0aec22d423d8632225a0d4c1a90479059e2c9816686130974448427983be2c6c28941c5966a099c26f822083530c2418783110dae14640e287370352023c38c82188353145c3e183390f8e09e43c286b30222071439b833d0352077c3d583bb006602542cd433d835209e43c281df038a1cdc19d833d067e289c3df85bb07460e9c3d586b300662a4c08882670c4e152c3ed853f0ea6235c55b433984f21e140e28737067204943598443134a1eaa221c1a9006604140ef844301b6166e5e188408887085c10c814900fa264a19cc1c50e6e09e43c28339067a286c22183b307560edc3d587bf0d6606a41e8859b0e33096438c459b842e08640a4807d168a166c1b447c3874611dc3e1850d0f9509e60e2873704f21c6246bcab30c19227e12e891c84f309e445a41c586760cf40e2838b06760cf40e28a270f7e25fc35983a316b21eaa0e2c1c503351f3e2f1807f02a11a060ef879684eb2bc427741a9847a06a43e78339067e2eac27c82750fb516ee19d833d0715157e1e880e089bf058c47144af87f62dc2193c24504310bce1ca838a84f70de41ba82f3059504d61ed813484f305742dd41a9835208f63e981af8a06066a0d4c719035e1f3c1878b2b095e06a411e849d0d021cdc22e83111092085a0d4c1a903360ce419f84ff04eb11c428487ca847709b414f41c58a161f0a0d7c7cf0df21c640d787d3038a07dc23f818b02b216ea0d7c7cf0df208ec0d785050f9508ee37c8505047508f63e5844b0b7508ee3e581eb82da1d4a0e2c75302d216ea0d7c4751405069e0a98939157d066e19f833d0a8a1f6a076c3b3073e)) (q (ReplayFast.packedGroup 6 0x257c4c9803302a626bc10485990b6216bc41581dd03ae252c4b38609107617043258913162602ec22c82b7057a24742938a5916061a3c14f483f814214641d183af13ce257c04485f302a608342d885af0aca20ec1b483d113b1205628c80610e12201c28687f5113a0e8c40a47538ea61bd2250c3ef09622ae2097c5af093a04ba050c51708f211c423b80a109420f8438144a18a3210a428b8477015e11e423880a107760dec25085210f8e1bdc32e810f01e61bea050c5190a2e11e423884770222081c1cc89090e061fbc5fb87b512f2082401989030b6220ac420883f12ce0282484c5190732145c23884790222246c35686f30cba043c37e8277147a0df429288530412021403f86510c9e078c0ed814f0b8e182433e8909053d246e28b847902221d4c48d870686fb082c2d889670c1202dc1be8ab6871301843f4838914d723943dd4a69868e143408886830f821e6c0abc4a50c9a2ddc2928157029e078c0ed86510c9e171c4398609053e299e4848abc947b0d1c08885b1105618242e0864b086e2adc59e81eb03820f740ed83348b771a7433c85ba943727fc40345e184ce0a7a079c1110112018457f820b13ae00c42d8882b07a6259c30485c10c3a2adc59e80f3082e076c2f04a07822206a42f885ef0dce20ec303825f136e2c9c21b45bb96ba1fd428688070eca05b42dd4a0194021fe2501cb590fd1280635686fe93ff14343fa49f9889229fa4f9c6d90e3627be12f88250a5e14c425889eb87de0c52487c761121e1b2a4f3c7e10a1a1f724eec3a3076625524c3c29717de20f2008c93d105617042d889670112044457f898700220a7c0f582a501e206ec01b44a189ca10a425049d982a6115424e852d123927460a985988f8f1f1c4e7c7ad0f72022449e81530b5e275c41d892787a2249a4e1c45b0a5924e649c875a93771e24286878c907b054c104883d0f721e0422a871506ff095443a41d98066054c10485990b6207840ec89670bba182405d8a4b156e0dfc079801e911313fc1a088888d1f03c45a640a183ba075c32584ab094602ec29380a107aa1a3a4d7c6db134f143436f49938f6614343d748218b5e20ac2ed85c109de2b3c14e440b9042102a0d7c3eb035d264640089898a1a1fba4bcc6e112261c8a4afc7010a1a1bf24aac7f70a1a1faa4a7c3f3035d22260888889053d247648e87f292971c742868720927314343ab491f87561d6248ec50d1009246e37486c51227097c448490d82a61ba23e7c4a50a4a1944439820b00fa236a2d5c0e30c5d128625087070be61bea250c0af040e04442d581ab0be6077c3de867f0f32214c59e8319094216fc41088510f9e082a2d5c80b0fce077c2d5490b81c6188a484c0f5156d0c9619287fc92071d4c40547ab84aa1eaa40acbf90fd1066e0cd881481c7066c07148ef833627ca471c19b134d03660cd80d883ff066c0ff45238336148a261c19b098523860cd894a832b066c0ca48d783362e6245fc19b158502d60cd80b4915f066c4aa4173833605ca449c19b135d0c560cd831490ff066c4fc486d833627ba430c19b1215215e0cd89e6908b066c51e40f9833603e208fc19b023d20760cd88608fb7066c48644e38336138a02ec19b00b91f4e0cd881c8f97066c071800c8f871ab440647ab8a5e1dd624e81a68ea7077c0a983188df3112c31246b38dda1d743aa86538112166a321ca59029e190a30ec089130d17f603e88930dc5177e43681a88b9b0aec2f2406180c21eaa2d9c07d120a1b8a0d7cb3f06e1018628485b30a32142c3f683990fc2018438085030a2e117c0d745b396d216ca2ddc399154516ce28c80610a161bf41cc83a30b661bea2d5c5ab127916ce0c786f489a31bec37a870704ee0b0e3ba81a8831f117c0d44183889618ba055c2d50155043e23c84770de9015608780bb02120152030c50300c203ae2848bdc817300cc10685b10b5e259c2b18a6b017202f40c1817f01d60b0a030c18f0a161424030889d060b0c143f6427188922b1a030c6ad031e142c284827100c2145c238889d0fdd0186285818f00c222745a587ea80c3063c285850904e213440198061068e16cc44e818f0a161fcc20086da8b6716cc1cc8b8f06e201f415d82e514e6177a2d9c50b0fe6054c42e85938b5e20ec38e84550a2b12744bc40618a72142c030818f0a1209c4268834708521d2c3c4879302a614542a0c4010d9d145653e88e1171d13465a1889d0f5d102e42888be84e322743f6418f8a1614240c7840b031e142c13887dd09a226cc3ef44d18a2a063c13887990f7a142c3ee84d10a12298c3d68033068e054c35687e70b66177c306861712be0b9456e82d3057a1c6c2e688fd0b920f444a74271831e150413885928b37054c2528a068b27063c28587c316b215ee4d987b08a83022410584290a2a063c2d885af0aca20ec17583d104e212bc5ac86d302a6115412b892e8a2b063c030850b0a121e343c4878716b2298c3c044d1831e142c284840b0a16063c26887ef0fc62d6453187b489a3294c0c744cd841a16c42d789670ac62b2a257c15301122d6410687b90f6216c42b289ba88171fb43f0851907462d643d943e18df21ed2182ca530fdd09c623b8516831f140c0c78724834b0f44487418f8a06081c49b850300c21e443f2818f101e095428187e50112) (q (ReplayFast.packedGroup 6 0x22ec15bc4010dbd09c60c7814b032a0e5c16a88eb071602742108271056e054c45d84010db909c60a988bb07fa09c215bc11103b325ac289807d0c6a24141bb88cd0cbe2a1a0c7c14b032a0e5c00f8207126e063a0cacb39003e081c3c887fb0fe2044428688030ebe24dc0ca811103be0c620cac809110213542398267051e27dc10488e1105607545a4418f8a420d8c00f834d1175052e00f806110221c240ca80610296063c3dd8033003e204428387f5072a076440982578a26102c31a41d980c2007c40885070fea285c445807d02a613320c7c061003e20440ca8061003e204428387f512ee0b541ce8959031e204c3e181ab873a0b542248785059229820c7c5070fea0e741f983c08297018400f88110f2a1f643d3869b0ffe04440c781ab0f76144c019863f0b8e21cc2b380bb005a158410487d7053e075c0a580f1157906ae030801f1022141c3fa8397032b28ac3f4418f80c21e543ff8111003e204428387f512ee285c0c787bb0a2600cc31f863d0ace177405d809d071e0b3c52582e30ac22e04406834103aa11a423684fe831f018400f88110a0e1fd44bb82d5071e027403087950ffe044400f88110a0e1fd44bb84430fd202244b5410f90da15242a384230213136402e40a190261fa44068a6b0ffd010e22f87ba803f018428c80a1003e010c2c1810913661e2c26187588213146400f80430b76279c0c781aa8087145c23c847708e2010c08484d107c2043c3568b590fcd043e3dc86530f59042600f851708f211c45a583250dfd010e030801f0a2e11e423b80430142146429081090d1e16c42d785650ac6043c0d486fb0f0e00cc4c389cd0e360a040ea82550559043e28b85190142007c030847908ee010c0848521139e043a084c91f169613ac3c540438ffe1eec5a5845e803f010c0508519003e2274084815709861d842f9875482af1e4c2f987868213018440985f30fd1007e00f893900c2286c05089bb135e0a044a58a370329010e00f84290a2e14640ec8043108e120c08481570586227434785b10aca0adc12b833503521d5219ac28111be15241c2842111a613841868493179d0ade29882b707a20bac3aa42c3885202bc19a83ba82af042400f80a1137622743c385df0d1d04260ec80430a2e120c00f80a10a321e0416189928087010c0ec801f08521464057810905ba12bc0ab83bb04ae1b2c261c281158912be021801f0a320e6419ac911135d042602181d90a3204241d182c38e9e0adc12b86d28213146400f82c30086042412b89ae85870ebc1cc89928087148400f80a10a3202bc37889bb113a0e8c3c387810112275c01983d113a614c436781050496010a0ecc061003e028428c8795100e14343fa889d07461eec0ec849d12e214ba15bc28111be15244a183851469078626188be83b3018416187e882af0b7428b848710822052084c53107a214bc05085190a2e205408483a30f021d3c24384f311bd04264f3895f01120da40a98900803f10a428b847908e211dc00f810909a20f84257857a8213146428b8477085202bc00f83bb06f611e4314847108ba144434785b10bba159408481a90df5042603083e114960b4c2e8856e803f145c050847908e218a400f845d02ae042438382770de21c0c1a386ed0d8a26c4292828103aa1944156887304a6243410441098066054c10485990b5e075441d8455021212943c7875d0e460a0415682530dc1042601981530b32075440587930ec20a045c681d8803f11743d5801f0de213ac376401f82a608242d7883b08aa127429683d108021b840a982090b5e20ec22c82bd056e00cc2cc856302fe06e400e85b10c1217741a381e114962b740ec842f02120cd400f47ab80c21e5438487ab0e5118a628b847708e2028408787b50d5a20f22bdc6ad0fcd117e50187088713250c46f41578a2e11c423c806110261f0c38440a18a3202840ab85bb03560e241cf818f13cd0e263ef845f0c51055e0ab80a10a2e11e423884770af60e245a584d10a2e02840ab847908e211dc2bd838916961f1c35683e08f8f1f1c383457b88ee11c43dc810f0d5a1ed20abc0a10a3214840ab857b0b761a3c2d885650c520e7c0d489e68c5306a43ef45bb87322d2c4aa45838ffe201c1cf89fe8af714840ab82dd0142145c23c847107122d2c34785b10aca06a43e386fa87131bfc314803313a1055e050851902ae06ae4ee857b1325055e050851708ee043c3d88b4b139d03ce3ef83fb0db1028628c8517015e081c214858302f2211c24180a107760dec324838901e606ac40540f382220d1c07985f30f7a1e6433f815681e71f9c3ea869701e50e262c18179108e145c24180a10c920e2434785b10b7615940d487e28d1f24f44f946498f5a1ea400887b48143145c2c18483108e028408885190732264c4c883470c9224742528a6916ee1494345879f0f921fb40f181db0c9e0df451e8609010a082455b814f08262af2324c9af1226252a2ddc1110b6220ac30485c1156e223c14f43898a2e160c241884708520184057880d0f760d1c3b185bb0fd20e244098a070e51160e05081110a2e205441f868f10b217cc37d86490b05216624388591206063c37d4903822200cc4e987e70e361b6412f884090b3273c37a484189ca14bc29884f3095a21644a4468f907e028408885190732) (ReplayFast.packedGroup 6 0xe5c5f988da841b007c290820b1056192c0f9cbf30a4906e6034801f0f221fec0bf818f0ebe11741bd8111003e1a4c3d187d1005a01840b6850f0ae60654042807f17aa156c5c58650831f044400f86930f461f441b1802d0fe21434401875f02da063c23a84d508de0b5c16e819500fa021403f81b90412052439281f7031a0bc417441b98b5e20ac41d864b17aa172c2a9814f058d065610585b11056259c2e089fd016d063e00f87f102221a4c3d187d11012063c3db834706fa28f4042807f0412053c5bb858b0aa6076c0f1864f0ab218242098ab6831f007c404802d0a1a200c3af816d0a4204443d187d108f62fcc2c588530ca207540ed81e310e6159c1058209010a05240a7818d013e21aa0bfc01f032a203a07bc20b0b62259c30480b711a22ada055c3970155036e00f8ad280d3018400f88110df225da024c39711d900b6016801f031d010e16982de805b00b402480690086036c50c801f040e24dc07b817e81b700b4024804300d2036c140828303722844335841d103a2184220884d072a1aca0dcc01f0ebd036e0168049008601a40f989250a0e14143f681530372036a0f9c049005a01a400f8207126e05fa0d5c9250fe105fe00f86e30256007c5bf8617137e202450a8724808701a4024802d00c2010c0bf83f50dcd010e030801f1022141c3fa815312ee01a402487e9008602241ce82d50b36265c40682bb0f0905fe030801f1022141c3fa8977072a05fc0d5841912b20e3416782d5013a1eec0198441087e04141a08a5a8357018400f88110a0e1fd41ca8a61035601f41b986e7064204ac22341ab80c2007c40885070fea0e540a989770b36083440685b110c606ac4b3810512fa1eea0dcc4a503e505fe030801f102211244bb4069809200b4138817f0a0e01a405782070372107404b892505020a1414187550cd62d6440e805d0e9e0d641ce84448373141c0dc815307ee0bac3ee80890b260832175c9110db505fe00f880f05d605fc3f842eb803e1434401875f0502237c52184db17ca0fdc5364271805a012400f80611022204c28381530fea095c3f48089041a16c42d7856510760bac22a83d10a2a1ca212bc3f3072a22ea0dcc5070a0a28443f6828111be290c26d831480d31d8403487f282ff249407bc2810ebd036e2838a1112a21fba05cc3ff06290156269831480932ce400f87fb009200b4044801f00aa2c34407405593ae0f445364049803e1fec34987d1005a0a5c10387e501b601243db803301ee24dc05c808500fe018400f88110d261e8c3e88297041216642d885af12ce158c0bf81630372015404e8a2d0ebd03de00f802d0ff61f9406d804901ee081c3db834709ca00cc49b8bf30916115430b86150c2216742ee862102fe292c2748163059e118425f846f100503de00f80f70297224437140f7803e2b7a024c02d00c2007c408875f05021f941cb8bd9029603dc40488df021e1524269835b034e10845f2849d05921c94024832d07fe1b8a0a5c397003e081c2d98937041a16bc41d845506fe1c9206dc01f005a1fc406d801f00c220443f8875f0a1a200c07b8951101103de00f86ad101d036e030801f102200b43af850d1006237c26d8adf0a6220941f58be4805b03dc06d837701ee036c016814b0a0e1bf41ca8207015e025c12b8706825f0e744a240db967203da04bc41d072a0fcc44585310882036c04b40f7803e04bc4078705005a052c10389370d5a082440485af107603dc0448b5913ae1edc1e8834c81ef007c097880f040e1c1449b82090b5e20ec01686ad1012052c07b87b705e600cc26a859908aa075424e84fd06aa11244ab8be481ef1f941d4835708aa1c9424e8271100614343af87f1083a2f64222843f01ee0fc41f2884508bf282c5f242f38fca200c16c850d0fe21074179442382e22a8a1e0c7e50fe20e542fe434d86ae115424e8271100614343f8841d148109c626a847309f104be00f8705005a081c49b812f0fca022410685af107616c42b2892705d504be417812f041100b6138802d069a0dde51586fa869b2ce4138433594561f8218cc6d908060fbc4fc4271805a007c10387050ff61f9404485f3101e24dc10685b10b5e159441d82eb0dc60f44392825f152100b600f802d031f1c14282818f0e0107664288b6717462f520c7c44b0c4500b659c802c81b3112c5ec800c805b00b400f87910ff6203c088801f0d261e8c3e88207126e2d9c10483190b7e16a441581dd03ae16d432587250a4e29641ee83d50dc6225c074877901b22302016c14b003e063c0ec86f10e0a1bfc37a81110a0a1c04289863f0b8e00b438185e1110100b6088801f0e0a144c31f8567005a18f43048ab7003e1c14289863f10e6171c088856110720a7c10481eb03b601fc07a814f0cf90766103827103b21414192c877104509c613886dd12261c7a138c14b031e076428382710f121e04192878f09aa151421083350a8214b219ac78f095a2cca192c15303f62ca436781f308020b0e12f892e84e30444138888104ce0cf2138c111040e144c31f86350ace23341388bb100fa2bec5fb86e10b9a1162138c5130c6a23340a9883908b21b4c03e85cc83b3007c0cac6e312261c920c7c01f031e1bc438286ff0a0e23e408886fd072e0e3c04e81d8831f052c1038195072e063c282827110ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1a406d80a304ce0a44144828f017228ac0038429115a1dbc28988390c6601f42da80f30db208bc09480cd0e36097c07040b38a0e02ca05cc507000e02bc103809707e614c436d825f0e39028e2838007124a151c52184db062a028c41780b394561f72051c4b90e39021600f81a90f6d01c62588be480d3018437c401192ee2042004ca171021001e01680690022141400380090eb60a044b7868c80130024003c0110a0a001c3df87f6800f00442828007066a028c0088507000e01a4016816d010a055c51587e70fba1ef43cc867f016601c43d640b3975a13544e487e2810b004451580a3010a099c0088007067e1e1a051c011000e28ac3aa4085802228ac0348881000e1e1c3f180a30ede044400880070cfe1e643de88390a26158404286330c7e078c0ed85b50b8e21cc07483390411028e0888011000e01a444087e30cfe1ef4016850702f2018411586d90496241c11a80d30146192428985610c7e18f40f181db0b8e182414f8ab7015703d44ad40a38fba05b45d683190892137429a844b14fe12e40d0407f87de100c54a4011800e00b400f87fb0d2a1f94044875f00221e444eb83db101e148c3714011803e036c3af804906f601a400387e501121fec49e89d70b5216c41e985b512ce1874008826705121de403dc22f006303bc03d4011803e1fec00387e500d2036c3af893d0b62259c30e809d009202bc00882d91329004600f802d0be6203c34a87d102f20b740088809021e080c1ad84810a9200c4280404387de100c5f2400780d200b4003804300fe14143ad82810146201436f89c91002080415682530e41028e28289110dbd01fe00f8069000e00b43af828117bd012602485050a0e1fb2024c7f10a1a200a021c007001301a40c18009005900c6210894c801305b4267400780d200b400485050062001c3c68a3108ea13544fb8952800f00c400485070a0a010c34587f70f3e1f2400380710f65001e4e485070a0a1fb43e4879f000e01f443d80b2808700c40048507015e010c02487590cd21d343a880ab0e9e01c60cb808500fe144c0ec8634809301a402484d5005a11d40218031001205b4221846f059e01c43d885130c7e18d431e871f10e621442ee81f7041214940a48451031a00a417040718222144c31f86350b8e102c14f8387138901260048031009227243fc4049805a05e403081111072144c2b0807d010a01fc31f86350c7a171c439856710a2182414f8209162614942938b0307a20f541bc82bb01461e843214043806200242838069005a28443e0879b0fd605b436d89c90fde001c23a84d500fa112423782d700860fb405c404386ea0b9c1bc40318012141c2828069005a081c018878d0f121d2c3c9816d00861e3c23a84d513ee112c03840438062002428285070f121e4c3c586710efe20e4289807d010a01fc31f863d0d9e21cc2ee8401120a08241bc8397029e0aec3c0855b068e174c0214031801214140188049100a03dc29684b50e4103de28282b6809300b4034847509aa27dc0248759110215145c98267081a22bc4444049805a01a407b847509aa27dc103816d0896112423780710ffa044428981950c7e01f42e38049053e0dd413383830a9901c6087820309fe13ec03884b502c2063207bc47509aa27dc508816d110211bc5c9828f05ae22bc470403180121414016817900c200c40bf88050fee200408881b905b21ecc07b8513118e158403e808500fe18fc1e885c7031e0de20dcc505072e20e403e89050dbd05fe0bf87fd0a2620e431a807d119a1b7420085e50576114c161871e831f0aec051829e82ff044422188390ac2144c03e808500fe18fc31e85c710e6159c304829f04122c4c0bf81bb02222c0c3d2880b0f72078c0a78a6682ff144c31e8609022205fc1e88401086e1b841a386d282ff144c31a88cd005a05e403083790576028c370845305861c8a051c1bb0222144c31e8609160618fc2b38b130c6a233428381e302fe03d42b885ff0afe105c05183c30176266401b417f886a139c229404986c6116c26f40318012141c3f98507107201f436d84010a261c7431a825f119a14d424e84b90962114c18a82bb0bed0026034802d02f2007c3e887a30d261e443fd811102fe063c1bd81b909ca01243db8197010a01fc0f28209029e00242ab85530b4a15fc5ea86510b8e159c59e829f037600c20f2c01f0fa21e8c34987fb00d2063c1bd87b7032e01fc088802d02f216c441589670b82192c59e829f0a4a149c0dd831f07aa2f5452c857d060e169c018c1e5009a00c453741978222018410585890b5216c441580310b6a259c2e0864b016e2cf414f85250a4e03c40dd831f07aa256c44b807b092208c2024c4e5003e063c1bd81110d261e8c3e8802d02f2001c03e808500fe1b8c059882b0412053c00485530b4a2f54328864f0b8e182459e829f04ce06ec0f28067072e01241ba83d107da10cc5f2840d17a502ce1cb864b16d5001e088802d02f2018410585a90b6220ac2da89670b82192c59e829f0a4a149c5ea8a5903760c7c1ea857d060e16842d385b903ca013403182730166028c03d8007032d06e600f81b9100601a43c887fb02fe148408886930f461f44404820d00fa021403f82710f6e0d1c16383dd07aa2fcc326814f09821c4a163c885133109c600f818f0a42) (ReplayFast.packedGroup 6 0x63e00386bf0d2a1f941cd8a0911760ff4006844d17c905be10485af1056158c2e0873717c1055e46187fa81ef0f6c3f2839b01ed044e00780a395a60122007c00f0146055c051889d000e1ad428b84830d5e26cc35c86750d821a8c4f7869e8147001c5b4807312f6001c5b4807312aa213c46489e7132619d448e894b13de26ba034c02510da215a007c011001e028c03440d9873e009c4fa40a381460e7c20e800714ca25fc49286a10d5627d4133802705b20bb435e844503be28bc0828209116e0a6a051c39f083a29942a2846513e901a6007800700d225ec0394069801e25ec0518a5300d1028e4bd8007145e001c10485af10762b8c3578a7508aa2e9c35a400f8022003c06c8207022605bc0c780a305b1063e1d3898e8147213c05383a7004a088c051886c82df001c35086b90d8228bc104816f1056291435a411381b2001c4bf86a1034e1274297800702172a0435140d9800e01cc4af8519109e0ee44f38085132501ce35b850d0d75003e28b8477001e1bc43c08153000e1aac42780730f0d003e28b847708e2003c034884f031d003e28b847708e200440cb884f001e1bfc3ef80850f61003e00786f50df60afc362893b121a097c298852f104a1282007c153041216bc41d800f01b21f8a007c1df032a077c00387ad0cee1ea43a981530216044c10485990b6216bc4158821001e00d42b285630bb61704216856906ce2cd40df856a832f001c35086b90d7a28bc357820903be06561a388208277042c09d403b807601720c7c089140202240c787e30cea1ed20c7c089031e1ab447286fa81130224383418f8dea1ab43dc416183be2d3a034c0070d4201a43604011802205820bfc7550ec21d3c0f6875c82c3060c490414f95121d8a008c0070022053c40886bf0a12142c40189e30fe1053e079814f02af0e9c053838f02a3146c23c848305b1053e0038b69003d03ce5b4802c8023001c103801110221afc38285090a16200c3f880f30742053c40789370b5a08241e885af1076054445d87e482a3001c35f83a114ea25043db414f800e1afc408850b0fe20e8405385091006081c49b82090b5e20ec0a787e514ea23ac3db414f9022142c12b87f081e70044408850b0fe21e4438280070d7e1a4c3d187d10ff603cc407815107361f941ed814e82a3001c35f8207126e16b41ed80f70fc9053e2d6852713ae14fc32880830216044c2e3815104de156207bc3d106ea024437140f38022204428587f10a12200c38280070d7e081c49b82090b5e20ec07988a507361edc53a87e481e71fc44a087b708b20aec15f87e506e20fac1fe871881df1e3422588aa81b70b644c740d988b20afc3da40118022001c4d98519076e02e6361850b0d6d02ce4bf802c80d31ab435e40118a2e146403483a7005a11c41dc884f00221c243f480850f7501a628b8007003e11c4003801f0d86142c35b8a630d5e1aac35c86a10d7a077c51782090b5e20ac2ed85c100d1028e01d8b0e81131f9c3dc808582a601ce15f893a8023142c3ee86fd0fd61e2434187c10f361fbc0a980110412158c41585c1038901a65a7853b166901861d380a70a360e3c234895c805b286c284850b0fd9007e36185090d7500462e185af166a07ac10582091516020c0a84009897214ca003c00900d2141419a800900d214143ad800700c2007c0088049083a00b41ca838b17b20e3416c80a900e612041ab88af087e0f9431b40738012001c030801f0022012420e839507160b640348505040e02bc04b88051002162c25286510c9621cc308820b08a601f415d89cb0dbd01a60038061003e00240088049083a00b4042880f00d21f9449e85b11056159432581a90b161edc404839d09020d5c21f83d10a52127428081f70e4901a60348085003e00243af8695000e01840088049083a00b41b1839505e60e3404480a909b212041ab805d00e60f9421f4069803e021440780090ebe1a5400380610022012420e802d01461f9449e85b11056159432581a90b161edc404848100d1028e042801f00121d7c34a800700c20044024841d005a0d8c1ca82f3071a02a404488af09022832044c01f101e001c4048bf30b16194432588730c22082c229807d0576272c3714085803e00243af8695000e01840088049083a02bc1038097124a1f94147886d127a16c42b281a90f6e0e741ac84450fa61b8a034c54b105221b2004c007005a01a400480db14221d5449e85b10aca25cc15d81a90e9e0e7423d82d512b2112417a835115290026030801f00d2002410380af000e036c50880970ec227245cd875c80d3028c0348085017202cc26a808914561f9a059c007172a02ca044c839139202243f140b9810a01a4051802d02da001c05c8007072a036205cc5070fe602e416b89c90fde11d451440b98a0e0ea405c84d50f9e1fba05cc47b0752141c4fb87cf01de1fba042c0690146007c40780b90fca24f4415864b0b621594003802d003e03cc04240b9803e203c05c837b06c6001c00f83c1041620ac325858b1736202205cc01f005a05b440780b905ae001c0a7847501ed053e00f880f000e11bc26a80f790122fcc2c586510c9621cc308820b08a601f415d8b9f0dc502e60168007003e02e4105882b0c9603ce2c5847b0d2a202426a80ef86ae2e4c414893500b902e61d485fc8147)) (q (ReplayFast.packedGroup 6 0xbae2d586ca85d3262c11241f583ea1b12173c8cb11e2198a16fc8cb138e198a09bc13711810b6608f8704808714c44b68042858b0d94162803701790b5e5ce8aac858f2f9c0ae86a2834309740d042c389722b1a015c02b017908561ec8345086d06865ce8531034214ba0d7c08f042905460a888b1144e0e3c08081af084d0b06465862a856f1cec458873285531b4c45886da80cf019c21b42a1919618b214dc4ad062909c643488c084cb0afc2c782de84af2754306423b8e4208c647b868c841b080c385820b918a1d02104c0e30d21080e12e8aae8403038c33341ff84ce03e412281fe806b060458c803483ff1c34498862e83fb077c5ad8ab683ef23dc00641f592161ba20edc1db0e2907a6258870c83cb057446041db81c618620ecc2bf0e2903e61368748818f092438540c5848a085a036c0a7018e031403680f883a7104458a41cf95a208ea0e4c159031207a40fa805c838b029c46e41bf913e1b3a0dcc6d90ece1c6a0d4cad70431069609e8216834312b44f541978fe20ec43ee4195846e08840e48be2831f0b641c9403b8286063a010c021007506460a28228828708a40a18236831f08a411b81c902ed060e12d872882ff04ec10d4073814e01ca0bdc2590e49056e28586fc802b112400a413b82b62302097c11107b6070c29e8886823f232c46040df8222001c375874101fa2a4c29d862681471fa404bc50b0fb9022e37380898a161b6a042c6250107142c315401195aa2042007c00705421d1a003c00f0a0a00442888049000e1aec3ad8083014e23543464083801e14140088207064a1c02008c00f011200440428a1117361d7400780850112284400386a701461bb40418011083a19ac272808b02fe151426e811f0d960fec564408b810a003c0448a11000e1a9c05186ed010600441d0894f13921d82042c08502da022c4ae80890022022c20e886f1736001c35e800f000e1aac04b89c90d81025e00780070022022c044841d025e1abc1038097124a1ad41338289057e1aa428986330c7e18d441c85b50b8e20d403e86a3045e0a7c1b3869f04be0334082855e811702140088089001e141c00386b701be022c3f741158502045403440df89aa11d441480688117003c283808b13921fca045c00f0a0e021400386b70116099c008808905122e9441c851300fa18cc36d85b50e3a04941fd822f04be2a72042c011014602240078507000e1a844a386fc802300440c14083874a0b5401e847b137a112417d8321152a10841c540118112028c0078507010a020c140831d146e01ac159801112ea1bf2041c0850276029c4f0808902f60a24133813b010a028c37886f70de6197437f86ef01be020c37d417b810a04ec05380a313ca2d44311413b810a028c044800f0a0e1e2434187c10f361fac37e808b04ce0a243b8813b02f61eba09dc16d007a11ec4798191029207540e9408b801e141c051860f0df9020e0078513107218cc31f808b010616d42e38873053a0a7c09d820882f7144c41c86330c7e18d42da85c710e62334117829d053e082416080790275059e4988630823b1374147854c81bf17e45d440a39672003a00ec01d02cd022600785030df100460b681fe801f001c00886bf001e022402488030a122044051875e8143028439240bf8c26149205cc4210a99028e14089748143033c371408980222b4a039c17b044901ae096811d00b90046007807312f6003c28c801100e60e9c003806b1272145c14080250446237c1108549014e02940e7842500ba0c4c09684e109ee0aca039c007002201cc353806b09861462035c0b3003d0046050897f0022028442782070146145c23c847108ee14641db808900d61d743a787550dda0afc4df86150aca0d9c1ed875880d70edc140831d11be15242338bd7043e008c05f80c3014a0e24159805d084a224c03583c9079a037c13240898142145c23b84790146213c04440a38142004442785210a2e2da423b84eb0e9e1bb43aa82bf02a629d430a856506ce0f4448740a1800e004435382810a2e0aa42a34011800e004444e8519073e0e9c1d186b90d6a1abc05086c107b620642f8883b16d228bc53a40a1800e004428c83a7113a1ad41d186af057e2da45178a750c2a1a8c2b282550145004600380b9109e063c28c83b70772004422e8517060a11c428580a080231394008416f901a142c3f7401180222fd4050850b02de1f720c7c0070172213c28b8b6908ee0654285818e832b1eec3f48709057e054c22c86150aca20640d286e6831f1f743d786fd057e054c22c871d0c2a09542b28b5f103105be47287ae80232bbc409400f8022003c3af40f788ea2e42008c00f000e004449c897f0d4d00465b48010810b001c52a4011801e004407b897f0109055e36284a10dd1021607b86ed02ae0ee41d8874f010a1d520abc6ed127205bc3a782d702ea11243ae815702a624ec10482bf0b5e1d5441d8455093a270a0b7c9a91271055e356876081ef001c35340a396be0d9a007c007001e1afc07b80a3014e044e5ed8224821f07d449188c081ef003c3c880070d7e004408980a702ae043c4078705040e24dc00386bf041220ac32580f70a4d043e38280070d7e029c34a8207126e069c104816f093a16bc404883b021e063c53a86e3000e1afc3db816f10121c940fe812310c9) (q (ReplayFast.packedGroup 6 0x5320b7c1df1496266c453414d82de22740a6416f829a142c0b741b18e42108c331416f8e761c741af86da829b001c0a681e5003e14240b78b690fc105be28483ed0a1204bc5b487f6829b079400f816f03621ce433287310e6a1d1439986eb0e7a00cc15f83db022220642cf85f50be217bc1a185671076181c5d8802b14ea114c0e98081029906c60dc85090362294c40241b1803e06c437a86750dfd06c60ff81b1025e1ec20d8c50b0a1200cc15f82110be217bc2bb883b0c960b8453a845305720ccc16981490946173c10b85e3036108461b5836700fa0f6c30d821883ff1c5433a871e83cb05bc29c819794a626cc016416f82de00441be874082df06e439c40a38ece1b62045c539014600440b7401f803e022c0c5c0070e85007e0c5884f000e022c00f87388317022c06dc0070d4902ce13886e28117007c04580b30a1614641d3819681671f94392809303ca086a045c01f0d6a1a7c18289aa80c3090412186c6803f14e4284801f01661afa00fc50b0a12004429c808b00c2294c00f802d074e146c23e80da80c31af43f780611001037e0d786be81171a9c3af8921029e1d741d389da80e71fcc05386c08023001c28182110116004405785390e861424285800f0e7e1cac039835902da0adc23c85fb0e7a0d1c25f811104ea0754155818a80e7022c3a185090e7e14e400786650e6a1cc4108801109ca03f437580730e7a044406f88a7077a1ccc2df85c10b8607fc2e2407381161bac3a185090e7e14e40078073002213941cf8a6513520e6c1de4211842209b428187788423140c04580070a121d0c39f8b690022001c04580730d921d0c12589190e7a142439f8539001e139406f8a630e65076e19a86ee82af232c4f6408b8116055c03940f984ce09b4108408b8a06022c00881df0a7203e42848921029e1d3433487510ebe1d6408881db1526229c3a785bf0b82170c2e2847703ff0e8c16a8835119a16142cb85db0c1200ac10a81d315b217242c881ff08a6129c22c41ff85760be417a802906822c241c441db80e6022c0ff40f9811600440bc820700e6139429c8921029e1d7c532847707361d3a045c50301d600440ef80730a721444284850b01161de4136823b01f226cc53181db0f62044445385bd0b8a16d430481d30da6097410c822f00fa00c44b141db80e6144429c80110a12022c3bc826d03b503e629c801100e61424163823a8117077c0bc8245018a0c9c0a4807d01160b1c4d98a6305e6099c0ef83870f62044445389630b8202742cb82e8811700b40ca89b304ce1fdc0888963013a293a039c0070a12140c03987430e7e022c5b486ea811701cc00385030e8a077c045877904da05c2045c073000e0802039c5030a7201cc490875f01162da4376408b80e61d840ef808b01f205c614e85eb0b7d022e17680738a0614245ee84e50a16022c0398b690dfa1c1c531827681170094281807302e21de4136808b14c6076c1c786d283b7004401983828117142c29c808b064a1c720b8c073002214e41638a6302e2090c10b8149070e076a0b8c539002201cc0b882c714c61b943698a930d8e1b7412084a5062d05c6039853900220b1c53181df04ce088c110809d02c605c41c88243043201f44388618872314ec0ef87970dc90b1e0578423010901ce284837e80230b1c28185390022053c4bf875e80230b1c28185090a7201cc00840b381661d7a194c1ed0e9d01ce163853900e50b1e00382c70d4902ce008807395d202ca008c01100e6200a173c2bf0d5d072639d873f0e66029c1c8415795520b9a0a8c39902a1017e0bc805e81bb097c06e404384be010a005c00b039103b619581568013097c004402781da009a054c3290595008e01180a900b9104e57a8af30465102e3b486e287ef28dc42b42eb8e1a0bac3a443118d7a1c8c18886e087e3125422743ed96d2201219cc10706710f9638b88cb0d210b7e4e386c704860b7a063c245018d0f6610686c8879b238c38a426f8a6209bc297439b87860e6c1e643d789722a521e5c26701f22edc11b85310a5e20941e5849715290f3648b86ca87871b241e0c3fb073b080c298439b8a2e121c43e803306fa0e0e0ef8382872f09142978531104a12b41f3831484df12c41f386d6813f171c2b3859d0fae04e42b6809f170508f601985bd0baa19143eb8af904de0b942938a5904790e3e1928714871304e459d4387857e16545a24383954216142cb8aa686430c843b0420984121b8218bc21715c6052418b81db0da50c5e4c68b4480330064058831707050806100870a870700bc01989a086ff1b7c1bf82590e410dfe10b868d02ba1c821bec6e1065f0cbc391437786361c8a1b9c13b03150dc62ba88c084ef1bd413b81e686b72b8c30c41af8dc61c940f281ae86b305b43b2839f15450d561eb8526827704ec382435184360c7e18f834d82be2ee218fc31f0dd10d160f28724867304342b641b184b21b720cec217044204f432040dd81ba0fbc0cd88e3033a06c219ac8f10e1d0cb6372872704b2297a192c2591096085a190c2210dca090c50282168037006c5f5431f82ba188a18cc3a30a3100ae043802a858f1a7c18282c70d3d0c1612c86a2858f085c163821884030804364421184220bce12282f3046d0bee04c821a85cf0b9c52642f3842e009440b42ed8e1a) (ReplayFast.packedGroup 6 0x1c0c3e9805e80c7077400b40498a2224942a384d500910136000866d0ed603ac3b98111011203cc0dd8067009a018c51040f3967a16fc078c8511441019e1ed81110112256c5e485bf0c0a019c59e40eb803200041338507124a1dc206ac5490a8e107c084409784ce025c00c80d51421038e3b486ca81ab099c49240198032022404fc69d0dce0c943944031815e02b200cc0010ef209ac13482670032027c00c8031016602bc1b180bd8442088c2a485470a2e146450f810108ce0eec212847d06261382059c2230a920e1428c409f84ce000401880978eb204441ed888d110d00c605789250a92151c521841f14ee12fc3ab86cb00621bb43868259012e1a043ae40978cd61364269884500ba2a5402284b7034500c65b4802b8a1a1d6a00cc6e30ebe1f4434987a300321fec08883db0a4e194432585c70ace17bc1028bdf0e0a103c0158559026e154a00cc75f0fa21a4c3d180af08521c9412c89250fe202cc04b80bd03be149432885c7054a192c2f789b1003200c4043809e817b13942908bf281672024030c5490a8e290c20f8060812f0dc438240618d2a136426987d300ba2f94023c3f9008e0352000c267000202243ec86d5048602ac12189310c150006133800100c208e4057809706f603ec03080b30e1a050c33140978222022404b8061016724c44f6862e8157151c11b814703950286492875680c7194432785670c122c4c0558b84800b1fc442386fc800301841338001036a06ec15285bf0b8223342c2856105be07d4075807d014201644be8005042e08840ce813d06b605da002c70d0d961d643a780bd01c626e4348400184ce03cc00082df03ea001407380f101ea018c05980a0817b018410b8149176902ce04480af016e16042c2854f0b820a940ef80b306f602b41c0850d04460b3c3ad876302ea1d72059c061012e082410b815d0c82145c4d98471032a1d5a031c0590c0a2e1200bc35514b202cc44b400581120b7c0fa80f304560012000c0f316420002002c003002e256a001cb1f12c21f5a000c0f30456022413985b700c615c40008003000a198432d80e3050d018e2b08063160e02f2079c07d01d7018410c40b387be12ac29540978e521c7c492871c8117035c10e40898a06003a041c13d1545007e0ef8705002323c4392400f81d6004418c8539001e14e40a78089003e02bc10b8aa3027a020a02dcaa300b6073453b408980220c64059808b04ba0222045c08b019a0042045c51900220e8c577808b003e025c29c812f17e903361d78518802f005c33087cb0cb5022e4d280108103077c0b840438d8a0964374402380c21b24123870a8023008c00886e300861c9203dc379047e0b2a008c02300f6004404089b30a720542040c07b003e2a24057823a802301ec29c80810116211c00885090fc203343aa40e184ba0a82066c4790bf611ac2714011802214245b48800811701ec00f80af0776147c045408180f614e44d980f280f701ec04080c5800e1baa040c07b0046020406286fb073224a436240c580221c0c2848a530e0101ee040889d01c205b403d84e50046007c062811f022203343bc813b029b001c39c413b951a0f6208fc7df16b21cf2070c07b00461424529823114a61c82062c0070e6501ee00f808100f6008c0b680c50ef2053409d815b01c21ccc3d88153023d03861cc81df00660384482807d0b0e274439e414d829a0e6449486d3073224a43708033073224a454c80af03be0a8c2e085850b2e05fc0b7867b059e20c20bfc1df00662a644cf814911661c7a0a6c14d02fe1b8412e8196818b031444e815a81c32a640ef82a30b8a1824070816f156e0b3c10840e181c21cf20adc14d02fe056a062c245032e0e645ec8a3b0189065e0a6817f0ff21f8c08882bf043220cc03e856712f905fe019801103be19fc3cc87df114e04441a3899d0b86267c0fe8275057a11442ed8415082224fc1e2416d936602020adc3e10e8105363d680110f69020603d8023003e14e4040800e82771d043fc8bf7023f04440e74081823e020418486d28103047c04083090d8e146412d853706de0862040c15b0102047c1848033153204ec15185c10b0a165c33d8a888277077c37040818102047e057811f077614e404589db0059047e29c8197011503e610b802511322a8a03dc02304da01ec3bc40b38a72003a03dc0b300f6227406640e183be00cc54c8b04819b001c39c80110e16031c10540b38a7201ec00740818756253a03dc0f9048a0f2a01fc97d005602042ad40318ace16744fd40238062053401187fb101e09c43bc826d007e1f9400387430dc602540bf403f8386007a011c14d0ebe053400f82710062001c3a180230fca02bc29c8297007e0534018801f015e0dc2037c37902920c3a01fc11f072a2ad41318bdf118205a41918295007e002a011c14d0ebe05340c5814d002220240bc806f0a12200c0b68475004607c41b94031829a1c140c5814d0e4a00c405987e480630534138877904da203c00f87250f6e00cc3e886930f460afc371865904b208f42da806f06f601ec082822f037a033401883d101c201f42f6407b80f62df2037c14d15a9008e0bc89e102da11d4011813b00dd09c60a680a0848315ac2f3834e847700942ba800c8423103451341ff8b7e216a0f2c6ff03a725bc320414d800e)))) (q (q (ReplayFast.packedGroup 6 0xb640bc82350512033c11c80fb0452005401d408b8002070c3fd4087803200043f8841d0dc60b6434a81ab051e21b403f802f9012077c017829c80ff1a54032c7d3109a00461f4801080ab120441440198032141c3af4037853e0a740838002805f16fc42881f280331d8400081c30eb20bac1158001052e02843ab875f0e9a19a43a8866b0d9610742a281d105261f4c07380ff0a2618fc31a85c710a20a74293800307a21d745248b9b031d00462a284d3062a0fe4596400387c60d5426540018006022407880890006099c00880011022145c1108463028a0fc401740018112000c00c87ff04ce00044098111002200bc01b87090306055a01bcafb10362032017c0890006000440981830a5d006600180890002204c48b86e6802302243b18003800e000c0088019005e141c3a1402f80220064364800300220064057836306f600bc01b86eb0e7a04441338549081a08340ef8055054900de5b08516805f004400c83c2803f2b8c399401b904a14bc2498aac8033099c55485470a6228e4412852f09260c52008c0030a0e000c1bd80eb0002203c13380af00220d8c21480bc8023088c00c87fc8007099c0018757015e26b2001c089018e000c135826904ce249400887350cca1cc439e8111003e00bc3a18afb0a2618fc31a863d0b8e159c41a88cd0c1207ac2ae860300360f4c5418417156e127c16284528037231c2188205082e006c01b8ada805f099c06389250006004439e801f0a8e152425f840d0d921394088802f01fa2cf402ac5c50c1210c41018b5e805f0adc1a3833b040621d200fc2670e8215242a3842109a62ab4259852d08061b22008c267124a09ac134822b00020d8c0578011003e00bc02a810502220a6454c879d0d0e144c3e2825d067218fc31a81570b3a20d437f806507a208140aa8551027202c41b4405584ce00bc288892500022bec5de812f0d8a2bec37b805507a2100c1f788c7062a123428985610c7e18d431e81e30ace20d43048205042a10c400d8413006f02ec043803680ab097457d8363015e019429a86e9001212c418a8421079e0c7c045402f86c61b2c12e89250eb2044457d86ed0cd600bc03f85610e1a0754258815f035900be12e89250eb2044457d86ed09ca14440578535005e07a454a842101720f3c43c8bb3071a0e4c1df846b05de0bc431784e1028a071c0c6402f89721c3200fc267124a007c0888a9904ba00ba00fc26704d209ac008801f177a28dc492822b00020d8c14b80af00aa04cc03283d10166096c2a4840d161610c438f40b386c624944128a390809015612e805501660fbc2108065079e035c45140b384ba1c8c59585350e4600341bb80dd11f501565ce85310a8e28e402a402f924a03cc3fc401f8eba22045ab401181ea047405986e3016624943fd801f167a17042c280110e0a29443db81110b8a18242cb85bf106a00bc04e80b700fa06a2017c92501661fec272822902c600bc1898421017224b4454402f84ba1c1410a87d102fa06043928149005e002410e8be500fa123456d8232823b151c2a484210e1a096c412852f09262a5207ac0f5016620242a48421129a2b5c29740f58eba151c2a484d308422a5454b8824818f00043a2800301ea08ac0638111085200043b0826706c60a5c05788bd0e4e047c12c811c823f04cc2038064823b00043b082670e4e2aec10e863900fa27040c840c780021fcc13380c681eb00043b087f304ce02cc40740c7924a1ff2001c0030e761cb413380010e8a152421080c7104a14bc5128aac8007000c000826701ea1dec3b88779124a1dcc0888afb03b503d60008267015e047407a87f317822eda07ac26701ea047a097c7fb15f61bfa08fc00104ce0c8208ec75701d6099c07a40eb80021d82001c267000203ac08f800310161d043f7877701eb091411b85490a8e2094210849b0629000e0008267025e03d4059800281eb1dec39685490a8e1084269876d15622092001c00104ce000c03e80f50e8a1b241258bed026e151a07ac0f50dca090c11b821d027e18e2001c26700061d0c44081098a0a1cfa001c00104ce0d8c084811d04ce0224000880f000622f438340038faa1a5c08880031646256c0dd8560823f1d741338001023e04ba09bc4d305ad047612285490a8e14c4412811c825f1fcc39d8771048a14c4412852f14260a6a08fc267000203ac3a4800104ce0d8c3b0872b048a15242a38531104a1084269807f0809047621084d303361012084c7fd01eb0914079c5490a8e2094210805481d724943f9873b0fde0e5c3b840018112000407580f1800e1d1a075c0070002099c2a4840d01d61cf45c380f10c0903ae13380eb0063152420f89250062088a075c001012f001c3954067915e11fc28040638eba211c376404d8e06294c4af404983aa13f425b87248033152420f80ac800300041338089003201243be826904d61d8c2898089015e18fc31a85c710a2149c1e8836300c60a94082805f009a1c22031c7a70fb21a6c02680630e1101364b78624809300640008267012e0134134826b00920d8c05785130c7e18d42e388510a4e0f441ed8067054a041402f81e480cf1a1c3ce87c503a6018c37f40498092019c4e485070fdd019e0248a37015e10744e483630dc214142a6880100ce136c1f483f915f9019e400860f023a) (ReplayFast.packedGroup 6 0x420b6c3b7002105ae1cf801082cb0eac008412b825600420afc3a90021056e1d9801082af093410c40c180d605ac06088d2802319cc0084155807201a201bc179006d054603e85f6810304dc1594025804a0202043c025010d022e012808a829f00940f04147804a07da00dc0250035019e012806680ff009403f406b804a01aa0a1c02511dd04fe0128522827b009446b40b5804a02d209dc02502e504e60128892826f009443f4133804a21b2097c02510c1047e0128844823b00943ed405d804a017203ac74b0d9601d43ae400d804a003200bc45d002d043622e8aa480071174001410988ba0fc2083c45d032901fe4a9807e81ff294c03f40f98c1e01fa07bc45d129503d607b807e805b117401640f3863a01fa075c45d0c01039e5b4807e81c70b5403f40e189ae01fa06ec4dd00fd036626d807e81af117424440d588ee01fa067c45d02ed031e22e84e08187135403f40bd88ba212205cc45d089d02de224807e8167117416d40b188ba1212055c47100fd028e0ef803f15e22cf2012c0250cd5021e01e80a7010e234c03540a184aa25b2045c06b0186234a043c3a511b101fe1bf807e81030ad4157827f11dd01fe003873e80bf1e4c02f86470f0d017e003872f00be1c42013c007004d0196032871080e32bb4367406589620b0a031c8b9130501862b2858d0a61017e43488aa807f044401f405b806e1afa00bc0171545016600787e900021b0a005c16900150136012800d012a050410d4037806e031401b805900871b1402189aa806f001c0268059015e00dc44e823a806f00dc071872a80b300dc003800101461ce202ac4b900e1013601b87050816062a024c145154500de01b86c6807f0d1c50e8b62806f000401f8037008d00fe39380010e4a1ba438d88470e4600fc023c0070e1500fe04a803b978e086a01bc9150802038437d402f87de2ab200dc1a3008a0172002cb2b129212b439140018112000407880890002027a001c223044a0a3c0bb813d05f5000600380050d92000c000802f0e7a044414f85c50c1200dc1e883ef086210342a28203003500de00286c9073a000a018c5130e8500be00286c90782000a002c005005e000454c833d0dc6000c1b180310a2e0a7c2e2860915521b8436e8531104a0f44202899907921b4c23b8bd08063145c5548840805f000c12e89150a5e20941f7802b892a0c52002c003122e2aa4363882504dd000e0028003003f001c3a24003800a000c0238011800e1cf2001c005002200ac00380010e82000c39f8b690dd62cd42df88cd16ca007a001c7410e62199439a8429000616fc2e085c3119a21442c285970bb60d541f181c10b920c1c2f4802f0dd603f401884a50a56114c2788365163e0d2a018c0330272060401f8165067100be28e8b650e65000e3a087310cca1cd4000829f053a041c07e80030a3a192c399861116c900ae0088a53000e1cfc06c80158a1a1cea008c011000e1cd433287310e861d0428980010029004600880070e862e6c013c5070e75005631f86350b8e214401b4011800e04243a14005865a00440008005002a009c0178027000226cc28c83b30da600cc01583830dc100ae52989ae804f000401381c30ce5009e00089b3004e0204197402782f202bc529894b04b2085c551815d002f016c0bb40158062005400280110002005c0bc802702ea00aa00ac015006300040e18758802b004400a80050002005e040875c802b009c4f88756800b004400286c5002e0052017c1c30db9005e5b489a6802b211c37080010db60aa44d986dd15320f6c12b8998800b004400080af002e00141bd80f90386186c002837b015e03e400a8519076609dc12c837b00332da44a5401589ca211c0264005800200540e1861b0a2226cc00286fd0fde14740f687ae802b000400a8219136601f401d805903fd005e008800103861d64376851d0652018a00ac2c10df90046008801515ce081c0008363015e005c00c86d10cb61b5428986330c7e18d42da85c710a20a7c14e8105020e043400180230d9a149c1e8805f0b4606dc1164019802e00bc28382590e3a000413c80470c36006438b402f84b202bc017837b008615d4331402f802e00bc4e48716805f011c30d802500620a44032886d083a150c1ae86fd00aa22bc3d784fd093a079a00cc41d00ca152200bc17b0dc5005636582590e19004600c80150dca203c00b80110a0e1fca008c00106c602bc008833f0ff9004620e869904f2202c492828f05121f4c008805e802f2f343834015803200542838047005e00ec28986870f8a1e74000863f0c6a171c428829f053a1f5c0838016808f00040e1403b97761bfa017c001005e1b4432d86d50a2618fc31a85c710a20a7c14e8107021a1b1c40f86c5002f075c00b402f800202bc017803b124a009420e8545051e12644a984e0807700ec3f782790df900be1b180af005e0a3c02380610d0a0122030c9df00c101960128061851e0126032886c808f0a24147841d0d0a1f4c01d86fd1432017a01dc5750c5500be2a48a43146e107c017854701aa134c0948047062900be11a88670155005600c86e305b20004057808b010e0dec00a802f0d2a0184148828f10da1f4c03f835d0836150c01d85bf10a21494293849d07a2215427e403b853a0754024845f0e4900be000802e802b)) (q (ReplayFast.packedGroup 6 0x28e47f8018807f1bac088874101fa078401f40a18142006204dc8fd0031026625880188117095405088250a6203ac5564085893a01cc297406985a20afc03481e280e7095400c405189a601440d9406d805a1d7a02bc5450a8e0a140d140518a8e040c0d1401980321c32023c1db0c690066028804700321ca4140805680c3001c32b40198a060062023c047042e1314028c00700a21c6c385804d0d8d015e58e866280a31c2c028805700320184283871c80c325740d2866280af0064385805100c2084c03685130c6a21440398a2100ae1c72039c5070031018610d80530d8d006639280190e46018442386e880c3018438580730136006439187250a2e11f40424061813600643918073015e0144386820706c6198c32b82170276026458e4019803202ac38a83190e49006605587150e4a0064066871a8033018439380a50dd2028c388801900e60774386870b0cae01cc057808b042d029605587150e4a120c05240ab80320184393872501561ba4472871b01ce227407b40ab81560b740ec80b08157028c38880ab040e01cc0198019068e018439382e50bae20d4058836d0cae217a058c0a30e2202ac38d82070d8e195c4d540ab8e160184356872681470064039800f006e1ca437480a300e61c94000871b019a1c52030c07300c202bc028809b8e361c943868519113a012400640618d8e001c385825101361c54055807d012a1c6c10b814914ea018430a40ab800e1a24385409b8e4a0c6438680070e1601cc05781b50117020c331408596b21c5200cc08501161ba4392816b0031022e045872502b605ac2728073015e05e43868517153606c2045c7230e4a022c374847f0149022e391809b01161c2c38681d10d8d022e391872500e6029423e871516b2022a052c5170e49026e03980af0e4a0144045c71b010f059428c4081868e2d3c511842e80e7020438d86a30e4a01cc04385190772076404583670be220ec04d870b121a116204dc89f0d8d022e04386a300e61ba41e885310a5a1b1c3ba8202810f1a8c392808702da0212043c7250d46021c39380810e36239438a83b90109021e35187250e4602141d3871d0a2e143405540858a321c92040c6a3109e1c92039c72501ce232438a884f0e360764423897f0a321c8c38e816d11ca0b441a3872704ca01a647a892a80b706341c5402d805a1c940a786e2805b1e4402d87250e0a23040168791001e20440aa8169021e01a2036c21915521c9a035c25b1575015e0c5806c8073103c0e5400b8cce015c01c8555014a002c385405781121d1c0998bbe807b02243a34025838a00940348057007200f438e4025804a1e2404487f4807b002c3154025801a0504012402d822600f401680250c32056438a403d80fe00f404384830cf20ee405982cc805b00b405388d3018223540358081019100b604280a500e6022c03f8143148e00b2039c1ed00e604b40f54073810a02940a182dd00fe045403988c10162064a039c115004a032c042814900fe02bc04d813f00e5026e012834d109e026a08ac51f0227009446081590e4901ce039864d131101ce2868072810b021408940c1804a061401c8137043d021601288d300d6021452381870a2d021646a808481030e9c4604025822a0304012808102860a9c113411582d204540f4807e8183079406041ed807207ae09b83f683d3142431241898792068a040c189018200e404041e782be05f40cb405f80be1b3a0f2c1ef00d503ce079806a83c70b4413241e183be2d020eec153094a083a0edc8cd171105360dc814c83af09ac588413194b2072a090c121026204e409782ac83a7047c27e414f84a6053a04cc27d043204f404c41d1849e04ac09d415189620f5a027c2bb02a10076027801c839f013c12041cd809e2a0a0e5c04f112d070e027855c8383013c2b841bb809e15aa0dac251042d035615782b504fe04e2029c08f00a213240478051011e0004318815d1369014635180010e21013e02781bd0fa1013e02987a9009e14640b580510f81013e0da87d5009e1ef41ed888506c1014e18c87c10a2e143406a4051836a1f5402787bd06660cc415f850d125603fc25287cc809f0c0c18082fd00a6014402780070e6a1d44026889481c7038c5cb41b580fe06d40dd81c30f0606f400787d902ee15242a281c103a2126406341c380fe14240e141c782d614620e1c1bb000e1cd412881b50fb220b40bb8a33032106ee0dd80070e6a1b5412e88cb0c1506ee0dd81bd8a0a01fa0ddc6f7036a0ccc3e881c10f9a06ec3c1897f06321ac43d48a4b0bb218840038735066e0cc40de84e883771f440e087cd066e0cc40ef84ef14f206ea0e0c7d1000e1cd40da8a7b0f520ccc198897f113a1ac43de82bf000224ac3c181bd893a20b20ddc1b506660cc418c897f0f5212a435841b782da14620dac07f0a1a1f020d6c1df03f50646298882503220c520b7c16f0a6101261d88048835710a420441a988520eea0d1c429084900462228010833b11040084197888e0042098c1310021046e08d801082430484008419587d200420c8c3e70021063e21c8010831b0e54008418b874200420c1c3b50021060621e801082ff10ec008417d86ae00420bdc41f002105de20e801082eb0fd40084125824a0042094c129002105ce1fd801082e30eb4008416f87e6) (q (ReplayFast.packedGroup 6 0x18f4304863f0b3a171c06a87450c6a19943988001007a075c2078af703860224058808501fa2bec13c8267003a004c206842b0ca9007621681cd09de123c27840138cca06ec2b481c10af223343988081006a004c0e5849f164a0d2400e4013906a2b6c1b383c7002601e404640898cca0534018863f0b8e103c100872d03ae2bdc0e085ff011203543a280d7010a02c602982030161035e17f863d0c122c0428384168093012403a40d5829a001c09a803081330264029404980920a2a01cc5250956128c57b81d70071033e0bb8074819b039402940cb87de014a017c02f0f2503060948052817b065402940ad8082140427e80d701c1028e0b9805281431bc400086fa801300243a14085810a014202fc05f0f21027e0498350811f023c029409b80ca14ba04ac12500a501ce03980a1032102460488052802f005c029407f82ea014a03ac09f01e101c604a805280c7144c467863480b304ac02940198032014a01cc66f0071014e03f80410a0a1b8a00dc297003501060068007001100be36080010fcd006e5e58074801b006c00681b90082014c01780b50dc900be00681b9005e0f6c020807d12650106020800d03710106006802f0432086c04d806b04360524510864b0c22010453a8618808325943268084801b01fc02c800d0082028c084400d80b201fc017800d0116086c28b80bd061a0c4c0d5827a801b0164450800c80b300340a28095109e227455186ca805f021c017806300b2022c3674063836e016404581b900021a7a02cc02f010e146444d81b902da18c400088aa805f00bc26280cb015900be28c816500b20304031805902b61314017405980b201c2031c1b900b2033403e84c5042e05240dc82bf00c5016628880870a3205b402c40cd80a61b3a00cc35f0031006e00d801880d701ac00c40cb82420062064c1510031031e0e980188183055c00c40b981aa006205bc0f5003102d60a3801880ab015400c40b3903e0062058c8c5003102b605a80188157047c00c40a5833e0062051c8fb0031011602280188097012c00c409b82ba006204cc2470031022e12c8018810b0c4400c831b0fc600043c788b50031020e0c5819c80d3001c1f2874080a3001c3a0404983320062001c0030d3e0124028809903350146298804d84be0062024c52d016e066a00bc9130031000e00186ab0146005a001c01700d200fc35f805701121b0c02886a50a2e14640d0847d0d5e020c1478049113a000c1c2854509e60132024c1a90092033c55140838a32145c2a38549044613cc1c28101031214b2028c08b00d228bc10386a101121b0c14b8017007e1afc02b81a710ba12742d7852f0a5a20ec22c8a8104c20fbc0cd840100a21ad453d82e6802f00fc35f85190a2e01a43508a9b0746042c297849d034e1a9410b8083002d01a601f86bf108e021436180e700d20a3c04d8545021a042c297409b810a1b0c034829100ae00fc35f80e7013615d40c481090a59026e361842100321a7c12f88e30a5d01a604280690d85021601f86bf108e1af402b80890d56146428b80e70906131c35783470a161adc1cc86b5010a0cea045c01901121b0c144824902cd01a62a38bc501f201a4269896f017101a62a38b47018d019e09b82ac80af006402b8a810a61015e0b9869e809b13d41488067009a015c00c404d85221b0400386a50a32013435a806914ea00640a4821704b2000c056867502d501a6308864b144205ac28686b6809b013434f405795022312020c837003100fe2828a5680630024018400b80161caa01bc6b700021f72017c01914ba186200dc24d14ba0032004c0090e8e1b24288800f0e5e00640a7872a80130024352803700361cbc0558741005e14641d8816d0e72239415f874501ce1bac00c8347007e0d9c44185f1081a176c2a284bf02c100fe1e88a9f0a6100be28c80ab0e820024352803700361cbc05283b102da1cec1a3802f00d21ce201bc9a30e6500be00486a5005e213c39c402f81561d04472874480370024352884f0e7202ac3a08519036e0ee41d387330e7623941a3874500d203cc00c825503f20472004c519006e1cac1408549006e1cac004818f02f6291c00ac139003100260048015077a145a00ac0090e660e8c01b80ab01161cac140886f002a068c18980c7143e088200ac10111cd002601f81d5006e02ac3a082dd015e005407380190116037406c80090e721b244888253027a0ac4507812f050a010400d8045147e12ea004c01911ca1d143648657001200bc298401580ae1ce41cc801481172cbc01b4057806e02ac3a088e50e8a022c00c403f806e02ac3a08347007e1bac02b809b0e8a021459884ec80af00dc07380ab0e82187c46680570e72227400a405791ca26dc0428744807f02ac3a083470066015c310803f0bb22dcc172873b057e0e6439c4057806602ac3a08037068e026c3a2808500ae210c39c40578732015a04dc4a513d1015e04284ed097e015c185831307d6282447e84bc807f00cc0558741006e0d1c31085d905ca0afc39c8399007e1d1404d83eb07fa015c06c8aac807f187c42880ab0b161d0201bc0ab0a221cbc00080370e7214640b283af007e1cca055c51901561cbc05885170e5613dc15988df09b204f436440b181561cbc140872a815703fc00a80a587320e9c39c80010d49) (ReplayFast.packedGroup 6 0x8005037a000a002c067037a00b2001c00f00410006000806100060abc07980150559000e03080d7002a0ab415a80f101a900060008041037a00aa000c0010026013429780ed0a61000600980050006004400085130c7e171c4c280010a26004c0038635119a01340738535093a0194004806f0e5d002631a88cd0c7e21cc5d0804f14e1001e009800300020534560872f009a026c55540018006004c0108007000205340048aa9001a052a001c013002e000c05a801280070064009801b000a000c0ef801106c6002c0048153009a14bc298849d01962ebc02a86210a3227a41dc83cc800b013429785310196001200dc04d0a5e14c406580c880331aac00981bf00f1004e00e802700260074057802f000e1d140388aea8027007400d8001029a004400f80190222144c31f8567162618d442885c7000205340038731012e008c39687d70cde29645f48af90025008e00380af0046012403b80d90112029404e82390176034c07d802900660c54399835305920bdc071401f80020534003800900e2014c040821c803b009400e86a1013e031400ec025003a1b0401d801e803b009400c801b004a025c06d8011003a001c39886650a2618fc31a85c710a200c401c872c806302440448023019a029411c804b01a62ab200ec0110012054c00e803d00621de442e85ad0b5220ac1ee83d50b6a170432580e9081e2bdc0984031808202440448099019a029411c804b01a62f92016c0410ebd009600d814d002200940058647008a00ba012c007004a002200dc05f0023006c03980108037004400d8075002200c400dc761002200b400d8075002200b400d80318186037400a80308037006c008402d939200b2018c05900c20ac2016c01100c20164020875f01860ac40728014804b003406f4011804a011c0088007005a010c3a2402d805a001c0128011003200c424e84a500d2141402b4031904e00c2016c025002205e4043806c805705e40364025805601440a68001002200b4012803f029a00040e386be804b0044028802d06f600943b0802d06f600940db875f019e062c04a8a19033900b60a6802d006e141c01a402d80b600b42838024805b05e40db802c80b7284402d40498132012202dc1b70ebd015e04680b680a3004403c804380a602ca01dc093043201ac10d401395ee072a008c01300221a84013c0070dd6010c0504013802200ec0318083029a011c0098057003e1394041814d00fe001c35286650a2618fc31a863d0b8e21442ee805d01321f5c396852515ee2be424e84ab039e009c39981e702fa03dc0608050804f00cc17182cf00b6009a02ec5130c6a214431f85c700f6041407b80c101560174058829f0a4a099c24e80b901c101ee04180070d4a144c31e85dd0c6a214431f85c70cca13940a6807f03ce1ccc019807b040226043eb852515ee2be42558451039e0b9203dc07f03ce1ccc289863f0b3a02f43528b1702c601f44b4809d01fe2a8c395405780fe014c03883750152057c0c080f7018201ec028c08b018d004e008803b00c6020c0a6804700a2001c02b814d00fe202c3a2805300e20dd410e815f0292004a02bc0570d810146008803b00c6020c0a6801913920142041c001007d01e6003872e80c703ac01dc0110076018c03c814d000e01fc004807100a60dd4054815f030203dc060807b015900ee0518aab007501e601d8063029a01fc010807100a600341ba821d06f21afc4048bf302be052415d81df08ae2d543db4063804200d60008034808f01340b74011800e00440158745008b014c04781008077001c004402b814603e2010c0410f21004603c8011029a05c407e8027014e025a008c011018a023c1a8401180f2025401d8047030605f40cb80110056037405580c701620084022805c808f011c029808f0431011e04a804700c611442898635106a0d9c1e88027019e020a031c0070e660afc4748512808f02fc0a980630e6500ee1b18085007601e41b18085008e060c16e86ad0e5614142838027019e0722023c0470077023c01d40498092034402e40478d5a1ccc15f804681d714140774079800e01e400440e581ba01d2053c0a701fd033607580f500ba026402440a581120292033c06100cd02e60bf84fc815301c407e807f06f2057c054404b81ca012c0664067817203cc078801500cd03660448222815b017405580ac81a3036404c80d1047101be038806f043903f603880fc82032b9410e40bd80fe0de4054c0a9019900ae05e802a80b7033c02d40d581ae035402e4075818601d2015c32b0055011e023851281ff0634067838c80bf010402f40fd80fe0dd207cc04d0a6101de04c8089020d011602280768137032c04d408b81620172029c08b00a50136026805281ef046c02940f5822e014a079c11900a50116022805281e3049c02940eb8246014a073c40100a5012e025805281cb0ffc02940d381a6014a068c0d100a501d62a4807481c3152c03a40dd82f601d206cc28d00e9035e142807481ab0a0c03a40c3850201d2058c4d900e90236061807481130a2403a4081801a0d1203cc00d035d00f60208692802f005c0a6403580821afa00ec0410f45004e0d687b88017001c0a680010d4a002c37582010e5a0534018863b0bb6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2245447 : (runProg 6 (evenMask 217) (s2245447,get4 s2245447 0) p2245447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h92 h113 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2245447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4158,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1226,Z2374,Z3756⟩,⟨Z444,Z1586,Z2692,Z3922⟩,⟨(R u71 Z749 71),(R u37 Z1879 37),(R Z2911 u128 128),Z3994⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z2192 u41 41) u44 44),Z3432,Z4067⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2420,Z3828⟩,⟨Z500,(R (R Z1630 u30 30) u64 64),Z2755,Z3940⟩,⟨Z794,(R u101 Z1932 101),Z3158,(R Z4012 u22 22)⟩,⟨(R Z1072 u69 69),Z2256,Z3525,Z4095⟩⟩,⟨⟨(R Z191 u66 66),Z1531,(R Z2484 u128 128),Z3866⟩,⟨Z577,(R u50 Z1728 50),Z2807,Z3958⟩,⟨(R u113 (R u65 Z847 65) 113),Z2011,(R (R Z3235 u61 61) u64 64),Z4030⟩,⟨(R u7 Z1148 7),Z2276,Z3616,Z4116⟩⟩,⟨⟨(R u7 Z339 7),Z1547,(R u59 Z2614 59),(R Z3901 u22 22)⟩,⟨Z701,(R (R Z1842 u44 44) u52 52),Z2855,(R Z3976 u14 14)⟩,⟨(R (R Z915 u66 66) u114 114),Z2060,Z3333,(R Z4048 u27 27)⟩,⟨Z1201,(R Z2351 u14 14),Z3663,Z4135⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4162,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z2379,Z3762⟩,⟨Z456,Z1592,(R Z2697 u114 114),Z3926⟩,⟨Z765,(R u101 Z1889 101),(R u59 (R u57 Z3010 57) 59),Z3998⟩,⟨(R Z1017 u92 92),Z2214,Z3437,Z4071⟩⟩,⟨⟨Z141,(R (R Z1393 u89 89) u123 123),Z2435,Z3832⟩,⟨Z538,Z1635,Z2767,Z3944⟩,⟨Z799,(R u101 Z1938 101),(R (R (R Z3183 u30 30) u58 58) u61 61),(R Z4016 u22 22)⟩,⟨Z1117,Z2260,Z3563,Z4103⟩⟩,⟨⟨Z289,Z1535,(R u121 (R u113 Z2525 113) 121),Z3875⟩,⟨(R Z597 u92 92),Z1749,Z2813,(R Z3962 u14 14)⟩,⟨Z864,Z2031,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4034 u27 27)⟩,⟨(R u71 Z1167 71),(R u101 Z2304 101),Z3620,Z4122⟩⟩,⟨⟨Z360,Z1555,Z2630,(R Z3905 u27 27)⟩,⟨(R u7 Z707 7),Z1848,(R (R Z2880 u52 52) u64 64),(R Z3980 u22 22)⟩,⟨Z945,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3351,Z4053⟩,⟨Z1209,Z2359,Z3690,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4166,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2385,Z3778⟩,⟨Z479,Z1598,(R u37 Z2710 37),Z3932⟩,⟨Z777,(R u101 Z1896 101),Z3052,(R Z4002 u22 22)⟩,⟨(R Z1021 u92 92),(R Z2221 u123 123),Z3500,Z4076⟩⟩,⟨⟨Z159,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R Z2458 u44 44) u64 64),Z3857⟩,⟨Z557,(R Z1656 u128 128),Z2788,Z3949⟩,⟨Z804,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),Z4020⟩,⟨Z1127,Z2265,Z3569,Z4107⟩⟩,⟨⟨(R u7 Z315 7),Z1539,(R u50 Z2560 50),Z3879⟩,⟨Z628,Z1773,Z2833,(R Z3966 u14 14)⟩,⟨Z878,Z2048,Z3319,(R Z4039 u27 27)⟩,⟨(R u71 Z1175 71),Z2329,Z3647,Z4126⟩⟩,⟨⟨(R u71 Z367 71),Z1563,Z2678,Z3909⟩,⟨(R u7 Z722 7),Z1853,(R (R Z2885 u52 52) u64 64),Z3984⟩,⟨Z958,(R (R Z2164 u105 105) u122 122),Z3386,Z4057⟩,⟨Z1215,Z2366,Z3712,Z4144⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2409,Z3823⟩,⟨(R (R Z488 u66 66) u73 73),Z1614,(R u113 (R u101 Z2738 101) 113),Z3936⟩,⟨Z787,(R u37 Z1907 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z4007 u22 22)⟩,⟨Z1051,Z2252,Z3512,Z4085⟩⟩,⟨⟨Z184,(R (R Z1496 u89 89) u125 125),Z2468,Z3861⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 (R u1 Z1672 1) 37),Z2799,Z3953⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z3211,Z4025⟩,⟨(R u7 Z1135 7),Z2269,Z3612,Z4112⟩⟩,⟨⟨(R u71 Z321 71),Z1543,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3896⟩,⟨Z685,(R Z1814 u97 97),Z2841,(R Z3971 u14 14)⟩,⟨Z891,Z2055,Z3325,(R Z4043 u27 27)⟩,⟨Z1189,Z2340,Z3654,Z4130⟩⟩,⟨⟨(R u1 Z392 1),Z1582,Z2682,Z3916⟩,⟨(R u71 Z739 71),Z1868,(R Z2906 u128 128),Z3989⟩,⟨Z970,(R (R Z2168 u105 105) u122 122),Z3417,Z4062⟩,⟨Z1222,Z2370,Z3735,Z4149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4159,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1227,Z2375,Z3757⟩,⟨Z450,Z1588,Z2693,Z3923⟩,⟨(R u71 Z751 71),(R u37 Z1880 37),(R u59 (R u57 Z3000 57) 59),Z3995⟩,⟨(R (R Z996 u28 28) u52 52),Z2201,Z3433,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2427,Z3829⟩,⟨(R Z519 u27 27),(R (R Z1631 u28 28) u64 64),(R u50 Z2758 50),(R Z3941 u22 22)⟩,⟨Z795,(R u101 Z1934 101),(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4013 u22 22)⟩,⟨(R Z1075 u69 69),Z2257,Z3545,Z4097⟩⟩,⟨⟨Z247,Z1532,(R Z2485 u128 128),Z3868⟩,⟨Z579,(R u50 Z1729 50),Z2808,Z3959⟩,⟨(R u65 Z849 65),Z2022,Z3257,Z4031⟩,⟨(R u7 Z1149 7),(R u37 Z2278 37),Z3617,Z4117⟩⟩,⟨⟨(R u7 Z340 7),Z1550,(R u113 Z2624 113),(R Z3902 u22 22)⟩,⟨Z702,(R (R Z1843 u44 44) u52 52),Z2856,(R Z3977 u14 14)⟩,⟨Z917,Z2117,Z3335,(R Z4049 u27 27)⟩,⟨Z1202,(R Z2353 u14 14),Z3665,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4163,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z2381,Z3763⟩,⟨Z460,Z1594,(R Z2699 u114 114),Z3929⟩,⟨Z768,(R u101 Z1891 101),(R u59 (R u57 Z3011 57) 59),(R Z3999 u22 22)⟩,⟨(R Z1018 u92 92),(R (R Z2217 u105 105) u123 123),Z3439,Z4072⟩⟩,⟨⟨Z155,Z1447,Z2444,Z3853⟩,⟨(R Z540 u73 73),(R Z1653 u92 92),(R u50 Z2770 50),Z3945⟩,⟨Z800,(R u101 Z1939 101),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4017 u27 27)⟩,⟨Z1123,Z2261,Z3564,Z4104⟩⟩,⟨⟨Z293,Z1536,(R u121 (R u113 Z2529 113) 121),Z3876⟩,⟨(R Z598 u92 92),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2815,(R (R Z3963 u14 14) u27 27)⟩,⟨Z866,Z2033,(R (R Z3262 u123 123) u128 128),(R Z4035 u27 27)⟩,⟨(R u71 Z1171 71),(R u101 Z2311 101),Z3635,Z4123⟩⟩,⟨⟨(R u71 Z363 71),Z1556,(R u113 Z2632 113),(R Z3906 u27 27)⟩,⟨(R u7 Z710 7),Z1849,(R (R Z2881 u52 52) u64 64),Z3981⟩,⟨Z948,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3382,Z4054⟩,⟨Z1210,Z2361,Z3696,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4167,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1331,Z2389,Z3780⟩,⟨Z482,Z1600,(R u101 Z2729 101),Z3933⟩,⟨Z778,(R u101 Z1901 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z4003 u22 22)⟩,⟨(R Z1022 u92 92),(R (R Z2222 u105 105) u123 123),Z3501,Z4077⟩⟩,⟨⟨Z161,(R (R Z1473 u25 25) u61 61),(R Z2459 u64 64),Z3858⟩,⟨(R Z567 u28 28),(R (R Z1657 u92 92) u128 128),Z2793,Z3950⟩,⟨Z807,(R u37 (R u7 Z1971 7) 37),(R (R Z3208 u125 125) u128 128),Z4022⟩,⟨Z1128,Z2266,Z3570,Z4109⟩⟩,⟨⟨(R u7 Z316 7),Z1540,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3880⟩,⟨Z635,Z1791,Z2834,(R Z3968 u14 14)⟩,⟨(R u50 Z879 50),Z2050,Z3321,(R Z4040 u27 27)⟩,⟨Z1177,Z2330,Z3651,Z4127⟩⟩,⟨⟨(R u71 Z368 71),(R Z1579 u27 27),Z2679,Z3910⟩,⟨(R u7 Z723 7),Z1858,Z2886,Z3985⟩,⟨Z961,(R Z2165 u105 105),Z3388,Z4058⟩,⟨Z1217,Z2367,Z3713,Z4145⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2411,Z3824⟩,⟨(R (R Z491 u66 66) u73 73),(R (R Z1627 u28 28) u30 30),(R u101 Z2742 101),Z3937⟩,⟨Z788,(R u37 Z1910 37),(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z4008 u22 22)⟩,⟨Z1054,Z2253,Z3514,Z4087⟩⟩,⟨⟨Z185,(R Z1497 u125 125),Z2470,Z3862⟩,⟨(R (R Z571 u28 28) u44 44),Z1712,(R Z2800 u114 114),Z3955⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z1997 71) 101),(R u59 Z3229 59),Z4026⟩,⟨(R u7 Z1137 7),Z2271,Z3613,Z4113⟩⟩,⟨⟨(R u71 Z330 71),Z1544,(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z3897 u14 14)⟩,⟨Z690,(R Z1817 u97 97),Z2843,(R Z3972 u14 14)⟩,⟨Z892,Z2056,Z3327,(R Z4045 u27 27)⟩,⟨Z1191,Z2341,Z3656,Z4131⟩⟩,⟨⟨(R u1 Z398 1),Z1583,Z2683,Z3919⟩,⟨(R u71 Z742 71),Z1869,(R Z2907 u128 128),Z3990⟩,⟨(R Z991 u28 28),Z2170,Z3424,Z4063⟩,⟨Z1223,Z2371,Z3742,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4160,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1228,Z2377,Z3759⟩,⟨Z454,Z1589,(R Z2694 u114 114),Z3924⟩,⟨Z758,(R u37 Z1885 37),(R u59 (R u57 Z3001 57) 59),Z3996⟩,⟨Z999,Z2203,Z3434,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2430,Z3830⟩,⟨Z525,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u50 Z2764 50),Z3942⟩,⟨Z797,(R u101 Z1936 101),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64),(R Z4014 u22 22)⟩,⟨Z1114,Z2258,Z3550,Z4099⟩⟩,⟨⟨Z287,Z1533,(R Z2486 u128 128),Z3873⟩,⟨(R Z595 u92 92),(R u50 Z1732 50),Z2810,(R Z3960 u14 14)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2025,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4032⟩,⟨(R u71 Z1163 71),(R u37 Z2285 37),Z3618,Z4118⟩⟩,⟨⟨(R u7 Z343 7),Z1551,Z2626,Z3903⟩,⟨Z704,(R (R Z1844 u44 44) u52 52),Z2859,(R Z3978 u14 14)⟩,⟨Z924,Z2135,Z3337,Z4050⟩,⟨(R Z1205 u22 22),Z2356,Z3670,Z4137⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4164,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R (R Z1312 u25 25) u28 28) u58 58),Z2382,Z3764⟩,⟨(R Z461 u14 14),Z1595,Z2700,Z3930⟩,⟨Z775,(R u101 Z1892 101),(R u59 (R u57 Z3013 57) 59),(R (R Z4000 u22 22) u27 27)⟩,⟨Z1019,(R (R Z2219 u105 105) u123 123),Z3443,Z4074⟩⟩,⟨⟨Z156,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2450,Z3854⟩,⟨(R Z541 u73 73),(R (R Z1654 u92 92) u128 128),Z2781,Z3946⟩,⟨Z801,Z1957,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4018⟩,⟨Z1124,Z2262,Z3566,Z4105⟩⟩,⟨⟨(R u7 Z304 7),Z1537,(R u121 (R u113 Z2532 113) 121),Z3877⟩,⟨Z599,(R (R (R Z1763 u66 66) u97 97) u114 114),Z2829,(R Z3964 u14 14)⟩,⟨(R u50 Z868 50),Z2034,(R (R Z3263 u123 123) u125 125),(R Z4036 u27 27)⟩,⟨(R u71 Z1172 71),(R u101 Z2317 101),Z3644,Z4124⟩⟩,⟨⟨(R u71 Z365 71),Z1557,Z2639,Z3907⟩,⟨(R u7 Z713 7),Z1850,(R Z2882 u52 52),(R Z3982 u27 27)⟩,⟨Z952,(R (R Z2143 u44 44) u58 58),Z3384,Z4055⟩,⟨Z1212,Z2362,Z3708,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1335 u89 89) u92 92),Z2392,Z3782⟩,⟨Z485,Z1603,(R u113 (R u101 Z2732 101) 113),Z3934⟩,⟨(R Z780 u14 14),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4005 u22 22)⟩,⟨Z1023,Z2250,Z3509,Z4078⟩⟩,⟨⟨Z163,(R Z1494 u89 89),(R (R Z2460 u44 44) u64 64),Z3859⟩,⟨(R Z568 u44 44),(R (R Z1658 u92 92) u128 128),Z2794,Z3951⟩,⟨Z810,(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u122 122) u125 125),Z4023⟩,⟨Z1129,Z2267,Z3589,Z4110⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1541,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3881⟩,⟨(R (R Z651 u69 69) u73 73),Z1799,Z2837,(R Z3969 u14 14)⟩,⟨(R u50 Z880 50),Z2051,Z3322,(R Z4041 u27 27)⟩,⟨Z1182,Z2332,Z3652,Z4128⟩⟩,⟨⟨(R u71 Z369 71),Z1580,Z2680,Z3913⟩,⟨(R u7 Z725 7),Z1865,Z2891,Z3987⟩,⟨Z964,(R (R Z2166 u105 105) u122 122),Z3390,Z4060⟩,⟨Z1220,Z2368,Z3715,Z4146⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z1339 u89 89) u122 122),Z2414,Z3825⟩,⟨Z493,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2753,Z3938⟩,⟨Z790,(R u37 Z1911 37),(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z4009 u22 22)⟩,⟨Z1056,Z2254,Z3515,Z4089⟩⟩,⟨⟨Z187,(R (R Z1498 u89 89) u125 125),Z2479,Z3863⟩,⟨(R (R Z572 u28 28) u44 44),(R u50 Z1724 50),(R Z2802 u114 114),Z3956⟩,⟨(R u65 Z840 65),(R u101 (R u71 Z1999 71) 101),(R u59 Z3230 59),Z4027⟩,⟨(R u7 Z1143 7),Z2273,Z3614,Z4114⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1545,Z2594,Z3899⟩,⟨Z696,Z1818,Z2850,(R Z3973 u14 14)⟩,⟨Z895,Z2057,Z3328,(R Z4046 u27 27)⟩,⟨Z1199,Z2343,Z3658,Z4132⟩⟩,⟨⟨Z440,Z1584,Z2690,Z3920⟩,⟨(R u71 Z745 71),(R u37 Z1873 37),(R Z2909 u128 128),Z3991⟩,⟨(R (R Z992 u28 28) u52 52),(R u59 Z2189 59),Z3425,Z4064⟩,⟨Z1224,Z2372,Z3749,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4161,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1288,Z2378,Z3760⟩,⟨Z455,Z1591,(R Z2696 u114 114),Z3925⟩,⟨Z764,(R u37 (R Z1888 u5 5) 37),(R u59 (R u57 Z3002 57) 59),Z3997⟩,⟨Z1009,Z2205,Z3436,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1392 u92 92) u123 123),Z2432,Z3831⟩,⟨Z529,Z1634,(R u50 Z2765 50),(R Z3943 u27 27)⟩,⟨Z798,(R u101 Z1937 101),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64),(R Z4015 u22 22)⟩,⟨Z1115,Z2259,Z3551,Z4101⟩⟩,⟨⟨Z288,Z1534,(R Z2487 u128 128),Z3874⟩,⟨(R Z596 u92 92),Z1734,Z2811,(R (R Z3961 u14 14) u22 22)⟩,⟨(R u113 (R u65 Z856 65) 113),Z2028,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4033⟩,⟨(R u71 Z1165 71),(R (R Z2299 u41 41) u61 61),Z3619,Z4119⟩⟩,⟨⟨(R u7 Z344 7),Z1553,Z2627,Z3904⟩,⟨Z705,Z1846,Z2875,(R Z3979 u14 14)⟩,⟨(R Z943 u27 27),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3339,Z4051⟩,⟨(R Z1206 u22 22),Z2358,Z3689,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4165,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1313 u25 25) u30 30) u58 58),Z2383,Z3776⟩,⟨Z478,Z1597,(R u37 Z2703 37),Z3931⟩,⟨Z776,(R u101 Z1895 101),(R u59 (R Z3024 u27 27) 59),(R Z4001 u22 22)⟩,⟨(R Z1020 u92 92),(R (R Z2220 u105 105) u123 123),Z3469,Z4075⟩⟩,⟨⟨Z158,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R Z2456 u44 44) u64 64),Z3855⟩,⟨Z546,(R (R Z1655 u92 92) u128 128),Z2783,Z3948⟩,⟨Z802,Z1958,(R (R (R Z3206 u122 122) u125 125) u128 128),Z4019⟩,⟨Z1126,Z2263,Z3568,Z4106⟩⟩,⟨⟨(R u7 Z306 7),Z1538,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3878⟩,⟨(R (R Z621 u5 5) u14 14),Z1765,Z2832,(R Z3965 u14 14)⟩,⟨(R u50 Z873 50),Z2035,Z3318,(R Z4038 u27 27)⟩,⟨(R u71 Z1174 71),(R (R Z2325 u105 105) u125 125),Z3645,Z4125⟩⟩,⟨⟨(R u71 Z366 71),Z1562,(R Z2645 u123 123),Z3908⟩,⟨(R u7 Z716 7),Z1852,(R (R Z2884 u52 52) u64 64),Z3983⟩,⟨Z954,Z2156,Z3385,Z4056⟩,⟨Z1213,Z2365,Z3710,Z4143⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2408,Z3783⟩,⟨(R (R Z487 u66 66) u73 73),Z1606,(R u101 Z2736 101),Z3935⟩,⟨Z785,(R u37 Z1906 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z4006 u22 22)⟩,⟨(R (R Z1046 u5 5) u22 22),Z2251,Z3510,Z4082⟩⟩,⟨⟨Z164,(R (R Z1495 u89 89) u125 125),(R (R Z2461 u44 44) u64 64),Z3860⟩,⟨(R (R Z569 u28 28) u44 44),(R u37 (R u1 Z1666 1) 37),Z2795,Z3952⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u122 122) u128 128),Z4024⟩,⟨(R u7 Z1132 7),Z2268,Z3610,Z4111⟩⟩,⟨⟨(R u71 Z320 71),Z1542,(R (R u50 (R Z2564 u49 49) 50) u52 52),Z3895⟩,⟨Z679,(R Z1813 u97 97),Z2839,(R Z3970 u14 14)⟩,⟨(R u50 Z884 50),Z2054,Z3323,(R Z4042 u27 27)⟩,⟨Z1187,Z2335,Z3653,Z4129⟩⟩,⟨⟨Z386,Z1581,Z2681,Z3915⟩,⟨(R u71 Z736 71),Z1866,Z2892,Z3988⟩,⟨Z966,(R (R Z2167 u105 105) u122 122),Z3397,Z4061⟩,⟨Z1221,Z2369,Z3716,Z4148⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1388 u89 89) u92 92),Z2418,Z3827⟩,⟨Z497,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u50 Z2754 50),(R Z3939 u14 14)⟩,⟨Z791,(R u37 Z1913 37),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4010 u22 22)⟩,⟨Z1058,Z2255,Z3524,Z4093⟩⟩,⟨⟨(R Z189 u66 66),Z1528,(R Z2482 u128 128),Z3864⟩,⟨Z576,(R u50 Z1726 50),Z2806,Z3957⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z2000 71) 101),Z3231,Z4029⟩,⟨(R u7 Z1146 7),Z2275,Z3615,Z4115⟩⟩,⟨⟨Z334,Z1546,(R u59 Z2612 59),Z3900⟩,⟨Z700,(R (R Z1839 u44 44) u52 52),Z2853,(R Z3975 u14 14)⟩,⟨Z901,Z2059,Z3331,(R Z4047 u27 27)⟩,⟨Z1200,Z2346,Z3660,Z4133⟩⟩,⟨⟨Z443,Z1585,Z2691,Z3921⟩,⟨(R u71 Z748 71),(R u37 Z1875 37),(R Z2910 u128 128),Z3992⟩,⟨(R (R Z994 u28 28) u52 52),(R u59 Z2190 59),Z3427,Z4065⟩,⟨Z1225,Z2373,Z3754,Z4152⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2245447 ok2245447)
