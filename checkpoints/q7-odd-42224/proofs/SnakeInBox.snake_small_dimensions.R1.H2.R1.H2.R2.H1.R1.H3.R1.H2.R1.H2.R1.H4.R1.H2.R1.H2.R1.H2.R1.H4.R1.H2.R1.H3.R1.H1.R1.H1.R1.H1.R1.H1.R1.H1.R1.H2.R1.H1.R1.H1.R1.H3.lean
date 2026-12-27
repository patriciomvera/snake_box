import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126455380754476) (lf 286725) (lf 286725)) (lf 12819226791) (lf 16846135515) (lf 3383707)) (node (node (lf 2214731785) (lf 2080835) (lf 2214731785) (lf 2214731785)) (lf 11732412989545260630046) (lf 9445746397715736690848) (lf 3408193)) (node (lf 14832378013) (lf 1477224663142154248) (lf 15906726115) (lf 3162479)) (node (lf 56628003282983) (lf 114912724066449) (lf 8389615675) (lf 94568200896536))) (node (node (node (lf 4630814725) (lf 16644489270) (lf 4630814725) (lf 4630814725)) (lf 34638307680295) (lf 12839366271999406669900) (lf 3424531)) (node (node (lf 14161207443) (lf 15436734566) (lf 14161207443) (lf 14161207443)) (lf 1441187619047702560) (lf 1876069) (lf 3490121)) (node (lf 10671579287) (lf 876623) (lf 8389500973) (lf 3187075)) (node (lf 15637815465) (lf 14430134419) (lf 1711436586065559612) (lf 17046896664))) (node (node (node (lf 22541666230281) (lf 17047175226) (lf 22541666230281) (lf 22541666230281)) (lf 2039961) (lf 139103053652125) (lf 3309861)) (node (node (lf 47830836387863) (lf 126458199326806) (lf 47830836387863) (lf 47830836387863)) (lf 1728707) (lf 1612345298024710182) (lf 3490133)) (node (lf 123705863954589) (lf 5436448781) (lf 7449960551) (lf 11543085063)) (node (lf 1053937981860438178) (lf 1540278906820018198) (lf 1153061709118554334) (lf 2031772))) (node (node (node (lf 647185) (lf 1695811) (lf 647185) (lf 647185)) (lf 137451504222362) (lf 140202699612375) (lf 3522861)) (node (node (lf 50029859659795) (lf 16913465468) (lf 50029859659795) (lf 50029859659795)) (lf 7822338331541218279556) (lf 136904835915945) (lf 3440993)) (node (lf 15235080355) (lf 778319) (lf 1007667) (lf 14227767303)) (node (lf 129753983303820) (lf 136903762026697) (lf 1157563659344150720) (lf 126455112319016)))) (node (node (node (node (lf 1597573) (lf 102266795671606) (lf 1597573) (lf 1597573)) (lf 106114751783085) (lf 14967070875) (lf 3178765)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (lf 140200686117039) (lf 7181475939) (lf 3522881)) (node (lf 2214846487) (lf 128107668906183) (lf 16040943787) (lf 3309935)) (node (lf 127004935774371) (lf 941365585509941392) (lf 16980599019) (lf 10201096216))) (node (node (node (lf 1613957) (lf 12482797626) (lf 1613957) (lf 1613957)) (lf 1396149973036711958) (lf 123709890977949) (lf 3375385)) (node (node (lf 1745043) (lf 16913129596) (lf 1745043) (lf 1745043)) (lf 175926223028256) (lf 1603340847750348836) (lf 3244363)) (node (lf 14966579351) (lf 1679555) (lf 68726792233005) (lf 3416479)) (node (lf 32438613270563) (lf 51132995625029) (lf 141304224768221) (lf 12483526714))) (node (node (node (lf 7379454317793297612932) (lf 12885549120) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1531963) (lf 1826911) (lf 3227943)) (node (node (lf 6715326495144419672198) (lf 125359358771296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 46734143692805) (lf 131407277777063) (lf 3473751)) (node (lf 123708011454621) (lf 7315628109) (lf 140203773485287) (lf 12482723847)) (node (lf 1417261) (lf 999917878962176198) (lf 1148555359906676926) (lf 100066832859176))) (node (node (node (lf 9961593105864873607174) (lf 14228676692) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 68723839311917) (lf 1843297) (lf 3473719)) (node (lf 102815008792731) (lf 98530627489893313900199942) (lf 136904835670185) (lf 3375461)) (node (lf 55528088969251) (lf 1827023) (lf 1666398938913718322) (lf 15033171975)) (node (lf 4228243499) (lf 136903761928345) (lf 3227907) (lf 100067101294636)))) (node (node (node (node (lf 1597587) (lf 109963377180726) (lf 1597587) (lf 1597587)) (lf 864788446912512144) (lf 1810525) (lf 3162383)) (node (node (lf 14027202705) (lf 138551887888456) (lf 14027202705) (lf 14027202705)) (lf 140200551866551) (lf 7181459491) (lf 3227973)) (node (lf 6375596059) (lf 7969930299079227113608) (lf 8389501035) (lf 3457393)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 17114816731) (lf 13892780056))) (node (node (node (lf 319495) (lf 13893058618) (lf 319495) (lf 319495)) (lf 1581239) (lf 139103322218709) (lf 3490073)) (node (node (lf 1745053) (lf 123159530176596) (lf 1745053) (lf 1745053)) (lf 1153027620231053472) (lf 129757943210210) (lf 3178833)) (node (lf 35736342749209) (lf 1925327) (lf 139104127590605) (lf 3539325)) (node (lf 10994736881380318601250) (lf 1531274456545771588) (lf 140754468946140) (lf 13423050824))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 67624193466427) (lf 12913153249393756454942) (lf 3457321)) (node (node (lf 18143619768329) (lf 17047486560) (lf 18143619768329) (lf 18143619768329)) (lf 97926090784102505085681668) (lf 1071984270166999206) (lf 3277149)) (node (lf 8265006124671624773784) (lf 14832738501) (lf 1144045712696787118) (lf 1597447)) (node (lf 11068532865973856059404) (lf 999917328870719638) (lf 141304358969569) (lf 13087604776))) (node (node (node (lf 1695889) (lf 15033983072) (lf 1695889) (lf 1695889)) (lf 35738356244535) (lf 1585320401457250336) (lf 3391803)) (node (lf 120409073901723) (lf 7896134315035445444742) (lf 1117020815994978472) (lf 3506533)) (node (lf 55528088969221) (lf 5436448841) (lf 16779067602) (lf 2031623)) (node (lf 7449600047) (lf 1794139) (lf 3326211) (lf 13087637548)))) (node (node (node (node (lf 872488965) (lf 117659958689846) (lf 872488965) (lf 872488965)) (lf 3691405331) (lf 53332555767885) (lf 3293455)) (node (node (lf 1237139) (lf 14362001487) (lf 1237139) (lf 1237139)) (lf 7084410014100092207262) (lf 15772475619) (lf 3375433)) (node (lf 10805829787) (lf 8560262142083443753096) (lf 68726792478765) (lf 3391859)) (node (lf 162730472685604) (lf 14430150867) (lf 2072701) (lf 125354526933016))) (node (node (node (lf 1368199) (lf 125356808634426) (lf 1368199) (lf 1368199)) (lf 1581225) (lf 139103322218653) (lf 3178785)) (node (node (lf 17044108140563) (lf 138552693194836) (lf 17044108140563) (lf 17044108140563)) (lf 680003) (lf 1892455) (lf 3375445)) (node (lf 53330676293657) (lf 1053962173398220994) (lf 1135037413930598604) (lf 1277959)) (node (lf 129204227498147) (lf 990910679573217476) (lf 141304358985919) (lf 14362574934))) (node (node (node (lf 112711552835717) (lf 138551351017536) (lf 112711552835717) (lf 112711552835717)) (lf 94905178124558541550600218) (lf 140202833862875) (lf 3375405)) (node (node (lf 1261025489527685128) (lf 17047519332) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 125908377215173) (lf 136904835916005) (lf 3318163)) (node (lf 2617548835) (lf 14832738445) (lf 24696963152) (lf 13422878792)) (node (lf 130303739125901) (lf 136904298930391) (lf 141304224751809) (lf 116559507521576))) (node (node (node (lf 927837191354318982) (lf 2031683) (lf 927837191354318982) (lf 927837191354318982)) (lf 35738356211743) (lf 9445746397716005191888) (lf 3277119)) (node (lf 10805813403) (lf 44535120453641) (lf 7449960491) (lf 3457383)) (node (lf 1368103) (lf 5436416017) (lf 140754200363224) (lf 2080775)) (node (lf 16040468655) (lf 6376087579) (lf 3482023) (lf 116559775957036))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16644407340) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 14832853147) (lf 3178761)) (node (node (lf 5436088337) (lf 2080963) (lf 5436088337) (lf 5436088337)) (lf 106115691405487) (lf 9445746396616225063072) (lf 3440961)) (node (lf 14832345229) (lf 1477224663142137864) (lf 16846266603) (lf 3211631)) (node (lf 56628540153895) (lf 123709085556881) (lf 8255266875) (lf 100065759117336))) (node (node (node (lf 9592613182895642705925) (lf 138550679928886) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 34638307581975) (lf 12839492374438441861196) (lf 3490067)) (node (node (lf 14161240211) (lf 2031695) (lf 14161240211) (lf 14161240211)) (lf 175926223028284) (lf 1603340847750594628) (lf 3539273)) (node (lf 12819095707) (lf 876635) (lf 68726792429645) (lf 3219847)) (node (lf 1044931881915957384) (lf 14698569875) (lf 14020088513050138345532) (lf 11275567144))) (node (node (node (lf 40134926082057) (lf 12885450816) (lf 40134926082057) (lf 40134926082057)) (lf 16711688361) (lf 8265136760400524181660) (lf 3326245)) (node (node (lf 47832447000599) (lf 16644751446) (lf 47832447000599) (lf 47832447000599)) (lf 1859779) (lf 1612349146650951718) (lf 3539285)) (node (lf 123705863954585) (lf 6241755205) (lf 7449960495) (lf 11543830572)) (node (lf 1053944579064430763) (lf 1540282755446259734) (lf 1153061709118554302) (lf 16912711804))) (node (node (node (lf 385055) (lf 1597519) (lf 385055) (lf 385055)) (lf 35738222026797) (lf 140202699579551) (lf 3359031)) (node (node (lf 50031738707987) (lf 2081016) (lf 50031738707987) (lf 50031738707987)) (lf 8412670172895966150788) (lf 128108608430249) (lf 3490145)) (node (lf 15235113123) (lf 909391) (lf 811091) (lf 14228185172)) (node (lf 129754184654988) (lf 136904298930377) (lf 3162371) (lf 16644374568)))) (node (node (node (node (lf 1204359) (lf 105565330604086) (lf 1204359) (lf 1204359)) (lf 97318390276241) (lf 14698569883) (lf 3195149)) (node (node (lf 14026940553) (lf 125357748158536) (lf 14026940553) (lf 14026940553)) (lf 140200686117023) (lf 6778806307) (lf 3547567)) (node (lf 4228128799) (lf 119310502125705) (lf 15772442795) (lf 3375473)) (node (lf 127005338427555) (lf 1008921229322190992) (lf 16980599003) (lf 13087473688))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (lf 1396146124410372118) (lf 139103053766869) (lf 3408153)) (node (node (lf 1286297) (lf 2080847) (lf 1286297) (lf 1286297)) (lf 175926223011872) (lf 130307766132963) (lf 3260747)) (node (lf 14966841503) (lf 1794253) (lf 139104127639781) (lf 3441021)) (node (lf 58827831877675) (lf 1531274456545771588) (lf 141304224653533) (lf 12886179904))) (node (node (node (lf 1155085) (lf 13893107776) (lf 1155085) (lf 1155085)) (lf 34638710399027) (lf 53332690034775) (lf 3375401)) (node (node (lf 7895918115861830975622) (lf 126458870415456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 55530236715013) (lf 128108608413863) (lf 3490135)) (node (lf 123705863905425) (lf 14027432133) (lf 140203773485231) (lf 12483354682)) (node (lf 59926403964965) (lf 999917878962176150) (lf 141304359002361) (lf 102265856147496))) (node (node (node (lf 1187975) (lf 14362001475) (lf 1187975) (lf 1187975)) (lf 1423172670715281452) (lf 53332690051153) (lf 3506487)) (node (lf 102814874558611) (lf 98531217785703672605851654) (lf 1117020816129425576) (lf 3391845)) (node (lf 55528357404707) (lf 1958095) (lf 2056419) (lf 15033491552)) (node (lf 7449468971) (lf 8265118743802991411352) (lf 3252619) (lf 102266124582956)))) (node (node (node (node (lf 1597603) (lf 12214460470) (lf 1597603) (lf 1597603)) (lf 864788446778294416) (lf 53332555817045) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 17047289928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551866543) (lf 15504023779) (lf 3211591)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 7315742765) (lf 3482023)) (node (lf 8486322024707362447494) (lf 5704933395) (lf 17114816699) (lf 116558433779736))) (node (node (node (lf 581639) (lf 116560715481146) (lf 581639) (lf 581639)) (lf 1499305) (lf 123709890928797) (lf 3522841)) (node (node (lf 1745029) (lf 125358553464916) (lf 1745029) (lf 1745029)) (lf 1597507) (lf 127558718603460) (lf 3211601)) (node (lf 53330676293663) (lf 1794243) (lf 139104127590573) (lf 3383707)) (node (lf 96218878664867) (lf 186923151433796) (lf 139105000063196) (lf 1278031))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 94902964506261946789871642) (lf 12913153249393488019486) (lf 3506473)) (node (node (lf 1261025489527685128) (lf 126459138850916) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 97926681079912863791333380) (lf 1044962122311188646) (lf 3162463)) (node (lf 8265006124671624741008) (lf 15906480325) (lf 24696963180) (lf 1105987)) (node (lf 11068532865973856010252) (lf 123709622509781) (lf 141304358969537) (lf 109962437656616))) (node (node (node (lf 1433759) (lf 15301640259) (lf 1433759) (lf 1433759)) (lf 35738356244527) (lf 1585320401323032608) (lf 3244349)) (node (lf 837756402579759250) (lf 8486430125394151096454) (lf 1925227) (lf 3539301)) (node (lf 55528357404677) (lf 6510223437) (lf 17249018089) (lf 2031751)) (node (lf 11879702699) (lf 6376104027) (lf 3350935) (lf 109962706092076)))) (node (node (node (node (lf 2483101701) (lf 123157516910646) (lf 2483101701) (lf 2483101701)) (lf 3959840803) (lf 68725987057749) (lf 3326223)) (node (node (lf 1269907) (lf 15033172047) (lf 1269907) (lf 1269907)) (lf 9371810785588483047582) (lf 15504007331) (lf 3408201)) (node (lf 10805829783) (lf 647245) (lf 8389501029) (lf 3539315)) (node (lf 162730472685576) (lf 14698586323) (lf 68727731888189) (lf 126454038577176))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (lf 2040001) (lf 139103053717709) (lf 3244321)) (node (node (lf 30238247673875) (lf 17047388244) (lf 30238247673875) (lf 30238247673875)) (lf 811075) (lf 61029808136231) (lf 3391829)) (node (lf 53330676293649) (lf 1679437) (lf 1067481769849749676) (lf 1278087)) (node (lf 129205167038635) (lf 1761367) (lf 141304358887647) (lf 15033663584))) (node (node (node (lf 112711552966797) (lf 17047224384) (lf 112711552966797) (lf 112711552966797)) (lf 104466155389082) (lf 140202833862871) (lf 3391789)) (node (node (lf 153933775577096) (lf 16644882534) (lf 153933775577096) (lf 153933775577096)) (lf 125907571875973) (lf 128108608659657) (lf 3342687)) (node (lf 3422855203) (lf 15906480269) (lf 24696946768) (lf 1695751)) (node (lf 130304007577741) (lf 136903762043081) (lf 141304224555201) (lf 117659019165736))) (node (node (node (lf 1187857) (lf 2031811) (lf 1187857) (lf 1187857)) (lf 34638576148527) (lf 8302034753247350751392) (lf 3326271)) (node (lf 10537361549) (lf 44535120437257) (lf 7181459499) (lf 3359083)) (node (lf 30239321546787) (lf 6510223377) (lf 2056315) (lf 2080903)) (node (lf 11745452199) (lf 104576584825608357357961242) (lf 3490053) (lf 117659287601196))))) (node (node (node (node (node (lf 1106053) (lf 138550008840236) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 14967070931) (lf 3227913)) (node (node (lf 11879456909) (lf 13422420040) (lf 11879456909) (lf 11879456909)) (lf 106115691405471) (lf 1859683) (lf 3473729)) (node (lf 990879889489084556) (lf 119310502125765) (lf 15906726059) (lf 3244399)) (node (lf 56628540203047) (lf 123709085524113) (lf 8255135803) (lf 102264782405656))) (node (node (node (lf 1122437) (lf 17047142454) (lf 1122437) (lf 1122437)) (lf 11437260579116744491030) (lf 123709890978005) (lf 3211543)) (node (node (lf 1286291) (lf 2031823) (lf 1286291) (lf 1286291)) (lf 1441187619047702560) (lf 1603340847750594596) (lf 3162443)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 68726792429613) (lf 3375485)) (node (lf 1400875) (lf 8043744303020015894674) (lf 1711436585126035516) (lf 11544002604))) (node (node (node (lf 79791760533807327459983364) (lf 13087801408) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16711491737) (lf 9298167940976811278492) (lf 3162407)) (node (node (lf 47832447049751) (lf 138552827412566) (lf 47832447049751) (lf 47832447049751)) (lf 1613893) (lf 131407277777123) (lf 3359063)) (node (lf 106113677893777) (lf 7315497029) (lf 7449927727) (lf 12214255623)) (node (lf 1053944578930204834) (lf 122610110881991) (lf 1153061709118423230) (lf 2080924))) (node (node (node (lf 647199) (lf 1695939) (lf 647199) (lf 647199)) (lf 68723839311931) (lf 8265145767599913156766) (lf 3408183)) (node (node (lf 1270064574955216914) (lf 17047715964) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 1630279) (lf 136904835899593) (lf 3514795)) (node (lf 124256223805603) (lf 1712335) (lf 811059) (lf 14362001415)) (node (lf 1433647) (lf 123709622395033) (lf 3187075) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 12214362166) (lf 1335431) (lf 1335431)) (lf 106114751766673) (lf 16846119067) (lf 3244301)) (node (node (lf 11879587985) (lf 126457259802696) (lf 11879587985) (lf 11879587985)) (lf 105015911309487) (lf 7181492323) (lf 3178821)) (node (lf 6375612447) (lf 128107668971721) (lf 9224444023324234498218) (lf 3408241)) (node (lf 127005875298467) (lf 1728595) (lf 16980598971) (lf 109961363914776))) (node (node (node (lf 73735) (lf 109963645616186) (lf 73735) (lf 73735)) (lf 1396149973036613654) (lf 121510733455517) (lf 3424537)) (node (node (lf 1745049) (lf 2080975) (lf 1745049) (lf 1745049)) (lf 17248559281) (lf 130307766132933) (lf 3293515)) (node (lf 8191210140627843104918) (lf 1925325) (lf 130307900350637) (lf 3473789)) (node (lf 58827831861283) (lf 186923151433810) (lf 1153060609606910172) (lf 1278019))) (node (node (node (lf 1207006482650996740) (lf 116561118134336) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 34638710399019) (lf 53332690034719) (lf 3408169)) (node (node (lf 7896026202252887867526) (lf 16644833376) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 55531042086981) (lf 131407143526599) (lf 3539287)) (node (lf 123708011454609) (lf 15906513101) (lf 140203773452463) (lf 12885426183)) (node (lf 11068532865973856059428) (lf 972895731106496662) (lf 141304359002337) (lf 105564391079976))) (node (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (lf 1423205656064114732) (lf 53332555735073) (lf 3522871)) (node (lf 120407060603027) (lf 98531217821735768159698950) (lf 1049465172316979368) (lf 3424613)) (node (lf 24741763391493) (lf 1712209) (lf 2056403) (lf 15301927012)) (node (lf 4228243495) (lf 9150593986187843240088) (lf 3285391) (lf 105564659515436)))) (node (node (node (node (lf 873787397950718084) (lf 13893025846) (lf 873787397950718084) (lf 873787397950718084)) (lf 3959873587) (lf 68725987057755) (lf 3244303)) (node (node (lf 1812127763) (lf 14227767375) (lf 1812127763) (lf 1812127763)) (lf 140200551866527) (lf 15772459235) (lf 3227975)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 68726792478821) (lf 3539313)) (node (lf 1384489) (lf 6107619411) (lf 16846250171) (lf 117657945423896))) (node (node (node (lf 1122439) (lf 117660227125306) (lf 1122439) (lf 1122439)) (lf 2039991) (lf 139103322218701) (lf 3195163)) (node (node (lf 954848893111255172) (lf 126458065109076) (lf 954848893111255172) (lf 954848893111255172)) (lf 565315) (lf 129757741859012) (lf 3244369)) (node (lf 35736342700049) (lf 1925315) (lf 130307497500845) (lf 10200743943)) (node (lf 102816082665643) (lf 119311307530437) (lf 140754468831452) (lf 1695900))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 94905178124558541550665770) (lf 12913148743045081579550) (lf 3522857)) (node (node (lf 153933775577110) (lf 16644866148) (lf 153933775577110) (lf 153933775577110)) (lf 117111747322053) (lf 1071984270166769830) (lf 3211615)) (node (lf 8265006124671490523280) (lf 13758931085) (lf 202317522370640) (lf 1597575)) (node (lf 97318390292621) (lf 136903762043093) (lf 141304358772929) (lf 11274936360))) (node (node (node (lf 1695903) (lf 15302418532) (lf 1695903) (lf 1695903)) (lf 35738356244511) (lf 141302345490593) (lf 3326269)) (node (lf 981871590655615122) (lf 8486466157489704943750) (lf 7449976939) (lf 3359079)) (node (lf 10773096719422698307588) (lf 6510223433) (lf 17249018073) (lf 16912449543)) (node (lf 11879702695) (lf 6241869851) (lf 3416479) (lf 11543371820)))) (node (node (node (node (lf 2483134469) (lf 125356540198966) (lf 2483134469) (lf 2483134469)) (lf 3959840787) (lf 68725987057741) (lf 3358995)) (node (node (lf 1728659) (lf 15034081376) (lf 1728659) (lf 1728659)) (lf 1581121) (lf 15772442787) (lf 3424585)) (node (lf 12819112095) (lf 745549) (lf 7315693613) (lf 3252619)) (node (lf 162730472669192) (lf 14295916691) (lf 1711436586065690716) (lf 16644243480))) (node (node (node (lf 1122313) (lf 16644522042) (lf 1122313) (lf 1122313)) (lf 1384601) (lf 121510330736797) (lf 3326241)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 1614019) (lf 1612349146651181126) (lf 3424597)) (node (lf 10625756950164884619280) (lf 5436448837) (lf 1135037413930401964) (lf 11274616839)) (node (lf 102816082649251) (lf 1540282755446358086) (lf 141304358887615) (lf 15302099044))) (node (node (node (lf 253969) (lf 13422362691) (lf 253969) (lf 253969)) (lf 137451705688234) (lf 123710025162911) (lf 3440941)) (node (node (lf 10805780631) (lf 138553901154406) (lf 10805780631) (lf 10805780631)) (lf 125908377247941) (lf 128108608659625) (lf 3375457)) (node (lf 87650737709102135901454371) (lf 663631) (lf 1007715) (lf 1105999)) (node (lf 96768634470540) (lf 136903762043033) (lf 141303956119745) (lf 123156577386536))) (node (node (node (lf 1140957193) (lf 16912449603) (lf 1140957193) (lf 1140957193)) (lf 34638576148511) (lf 9445746397716005191840) (lf 3350935)) (node (lf 14832345243) (lf 1477224663142154308) (lf 109412288176133265261609002) (lf 3441003)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 8389615723) (lf 10470227992)) (node (lf 12819226795) (lf 14967087323) (lf 3514795) (lf 123156845821996))))) (node (node (node (node (node (lf 1335429) (lf 17047060524) (lf 1335429) (lf 1335429)) (lf 97318524526761) (lf 16846151899) (lf 3326217)) (node (node (lf 14026940557) (lf 116561655005256) (lf 14026940557) (lf 14026940557)) (lf 140200686117051) (lf 6913040483) (lf 3506497)) (node (lf 1302559) (lf 128107132035271) (lf 16040943843) (lf 3285391)) (node (lf 88859811120685952352403462) (lf 1008921229322191048) (lf 17114833147) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 105565599039546) (lf 13221601413) (lf 13221601413)) (lf 1396149973036711974) (lf 139103322218715) (lf 3277079)) (node (node (lf 14295474323) (lf 16912449615) (lf 14295474323) (lf 14295474323)) (lf 1441187619047702560) (lf 1603336999258325028) (lf 3195211)) (node (lf 12819095703) (lf 1695949) (lf 59930162339885) (lf 3391869)) (node (lf 32438747504683) (lf 1744981) (lf 141304224768237) (lf 12215091254))) (node (node (node (lf 6198790635083801870468) (lf 109964048269376) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1116998272919339160) (lf 9298154428528259072156) (lf 3211559)) (node (node (lf 84023517546408279781031942) (lf 17047404630) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 55531042054213) (lf 131407277777095) (lf 3408215)) (node (lf 123705863938193) (lf 5167947789) (lf 13503516619794991923246) (lf 12214919222)) (node (lf 1053944579064422562) (lf 122609976631447) (lf 1153061708313116862) (lf 94569274638376))) (node (node (node (lf 647215) (lf 14227767363) (lf 647215) (lf 647215)) (lf 68723570860077) (lf 9371954918371161129118) (lf 3424567)) (node (lf 1270064576834289691) (lf 56630687899719) (lf 128108474212521) (lf 3539297)) (node (lf 24741763391523) (lf 1695943) (lf 679987) (lf 14362402902)) (node (lf 3154468903) (lf 136904298930329) (lf 3195139) (lf 17047027752)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 864788446912544936) (lf 9224371956933029675162) (lf 3326221)) (node (node (lf 14027071633) (lf 16644636744) (lf 14027071633) (lf 14027071633)) (lf 105015911309471) (lf 6913024035) (lf 3195205)) (node (lf 2080595991) (lf 8560262142083443769540) (lf 1941613) (lf 3441009)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 17114816747) (lf 10201194520))) (node (node (node (lf 188423) (lf 12482895930) (lf 188423) (lf 188423)) (lf 104465886920854) (lf 139103053766813) (lf 3473689)) (node (node (lf 1286277) (lf 117661971955796) (lf 1286277) (lf 1286277)) (lf 17248559265) (lf 1062977070778040516) (lf 3342667)) (node (lf 1318945) (lf 1794255) (lf 139104127639725) (lf 3506557)) (node (lf 10994736874783114616866) (lf 186922681647172) (lf 140754468946156) (lf 1597596))) (node (node (node (lf 1207006484530069517) (lf 117660629778496) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 34638710399003) (lf 53332690001951) (lf 3424553)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 55531042021381) (lf 1071984270166999238) (lf 3490139)) (node (lf 7084274890716363292816) (lf 14027432077) (lf 1076488969238724782) (lf 12886007872)) (node (lf 11068532857727317475340) (lf 999917878962077846) (lf 141304359002305) (lf 11274838056))) (node (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 1564735) (lf 1585320401457348640) (lf 3359035)) (node (lf 120409073885339) (lf 127008023060679) (lf 1117020816129196200) (lf 3457381)) (node (lf 55528357437477) (lf 53331750395977) (lf 1859795) (lf 15436144742)) (node (lf 7449468967) (lf 9150562459341049888920) (lf 3293443) (lf 11543273516)))) (node (node (node (node (lf 1089541) (lf 116560447045686) (lf 1089541) (lf 1089541)) (lf 3691405347) (lf 68725718605909) (lf 3260687)) (node (node (lf 10109185075051814371347) (lf 14228774996) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200551833775) (lf 15369789603) (lf 3342663)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 59930565189677) (lf 3359091)) (node (lf 22542605918217) (lf 6107586579) (lf 16846119099) (lf 123155503644696))) (node (node (node (lf 1237127) (lf 123157785346106) (lf 1237127) (lf 1237127)) (lf 16711606441) (lf 123709890863261) (lf 3326235)) (node (node (lf 1237015) (lf 16644735060) (lf 1237015) (lf 1237015)) (lf 581699) (lf 129757943210180) (lf 3342673)) (node (lf 53328528744465) (lf 1925339) (lf 139104127393965) (lf 10201653272)) (node (lf 102815948431523) (lf 14832836821) (lf 141304358985967) (lf 14228357204))) (node (node (node (lf 95118293049477) (lf 16644571200) (lf 95118293049477) (lf 95118293049477)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3309867)) (node (node (lf 153933305790472) (lf 138553766936676) (lf 153933305790472) (lf 153933305790472)) (lf 125907840344261) (lf 1071983720075411622) (lf 3277151)) (node (lf 1335331) (lf 15906611405) (lf 202317522370640) (lf 13422362631)) (node (lf 130304007577771) (lf 123709622509769) (lf 141304224751841) (lf 13892911144))) (node (node (node (lf 1695919) (lf 15436636262) (lf 1695919) (lf 1695919)) (lf 35738356211759) (lf 123709890961617) (lf 3211583)) (node (lf 981886983952621714) (lf 1646665) (lf 7315742763) (lf 3408231)) (node (lf 10773348923200854310916) (lf 53331750363153) (lf 16712016089) (lf 16912539772)) (node (lf 12819243183) (lf 6376087635) (lf 3449251) (lf 13892943916)))) (node (node (node (node (lf 4630618117) (lf 126456051843126) (lf 4630618117) (lf 4630618117)) (lf 1499191) (lf 68725718556749) (lf 3391763)) (node (node (lf 10403111059) (lf 15302516836) (lf 10403111059) (lf 10403111059)) (lf 35738356260897) (lf 8634112179769926238370) (lf 3457353)) (node (lf 14966595743) (lf 745551) (lf 8389501005) (lf 3449251)) (node (lf 11879653543) (lf 14698602707) (lf 1711436586065690684) (lf 138548666662936))) (node (node (node (lf 22541666164741) (lf 138550948364346) (lf 22541666164741) (lf 22541666164741)) (lf 2039977) (lf 139103053717661) (lf 3359011)) (node (node (lf 30238650343447) (lf 125358687682646) (lf 30238650343447) (lf 30238650343447)) (lf 1630403) (lf 1612349146651181094) (lf 3473749)) (node (lf 10625756967207516225552) (lf 6241787981) (lf 1957999) (lf 11275395112)) (node (lf 129205167022243) (lf 1540282755446358038) (lf 141304358756543) (lf 15436316774))) (node (node (node (lf 385041) (lf 13423370312) (lf 385041) (lf 385041)) (lf 137451705688218) (lf 140202833862815) (lf 3457325)) (node (node (lf 1269787) (lf 17047535718) (lf 1269787) (lf 1269787)) (lf 125908377182341) (lf 136904835915977) (lf 3408225)) (node (lf 11476983971) (lf 647239) (lf 1007699) (lf 1695879)) (node (lf 129754184655018) (lf 136904298930389) (lf 1157564758855778496) (lf 125355600674856))) (node (node (node (lf 5435957261) (lf 16913031292) (lf 5435957261) (lf 5435957261)) (lf 11732417495893935505438) (lf 9445746397716005126304) (lf 3375425)) (node (lf 10805813389) (lf 1477220814650114056) (lf 16040960235) (lf 3539307)) (node (lf 30239724216359) (lf 123709085556937) (lf 8389615707) (lf 92369177608216)) (node (lf 16040452267) (lf 14832853203) (lf 3547567) (lf 125355869110316))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcec2c688410ef622043bc88ab0b1227f442d8a030fce238c11a8241104a1e8413887c511d60294057801502ae038c2da85310a6e2364403826302de007c15143dd824a03da071c5870f8a163442089fd10b6238c11a882504e2085412087a114061f9c1ee88930b4e271407186630cfe231c300c601018623da2fbc6830cce26ca2fac4df0af1179602d81e081c7161c4fe89ff10b5007e28e867f0d021a0c30085f50bee187432d86eb0c9e07340e984a5095206740cc81a7035601f400f85630aca121c02686090bca178c32286a50006061c19280bb01c6025a2fcc5f90ca11ac603486b10e421842501c587140308fc47149ff938a0aa24fec58713b308ec47143dd93b2161c44188ad12e20f7446c853111c615ac2b984b093f723f40ce49f98e3e193a4fbc355096927d6021819c93b3161c44188ad12e20f7446c853113b127ce495847293d308541388183136624f40cd49c98bae2342483c2a911fb241c32743dd8b0e238c1ee823f0fcd0f761ee858711c60b1c44188ad12e21634420816f100e14dc11a8241047620943d0885b04e2010c47e85d711a21aee1ba813906060aa4483869c87bb0b1c35d85f50e1a1a6c326858711c627a411f87e7139215e4120823b07ba1e8447e885a9393161c47189e9058e169c2eb88d106ea06642ac89c905fa12ec46f49f186ea11ca4f4c9e913e11aa6354832493e3161c47146bb8d761bac4ee49e98ae627a24f7c7a101561f124f6c6510e2618ba4f4c5870476216c1638883115a25c4120823f0f421f9c02189e911fb010c456888311fa16d44688411027227544f5c0db1233246435d49e98a1e14dc403816f033a12a44f3c94d0c99279624384a293b316242da88eb0f890f76163850f09521bac37785f50bf21a6c35f83af13b20e3c46888c706ea0f7418187a1047e010c3f349e3858e12a24f0c13901a926fe04f89be93bf121c28e84a493bb129c4edc563075d27661f183d91126231c4ebc2c71291275616383b293a70b141d949d187c6273e2728578939b010c06d49cb81be04bc08249c98b0e22b42c4856b13920bf417284d3099e080c2a849c98ad60b1416384af11b127164418589115a23ac05585b50f42271442d85d911c5271e0b6819c938b220c2c488ad11d616d409c88d10bae238a4e1c26305451aae36885ed864a17b435546639106162445688eb0b6a1634420856d11c608d411d8575104a216c10a8271055219fc34186010bee198c31689b301aa237c05b89609383016c0f149bf824203da318c6e50c6126f616d84b29377241c31649b98aba129226ec49309ba12c24dbc375060123f62da85af0b1223f24dac49305de136c269415589be05524d9c183044d26c629089af8b0209c42cf89ad921e0a8a4d5c02f006208aa4d4c4a5134f15742cf49a5830606624d1c139125e167a4d0c37306f60c9402686a50e421822362c7330d8905de04d840301e9056e0ad81768107020c0cc819d03da01a430885e50c721ac409e804306f9267e03482810cf3185c3838678933b124c16c84db096507e604681f900f1266e2f286a50649266624384a4932f0dec2ad499584be10242e4415585de25842b784d282a3054403681549327049420484669323121c25f498f8e561af638f86bc931b15842d0428d851a01e4147c0e9051e097a146c1b50519262e1c884170761262617783d0930f02c43be4985892e12c2353c6a706490a36146825c9307172c2d8498184c620fa4bfc8cf04d21ff24bec293052a01e24bdc5cd12f3116c2e24977836e0982142c58d0b262392141c283050925d6103807892e71e8c055877e928b251435e49718b12162c19c496f883611ca4b6c5cb0af125ae0db81de92d3116c1e74967892612ba4b2c4930965258e1a983510b59258617783cc92bf157c2d0495383a6254c2cf495d8e261cb24adc2bd057e0c52142c28500f1256637787130d7d255e386855a823b07dc08e807892ab156c35d87290e19254e396865f8e26197a4a8c55b0952253e386894d8e521baa4a5c317062a0d2c1714949871e0eba31ac7230c69251e394865a928b1c7c32e491392261baa4a1c2d7096921a643480148ddb1c7c376482b90561d2c00a4941916222ec2e888b6927f13642bc493d9212192a49dc12501e924e62a289378a8224d603483250c261c8c3534933887e16c2498c5870b5d24be48782aa925b11bc495c6870dc71b94371472788de1c9c39486de92532434386466d8bfe19b2493c58d0ae12496090809f0191199e38f866692470e6c2b849218a1e16ba48fc183097d247609c82a892370e641e449198e5218aa38bc7170ad1245e06180d48d8312fc2b2822a8c371a5c2f9c0690be6186a2fec5fd0d81245601e8092922304e448849138e521a02488c2a50b42243e340890d8e521c9a37ac7330de9242e33f89098e66198a483c71f0d0517ae00180690bce1c8c30945e9800617ac2f449058e261bba481c39f07a11a262ff868892031a0447fc7290d7523f62138435067123ee036806f053123e600183250bd21c743544447866e111a2f8c0030be617c247bc663045123d60a3814100f123ce416883910660b1c1d54335866a0052478c183097e23be2b2822691db030c1e048eb885e110419c48e9830a151425f40c5818a113c13c83bf0ace08a2473c2710545) (ReplayFast.packedGroup 6 0x162c29b801300221c724efc2ef062126de2d885b50b12162c29b882b8026004441549b18026004437e49af85de036c06a803d016e0c544b082c5071a0eba4d0c5791106237426f8890910719142d84871808626da391c0130e45203e3d187a7101e1df4441887090ef05fc43b476b84f61daa441c7c110ff217c43f83e307b61ea43dd87b90272279243fc85f0f52085413882a30cfe242433187b907b21eec3b7c1390edd203e407887090f7004c008871a8dbb1ae436e83b308e60b141b6831890ef05ec4ca487582de2692438c7c110db08ec3d548698c5a280a30dc9f90e1d0d7e1af861b05d9203e40787a690cb05bc4ef480f90be203a431c4df0f7d217e3d282630f51203e40787a90f821e8c3e1821504e20a8c33f890913661efc26f8579108b172c3e2480f8f4a1ea43e0877d0f461ec410a826304e2010c151867f0d0624244fc89b30f7e06740b787bd0fe3136424987d1896612c43d7c353008d1dbe3b78271105a010c155878b9376036a3b7c2a50cfe1a0c484862d01aa036c01f804300822174442882d0ed608544ca817b044d1db60b7819c8ed708540bf82268ec7152426747598a2224d23aac4830b7e11ea3a8c1b71476004a3a1c597081d1cfe14887338b260972106c209041a1cca39dc4890e2d1cde28d87de8e670a0c03c80e904b51ca6201859704c11c8e00887108e4306d40db86d300f1020e0858082802b1dac00a471f8eee1c7a38ec7370e391c6e3b9871a8e331d1c38c47138e9e1c4a388c76310d11c063b387108dff1dbc38046fd8e761bfa37dc76d0df91be63bd86fa8dcb1cfc37c46d98e861b92367c7590db10ce63af83388cfb1d74367402b805619f215fc03b057d0ace3a982b285eb0d9c17a42f186ce0bc2179c36705e51b4e3af86d285db0d7c17642eb86be0baa174c35f05d10bb615b82ec85d70adc17542e9856e0ba219cc7550671004e00983388013002419c401180220ce200ac87100291c7e43f80148e3b1e2c00a471b90f6005238cc80f00291c4e42280148e2321b400a470190ee005237fc7af00291bf643a80148df7220c00a46f98fa20052372c7f100291b6642f80148da7219400a46cf90c6005233ec75100290cce1998014857f0afc00a42b385660052160c2c100290ca61948014857b0af400a42c38586005233dc67d0cf519d633e86748c8719f4321463d8cfa18f231bc67d0c6d183e33e860e8c0f19f430343258db20c92034c6d900d1000e36c80028c931c7432446958e3a1a52353c7230d4d179e39185e68d1f1c8c347460b8e46182a2fdc7210bf51b2e39087008d171c8436946558d161952330c68b0cc1186638f86188d3b1c7c34e46218e521882308c7290c2119c6394867087f71b941fd46158dca1852011c6e500451ab637286ca8d431b94350469f8e261c4231fc7130df1188e389869e8c3f1ccc30f415d8e66057204bc733012d15a638d85688c431c642b444fd8dfa13f230fc6fb09f9187637f84fc87f71b3c1fd43258d5a0c920aec63f02b9025e30e80968c33188404b46158c46025a308c61f012d01a630c80688bf7184403445ef8c2a01a2011c5fb0045000e2f7800281070d740414995805e26ba4adc35d1341252e2cb89948a8f09a44d8445592b6252a0aac3db02a9061e018818685a70ad4169445386c6151a228c36108a90e2e1b0845085a30ad41684045805a0112176c03305d90bae01982ea85d300cc174437d86ba0df21c4c36108a5031e01780c685c30a4451841f986d607e2023c2bd05c100d601a804686cb0d941c4438786ca0e2a0c9c365070d032e01b80ca819300dc06440398072064a0c8c0390321153e1b5854e831f00e40c7446786d2119a1d2c2c1074915461b58550893f0b0c24f446586d2119217ac2bf05e90bc615f82f085e70afc17940cd806e0332024c035009128660ff8a1882ef03f40bb499386d2264a492c0371249292e22d847c94930bbc2674a47871e030c1df46178c2e01a22f3c5e70005291616382fe948706e40ef4a4188921722337c7330cdd0476046811c947f125c0b247178e661c5a51ec1b704b928ee2ca825c947306e40b24a3788020ff42e24a35806e00e41174a3388b61722375c6eb0b4128be51780689463164c2e44a2f8c221c8431c4a2d82f2089a383c2ef079d19e613f867900d1185e383861694571004201825e85c70af41714a29871e0eb2513c45b079215b42e04a25870a1202223c32d088d288e2d0855f075528861c783c0943f0dd42ad4a1d8926133a50dc0b708920f2a50cc5090381285e0db81dc942b06dc0b24395872a112c1de45e38e42178c00146918e3a1a42509c0bb01ad181638e86049423126c2b84a0f87b20f2a506c4c10dea192a357c6af0649282e06c8a0993760aaa4d2c487134a279c2524a078a1e16ca185c3cb06160f42502c9fd131e1682501c6e108e527fe1c782c7075e256425149fd88360eb24f2c271042a0a84352c90b0cc50c5e18b84d5007a1a924e2c55f075926be05f80bb0bd525c613289ae92bb0b1c4f248f78a1e12d2475c6c50c951bbe2d186eb931e0eb2352c1790335199e2cf89290ab5198e06182288cb7083410480788ca3128c327c95d0ddd18ce28d859e8c5b1c7c31645ff8bfe18ca309c61300d119162c3801f1176038e05887c4803f161c44188ad12e2)) (q (ReplayFast.packedGroup 6 0x13204ec09d0f81071e2528199090a05e4268409d8096071c275829d06aa012c41e81c701390d5645285890b16169c43d805b020a029407b8a6d00e701cc0368210813b235446d8487116e1e743b988a511461dc443c85b30a1e14bc29b887b136e02bc1f8815705c60d540b884ad111e238c2e688cd027211542b8816109760aa434086830d0a2534316869f094627845378553059a15142a0809c8977121c137827504e608bc05b89e10c5618bc4a6869f0946154c4cb82cd126d11561cf840b05ea0fb4082845500a600d2256c48700860b1c25186f30de2253432a86a10e1a066c17f84bb0aa50d5646d84870ee61294379894d0d12195438689f5033a156c2a9888f007a0db429f831311c60bd42e68461119a172409c826f0551071e45281c70b12162c43d805b020a26dc05289bf01ee0634091822e838f22942d9852f0a6e21ec4db849b031a05942b881d908160412025c79d053a20f40e3880303e6012c45b80b506aa007c2d943558d0a1a7c341862d0f3a1dcc452850f0b4e14c425584ad0ab615c443d836d073e10141aa84db05ea238c2e688cd07da04e41888aa5807a036a1aac79d111e0fbc542847b119902d62c4852b0b65012e45b879d06aa05b40b3826303e61a1434f86830c5a1a044a388a511461dc443c804b11b6238c00f85cd0b66233428785310a56265c4f0855b0aa621ec1b985450a820fc404ec6af0be602e42f8404b8ee6229424984b309620d4c014850f0b4e14ac2b8887b013a102c15e80b5020a06340258165034a07421aac01f0b6607cc340894704c6229428785a70a6214ac0e9887b06aa15c424b8aa3936e1f021aac04b081604143e041f384c60aac09c88e30b9a23320e3c8a50a6616cc2b585890b1612d443d802906aa07840f181f3038e0844007806d01ee041405a4aa1846a205a391c0090e452a7e0bc80b7045d297e4258a5e953b211c26f8854936300244d84a9b805e00b406b4a99929a1a6a4eac62b11fe2752540ca8111052a5e0b784a4952b13fc2a74a9382721eea548c815002600240088718951f04e454282a8951b1b143144a8b929a1292544c3750ab21c542ff89cc95030c5c540494f929e154a540c23515012a1e24984d909612a16341862d14b52a0e05b89e09503172c4124a7f899e134c101855094fb121416284a694f70bbc24989b5099e080c2a884ff0961298e34f84ae92a314741ba89508d17104c20c86ae8c73143c257c53f0aa50bf624986230d3e156c2ac850f0a7e12bc26782c505ca0bf218bc31714c629cc470410d81860e3c332866b11fe18c435683ad01ae035452383f30082043409f838b0d1618e253bc18314ed29e634e870e94ef121c2604a7587b6273a539c23b10b120ae004882a94c70c5c5318a71110528c62c585b090f7002443d480f914a203c5184a7190ae173c4714a6f808204dc06d4a6d914a270400989b694d7036c06a80411329298e18b8a6294d306a4247815c812f0e4c05d809694af002452b4a6787260eb2532c5d91105298e11d85d9109a298600f85b094bf004c00880090e2517662ec85cb10b50c5e18b821f053a091a4dbc0af014a1c6a4b2c831136d0c5e18b8965107d297628e89e28f230f3c1e685bb0f2126be26f89a187b615e24b2c8b904e208543cf89a1135e198c4d988c511ba0f6c1ec8891119e259435dc0430d75259616282c711ae13644b249af8f3e19ac31889af119e0f641f188c51122030c501c04301ad26be33586310f3e04e44d780c313c126be31888c507b6280a4d0c9af04e208543cf8a5d0cc626cc46289a111ba010c49f88d7058e1aec467847d08b6239252ec2710f3e19ac48486ad0cfe239448e88cf08fa112422d8a471189280e4e68890935f15d413882150f3e280c33189b3118a237447285d1119e04e415486810d0623fc31689cd135e2242527ca4f05512956311862e940709c43cf89090cfe23942e8876f923a233a18bc76f062e20c452889b7901e26da3c8c56f099d0c5e18b879114aa280a52cc2c90605280e4078a02862f220c2ba831690ff02943674863814a1c4218bc5cb0bae0c5c13889090cfe247446843178b96175c13882150cc626cc45d88c711a2237c00f81390b660aa428786830d0a18b44fc869f0aa627342ad853f11260db417784df062d21161b98934901f16c42da85890b1614dc004476f8ede02bc3d488450efa1e9443f86450b5a09c410a89c30cfe24244d986850d3e15e4407886304e2270c341862d0f7604e44e687b0901f143c241836d0ab51dbe407876f110629462e588408edf1dbc52a88828edf1dbc13882151106175c2e58a510cfe1a0c484862d0cc6296252dc1391399296646388d107b604e44e6889294af004400986d8949f1a0c31689cc8edf1dbc3c0878504c6085413882a30cfe24244d9879b149e29562e587a0949f16c42da893f0af6143c3cc816f149d1dbe44185d70b96210410a827114a219fc3408683121223fc316866313661dbc45d88c711a2237c09c89af89be26ba3b7c27114a21a1434f876f003e234444985b306ea294e287855a94a3270c48e87fc93cf010c4f189e70339293e1318a4f0546037c3408105128e012c0e94a4f84c60a8c12b8a4d8ce21a023b7c7f91162098c3b7480f843e203a518c5b10b6a16242c5853710f5280e2d885b50b12) (q (ReplayFast.packedGroup 6 0x1faa5bbcb770f512dfe25c84ec96f714fc2e04b77906216d42d7842f08822dda5bccb790b6216d42c58b6096f320c4217844116c220ac2c485ae96c723fc3634551885e20aa1f3c5d716f20f9c5bf883287cf0f9c11a880887cf2dec2eb857907c620b41f38785165e20d4061855110720b1c2eb8b2f0af20f8c41683e70f0a20d41c7823f0f96010c59645518bae2dec5978b63107615e410f874b07c60bc41d38b790a56124c26784d30406154411f87ae96c72e0c1f1882d16f2175c2878b7b165e20d45c08b6310712e0e5bd85d70af12e0624389fe96ff0f7c2188b7e96f72dec5c088330bae29825c0c5d708622de42bb8b7f8b6220c42b6858b0b120ee41a9882a96fb0eb448c80d496f3175c5bc4b7b88721ea25bcc8310b5e16d42c58589086a20aa5bbc58910552dd616f84b696e72d642a94b5f96e225942978b5e96e316bc2da858916bd2a361df8a8d01a92dbe474899496bf20c42158b5e96db20cc5b5c0b10f512da64d9890b05512d9e2e585c296cb1a0c1504b6390622d8c2c5858916c220ac21a85b496c716c42d7842716c320c42958531105523f647e819a93f727ec1554b5f887620aa5aec8090b02208a5adc27902660a92153c2a70ab62d6634f868496af1484153890f0b3d2d561c783930982179c5a9c69305d12d360fd8b4c96a32d3c51e871e969f03ac12f4b258cc62c945234b4d82be070211bc3d908b60f241e7856d074225e411b8b4b824e0322513c53f144e23924a7c94f09452d260c186290c5e242437a85f911d2066c0208995045608b459f82790c25286e31886e301aa286c2374b478406153a08dc11b01912d1631f86689603145c5804b43818202f42f54b4182de14744d24b3f842e08642f34b3d8b3a15f42bf86ae925f24bc2d248698f0a21a458bc23b104d2a661ba80430a362c5c163855d09462a641814b39830612fc29f8ab7044d21a64198869167220da59dc9290aa52ce611a85730aee202423e848306da23cc325870b0ab6146c41c84e509b220b441d8b378086060c0cd48f388921b14523883508b62102434c833083604e4479883909ca20b41ba886913992cd631686e091e720cc11a88090836128428d8b370aba157c59a883b09be20b4479895586ea255259ac51b027220bc41489a502e205a44fe86b90d861bd42ff8b34966f2c5c59b882d09be20ea59bc4870a3604e420d882f105208d42ce88090e4a1cc44d286f50bfe05c40b48b3591d229aa585c51b16152cce2928a969663134c2678203031d2cbe1ec8578965b0ebc48c80d696570b1c25185630755025612b80950c6f095412b84f701ca18dc3574b2989b21eba525c5d107b2292a593c5210ccd2c96356866a8f5f124c26984cf0a9a063c0038a870f5e12ca591c38d13f91bfe3df80af0dfd1c663d380af0e312c862e889d0960f106c583859c963f0d743ab86b0963b188c35f4b1b86f604dc4b749398ab6154c1bd837312712c6620d8b10962f146c02182c708360dd458ac59d06061a743954b138d7a1bb44edc9db0945244620d8910962316041328139161f24bc2d0430d88fe0c3423e4b0d84fa09ec2f74b0b8b0209944d14b09874615c2583c72b0d7a0eca582c8ff12912c0e44482ef11791bfe3df80a50dfd2c062448a9695ff042408a846e95fb00fc06b4863815e218a57dc1ef03312be624484a29583085405f8ac08cfb0294057867c95ef23fc2ff8ada95eb1aa424585e895e702fc06a49c5938a1672578c13905552bbe24d818d09a10b4e02182d293bb253447f82cf02e22772576c21513651aae09a82aa88431aac2104aeb821e095a574c0a515cf02bc37c4ae58f760294057801495c7107c28f859c95c30ae415a83aa95bf29ec1694ab589162ad256ec49309b612c256dca9b14e224d256cc7f50e821fbc49a4ad7873e15c256acad30bd2271e01f89c695a7059c0bd819895a3089c43b8228959f04d42f74acd953e0362565c49705852b2624b84b4958f00fc0b8819c958b02bc38f4159833a05640cd4a9f953e066a561c1cd03a205b40264ac184fa08a255fc5530ab607bc358c6b106f92af645480130012004438f4723912e1c8a55dc2c509692ae62c4858b14bd2ade13785c2956b05a42524ab3932a035a558c041026a036a0c3c159030d2abe4e0801288470fcc1d683430845006e0cc801b03352ab605280af0e39150e2f385e90c26150c35446478c8e08544064aab891e13022edc5cf0bb6234219fc35d06c6156219ec33f067a0eca554ca070ab52a9e16082c30ae12a161ae836108e12a061a186a694f7008401f819c8da3088c0cd4343875a0d0c1d744238bda1b442114625812a031c312863501c929c615c82b5075d29b626d8a7a937f04c413a82a4926f14cc2d94717826a0aa2372c131022a03521f9c39107e60eb209fca2f027d191e15c82bb0e2d13ae1d782cf0bcd012e02587d90fca1f8c2758a60862f1f5c18b45a7815e1b92275c5cb0fcd0c5e004801300221b92025c317009612ee47084ad846a208a22ac139150a0aaa025c3171502012a1a0c2ef09ad07ce05b80d4813b0e4420983ac80ff02e406a404b910629c43ce8821107a22dc02588d5013a200c13181f30a3a05bc34086830d0a251c4a689f90d3e074c0e684a5095206642ad834100fe06a40d38487059e0d560c386470c16) (ReplayFast.packedGroup 6 0x20bc33586e3163604e420d866b0dc611cc39386690bf2199448688ff0c2617cc3478373167a146c28886a715be0fdc1d5474b8ace2cfc01f89eb13f91b465b588330da20b94053882d02b2246411a880910821c0c41b891d0e9619fc1ed86c5106a1e2e1c788ec8e97246448e868111fe2dac41983e7107e2c8c5b5883312320f9c41f813908362474340868711fe286c51488348da31b44420472782721c5a368c6d1106a056448c80a7105a0f6c1f3883f0e0620dc09c82a90d021a1c47f86e30e4e20cc20d896f0e2e0db4224830f07920b141c683aa8e4f08d448c80cf07b60e644954717883611ba368c0a7105a056448c88410da2242433f8703123a20da381c3e304411b4611a88091232030c0ac83e7107e1d24414882f0cc608b40bc818302fe20ec26984d5092614fc41c851b0aa61c5434486550e2e0aa4563813107eb2cfc309436f8ace0f02180c39907aa24aa073c51502d223e2053c919046a20241f3883f01ce20cc1808277014e0f7c1ea8837106a1b44061836f0a1e146c5c6883a814f08d4404830110822464021815907ce20fc2bc85d1106e04e41ba86d10866143c28d86e7107211cc05384b08603039c419891900860564420830107aa15e42e8883702721e2c48e4301846a2464404815900860bdc1f3883f0e9620d417880c305f20c040bc81830e2a20ec26984d5092614fc41c851b0aa50c0602185ff01ad039e48c815901ce2a3c41b8841074e246402182f7046a20240ca83e7107e1d2c2e8857907b220d417880c305f205e40c1883b0f5e134c26a8839090a14fc163851b129d0be60cd893d0459039e48c8043046a20241f3883f0e9220bc137827704f2210443b86a30dce1c5407387030c260de458d855b0ab20c0441b85110a7e114c17385d10b8e116c41a40e79232010c420815901ce066c32986311232010c11a880901ae27340618139106a20dc1ec82218ba215e2073c63510521d2411a88091232010c43b86c30d46210413c83a705ee06540c1817b0446088441d80d70c5218bc2fc89f501ce179c0b88a7b10720bfc17287ae81cf0e4c04b83ad07ea039a0acc919046a20241f3883f0e9220a441782f91076137c26c882d1072010c28d815904ee09e43d480b110660b1c393837106f221a443bc5ff0caa066c11180d690d30b1c36186f316562be420b89348e4f156c53c83028da3010c09c83750ab61c54219c5ff0caa1b4406c415985f220ec1f3883f09b220e428d891909be20b40218235101220a4417843303362b1c0ac86810d061a1447f894d0c5a1a7c2ad837910ee2db41f3883f0a36246402180cf074e2cac06c8411025e21a20acc91905f220ec26f882d008608d44048433033605fc26c8839158e05643a48829105e1c5c154887702621ea43098a510bce02c44198393165910ce17c883b07ce20fc26c88390a36246411a88090c9627e4341870f055224742ad812f106e0db42b985770f52120c240843311e620ca17cc2351012060c25c89190e960be441682f30086066c32589f912121c3c42089690aca26cc115826f016e030c41a87270a7e259441b845b07b20f3a4b4c919046a20240c182f9105a010c0cd864b12121bd442089f90d0612e43a582f3097e130429f82e7106a1c9c137822d123a02dc41b857712d11c9e48c80cf046a15cc2bb85c30ada24aa17cc2351012060c48c83e7107e1d24414882f05ee139441c851b090e26940b8816916920be413b82790e4e19a43968a050456158459f859f0c260a7c069c04101a528160c180bb018626542f380410d26066c1748a0c85f3139441c848707ce20fc28d82351012060c48c8a050ac226cc5b486650cd204e44a685f90c7e1a7c41b819b09820be42ad4a0587ce20fc27288390a3608d440481831232210439386850cd21cb4154891d045a167409788370186104452588348e4f139441c848707ce20fc28d82351012060c2fc89050c7e1a7c0cd84a30982156c01e82c505ca0db42bb8310889f02dc116444b889e112c49a4623894613d62ae859c897b14442be859e88d71c9c2d043c3937603621cacb1d06050dde1c7841b14090dbe02182e70e9220a4417813901b218a4315862f0d8a1bd44868623072a0f041e183010abe158c227846b06de0ddc41e84bd126a0f9c27a859d107d029e24b874b08361ea44198b75014e0b0a5c6ca8710710be6172803d06da0be441684e507c620e418882c509452e2e47f89fc971309a41514a51858e02c441943e794a20f9a495c3cd079204a404c80c888e324ac2384b8785ce130a5c2c5fb0c1201325c1c37508e12e061c783bc96f30e641dc4b77893215c2422c37b10892dc606186630ace0efa5b0c90b04592d7e2b38ad087cf0f9c3e5c23f0f95278e22485c092cb0dd42ac43e98a3a154a1f3c23510120f9c41b83e910662d7c5b8850f12ca20e45b0858b085616c24b2c7eb02de2d0441d88eb105a0dd42ad87150caa27d448cc2410f0923ae1f085f487d30fa43d44551923227821f4c9e3105a2ddc5bc883907d223ac41889650a6e1542475cb7713c620b441c83e90a760d5c53043e9846a202427f852f0a021fac0b78b411076137c4d78579099e134441a83e905ca05e41c78785033223ac47649e396ee143c1f3883706ea156c3d4870d16f223fc4a688391656278c208816f12ca)))) (q (q (ReplayFast.packedGroup 6 0xc4c46282e511d92e464d288dd093605940bc81990c961934484894d11de12925c7c7991116232454787de93bf0f6c4ef4b8d836e0a340f04b83801a06dc1468a15841a0772146c97700b60a343a84189831228524bac00d142e082c4ba4b7d82122c725bac8d50a362382188c3190622137c17a419f833e05925b6c1e116cb14b45b2428d836e00344bb805b00a6004c141897d093a28ec2ca8123051a1f2c14d4b6b8a6e14bc0094b658a6a004a5abc1f716ad2d7e0db800d0f9607745abc20d05352d5628d84a89693172c2c38b438b5e0d5c2d84b2b900617444034b298ef217443b44b2390b617444284b1d86c6184c00d85e6962f14cc57ac58b0b6525de077859712ed030606080bd0a851cce143873294c310e45304951858e2542563c0fb03c52ace0498025009129ce0df8a3a9483106c1d949538a4a05bc4a9413780ae078a069c13701a5271647f890d138928ee2ca8260945f165c077825e944f141451d4777885e16c21a0c53f0681107620e85a48d4728bc09e4433912210cc15cc8cf05722392219c04302722a3c544826f0a7e108c41182710866239441e86e70b2629045c14423846a238217cc9f916c90ae653985d1019e1ddc15c8891144e2cbc110845b07b21f9411a804310462b7c17c84d911ae0b1c0ac82e5098e0bfc2e086a30b26195441f842313e90be646e82f303060f3c05b82f8857317441f182b90af1289e1d38235118a208c06182f111220e3c11f87e50086288c46e8b29097f0f9c46b42b9857212b2211c4bf07b20f7c11a8a7310460854120879f04e2108c4f4c23f0fc9108e4628823018622e41788891114e21f40ca80431446198c46e866912122ca417c85f911ae05ec56382c7084512fe11d88590ba208d44118271042a09043cf8891047e1f940218579049227a446e84d911ae05c40b487c30ba215e426c88d7046a208c11f87e5047609043cf88910eee229c454887d0162029445c82c70846242433188c508b602bc38f84bf0ada0f2c1e480c9098e049c2e344bf8936116c4bc85c111f61f2c2638079024e0f3a211c0430c52192c34c819b060605fc1bc8ab28573174417b83e31642137c27488d711ba1f94243818315ea192c35c8199158e05bc0b48805084620fc13882b888470f8c2e887c30b261ddc45480a5015e1c7c5a881b7052a0a4c4be826111ea0e140bb84828573060c24384690eea08544d986690cd618fc35684bf098215041728a27118a1f0c05888b9148e0ae42114af592121bd425f84c10a7e0b9451388c5018608b4137827115ae170a56fc26f04e2171456bc5931079285624d8a14920f241c0cd4abf8d860eba3a1c0ef0e8500c60188abe888f01bc223442394e2108a15cc2b915ad25460b78950905709a45ab42138b26163c2c8882a841f083c0378212957f0cfc55f44478076111a49cc33f1271108e1b0842295af158c5aa454386c6150a1fac02d07e921161ae884488970d8422543f780620fda556c2b916bd2aae0178b428db70ad436d4a8b832a012a534c21b14d1025e10c8096948714b4521435f80660d7a431c0b110c5295e0558aac8ec712643b148318fee295a415c831105521ee452887a9013165440442f580760bd2179c03b05e520f6053883c8df322b400486f887eb010401f83f494f7198c53cc66d0ad1295632a819881b3295406c4a6b8a5e16ba528c9bb01a9288e0c182228df322b400980110df128361c780c316f9281634182a8888f153c1798385090211e40a3844688cf04ac202846686130f4418483ca93ef14ac2d742f180760bc21cac395075506be16389da80c7018c0d749eb8f7a02bc48144fd8a8206ac27e49b18b0e17142e0896f840a153c27f85ae92d30e942b842a782720dd415349658852103a4afc0a901661c724a7c8ff121a288a065c55d1515027e04f80ca927b24a42ce4387869a0e1a48cca190b91240e37d80a50f7923ce2c6825e90ef0d4c1714869877202a415e48398e2602943d548378a361e621bbc58106ed20d61b583690b8120be426812181621eaa065c121019520b622c85910b891ed63da89b090532294295853110f520262c6859715791f2e0fe820102c91ebe2c88ad68e970d6c4fb403786661c0415f803712051d262448af48dbb15842cf46db8bc61a3416843ed85de0fb2053c0a70f951386068822c846f15f428c859e84430f642e882370442138427482f28da3243447f841b12be27f234bc6d507151a3e34f862e87ef05fc0bd85ea825304a406443e7858e2cb2053c0a7162d088e06182e704460f042b3856304562d1426042238d9a1b24336863f04561594260415988b60f241e7856d0742032409385c4814f2db43a4882f046a2024368827904ee1a3c2f9869710520f9c41f891902b2029c41688410e0620dc09c86130e960fdc20d8223018608ac0c182eb14422d8c51442238e9220bc11a88090da209e413b868f0be61a5c41483e7107e24640ac80a7105a210438188370272106c41a82e907b615e436d87af007a00fc4f08a6b0dba02dc11186f50f522aac41d46db8db618ac31688ff0dc21c9c04e84508f5f036c48c47a985de1e42347c919046a0564053882d10121b444208703106e04e41f3883f00822c6c21986e687ef246411a8159014e20b440486d110821c0c41b827904ee0f9c41f87491052) (q (ReplayFast.packedGroup 6 0x253425182c7111a0ae446581098836271205cc26f0d021b1c48e88cb0ba2292c2e088c10892291a022c17104de121c022878310261d1440b880d027a065c0c080b90d6e0424340870d123a156c40d837d149627fc40c40b98be217cc05c813107860aa209ec13d0726089447f894d13fa257440d82b91021089613786810c9a1c34154891d0336154c2ad81311036010c2a282b9163d04f6406874504de17c408486810c9a1c3415485530262151458e4109901a204c4a6890d12ba2cf4408841b0572206a022c4870306011433f86810d061a14484894d121a27e434f89b3045a128c0cd833f0ab6086401782fb0c7501160c184870552011433286f70c9a26cc11688f1098223a410c802f02120adc58e40458552060c243894d09460ad402289090dea26cc11688f111d20864017810906c617aa022c487129a128c15a890d05460aa40c1864b0e16066c19f85530ab600b417d85410a8a0894335866d05c618ec022846d027a166c21083970ad10116016859d167a157c30385f30c2a02e4022463b856a1b6c2f8813d16790b8e15a85610432167409e86da844b060c4d9822d04322df2106c1f5007101be0db828d03c20a340db8977002628ec074897500de08345c187cc841b0a340db800d03ba08340db800d000e25dc009849d02ca1d4414681dd023a1f2c51d80e912ea01bc2ca8b6d01620b8c136885305360224048822516be00e4302884d001e0904508878702ee0e9452589df10a22a6442346058156091a112c73f10b501be14e800d000e25dc009850f051a06dc51d80e912ea1d442ca849d16da02c4171826d00de089421981dd05362d7c0448091023a180e3ec800f02ee1f8c2b883a51496277c3ee87d308360dd44e289568bc71cac37684a4844b06dc0b287cb00721cfc3f3406f92ee004c14681b7147603a44ba8751093a01bc11281650f9608d401c422580de25dc009828d036e28ec07489750ea206dc24e81650f9600e439f88e280df25dc3a8826f075209b4356851b1706062424d80b1000e25dc0db828d16da07740f081650536023443b806f02f2164c55f826101be22dc11280ab0f3a271434086650c9a0aa411680d181a2066a1d8c91d138a1a021d4c00d00de06dc2c9825d12fa0a34356800712ee2db4136849b157e07740488089011a059413080df052a02c443b800f14220e341d281770156277c52583a9076222c45478792876328441c681790a36089416385e312aa0ec21d4c8870f1a222448e890113f908960bc807b0a36055c208841f082e106c11282c70752178e00780ab14220e341d28a4b0eaa1e5a1d4c2c710f21dc4055879d008627b45278b130336042405d870f0c9a154c4ee8542844b106c03d815702f207740448091027a21e4437867310b904f620d841f0a3604f437486f30dda242432a870f0336006c2ad822506f904f620d8417083e146c27083a9120e066c32589f912121c3c116855b0aa600bc084837d0a861adc04b863d027913860b882cf16a90ea601683a90e2a156c1be86b50d66089430285e9167e19ac0228393017618521d4c02d0d1219b415488ef09460ea4112837d0ab61c2c387863b0bc6180c27080448c77086404b8619008a0424302863b0279089601686b50d6618142f48b3f008a02ec1124abf801a06dc2c9825d12fa001c4bb828d16da02c443b826d0d5a10cc0ee808d011202444108809902e06dc2c9825d052a09840078a11074a09040bb89df14961e0c4088a99103501be5c1818909360a340db806f053707740b281f5042101be0038977036e0a345b680b110ee09b4356843317060624037806d053628f43a8825b0af60cec1a680df03ba01ec24d8157011205940bc88091049276e02182c70336193447f894d13b527b6021819b13da035a404c51b10121994334866b121223fc4a6890d0bf21a7c33f859d0336006c2ad8553055211b40168abf110222ec05584170f4204c42a182190726185255fc0d1021204f431d8605008a0bec4ed88ba901322ec113822d0ace02ac3d082470186231c4ef8893058e1d560218abf0caa066a356cb830312126c0588977036e0a345b681dd02ca07d40398211011a022404888d912ee06dc2c9825d04de098400381e110ee062400788d5142209040bb83a51496277c5c7467387c6137c18c4433836e126c0c6816485730f8c3aa426d836e0a340ee8007001a25dc0db828d16da02c45c6887716d62384287820d04da1f944ba80e904b6098408e8809050b0d5c082426d91ae22e40db81c901561e7c142823510b210cc411819505722374243818304d90a16137828514790ae642c849b09be05940fa82110112024433989df06321b3446283e30bfe030c4f088ce84db08d4411885908662d4c0cd8041007a2e440b8819510fa229c124815704da1994334866b129a18fc31886ad09460b1433988dd16de278415c46738936137c0b281f5042202444ef8313118a0b943c5426d808200f40ca885910fa229c3ba8aad044e08b410c8995018603442f481e5118a19cc108826d01220a8433f86890dea2afc5b782c513be23725a9cb9102e20bdc43e87750c96242437a8b9311ba121c0c189b3098208b459f80c316a52e4e326894d0c961b144848b9102e20654453849b09be05940bc81f5042201ec0448091155a23bc25182c513be) (ReplayFast.packedGroup 6 0x1fc2383c183132105c60b887e083df07bc11344678e0e25844c984668fef099447347f189b21fc21cbc6bf0aba0e5a3f8c4931662001c3f847e1859e129a3efc7ff058e1fca3ebc8ff13ad1f4e24a850c8f97102c1d2446788ce097a3afc4871665089611287b68eb702ac3d5475581561eea3a8c0ab0f6d1a8e04086a2806700cc0afc22f02be0972019c22f04ba07ec0c8402f805e00cc51087648e8702ac3e04737816222da04acaeb01291c8605480b3154d1bee01484b28cb702e4009865a8da7163c2c88012852f153414b85c88d6f164423085c88d6b164c5a746b38b2211842e046ad8c0e1f02339c5350a5a21ea32dc3670e39190e13b82a28c8302e41b380130df500563fe852f002916ee2b785bb079118f62c38b66889713cc225463b88ca1722312cb3b0b3d00462d88b430b5e1f1400888068c2b161c2e685c08c1710bc2208a90821f043c3124607885e110443d46058a5612d2301c59105ba12ca2f8c3a10ae10b7e05c836700261c0200ac3670172004c00a42dd85be0b742f5c33906ce004c15e45dd892e15c22cdc5930ae10ae620d82b8888f111c03c4559916210e43db448b91a210e43e244718b6214bc217872288db2c8c2ee85d311a1113e22789c911c9113e2e585d1119d10fe45d85cb117110f60f38934887704e423882a48253161c499409182520f22001c0030121008e00180228043000c010443380062daa216c00316c910860018b6c880f000c55743c38006196a009c00300250476001811c877b000c4be428380060a0a03cc00300f10ec600188f4802310bc29786f88013000c515801100120ce455343a980520ee21cbc90509450ae615c89fc86fb101c2b8436b873e1d0a013c0270e96011a1b4c58914d50d8e29f8b72866316342d9432f916e1f0421f88e0864f23740aa889084db22e43e1843d085a2af2112c43f085610ec3da400380062292109c26d055101c60388472830303ec0f04003847e000c3eb417585ce0ef20adc51f0b4902e605787b480ef0fdc11540758a42167a038c411140d00e62088a28800722941b1884b044a000c3fb8039115209a411a881500e222840c080b9113d01c61b1884b044a000c01c88a90fee09a411a88150a4222b40ba85d10546227433f86810d0a2424486869f136616942ad856108da20aa01cc0390449000e1128003115200e62e588ac800707241b1884b032a21843ad8077046a205410984a10302228401c818300e222b40ba82a30cfe1a0c48489f91366066400d82170432056c001864080e31d7c197807500e20cc419382650f6a20f405280af0da61c8451f421386c6212c11a88150b3201c40ca807704221d7c197807506620c9c44f85390a3625c441e82130f6902e628d832f06620c9c45681750ba20a8c44e8681121a02e42d24367814a1ed21b1c2250ba622b2112c23b046a0892171c2c70a360eac15cc98f0b390a36245815c850b057c0c7426d96b215620c0c4d903010896456807700ea0da41b585c7106a164c14c417586d20c9c1b581748427078c0ef8057014a1c820fbc1830459062622783ce83030d9c1b58a1c82eb09bc13882130b9102e620d80b8827b086405d822a8173225c05887b48123110421780128113175c21c85b080df09a420d892e809f137c5244023800e25dc0db828d16da02c4136806f0042126c0c48b83004607740f0850f10ee0d5c1a6829b00e6022404681050fce126c2c98602804701bc010809101722e341a6800712ee06dc1468b6d016221dc2878189170610cc24d826d03ba059414d817901120904011884d10161e1c4ed884709be277c3398313109e2144172838f13fa2d8c4764023812206dc14681dd0042126c0c48b8300de02e45c6829b011a02241a6800712ee2db40588877086609b401188091049008e146806f0042024405c8b8d06ae06dc0ee849b03122e0c14d808d020a037c120808900f605940bc834d000e25dc5b680b110ee0cec13681c902ae0ea4137827704f228f42c987a111021de445588bb0c26182c0278023132a179c4f680970726224c35c89fd0ce62342011c17100360b3c01f80230ca502e60108b8312ee06dc1468b6d0d5a214a048c02108662e0c0c48604808b044c06a4021836e008439f8031846a238a010c00d036e0a3450a806f001a06dc1468045142e0474010897503c203a41424021801a01141468977036e2db4136806f0062285c08e80b10fb21f7c3f084870f921f3439e87d5142e07dc137833b036e07240ab87370fce084403d809103c20d5c055877f048e008434086f70e1a0aa4474855b027204c42f987dd0d6e292c1be89ff0fb5008624387cf0faa253448689990946257401087d302ea0ae432187dd08362cf2022c031036e0a3451e825b0b2603a44ba87e680630654037833b065a09b4058800d12ee06dc1468b6d02ae07740f080730a1e0d5c1a6820d02ca15ac12e826101f202ac13781f716ae25f406f82470a9e01ec24280310f0e214c4268849108621544058183134a05c402288510836271433286f716de08b2022ca4b0572213c5118846806309bc05c8045094a1bcc37686890caa1c3c1548199027a2474018413d8f3626943c1403193ea04c401840b984de1e64459881d11a602e44648a4b057222fc511888a8173106c1d84045808a1e6c40f88b50172))) (q (ReplayFast.packedGroup 6 0x56c28c40698002072402f8139026a04c4124826f074e09dc03783bb005e01a40bdc7710e721de4594815d8b2628bc5a785c304ba0e9450c813b82c615c2034c237094e030c30b80690bf61b5c32b86090716291c36686c70bfe19b433088ff027614a456d413b846e167c2d28561083e08ac00e817b036101be27c86170bf617bc2f986130dae18241c4806f0af6164c2ca859711021be419d85210b3e1c9439886610caa00740d2825b01be025c56a406f89f21f3c12f825d01be069409d82b7042e059c0bd81cd0cb2197c0ae872d134d000602f81350262092400085210646267c03784a7046e056c5a981e905011466357860f003a251c386855280df1484396869f00dd0c8e3b882350e890c760578aa68503266c304801d128e1c34037401d83a2073400e804c8003017c09c8135026209bc13b8001005e129c11b815b05021b3457b86c6805f0eec13b8139026a04c439286c5148e00bc30b86d707160c741918277026a1c94398872b0d8a17fc35e86e5148d000628c8139026a04c427c89ff0002264228cc59314021f9a000c4f90a421f3c12f825d01be069415b8001094e08dc0ad86a68003000429087310e56198435e81d1170a107c1a383b282771464253813b0e5d0ade15b84a7046e27ac2d242b78e4a1cc404b86610bd2074400e81cc80df07c42a9405f929e0aac33f86810d8a251c48684a7046e2d54290806f0b3e15842bd855f00be0a0402ec24904de09740d28b5303a20734357801d00b90a0613c8a4701860e2c51086d5056e1a9a02fc2ab0d02251c341867f049209bc27c825f04ba037c0d281d1039a00743a981670f9e1abc47c860f0cf6025c30c8ac30226017c14047cf90f221bc4dd88808ea70aac340894704de09740d281d1039a007412480cf16b22cf459f82210d5e0176307867b00ba0132110c75310f21f3c110886a96b30aac340894704de1a0c316827704f22d62519c8cd1466230a5acc25d034a2d5e0e8801901b52d5620f8529125d017602f805d05012d4e43c823510192cfe0188824967b233411a881a95c314a42d24a098ffa1fec595897893bf1d242d3494f929e09dc483823512ee1fa24a7c94f0226282406a4977846a25da38bc6d10dbe1c5a4ddc86b130317444bc413b8afe105c09d494f8e92169c3f5c6ab05561a0434188ff121a18b425384bd02b62b6a3a4c23f120d1aae55889bb0d5513e63b887790ed22ca427c8764868b243425388ff0b4216944a78ae10afa0d142f644f98b2625e20adc41f02b5129e2bf89de81e3074c0e8816709f206c202cc59516790146002805100b201e407887b481cf262c3a484a701ce128a2f5c7eb04d226021d4c7510f250c3e11987e2806b0f8401a42d587520ee416a85ea81170bbc495403589ca0b6418a830f011602cc01a42f980860be259ec50504c10be613182f8959f2b3c3ec476d8f721e9c51187be85f30be43b64b2387a2249420745198a5214643574a9f8bfe195454f80d693f705bc4fd448f8982123c2f4436f81860dba31cc49309b2010c0cd81790c712c7e05887a486df2424362836e962f19fc1524b1381621f0a1b7c36f0cc52bae134823f0b4d21a61d48868959f02c43d14ac581621eea55fc7b7155f008c4314a79890e29e44d942fb8a3a05bc34086830d0a25344fc869f0952067417d855a8a4708d43c1450b8a46128a24fc50b02c6127a450c1b302c91f2e0b789e68147028c3e546fb8172004c55345138df61f421fdca8f102104ee1c883fa805b04ec4504019805a006227ec51309f9006603e80188e930aec3a444fd8b0613f2142c42f162d07ee0fd82848dcb1b941f98ada9077008441d46a3805a1a8a54cc4b10fa214d429680b894a30f8c2fa499182622642527c53b0a0a098404d8808943b16c450e85ae947710d429b85b49243248443a4a1d8a5e109c3da4a178fc20f6449f480188721632010c7bf0042200250ac0a5004628460578700940b23bc26049ff82622b3a499c933100927ce2b28ad092ab1a1434f868313f21a044a6816f07d2147429f81c68c732a1c31c84d08fff1cc4395872d0caa1af434f819b067a156a358c7bd12aa1ffa15ac2b50576128a19ec02d067a1ac24f6c04303351bfe20b83910dd51ac602080430d61008601086fe8e871d0c3ce49eb883e1a9a0bac38f02e9277e20b85a09393121c54b49a5858e23224c9c23f0fb9264609a8612931f234c3fe4003820610bc0018433037207824bec7e912ef1e9c05280230e3125d613482651201258604d825e92071ef43ff80231205255e01182b292ab008c4f54907920e200a499c023014a2b12483c8f50f8124063e08803107a23d601189b6912f110444b48ed94a20aa2473c7bb11a7008c57248ad947a1c62454c13914de18b450242b38f5a029405782b2914b0f6c23345a78f461f1c01180a50b4d22861bd89f30551203e59f8ad0803300645c24369901e0da4303489f892a181a1b5c42f06d516a62d48a8a913b14dc52f48978a6216ca446c9f5108d16362c685b090ef00fc06d40e587220e4c07248618b622d0c5158442883310641b984729097125425844b7888214dc2d942db89ca12dc25882db159520d634982ea8c0b1254302482b81561e9240ac51d143d202612e880904c11fae40282650fd50fde10c83f69013048c07a47e185e2) (q (ReplayFast.packedGroup 6 0x10425b887b09e6027456d4187912e20a443d85b3082205f64e9860482f705bc0cc4177803e20842e5863d0b8a11845a485af09fe2a420acc16702fa29a20aac001001202f613884ba80db231403688ce80df11841b54009907a01bc004806b846a230a004c06b0002019c13780830012172c05e800100ce020c13780090b96233407ac00100ce1f0457886830c5a09bc35a8a3501aa02dc0af831c81070004211406f8002019c137806f118a097446185cb0c7a2d242d8850914560b7a037c06b0002019c137806f0012172c04180bd82722332041c06f04de000403380090b960a74067824700de09bc00080670012172c035826f119a208413b82791146065412e81a511e61f044ef8a2f01d22bc455181770d021a0c0df8013140e251c316833b16ad01be035800100ce00044678139104609e413b887d114e1dd413780cf04ba097c06f892511c208fc0fd87e508aa1aac4488af10bde055433f86830d2a237437a80970c5a0ba40c18877091d01ae000806704de01bc46285cd168616bc2d8825d0a0a01aa037c26f0002019c4bc85cd00db2604470400984ba17142e18b430b6211842848013001101ae21382de80cf161c2c9883e808b042c0224051894e23e2000c00100a221041388b3e80cb0f640ac40618ebe05bc52a86f280a3000441e827100a201aa02fc67310050146000883d04ca09cc13a805100c208d443c87711146019c3f185910b1e21ec19d857b08d2019413982650b3e1cc434482ab13fe1924138827500bd019e1198061800220f4138882100ce01442c782710b222a4419d8745101a204c13a827304ca15ec234823f0f92018409a806d094e12f449a406d84e627fc324827104ea099402fc05f0e62195428886250cce1ffc2a08187010501863e488130fd50146000883d04e22cfc000883d04e209d4139826f00a208d4030406b96322cf2034ca630b910186137827304ea09c403080678b02099440d813908362c3a030c5d10b8608d429f858104ca204c4068745047e1f24030862480a320f42c082650b320a7403388cd0272106c028846a80cf2084451883d0b020994234830f00ca167c398872b0d7a199c19e8a9e80cb228c3b8887900c3147c288805f8d561bfc49a405d877612bc519400184de00043d988a300ba226c45585930eba0c8418f831b00ce01940308b4f00be2b6451e831c80bf04e41b082690e2d01764558593074e26042e887b30b26057451e867c800f102449d4001800209a40038593100e1f14012c02315d1001e000826904de01a4000826900ba1e9400389770f81001e137800100ba001c12f809b00490146224806a804b09a43d2826f04ba06d40dd825f147a1bf4028821f053e1d244ef87c103f600a4012805f01ea1024205894b15be15c429f85730aea153c54484cd062a1ec202fc7c1019e087c492846904de0a74036812515be17242ba853f0422153c54481e30f620e1c0aa831080bb09bc02e805f02f501ae2f085c480bf09bc000825f043e09e413b825d00ba06d40dd8a3d169e28bc0038269053e1d240fd89df0e92033c10f892508360acc05788f500562a9c03583390676017c0378a0d0e0101be057806f120602f436789d514b502f60aa854e80df0a7429a8211158d017e20d85c908921c9c37386df0bfe23fc4e28ab1013a1d6202ec00104d201743f4823510050176137800104be03a45a780df04ba001c134829f04ee09e402e81e90e8200340ab816300f201ec30987ef0e82277c2b8838d13fa1ae436180970bfe21dc2f3405d969e097413481bd03d1001e000826904de001c2c9806f0ef6234440387c5076206d407c825a800f0004134826f00d209bc000826900ba001c05e87a6800f09a400387fd147a2b92003cb4f04d21664067805f04be001c1dd809f041d001e3f48a2f04ba097c14e82810ff6001c22d81ff05c10a064bf87fb08b617240ff8a19001a0ec202ec26f000201741408a3d15ca09bc000829f00ba09a4061838f120e174456f844915190a061dd8269074e034202ec26900b9083e5a787e902be07a605786d882f72d3c02fca3d00ab1c6451a831c800f03a43fe87fb0fd2116c51a85c900f2142450c8831000e08cc21b838300aa083c23d809307ae0122017c41f15c1000602f8139025e09bc000806f04be02f401787e9013622b2017c26f00be04bc09c800100de01a41d3826f00be0004097813900de01741dd80d1147a2b9402f812f02720004037826f074e01741dd80d1120e097c0518571005e09dc09a81310ba220b456f85c30892049452386cd0cda05ec04d80f482f709740da81bb02f6153c28d84930d6105ee253859f0b4a15842be841f1356255c49a40d18f4a1ff4595815c817b08d4483406f8b2616542cb88d1100e1f1437c8023086e016c082809b15cd017602e8069900e1f1451e8b4f15cd01765048a3d120e01743dc8b4f1421017651e898115c9000602f8139026a04c4000806900de148413783bb05022d4c12483a7039205ec4cf81e903da0e3c05e84a7046e169420f86a700ba1b5432c865d07161b144fc80d1077d02f61c787310e5617fc33086bd03a207340b7816d02ce02f420f8347075502f6026860d0d2217a405e894905a6035a037c26f0502092427c806f133d0a062c98b3e80df07a40f8826f0f9e148459d84a7046e) (ReplayFast.packedGroup 6 0x16841a48094805f2b5c41e802f017a2382018c001006102f641080010ee6228c43c8771077a01ec4838521054619fc3408909128e2434253815b097a167c35785610c1e08a4113801d013b02fc21e40318272106c48882a50ac215fc33f86810d0e24241a286e304521b5c39380bf08a100be3e0882104be03a45a7825d005e28f4057871a805f000415180010cfe1a043438909128e243437188e1114621e4401802f094e08dc35386af0daa183c018841b0e4e26342288aff045100c63b981a5146607fc290807900f60072004c8e10da22332000c09d00620eec00080090f8a08d4472801f0ef609bc1d3882504e221045a788f3014609744938163015e0b0a034c235104900c601880010012239403488c7013a175c00487c5046a143c000800911ca007c13780cf104a09c442088f3145e289c49286f9112e14dc46c8807047e1f9c3e58b411126229446f409d8012238a034c09d046a01a204ec031053a002404e84690bbd0276004800111ca007c24585b280d3002400088e504de2094138884111e60cc407e87c48063002401880688023098c008408394c21f12034c009104a09c4420800111ca007c13783a7010623cc43080ef168601a42d740838012209413888410002239440087c480d3289c37c406792c614c44b3400980ce007c137806b00121f0202ac8f3145e03a4034400980ce00240aa826f003e01ac02a829f119a228c43c8771010620f41278251049a098c125827304ea09c44018821046612dc3f1809d0dce1b7c2ff865511fe2b3402085f3017a05dc30382850b66235428780da817b21e445184f30d1628a204ec2330fc6007c25b877110f2228c20c809d0b6624dc287852f11aa05dc1f889b702ae02f4038868f14dd02f61c789350912036c314862b0c3e27742a180bd0c21036e43b89e1017b02dc555822f156a05a40bc828d0dd1027620880f506f611ca041c26f00ce007c035805507760e9c47980a3050101ae2e581d080ab019c02a826f003e07442e587c080ab002403380550492098c138801f000209bc03581ad0b960e9c06788c3100608cc03bc9b7000616cc02581bb086501ae00f81ad0b96208202ac83d00ee09bc033806b003e0e9c517828f00aa01a60b0863a80ab002403b8067003e0a7c13786b5043e015404e86b511e6087c02a80fd01aa020c50380690c5d027605b815e80ef01dc41e407186f601c44cb407784de0024033801f053e1ad40d685cb019e09bc14e882104ee09e403b8195048d01de3b888790ee6228c00f825d034a23cc07480df145e277c18e80fd02ae06f40b181bf0b66281c03c892702ee20a403d838d0676235430980770c5218ac04b88ff09d501de06d80d5003226540b982cf039e25141d7406b803e17344bd8a610f71019e000806b017a019a035c06b00022382036c405056d01ae03683bb000209bc1d3809d00ee20fc3e1825d0d6a097c517806b074a03a42b8846502c6246204ec0010ba20274256408384ba057c0b183c70ae101b600088e100da019c03bc23504e2208a036c00111c2231413780cf00da01dc3e1823504de208c138883f04ba1ad411f825f0fca07ec492806b100a020c16988d6810728bc05780830e3e289c009816306a615cc25942d3968225441934083815e1c7c2b9898480ef000413782351046170c0048271107e09740ff85090a7e0a7c11f87e50a9e2a244d7889080130024041807683a3170c2d88a3703232d0c0c885ae835b170c2d88b430b5e10bc0c8c4ff02ed0586479825d145e028c28481ff124e058c0e084b702ed044e28481ff0a9d020e0e8823503221734466813915e21a0c316808301a903d63b888790822181c225846e81070e9c137801f03a208d40c885cd119a04e457886830c5a000408982330fc621dc07a883d04e61f0441e80b7046608bc342869f0d12033c1dd8235119a04e43b888791146020c1f8842f0b66143c0b085c90a7e155c1bd88451556160c24881ad0c390586202857102c22a8a041c7e30d0e1b8c46682b70b92080c16985070a92020a169c20310f6153c25b88970992200c4aa88d481eb04e412480f4856f1124232846f023e0a3c2088a8a83230744137801f046a170c10787c08107020c0c8425b8e1e1552107c5b10b5e13fc30341d1803e09bc12d820f0b96173441088cd04e209dc13c883d04ba06943e08a2f03a206fc55141d18f8204e4451860710f60cc419d84b70a1e200c57886811416251c00c81d0850309744938163136d083e00f826f0b8a170c140883d04e2083a140c8f304ba10245a1850902ef0ce40bb425b803e09bc06188210b9618f4107c7a70b6216bc27f860a83e7003c0b08571080a0e920f4c1610107003c4b440778002002447080830002208c13880c300ce02742278139000209c441f827904ee21f4453826f047e1f9412f80df15e2282c355867f007e0fd4484809700ed02760008271107e019c1dd826f074e1f0c0ae806b815e2d42004c00904e20274035881882ab1734530409d82aa0024137827104ea09cc04e41bb88c20e7c07c840e830f1524524417786ce1bea04ec177046a1f0400f823512f6233457886830c5a08cc3f18455111e04e434386e313f21a0447f81f312f608d4466822f02f2027419b84610d6e0e7c4c48b46813b1f8c20c88a3030e23540bd819b1006))))) (q (q (q (ReplayFast.packedGroup 6 0x26841778791016e08b45058179032e00f44da84d3062a29f446b409d8186198c062822d01a60fda04ac4df07b626841778791016e2494116825f02f216f426a40638002060c4d981f711e2018c10c8217017e15140208b1c80c723f4150405d806227a40044039904600042e8823f0fca00cc41f82150076231406189e5164a198c09784490cca19ac47f8631140622443818039061900ee3f285d110460e9c0678b2f08b6019417280db11ae039446e89af098e224435985c100860b1c2b6858f141e2af405b843701b204bc5254033904608fc3f285d1074e033c01788c500661c0c59084df11ae23745a089328067208c061838f0fca0e9c4488a230086237450b84be8063002411a8033000200c401d87ad0e721ecc3d380c3054619fc3408683121224343168663045a12f40ad84a70432085c0bf86a90d4e17a44c88876807700c400480010076018c0008095018e029c02e898e807700c41dd8033032a002400083a70ba200ec4068813054619fc34086830d0a1b144a3890d13f21a7c25384bd02b60c944cd87090c12027425c80f116ba18cc07a881c81e31d1c4be81c90a4205742a983bd08a601ec0f5801c813b056c2538813101a12f42f686d71336182419286570ba211a41c783bb074e207c04e8b5d0c662074590881105ce05d41e080bd822a0e2a04ec747049225f40e48521138e05742a983bd0a8a01ec02680f0807717442348001018e029c01d8a510972000405e885d110a1d5c151809d0cfe00fc020890906de203c41a40bd80860276061800105461a0c31680d68077030c01d815f03ed00ee02e8020806300cc00483a7019e00c43d987a70f7202f43d381950ba2019406d802f0f7a20f428d8970806300cc004803b0062000404e80639036018c151409d80020274437889b021e0a8c25c867f0d021a0c3428909121a27e434e869f097a056c25386a90d2a0bb4088888916060f6c4d784df0f2202dc116817909a616ec26a4111808618e44d282fe821f21bc44d876911960a8c0c1867f0d021a0c484890d13f226cc25e815b094e006c10c821711f100c644c8819006222f204ec00100620d741b0843a807700cc0ca800900020e9c2e8803b10320a8c33f86811212251c486815b094e02742c082150c6626cc45f88c101eb2c8450b409d90d6226425e899b0c121d9c3b285d1014e28540ae87fb077a148403d859f003a1584113809d045100ee0048033074e033c017803b107903964d98b4514ed00ee1d38195019e174403280db0b0200ec22d83d900020a8c33f86810d0a2424486869f097a056c25385a10c660cfc208881d10e6292c23c8215064a04bc1d8836d13661c240f284530425036606c82fe81b717445908a1705e5031e2c080c6817b00c43dd4033801208d400480bd0065031e1c780c3042a08a45928a7b0cca0d8415d80f4817b000405e883d047e1f2410a860103cd02f6000823f0f92169c02ec521054619fc3408909121a1b743314033801200cc000805d1326027e09c82a500c71b44340405d801200041d380cf044200bc41e823f0b021f243ea821503ce2424337805d017a1a0202ec581042a00043ea873d03ce19bc12b82a5137e190c0978991149618d420880e50dd500ce11f87da805f164c4c085d1165e0f6422d8065052a0a4c2e0803b098e111a004c8e1005e1f041d380cf001201741dd8033107a16043e0800105461a0447f890d0b3e143c5ba89b71292125c55d4033861e06542c9873f052223d412f809f014608bc019859b09322d32004c001119a04e415280090d010176461802f0f82000423482a30d021a14486869f00ba20f42c0859f16ea26dc00082a30d0224342c0859f0a1e125c25a82c502b621e445184a70d0618b447f867f0cde087c2c0800100c60ebc06a8567072604c431b405d8492164c14880db00b9018e2c080010222087410d82a30d022434253859f02b612f419285ed021e148432b862704b2018c06341118b02000412b86ff021d00be01788e081eb19c447f825704aa0fe408884fb07162a0436a402f805e000441080f5042a067a07ac00101b603d42b0819f8cc6057e48481ce81eb06ec2cf40db8a42240204ac0010272244415285610d4900be4708001005e160448880950f82208446188cd042a116c2a3880301b6079c337825704aa037c0d2815f0b7216f407a887b05461a04486859f0a1e1f4c5ba415f805e208410a80010b0224440f3866f04ae037c3e088cd0a8e200c06d88c308b6057c2e480f5033e21ea0f3c001039f19fc151419f8a8e200c3e087730b020a7427f85090a0e152c0dd859f16ea02940ef81e1096a014c02b82bd033e08420ddc0011359036e2c0843700b6036c2cf850f0bca06b60d281698546293412a409591c200bc00085811222233404a882102bf00bc00080cf042a163c2c8856b0b020e9c14e87c110f6151c21b8803015e016c06d859f0a1e2dd44a189c10fa2068412340db8e4a1cc4337868904ae272c1524095805e036c04a882081eb0e7c4b2409584920a74461845b0b82081414c81070ee221e44518215000203d409a82150b020a8c4b8867f0d022424337890d04aa129c2d084f7083e24d404a81e7045903d62c08001054a19fc34086830cde243431684a70b3e16841a4809501a9036e4bc88c2817b243411484a70b3e) (ReplayFast.packedGroup 6 0x1a41fd881a813f03643dd4069801209a404f80b68063002411f826504d20e9c4be85a700d21ee43d88031071e030c021811080d325f42d38069074e008c05780a5142a1b3c1c780c31446010c41d87e102230f9c3584069874e1fec3f98069071e030c021883b0fc21f7c5964039801209a400083a7019e00bc05d80b711ce036401c83fa81b3000454787b08073008c057803881772bac00440b7801200044bf8a8f0fe5027e01180af11a600e601c887e80d31fec3f98a230f8d018e06180b680a3030c2a88a288073106c09c800111522734314862b0c5a242447f86e113fa0ecc54282c9155900960128806801300244718235001201a4472801f0072234402887e708aa224c09c8001054a1a0c316887713f219fc37a86c51212238c44088ab0ef2033c4128063013a237c4638a6d09be0bbc1ed88d912aa201c3e2808b0ade29fc598852f0107000c2d940698012000401c809f11a100e6004846911c6020c00480510fce00e446388e3110222ac00082a30cfe1a04341890d0c5a27e4253815b097a1a9c034869312120004061836f017607dc175408391ca113c04140518012280201cc00911c608d41dd84690012238c44088ab00022094028844f047e1f9c151867f0d021a0c48486f5121a18b44fc815b097a129c35386930176224c17480d914da2364319855d0071036641288df0306281205dc8ab0ef2010c088819a80a30024471823f0fce002441288e3022a224c4e88a5111b2237c2438b41100e00e4472801f0b5e16c451d852f084e1be201cc009110222ac3bc80010546146c01c868101b22ad42518171121a02ec16684bd00a10456004888111561de400080430f8a298447282a30d021a0c486862d13f2056c25e84a703361a9c088c17f13222732087c0c3071e00045238b25151a1b343638219042e19b447f84eb045a06144c840f5921e169201cc0010071036633f86811212243411485610c65025e28d892e80cb174422d8065165e131c30a406d8ba2116c4bd896f0c2900de0058005001a00dc19c403d873e118459140098012036401e87c10b961f0411a800115261f0400487a7054a19fc341868712121b1431686e30f762a4c3d987ad003e00041d385b11686104422189f107fa1ec44d8823f135e1e8c3dc8877013900f600480d9003e00041d3803d043e025c2e588cd061e04e422a82a5111e1a0434186850d0e251c47f894d0c5a27e434f86e310ee106403688d500e203d4401807f018312dc0ca877110f2166406785b30a1e14bc2a98ab502ee0fc447a80d500ee030446140f582de1474432817b07d2074c55a8afb06a901b62e5806d100624dc03fc003136d01b62e588cd08320c3c43b83a700da10440be860680db072405785cb061e1dc443c88a30ee623342cc80cf0b6602d4503882907e201fc46d849309b61ebc2b8806d07460b0414b818d15de05942de8161038501fe49c855b0aa615044ad81d302ce01fc47c4097803e16c4208842f032217042248235021e233201ec00901b20a74067803d0b96025c12340df93e62a5a04bc00101b200f400485cb119a04e415286870dc61a1434f86830c5a1a044a688ff0cfe1b14484801f10421dc443c80cf012e235406f888f01ca16cc2878aa501da241c401883d096e14bc10a887b0cc60fc407a88c3073e103c492898911b62b0449c40ed8a1e23541d386f50ee221e445188cd0002033c0e480ed11b6138c088853b0a021d8c172836f09fe29244614111869a0d4c18c83ed062503b609c8419003e044403883e914ce11bc2a080ec8223104c579893881cb04e420c86f51212228c00084110c0e00b4533846f09e60394483883d042a198c461811111b6126427181868223121c47486e481cb13cc37a877110f2228c00080e501da236c3b182e505de0dbc46140ed8a3a121c4cc88e902e605ac2f488f9089a17ba072c8a309c60fa446d85450dc9037e09c801f13e2104450381ae812f0004004801f0b9604e415286870dc61064341862d0cfe1b1448488210ee221e4451877301ca223c27380f10b5620a4299880301ea037c04b88c281bf245c410409787e219bc067839f00de103c41e80df124a03b410a809704a60f441e581ab03520c1447c84b3002e2b2a07ac44908c22dc446140f18b66227c25840e58272007c00089f1082216cc28782a6807b002400f85b10b5e2d0c208842f0a1e03d4078823f007a0394088801502722bc406dc6850d0e1a7c37185530a7e036a088c4a1003e072429d84ff0c7a1704095844908ca04444d7810f1036248446541119112043e09c892d15e10396208801f0fba0c5c09c84ff01ca2bc201ec001021e115401e8014821f143c15387dc81e3007c2d8842f08222d0c2d78001021e2324320813909fe03c2087c01f0b6210bc5a185af0a5605da07ac01f0b62104400088cd041e04e4078c2a501cb1a1c37180db93c611ba06cc0090b9a29843e0823501a7007c2e68a61018a0e9c3d3823f0f4600c43de803d16821ec452887be818b17343d28b49143900c63d180cf1642036c50b87b100ca1db2004c009046a00c205bc13900bb0004476403d8a3a1f2a01cc913054500c601887c310fa229c3ba80090002208c01c88cf0272017454782a5112219fc340868312121b1437a894d0c5a27e443b806311ba137c04e88c507b6)) (q (ReplayFast.packedGroup 6 0x37e2168ac881bb195434482a30332067408581ed0d45036e486894d02de014206cc40907b9034e2c389828133037404c811a81a315bc24e82d4818b0ce400980b906ce0af416083b88183149c0e98347095102ee29a852d14bd02762438183013902de297889c816b124c49f83b50ae1027e1e282f0813b15a4336822a812b08d4405408b92460b72044c6510b39020e2be85150b3901fe2c9825d0226170a03bca23115d01c63ad878680df06fc12e406d917600043d0406b87c2273a032c5b50b62162c21940638ad612540e281c103fa097a02ec3d505e1016619583370a75015e1ea8b7880ab25644eb40518a4a26a201ec8530fda05bc3e6403b8b0e16ca01cc27115d900de2f588590fda099c41340338b1e2dda018c591081d00be3db84b708e216ba016c52d109500962c0883c802b146c459400980121e8c11f8014803f148407a8af0802b00243e040118ad6180a004c001001208fc05887d880131cdc000c01511c608d400a8009004a210413288e50f8a08fc3f3801f0022113c09c800105521a0c316887713f219fc37a86c512122a3c4498263100e220445580cf104a027401788c711be0f6c26f82ef011615bc1cf8b310866020a012c0150f8a00544718025003e08fc0448235002a234409c87e700020aa4341862d10ee27e433f86f50d8a24245478893110222ac0678825005e027446f88c709be0bbc1ed808b08ce15bc4928b3114e629fa012c0150012239413480248043125c1c68570802b00c400a8021003e002401685cb0b5e143c2d88b49000220f442f82630a5e03143da8a9307fa0aa41b185c080630054010801f005a172c2d88b49074e033c0358291006200cc01b87bb002a1e9c03187b8806f172c2d785b116922c842138a4f0a5e05da019c5cb135e00cc22183fd136100c6010801f005a01ac00a85cb0b5e16c45a48031074e0a7406780370072110c1f583fd07fe25b42e089270956131427640398042007c016806b0522034a01bc2910526172c2d785b116920eec019815108860cdc1fe84030f5e098401b8163077a07040ec81d703262aca019c06500d90056010802d003e00242e585b1085e02242d7850f08222d240008033107a098c00a813901b60aa2019c021005a172c00f85b1085e16bc5a4817701fa0162016c7c100621f8c43c88a30042007c0048001074e05544668139055219fc34086830d0a1a1c48486c5129a18b434f86e310ee106401688c3013a2084019883d04c6200c038807f126e030446a403385220152016c0210012166400f8031074e033c016883d04c601dc401402d920e00840378155119a04e401887e3003e000415486830c5a21dc34386e30d0a1a7c4fc8681129a23fc33f8909151e223c019817700721044016846f089200ec39f850905c100ee3f188a310422ab41d6403990f2228c3b98331016a281c2828a2711aa1cfc1de882100f6037a019c441112e281c46a89c902f62a5c46d81790aa612141a04031847e1f04010819502aa0c3c4668821027200c446180c300b900c60ca8021061e00c400f829d019e00cc401890706d212dc01c85bf007a16ac297887b073e103c492812306160c2414c8201007500f603f85b2807312dc0ca830f0072181c43d85b3073e118401e86b7081e0bbc4928a9506160c24101803b840e068a01cc7730a5e16cc01c8057026e078410582070a1201e423185c880730294001871a806700840048155119a007c09c8195061e2084018800104c620f4154806f0cfe1a0434186850d0e23fc4a6862d0d3e1b8c552803311aa03b407283308067139c41480f080631f04010888f003e00040aa88cd02720dd415486850d0e1a7c37189f108222aa2015c39f08c20f2a010c02111c208d401088e10002208c015883d042a1f0c11f87e5006223141c780c30cc62c94334866b1212112431f86310cfe280c448876f0ba22c8452888d711ba29e4383857b16f500c63f28823000200ec4678139151e0aa45b488910d0623741ed862d135e137c54187a88057208c43e88a70002033c2c9802b119e04e411f87e5151e2474448867f0d06242436286f50c5a27e443b802f013a237404a88c4805f060c5b481f711de066c10b804116dd00ae01987c2804300244ba82350012099441e8269004200bc018897d00561eec01c87b880570004015805080d326e42ce405191a60024134897f0ff600e620d805080630024132883d15d625d2017c0210012099441e8975047e09a42d3897d0062164c00080cf005e1eec3d687b31526106c016891d0cfe1a0c48486f50c5a025443b87bf15a207dc2b2821716dd00be017800111a600ae09c841b005a247433f86810d061a1c48488ff0c5a1b8c43b8a85005500be0048269000225fc3fa8139083600b448e867f0d021a0c48488ff0c5a21dc015caad13f900860048265107a033c4ba8031047e164c1348001074e17444be802f0b4e2c8452886b10042146c01587ad0e721ecc3dc810f018611240fb85c114c619a2015c00904ca20f4134897516421ac411f85a70ba2294401083e300020294057803900462854159867d0056030c08781f711da1124332812f08fa10444e2403988d20024132883d04d20e9c3fd87410fde03443fa86d9021e0a4c14a800d08920ec45128078806300e403485d1006101a600080bb013e) (q (ReplayFast.packedGroup 6 0x1c4c011882702ae210c05587870e9a0e9c096800310b2160420d8857046a202c15c8393160e16744e282c50e56199431586ed15821dac53786130bce13841648853108e125c27284b28007008c001804a825b02940578713004602ac177804b109e0bcc177839f066e0cac05280af0e2604b42b58497033e084c20785390301012e2cc804a825b213c3d7885a813b0cac03287cd014a02bc3898023104e02ac3c3838f013a125c14281ad10b2160415c82ef019a084408281d902ca05e442b823510160854061810d0455033607f8141028e01e40d9829a813b215c05280af0e26008c413885303aa21642c0838f07760cdc19587cd01561e1c11a880b019a08540618539013a06940cf8169042204140298233049e04b403c818b1141093e202837c8467209c4058215071e09bc331866517160432108c40b081a15c20b4c0ff03c605a40f041d5814a02bc389800314ca215a032c0a5015e1c4c2878065065606940d688530a362bd442c41ad8e260e9c0ea8ac8834b040c20083ff02760782032c50f014a02bc38983a703ea019442c851b10a62b240d681a501e20d4400941f5892e067c109849d0bca004a0eac047049e215a0d2c497004606b403980f101ee06920d6ca43080d0696009874b0bca05a408240f1947206e40fa81e100a60842032c7cd014a02bc38980230156000c03285b30b12162c0788ab9080e17940b4c073011a06b20a7c03b047e215a01dc0ab0232029405780010e3a1e8401d879f0006034c3ce403b8076143c0558001015e029438e80230f0a053c0b481a1846a1e720b4c77f0b0209942878783034a05a4332890d0b3d05a63c1821504e226cc0cf8a2d02c9053e2c082650002167c398868904661fdc3c1403b8156000405780a50e3a008c3c287a1029e00ec3cf8169046606843c18985106e25c20b4c16903a900ee001803a83ab0004055879c835b06cc03c4169829e02bc05280ab00021c743d0823502d21e7c2c385cb000616c20b4c00100461e143c182710f4206940f0810302d106962c08265042a09c40d6416980461e142c08783042a1dfc0ea80fb00b6014c0b48165147e15bc0cf849d0f3229e4009838f006211843ca41698406062c108414f8156000405780a50e3a008c3c287a103be078c4e081a502061b4c2d9879f04ca16043ce82350f0609c410a8168829b000411f879c82331e0400087ec81e70b540a68258801f003c451408f8af6167a007c00f112a08ec12082a480670e64019815b04f1003e05887b2800b16441cd82eb05fe0014047840f001e02b4058811901e6053c03c81bd0e65023e17f808f05f90a9642480010f1d057615285b08213057408440698a3601a2189c26915e10c46152855882a711a40a9430f88d21112186c46908c909662408258861711ec12c430988fe096217fc47d04b10bf623c825885eb120c12c414b829609620a6c14d04b105060a082588287050c12c42f388ae0962177c42904b10bb6213825885d7109412c42e387a60962170c3d704b10b7e1f2825885bb11dc12c42db8706096216ac38504b10b4e22e8258859f11d412c42c388be0962160c45904b10af622d8258857710dc12c42b7886a0962159c37f04b1051e0a38258854f10e412c42a588620962150c5cd04b10a7e2ea825885330f6412c429787be09620a4c14904b10a462eb8258851f174412c428d87c6096202ec1ff00ba15e2141c1bb12550a0656a819b008217ba12cc259119909e63d782dc84b3096456288b1000208ec4284275833e248c128408b82b6064c0b581d70b6e022c2594273832a002212cc7550f2d046e08d825e84a70de41af4251801e06dc0118808800b0014434424f800a0b6a126c0050e41092e00283c2846f001415e422f800a0b0a114c0050665089e002833484430014160421b800a0ca208ec005023907e600283bc824700140fc411b800a0a0a03cc00500f104460ad81930965042e0028aa681130f5404440918dfa1c7400080b10e21022604883cc801b106c163851b0236157c2b18088801708541388b68800b042c006800b000a048c08842138972127a089c4b90225039626e80e4816b02d407240338066039203fc4b900fd019e03380e4841f12e43b6420d8bea0392105c7e101c9081e3f880e4840712e4106404f809e0392100ca4901c907fe47580e483fb2cc407241eb95ba03920f3ca8701c9071e0e380e483cb26bc07241d78ec603920e7c2fd01c907164ce80e4838726d407241c1927e03920c5c18b01c906fe26580e483770bbc07241af8a9a03920d1c54901c9067e24d80e4832f131c072419389b203920c6c4df01c9061e26d80e4830b12e42a7417d89ae03920b9c4d101c905c626980e482d7133c0724161898a03920afc49901c9056e24980e482ab12e417a415189720bca09bc4b909dd048e006800b000a1c44000874f04761dca02ac16f00a9046e163841b05c60e5c1d5410f8002043a08ac34f06c9044637e800d14ad043e43186fc821702c4006800500161bf204dc09b01b104262c985c30b8a042450c825c8213003c003825e80eb160403a40698e5e1bc403440f58afe1bfa00fc2690822007a072c7bf01ea039207ec5210ab503d611d88da80eb099c03a405580aa2972078c5990b5103b6084870c81cb0394055879a81cb215400080b11169) (ReplayFast.packedGroup 6 0x196a091c1230ef907760c389bc83b7161c2f8414782be13fc0be814702e501de03b81c083b300043a141d5802602e41b382be83a3271438640a7814e04620e7c0010f3106c63ca8001115d035629080fd12521692062c0b301520edc06281b70e520c3c1ab835903c1029e0d681b1014e02c406a87c308222c420dcc81d111609c435d41b380121dfa0d8c593049a06dc3948250835b08ec09041ab84ca09b20d4c823161620720d2c48d09f9064614c85788317106c2ce4189858e23fc4a689dd0311039e02182c7072a0c0c34d88ff129a2774073418981ce0eaa0c0c9090dea130c260853f156e23ba0b2c043148a094c181401d836200720a9c9ad0b49053e171891a80df16540374125824a0c320a5c27703dd048e1538122804715f42bf802281cf158c1c9850b01cd050e5378b3516350466401823b023104d60ca83bb05ee288c0e082970415046609a80cf02322c7c3fc413b8afa1504312409f8732027a09ac82b0f0104c6146820c825b0db412d4123854216c208fc34307e6019434b40c5844e08a410d830f018904261fe830c82030b8c1cc816481ff052c0a1807881f30e7411040d782b612c206ac0ad130d020606a808101ad01ce03986d681c70904036c0e300d90386020819a818314942d2409f857a01fe14c83c8808b011407f403b8c8a27da00ac03b116e04ec40b814f109a22ec11f82410f2600540ad8193038201dc03f81e5115e030c04f81fd02e207ac088817906a61b4c0f98adf16c2247204fc8b7002a00ec03f81c1060a044203fc14f109a00ec45b813b047e00540e08077032609043c988bb102e221c1038375013e073c56f8685123901de096828d040d005645b82410f26053c426813b102e00ec11f87d91176060c00a8077139e221c0a8822313da22bc32582bd12122b7c0c44015916e09043c9814f109a04ec40b823f0fb222ec00a87f910ce00e4419807f0272060c13781f916d2247403d8565042e19fc34189090dea27e4116801b01f100e613880391216270a03ec6450b5d00fe15b85ac807722dc0a988b7116600543fc851d00fa20cc13187510f2609cc3ec816f007622e458580db007e047c443403b8ea21e4c45d88b704e61f6445980150ff205bc03e883304c614743b08867007600fc44389f50c9a251c4a681cd03a6030425481a70596038417c813502620402070c8b3116e01f44198271154100fe00a87f9051a08d41068875102d00ee0b782630a3a04e457889fb0cfe1a0434282fb008200fc3378947129a1a7c0e680c109520fa40d481ab034e1b6c168853f043a1a3431e808d007609bc2c280e104ad01f645d8593116e00543fc851d02d21f643a887930f6e08d440b807d04d222e4069812303a210bc09c826f052a064415482fb10ea170444381e5061901f600a8235102e164c3fc807d04de042403f81e5025e2bc417d888680fb1d8443382a302de147433f86810d0624244a3894d13f2074c06084a915a6271c0ce89f50db601f410c80cc82d309cc11e8792802b005445b402782b607ac01384b4805f099410a827102d10056017850f117624c445c8abf1066005411d884d04ca079c11a8817042a09c411f87d902d317dc1514165857a0f22017c8bb116e00bc0a9c23b109900be0178931117204ec40b8abf12e220ca017c153117214dc297802f0e45054e45b8235102e2afc419823b12e221320a7c23b116d051e0dd84f0828306142e0413f86560cdc29c413b846a22da017c58b005d048e150812280ef0a3414c8077110d04be15e85c4825b0a3414c82f082470c442d8411f8c9a27d41d440d9851a273a040c08101b1003e007828081bb003c06e40e7801e039a08ec00f11f1006600780188207003c5564101801e2e1207fc00f0cf103e60078b6e81e3003c58640d9801e04fa066c00f15a102ee0078934813b003c192408d801e266a039c00f0bd9019600786a680b7003c357404b801e184a01dc00f0bf5008e00786a8801b003c4ca40038156046401d814f001e1f3405280af0e26008c4138157108602ac3c3874d074e0194025800d000621642c08857046a202c02d841b05722714583859d0726199431582c50e562b043b58a6f01be1bb4309885309c2179a02dc0a5015e1c4c05587870046019400683a7000621640258857046a209c2c0808d013a07d402d81b901e2077a02dc0230026101c02d8072813b1f34011809d0176004c1ad834d020a03641848575061502ee05d88530046209c19681b9093a140c27f81650ae207a41c6829903ba014c066818b009e01e41b282d3061503364058215090e15a4310866d0dee216c2368b38813b076c039c07301ee0412046c7cd074e040c15d8a5f0372127421081e103ba0594429850309fe05e410189db108e013c0f4400d8096019405280af0e2602ac3c3808d025e008c4138169016e02ec42c88530b02106c15c800d10ae16741c6838f108e1cbc42783db1435023607f80a5015e1c4c0a0814700f206cc0ee811d024603342b5885b0b920b3c2e1404b80ca0294057871301560274427839f0096040407c808d05e6103c2b580cc811b03e407f8101073e0cdc1958787025a162c207811f02a6023409d81dc825b04bc011882710b2160420d885702d22c1c2ce8539058a1cbc24b84b30aee286a025c00f013a01943e680a5015e)))) (q (q (ReplayFast.packedGroup 6 0x219c290890d0b4a1054035894712e2167c25e8561011a0274304865715e21a1434f868313f219fc4848553132e2b4c0a5801c82031a0418982410f2502c615e805a81570a7400480b10156073a058c0b1116503e601a86811711038e0fd850c81b7099c41e40d385de0022068c42f0011032e02b8014818b002c42c40c18912145c25240b9800e211a05bc1b1109d02d615380088167211c0308858810b02143e640af8fc6090405340a9815e0022052c0a50011029e11d809f83661f32045c5cb00b5022620d85a4810b0004567406d8eee0022035c51f083901862908a1e80bb0524004405b93de033c4ec806d10b5015e0588008806702ac004c0090f8100c613480c0805f24344a68b330a4a13d2015c5830e75007e135867500b5004620d83750055002612082350f8a1df401787a300221ef400f85d3051e172c3d587c3000609a428d816f0011007e01787a300221ef400f87c50efa00c43db81ff0f62000c11d816f0f5627d432689f90e1e205401987c3006b09a406d40338b0e0572018c0330ef9004600f87c50efa00c400887b7006700044364011832601740eb8111002202d2018c01f0f8a1df401787a30ba60a3c2e587ab0f86000400183130f6e1a0c045869d05ca071443887b0803f1e9c3e2877d005e1e8c0c1800304761eac00087b700661f0c03087bd006201ac01a82d9051e055400f8056806300bc01887a28067000c3d3802f0f46172c5a087bd00d600c60198151060100be12282430efa09cc3d5402b84d20352009c51b0bc618ca005c79f000222e2003c78d0002221a002c0130061000e11d8007000a005400187ab000e001400a8003000e001400a800104821df2002c007048208ec01781610b96001c11a824104760154002821b1172213409c802b001622bc061810111da20f4137859303ea2584085400b800a001c11a823b0ae605842e5821b117208fc3ec884d0272090402a87b710c6085c41e8b0b001622cc0ad87af02310156405881700021e0a017c2030f2500ae05787b680132bc44d180cb0d01001e11d812101c6001c0158055001209040178089013e08d4042409f8ada02cc10580f8811309041398986805f001c2b88055048208fc0d982350162164c0178008810b06cc058802e80630d9c05c8090805716444914007806209042b7856b00120e9c00280a90162093424b849d046a08fc0d98085000e00ac0448987018a0b9409c883d035209c40d5818303022c5a003c0310ad609340428241047e06cc11a8163093a02c40548009000a00bc09282610526001c0a040859262034c215820480671ec4107877c806315ac00480050b96029c05480ad049a00cc11a802b87aa15bc044815101a211840158925006100ce2b58009000a172c1268163092e02b405880a9046a08fc0d9802f024a20240fc813f039602140ef402f8f8620f401787a6801308d404f8599000a029c002809f016e02c43d380ad0efa04e40048213107a04043dc839907aa015c14182c500662c2c0dc410184ca279205bc0b7015a257a05bc0b30152043a04fcb1300ab0e9c2e589310252034c0f18224800b08ec0b0828f04820014322815d00aa02dc0008014800b05841478209002a02c43e18161051e082400a8297000a027c41e859304160932002c2c10009027e04f8161048206b41478209002a02c414b82350b02099408081c10f4e085413882a30cfe1a04484890d0cc618cc3cc4101835a058411f8241051e082400a80b1046a1e9c01781b2813f05841478209002a02c40cb8235013e054408087b8813f0a3c14b85790f72027c15e8399060e096404c83ca832f05841478209002a0a5c2bc80b1048208d43dc809f032e0af41cc85c70796049c05480c8835b05841478209035a0052109c59304250826104821b847600043d5823b0005086616380430c9a194c47f894d03122774318898b156a2be420f8a1302390826120823b0407000c3be41cf839e214a0e4c58904110586120806d047606b4426823b02c1059616381648233080c25840b7816e0462062c0c5023101660e48058842f2abc08c421384ea0462105c25102310826535811880c707240314037839200da01ec1c9007900b60168118840f2a6408c420588660462101c42d023107d651e811883e7092c08c41f183922862029c053023107be104811883cf072429e41e38a5e04620f0c1c90a7506de0db811883bf078408c41db8a6a04620b6c1e30231059e47f894d075a158c54b40418082067208bc183027a08ac10b811715fa179a05fc183027a05b40b385e70d2602fc477822d0982030c17440bf82ce060c09e816d0bce07c408b822b017e003a08bc1f10cee1a4c0008565042a13041748a47022e09fa0e5c96b023106d61028184832306d408c416180061eaa098c2670b0208540c189b30cca19a4338890d0bf209542d181cb033102de49885b105da02da06fc0df023104be11d879c824b097c12e8113129604942e441238c8a048c3d0405580aa04643d082911262034c29781de80ab0a44322805502ba1e4a02ac29100aa1e341468131139e15e43cc84e90efe2d0429140558522079c02a4077846a01da02ac2f70f3204bc3ca823f00aa1dfa097c2910c8a1e8414c82bd025e064411a85c1047e2dfc0b0819703b62d2c1e741e7910600ec0efc2ed056e) (q (ReplayFast.packedGroup 6 0x1934398813306e605ec0ce866103da00640e940178b5e2d0c27f81e08017002c071800b0472005a040c141032e06ba03dc13b04b9010609d80ec802f015c0058017046200ae11d8820802f005c00581a90156005411d87e300661e7403d805303520054461838f01862384292816f0ee221e414e8b41012620f404a8581018e09ec13e802b018212a416686ef0102105c31780bb0bf20102015c215071e1ba437886c5005617f408f8a46812706a409d8155022e04440f8819f007901ee05588e10a4a05bc3b88879111e010c10c819c802f015c0058017000601461188820802f02d400581a90006005403c883d042a014400b8053816201740d482e101e6096417f80990566034c0d88049828221ea00bc0030fc602ac470851b016a002c0d4801500f220f410a805101620eec3b8887900ba223c021821901ba005c15881b1035a07cc0f78147028214fc0c2819b020e21ec0bf81b302ca0c2434e812c802f002c0d48079002a0174055826f02c602640f98053002e01ac05280f7027e05b200bc07b019e104416e81890126199402480170199037612c82ff06da104407340518fc6002c02e81a90156230c028805d0352037413782b103e606ac0d88147028221ec0d982b306110376086866280f3055403c40519186033c44783ef00860b1c3eb86c70d36291c181844900a102d600187428017015c041810f0016027e019814c80a30db412c400b8066002c04f404580020112005c033010602d402880570015014604180dd008a02ac00080508247048c3cf40918152024200fc90d003e169206ec033008a020c00080030f3902d632280a3016900de0a080368107008442b405184d205bc06e86f30e620142023c13b008d007e486894d0c46167404182cd0afe160400f40dd8d120374155411b82ba03fa08bc15504b904460aa81ae820b02640d840ed82aa06c2071c5db0c8a02d605a85b0815702ac46a40d1827606c203cc0d101c607cc03c8145056103ae09d81ae81d3046c0748078815702ac11d885281c704ec0b480e281a304ec0c080d081c703a412f40db816206c206bc1970282038c0be40d18322097200ec001003902fe058805a814f02c40a7409982c6058403c400f921204f4323876b001d025606d88e0811f000402b801c80d7014c004406382020282023c1b7041603bc130404580ae043a010c021105d00f60358570806f057c0cb805b02fa02c4178402991d20112010c235047e000c0148853007a008403887cd000614744f38847031a018c023819f006d011e0b8816b02f214fc0bd861b07d100a6405802100e20e9c0c980d702220b141a98029008e023c04a82e50376213c0618a21160a1b1a04ac15b0326000c0b585d909fe079a047c02906a6011c0ad819300060834182816b09fe03440f3406380e2000c28e89e7108e202c010806301320fa4364853f0209018e405870b0e2a1b1432a80991119008601080a6806f02a441c402180e2025401b82f70006210c3a681950042023c42782351016060c06180b3033200f406888590a42106c03140b38306192c32989090d8a1bd4318822d022e1b02010c00300e2025401b82f710861d342ec88590a42106c010884f046a202c031c063145100862ec8859000601c404a803705ee08d429088430e9a202c010806383061ae436186bf12121b1437a86550d3e066405f85528043202c5a088530836210c3a68a670166209c09d8063015227f401087128167060c03a81310e6209f413d8655001d023e01b823f0f9a000c53a8235011d018e2f880eb00c6098204ac037051a000c236823f139e08d43e6808f90a62d044054037811e00dc053408f82ea01c400180a7011e08d404a40a180b606d40d84095908e010c4058183033627e438780d10165023e2ec885901661484076403782ea11b4068846d02ea054442380710eb600dc050884f026a025201bc00310b214840ba8071027600dc047407f816201fa050c0b105320f3c0d88235079202845a540d18c8a220c5a1803b01a2297a053c75b014d05d63ad80a7108e000c429851d12ba1bcc32a8071166e025204cc2e503761e2c427408f811e0e9c23680d90382211a047c3a70c9619344fc86c50dea2434387846d01b2211c03b81510372026429f8175011e016a0bac449016205d4427409988da15541b68099170e213a04cc299016208d412c8099079d0706021819b037211b403b41b983060252082c5f9120a27d454e81c68013041400441b385760022029c053001105160a2800881df03bc00440fb81f60022074c0e9001103ae075800880b7170402d41b18b8a016a0d7c5c300b506b62e3805a83570b0c02d41a9853e016a0d1c28f00b5065e0d1805a83030a4c02d4169852a016a0b1c28b00b50586144805a82bb06bc02d4155850e016a0a5c5cf00b505262e9805a828f164402d41418b1e016a09dc59300b5047e538811e81032a6c040410d8002043209ac21f026904e6288813a825314ac0a34077847e01da031c16300c504960ad81dc8243000c483410b8b12042a04ec2ed0139029e11f80a6822b021c08a410f803a2132085c52b0fa50406160805a81470a8402d409d8bb628c2046c35303cd007600e88b680d7028c12f401d803a250400a401d8006007421f8014803b08d440b826902d21f6408082410f26) (ReplayFast.packedGroup 6 0x1bd448f800f1079000e0008195000a000c05a8079000e04dc021883d0b02007a009c005010900460008019032a00140a4813700ae00140038068801f14fc038400d8002193459b400b8d8a01cc0058b80800b08ec002400980020cdc0114005809608ec0198001000a0bdc02b88b70ee221e4118879d003200ac0c180531186030c05980e1001a20f410a8008801b000406181a903060a74124815501a21124523810d0d9a1b2411581f70bfe18fc2b28028801304341154005806600143b8823111c21e7400c802b08360024290800f001a20f2007c0010306160403a81310e4a1cc413e8655001d00360008019046200ac0c1841b02aa04ec03d825f022603bc07582ad055e2a8c07d89c500de06f4326887b01d2066c1c0891480131e740008121107a08540c188791546050c0ab80090d721b0c48486550ed608ac00d800c801329044fe82c5071a025c0a380ba800f029400980a9045d001602b88b68003015c00480930022191401980250042043c000808b034208fc033800700da0012008c009046a002402b8011034601da008c0330012015c0018027004a008408780c5002202e2013c00900ae000c05680250042043c062805504d2106c290804702a6151c137883d027600f2012c23b0013015c45b80270462002200bc03b1105002e05e8a208013015c01288b70012028c0188065007e215c000879d0016005c028887b015e013a00bc0a30062191417681010362016c47d815d06ca03fc184400b804a0024051864505be00bc02f400980ae22dc01380330f3a009411c81a900ae02b4043800b001206cc024887b032e00dc04080bf03d205840c74009804a011402e81a900ae005c05883ef05ea045404d8008802f02b4012808700ba06a4184806b00920d341a58016801702b40128087008a20f411c88210352238402b88b70142014c01688c3012a031c137808110f6002c026408780ba06a40a3810101a606c41848099010e0844004406b804a06a402d81b10612065c04c82db10f501962ed8645013a017e02885ae809f028c0278037037e001a017c0a30c8a0bb408082ff0236016a003c197005e07ec003403f80fa163417680d680631914018803e808b06a402b80ad0276055406d803c805b028402e81a9015a00b40668211028e0404069806b020900b60558045014202b4026802d0182037411b81d5028e2c22012c02500ae22dc013804b8c8a052c2d8803b80761ab2012c057116e0094013c1d910ad00964708239004a009c4478057116e106c030852103a1009e02b88b70472238401280471186009c41e809506ed011e05080ad040202ac0cb808d0099009e02b80ad0276055408b803d03f6027a012c7e300ae22dc41088790ee202b405a8025111e010c1ba8121107a009c395872d0d3a1a7c06a8302804f16041ba80430836015c056818b15c6143c28880cb004e0b140b68303072a07cc34c869d0722041c48486e100ca1dac58d804a803f013400f82c50a1e2c52012c057116e02b405080c101560134287805f058a051c584871b160e011c01240d980c2148449e40d78c8a0362027c0ad009e035a01bc037014200ba06ec0ad03f90366018804f02ed03561628a53002d001e0858006819f0364003405f80be001a066c119000d032e47b800680ef01dc00340c1824a001a05dc5dd000d00ee01d8006804f009c00340af81ca001a056c15b000d019e0338006815707ac00340a1830e001a04fc1c3000d025e06f80068127064c003402d805a001a048c207000d01a6289800680a320a4003404f8a56001a026c4b3000d01160ed8006806314c4003401f8962001a00bc4b5000d004e24b800680170b5c003c0450062001c0098003002e002c0558057116e007c0284049828e012200fc01f024220f200fc29d0a36106c00f86df16361994001877110f216040c5872b0d7a1bb453384e1156a17a40788103057100c600980b4803f253415a801e802f004c00b800311c1005e32280070296004c0018016805f057c0cb817280470ff4050401783921ab42d8401380ae001c00580170156011428e816f009e004c0a488790ee222dc20d802f00d21c342fe80fd07d20dcc019879d14ce014420d802f0c9a05bc56a8afb0e0a008c229818b0c9e2c02009c00b002e02ac022851d02de013c0038015083600bc38680fd132e0fa4018837300e220f4133858100ea004c4a987310e56122433086ed039a13840d3804d08a61b2c3044017800e01640658017000e00cc02280ab0a3a05bc09789e7010b08ec4474017800e01640278017074e07fc197888311c101660a4814b11c1005e0038015002e08ec4704017800e0114055851d02de0654027800b0c8a16bc2d88b43002e016420881e1035e016c0b1830d03ca04a40bc819902ce1932038c13b0221013e0038231015601145a0802a808b001c00cc239015d001e02b8083000e027c0874007800e02144b980078106011402b80710016006404880ab021e2544003808b0e85001e322800b015616c45a185af002e078428080330f3a06840038783035e016c5a0812b009e0422048c09100660682048c0030066091a01ac0a50121006600c80450105006600c8987015a0062018c53f07d10066055800b12e6020c08780190066031200cc0b502de1474134841b006a03e4018809701aa))) (q (ReplayFast.packedGroup 3 0x743ce800d0c8a022c0d0823f00aa1dfc01c883d00fa163400480d6801f000c0008057021e001c00e800d04d21484044872d0d3e1cc4344879d0e6a1e2407a823500aa2d6c49c400d816a023c003c083000708c4019802b0006003a002c001066e018a001c23b0002000c00c8183035208e402e8599000a05443ce888f0ee221e40218a231186029c0588015008220f42c08137000e02540068521121a168c4f68411082e107c325865313f20c2448481590d4206941b6813d14b20472003c005000e021c04840038006003e02c823b002e2382001c0010022015c00a841b0032004c1ba800300c20364385855d0b02) (q (ReplayFast.packedGroup 2 0x1e7409181a304d2033c05c8139001e02dc17380f5000a1e142c08075164e1c941b8800a800b02940038035001e002402b801d0f3a068c09d80bb000a0e92007c0010012001c02b801d0f3a068c0678151053202c403f83cf046a15b41d080c9024e036a004c00300ae002400780c48013000c000800700ae) (ReplayFast.packedGroup 0 0x3300060004003800d0012015c087801d0f12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4012,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1172 71),(R u101 Z2310 101),Z3341⟩,⟨⟨(R u7 Z339 7),(R Z4101 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1579 u63 63),Z2486,Z3615⟩,⟨(R u74 Z691 74),(R (R Z1843 u44 44) u52 52),(R u101 Z2732 101),Z3818⟩,⟨Z924,Z2050,(R u57 Z3112 57),Z3941⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4047 u60 60),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1352,(R Z2351 u14 14),Z3405⟩,⟨⟨(R u65 Z428 65),Z4123,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R Z1627 u24 24) u28 28),Z2541,Z3658⟩,⟨(R u71 Z742 71),(R u37 Z1880 37),(R u56 Z2768 56),Z3866⟩,⟨(R u92 Z1014 92),(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64),(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z158,(R Z4064 u63 63),Z158,Z158⟩,(R u92 (R u90 Z1436 90) 92),Z2375,Z3495⟩,⟨⟨Z500,Z4142,Z500,Z500⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2618 u52 52) u59 59),Z3713⟩,⟨Z788,(R u37 Z1909 37),(R u56 Z2807 56),Z3901⟩,⟨(R Z1072 u69 69),(R (R Z2194 u44 44) u59 59),(R Z3258 u123 123),(R (R Z3977 u14 14) u60 60)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4082,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1498 u89 89) u94 94),Z2420,Z3534⟩,⟨⟨Z612,(R Z4165 u60 60),Z612,Z612⟩,Z1760,Z2682,Z3760⟩,⟨(R u65 Z853 65),(R u37 (R u7 Z1973 7) 37),(R u57 Z2925 57),Z3921⟩,⟨(R (R Z1127 u82 82) u94 94),Z2263,(R Z3316 u120 120),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4034,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1210,(R u101 Z2317 101),Z3372⟩,⟨⟨(R u71 Z366 71),Z4107,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1588,(R u57 Z2493 57),Z3619⟩,⟨(R u7 Z710 7),Z1852,(R u101 Z2742 101),Z3824⟩,⟨Z947,(R Z2060 u120 120),(R u121 Z3136 121),Z3946⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4051,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z1364 u28 28) u59 59),Z2359,Z3432⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4129,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3665⟩,⟨(R u71 Z749 71),(R u101 Z1890 101),Z2773,Z3875⟩,⟨Z1028,Z2122,Z3187,(R Z3964 u14 14)⟩⟩,⟨⟨⟨Z191,Z4068,Z191,Z191⟩,Z1447,Z2382,Z3501⟩,⟨⟨Z540,Z4147,Z540,Z540⟩,Z1727,Z2627,Z3721⟩,⟨Z800,(R u37 Z1913 37),Z2843,Z3907⟩,⟨Z1076,(R Z2217 u123 123),(R Z3263 u123 123),Z3982⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4086,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1515,Z2435,Z3577⟩,⟨Z628,Z1787,Z2693,Z3775⟩,⟨Z868,(R u101 (R u71 Z1999 71) 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3925⟩,⟨(R u7 Z1143 7),Z2269,Z3321,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4038,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1233 u120 120),Z2329,Z3382⟩,⟨⟨(R u71 Z370 71),Z4112,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1592,(R u57 Z2506 57),Z3635⟩,⟨(R u7 Z720 7),Z1866,(R u56 Z2755 56),Z3829⟩,⟨Z966,(R u57 Z2070 57),(R u121 Z3143 121),Z3950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 (R u90 Z1421 90) 92),Z2367,Z3437⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4133,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1656 u94 94),(R (R Z2589 u82 82) u122 122),Z3689⟩,⟨Z764,(R u101 Z1896 101),Z2796,Z3879⟩,⟨(R Z1049 u5 5),(R (R Z2142 u10 10) u58 58),(R (R Z3207 u94 94) u122 122),(R Z3968 u14 14)⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,Z1451,(R Z2406 u63 63),Z3512⟩,⟨⟨Z551,(R Z4152 u63 63),Z551,Z551⟩,Z1734,(R Z2642 u123 123),Z3746⟩,⟨Z807,(R u101 Z1936 101),(R Z2856 u120 120),Z3912⟩,⟨(R Z1100 u24 24),(R Z2222 u123 123),Z3296,Z3986⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4090,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1554,(R (R Z2460 u44 44) u64 64),Z3591⟩,⟨Z641,Z1813,(R Z2699 u120 120),Z3782⟩,⟨Z880,(R u56 Z2023 56),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),(R Z3933 u60 60)⟩,⟨(R u7 Z1149 7),Z2276,Z3327,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4042,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u57 Z1251 57),Z2340,Z3388⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4116,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1600,(R u121 Z2525 121),Z3652⟩,⟨(R u71 Z733 71),Z1870,Z2762,Z3835⟩,⟨(R (R (R Z992 u24 24) u28 28) u52 52),(R u121 Z2093 121),Z3158,Z3954⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4059,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u90 Z1431 90) 92),Z2371,Z3469⟩,⟨⟨Z494,Z4138,Z494,Z494⟩,(R u37 (R u1 Z1677 1) 37),Z2594,Z3707⟩,⟨Z777,(R u101 (R Z1904 u69 69) 101),(R Z2800 u120 120),(R Z3897 u14 14)⟩,⟨Z1056,(R Z2164 u122 122),Z3241,(R Z3972 u14 14)⟩⟩,⟨⟨⟨Z292,Z4077,Z292,Z292⟩,Z1471,Z2411,Z3527⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4157 u63 63),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1752,Z2675,Z3756⟩,⟨(R u1 Z814 1),(R u101 Z1940 101),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3916⟩,⟨Z1112,Z2255,Z3303,Z3990⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4097 u60 60),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1559,Z2482,Z3610⟩,⟨(R u74 Z679 74),Z1825,(R u37 Z2716 37),Z3789⟩,⟨Z917,(R u56 Z2030 56),(R (R Z3099 u122 122) u123 123),(R Z3937 u63 63)⟩,⟨(R u71 Z1165 71),(R u37 Z2291 37),Z3335,Z4008⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4014 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1174 71),(R u101 Z2311 101),Z3351⟩,⟨⟨(R u7 Z343 7),(R Z4102 u63 63),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1581,Z2487,Z3616⟩,⟨(R u74 Z696 74),(R (R Z1844 u44 44) u52 52),(R u101 Z2734 101),Z3820⟩,⟨Z926,Z2052,(R u57 Z3123 57),Z3943⟩⟩,⟨⟨⟨(R Z61 u10 10),Z4048,(R Z61 u10 10),(R Z61 u10 10)⟩,Z1358,(R Z2353 u14 14),Z3408⟩,⟨⟨(R u65 Z431 65),(R Z4126 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R Z2562 u52 52) u58 58),Z3660⟩,⟨(R u71 Z745 71),(R u37 Z1885 37),Z2770,Z3868⟩,⟨(R Z1019 u82 82),(R u121 Z2109 121),(R Z3183 u58 58),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z161,Z4065,Z161,Z161⟩,(R u92 Z1438 92),Z2377,Z3496⟩,⟨⟨Z503,(R Z4144 u60 60),Z503,Z503⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2619 u52 52) u59 59),Z3715⟩,⟨Z791,(R u37 Z1910 37),(R u56 Z2810 56),Z3902⟩,⟨(R Z1073 u69 69),(R (R Z2195 u44 44) u59 59),(R Z3259 u123 123),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4083,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1502,Z2427,Z3572⟩,⟨⟨Z618,(R (R Z4166 u60 60) u63 63),Z618,Z618⟩,Z1763,Z2683,Z3762⟩,⟨(R u65 Z856 65),(R u37 (R u7 Z1974 7) 37),(R u57 Z2926 57),Z3922⟩,⟨(R (R Z1128 u82 82) u94 94),Z2266,Z3317,(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1220,(R u101 Z2320 101),Z3373⟩,⟨⟨(R u71 Z367 71),Z4108,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1589,(R u57 Z2497 57),Z3620⟩,⟨(R u7 Z713 7),Z1853,(R u101 Z2745 101),Z3826⟩,⟨Z956,(R Z2061 u120 120),(R u121 Z3137 121),Z3947⟩⟩,⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R (R Z1365 u28 28) u59 59),Z2361,Z3433⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4130 u63 63),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),Z2568,Z3666⟩,⟨(R u71 Z751 71),(R u101 Z1891 101),Z2784,Z3876⟩,⟨Z1032,(R (R Z2138 u44 44) u58 58),Z3198,(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,Z1448,Z2383,Z3508⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,Z1728,Z2630,Z3722⟩,⟨Z802,(R u101 Z1932 101),Z2847,Z3908⟩,⟨Z1083,(R Z2219 u123 123),Z3291,Z3983⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4087,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1521 u14 14) u26 26),Z2437,Z3578⟩,⟨Z631,Z1788,(R Z2695 u120 120),Z3776⟩,⟨Z871,(R u101 (R u71 Z2000 71) 101),(R u121 Z2939 121),Z3926⟩,⟨(R u7 Z1145 7),Z2271,Z3322,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4039,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1234 u120 120),Z2330,Z3384⟩,⟨⟨Z386,(R Z4113 u63 63),Z386,Z386⟩,Z1594,(R u121 Z2516 121),Z3644⟩,⟨(R u7 Z722 7),Z1867,(R u56 Z2757 56),Z3830⟩,⟨Z968,(R u57 Z2074 57),(R u121 Z3144 121),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4056,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u90 Z1422 90) 92),Z2368,Z3439⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4134,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1659,(R (R Z2591 u82 82) u122 122),Z3690⟩,⟨Z768,(R u101 Z1898 101),Z2797,Z3881⟩,⟨Z1050,(R (R (R Z2143 u10 10) u44 44) u58 58),(R (R Z3209 u94 94) u122 122),(R Z3969 u14 14)⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,Z1468,(R Z2407 u63 63),Z3514⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4153,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1735,(R Z2644 u123 123),Z3750⟩,⟨Z809,(R u101 Z1937 101),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3913⟩,⟨(R Z1102 u24 24),Z2250,Z3297,Z3987⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4091,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1555,(R (R Z2461 u44 44) u64 64),Z3601⟩,⟨(R Z646 u69 69),Z1814,Z2700,Z3783⟩,⟨Z883,(R u56 Z2025 56),(R u92 Z3096 92),(R Z3934 u60 60)⟩,⟨(R u71 Z1158 71),(R u37 Z2278 37),Z3328,Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1253 57),Z2341,Z3390⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4118,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1604,(R u121 Z2529 121),Z3653⟩,⟨(R u71 Z736 71),(R u37 Z1873 37),(R u56 Z2764 56),Z3841⟩,⟨(R (R (R Z995 u24 24) u28 28) u52 52),(R u121 Z2096 121),Z3168,Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4060,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2372,Z3471⟩,⟨⟨Z496,(R Z4139 u63 63),Z496,Z496⟩,(R u37 (R u1 Z1678 1) 37),Z2613,Z3708⟩,⟨Z778,Z1905,(R Z2802 u120 120),(R Z3898 u14 14)⟩,⟨Z1058,Z2170,Z3245,(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z293,(R Z4078 u63 63),Z293,Z293⟩,(R (R Z1494 u89 89) u94 94),Z2414,Z3528⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R Z4159 u60 60),(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,Z1754,Z2676,Z3757⟩,⟨(R u1 Z819 1),(R u101 Z1941 101),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3918⟩,⟨Z1118,Z2257,Z3306,Z3991⟩⟩,⟨⟨⟨Z334,(R Z4098 u60 60),Z334,Z334⟩,Z1564,Z2483,Z3612⟩,⟨(R u74 Z683 74),Z1831,(R u37 Z2719 37),Z3801⟩,⟨Z919,(R u56 Z2031 56),Z3105,(R Z3938 u63 63)⟩,⟨(R u71 Z1167 71),Z2299,Z3336,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4015,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u71 Z1175 71),(R u101 Z2313 101),Z3353⟩,⟨⟨(R u71 Z363 71),Z4103,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1582,Z2488,Z3617⟩,⟨(R Z702 u94 94),Z1846,(R u101 Z2736 101),Z3821⟩,⟨Z935,Z2055,(R u57 Z3124 57),Z3944⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4049 u63 63),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R Z1362 u28 28),Z2356,Z3424⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4127 u60 60),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2563 u52 52) u58 58),Z3661⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),Z2771,Z3873⟩,⟨Z1023,Z2112,(R (R Z3184 u58 58) u64 64),(R Z3961 u14 14)⟩⟩,⟨⟨⟨Z163,Z4066,Z163,Z163⟩,(R u92 Z1440 92),Z2379,Z3498⟩,⟨⟨Z512,Z4145,Z512,Z512⟩,Z1712,Z2621,Z3716⟩,⟨Z798,(R u37 Z1911 37),(R u56 Z2813 56),Z3905⟩,⟨(R Z1074 u69 69),Z2201,(R Z3260 u123 123),(R (R Z3979 u14 14) u63 63)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4084,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1504,Z2430,Z3574⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4167 u63 63),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1765,Z2687,Z3763⟩,⟨(R (R Z859 u82 82) u89 89),(R u101 (R u71 Z1988 71) 101),(R u57 Z2927 57),Z3923⟩,⟨Z1129,Z2267,Z3318,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1222,(R u101 Z2322 101),Z3375⟩,⟨⟨(R u71 Z368 71),Z4109,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1590,(R u57 Z2499 57),Z3632⟩,⟨(R u7 Z714 7),Z1861,Z2748,Z3827⟩,⟨Z958,Z2064,(R u121 Z3138 121),Z3948⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4053,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1366 u28 28) u59 59),Z2362,Z3434⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z4131 u63 63),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u92 Z1650 92),Z2579,Z3668⟩,⟨Z754,(R u101 Z1892 101),Z2786,Z3877⟩,⟨Z1041,(R (R (R Z2140 u10 10) u44 44) u58 58),(R Z3205 u122 122),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4070,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1449,Z2386,Z3509⟩,⟨⟨Z543,(R Z4150 u60 60),Z543,Z543⟩,Z1729,Z2632,Z3724⟩,⟨Z804,(R u101 Z1934 101),Z2850,Z3909⟩,⟨(R Z1098 u24 24),(R Z2220 u123 123),Z3293,Z3984⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4088,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1525 u14 14) u26 26),Z2450,Z3579⟩,⟨Z632,Z1791,(R Z2696 u120 120),Z3778⟩,⟨Z876,Z2011,(R u121 Z2940 121),Z3928⟩,⟨(R u7 Z1146 7),Z2272,Z3324,Z4002⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1248 57),Z2332,Z3385⟩,⟨⟨(R u1 Z398 1),Z4114,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1595,(R u121 Z2519 121),Z3645⟩,⟨(R u7 Z723 7),Z1868,Z2758,Z3832⟩,⟨Z970,(R u57 Z2076 57),(R u121 Z3149 121),Z3952⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4057,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u90 Z1424 90) 92),Z2369,Z3443⟩,⟨⟨(R u74 Z488 74),Z4135,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2592 u82 82) u122 122),Z3691⟩,⟨Z775,(R u101 Z1899 101),Z2798,Z3895⟩,⟨Z1051,Z2145,(R (R Z3210 u94 94) u122 122),(R Z3970 u14 14)⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,Z1469,(R Z2408 u63 63),Z3515⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R Z4155 u60 60),(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1749,(R Z2645 u123 123),Z3752⟩,⟨Z810,(R u101 Z1938 101),(R u56 (R (R Z2882 u24 24) u52 52) 56),Z3914⟩,⟨Z1105,Z2252,Z3300,Z3988⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4092,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1556,Z2471,Z3604⟩,⟨(R Z647 u69 69),Z1817,(R u37 Z2703 37),Z3784⟩,⟨(R Z885 u26 26),(R u56 Z2028 56),(R u92 Z3097 92),Z3935⟩,⟨(R u71 Z1161 71),(R u37 Z2285 37),Z3331,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4044,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u57 Z1254 57),Z2343,Z3401⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4119,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,Z1606,(R u121 Z2532 121),Z3654⟩,⟨(R u71 Z739 71),(R u37 Z1875 37),(R u56 Z2766 56),Z3854⟩,⟨(R (R (R Z996 u24 24) u28 28) u52 52),(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z141,(R Z4062 u60 60),Z141,Z141⟩,(R u92 (R u90 Z1434 90) 92),Z2373,Z3475⟩,⟨⟨Z497,Z4140,Z497,Z497⟩,(R u101 (R u65 Z1692 65) 101),(R (R Z2615 u52 52) u59 59),Z3710⟩,⟨(R Z780 u14 14),(R u37 Z1906 37),(R Z2803 u120 120),Z3899⟩,⟨Z1060,(R (R Z2191 u44 44) u59 59),Z3246,(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4079,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1495 u89 89) u94 94),Z2415,Z3530⟩,⟨⟨(R u74 Z573 74),Z4160,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1755,Z2677,Z3758⟩,⟨Z833,(R u37 (R u7 Z1962 7) 37),(R u57 Z2923 57),Z3919⟩,⟨(R (R Z1123 u82 82) u94 94),Z2259,Z3309,Z3992⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4099,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1565,Z2484,Z3613⟩,⟨(R u74 Z685 74),(R (R Z1839 u44 44) u52 52),Z2722,Z3805⟩,⟨Z921,Z2033,(R u57 Z3110 57),(R Z3939 u14 14)⟩,⟨(R u71 Z1169 71),(R u101 Z2304 101),Z3337,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4016 u63 63),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1209,(R u101 Z2316 101),Z3359⟩,⟨⟨(R u71 Z364 71),Z4105,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1583,(R u57 Z2490 57),Z3618⟩,⟨Z705,Z1850,(R u101 Z2738 101),Z3823⟩,⟨Z943,(R Z2058 u120 120),(R u121 Z3132 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4050,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1363 u28 28) u59 59),Z2358,Z3427⟩,⟨⟨(R u74 Z473 74),Z4128,(R u74 Z473 74),(R u74 Z473 74)⟩,(R (R Z1630 u24 24) u64 64),(R (R Z2565 u52 52) u58 58),Z3663⟩,⟨(R u71 Z748 71),(R u101 Z1889 101),Z2772,Z3874⟩,⟨Z1025,Z2117,Z3186,(R Z3963 u14 14)⟩⟩,⟨⟨⟨Z188,Z4067,Z188,Z188⟩,(R u92 Z1445 92),Z2380,Z3500⟩,⟨⟨Z519,(R Z4146 u63 63),Z519,Z519⟩,Z1726,Z2626,Z3718⟩,⟨Z799,(R u37 Z1912 37),(R Z2832 u63 63),Z3906⟩,⟨(R Z1075 u69 69),Z2209,(R Z3262 u123 123),Z3980⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4085,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1509,Z2432,Z3575⟩,⟨(R (R Z623 u5 5) u14 14),Z1773,Z2689,Z3764⟩,⟨Z865,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),Z3924⟩,⟨(R u7 Z1141 7),Z2268,Z3319,(R Z3998 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1230 u120 120),Z2325,Z3380⟩,⟨⟨(R u71 Z369 71),(R Z4111 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1591,(R u57 Z2503 57),Z3633⟩,⟨(R u7 Z716 7),Z1865,Z2753,Z3828⟩,⟨Z964,(R u57 Z2067 57),(R u121 Z3142 121),Z3949⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4054,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1393 u89 89) u123 123),Z2365,Z3436⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4132,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u92 Z1651 92),(R Z2588 u122 122),Z3670⟩,⟨Z758,(R u101 Z1895 101),Z2788,Z3878⟩,⟨(R Z1046 u5 5),(R (R (R Z2141 u10 10) u44 44) u58 58),(R (R Z3206 u94 94) u122 122),(R Z3967 u14 14)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),Z4071,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1450,Z2389,Z3510⟩,⟨⟨Z546,Z4151,Z546,Z546⟩,Z1732,(R Z2641 u123 123),Z3739⟩,⟨Z805,(R u101 Z1935 101),(R Z2855 u120 120),Z3910⟩,⟨(R Z1099 u24 24),(R Z2221 u123 123),Z3294,Z3985⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1553,(R (R Z2458 u44 44) u64 64),Z3589⟩,⟨Z635,Z1799,(R Z2698 u120 120),Z3780⟩,⟨Z877,Z2022,(R u121 Z2942 121),Z3930⟩,⟨(R u7 Z1148 7),Z2273,Z3325,Z4003⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,(R u57 Z1250 57),Z2335,Z3386⟩,⟨⟨(R Z410 u10 10),Z4115,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1597,(R u121 Z2523 121),Z3651⟩,⟨(R u7 Z725 7),Z1869,Z2760,Z3833⟩,⟨Z973,(R u57 Z2083 57),(R u121 Z3150 121),Z3953⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4058,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 Z1429 92),Z2370,Z3449⟩,⟨⟨Z493,(R Z4137 u60 60),Z493,Z493⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2593 u82 82) u122 122),Z3696⟩,⟨Z776,(R u101 Z1901 101),Z2799,Z3896⟩,⟨Z1054,(R u74 Z2156 74),Z3239,(R Z3971 u14 14)⟩⟩,⟨⟨⟨Z290,(R Z4076 u60 60),Z290,Z290⟩,Z1470,Z2409,Z3524⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4156,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1750,(R Z2646 u123 123),Z3754⟩,⟨Z811,(R u101 Z1939 101),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3915⟩,⟨Z1106,Z2254,Z3302,Z3989⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1558,Z2472,Z3608⟩,⟨(R Z651 u69 69),Z1818,(R u37 Z2710 37),Z3786⟩,⟨(R Z889 u26 26),Z2029,(R u92 Z3098 92),Z3936⟩,⟨(R u71 Z1163 71),(R u37 Z2287 37),Z3333,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4045,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1341,Z2346,Z3403⟩,⟨⟨(R u65 Z424 65),Z4121,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1609,Z2537,Z3656⟩,⟨(R u71 Z740 71),(R u37 Z1879 37),(R u56 Z2767 56),Z3861⟩,⟨(R u92 Z1001 92),(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64),Z3958⟩⟩,⟨⟨⟨Z155,Z4063,Z155,Z155⟩,(R u92 (R u90 Z1435 90) 92),Z2374,Z3477⟩,⟨⟨Z499,Z4141,Z499,Z499⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2616 u52 52) u59 59),Z3712⟩,⟨(R Z782 u14 14),(R u37 Z1907 37),Z2806,Z3900⟩,⟨Z1067,(R (R Z2193 u44 44) u59 59),Z3247,(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4080,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1496 u89 89) u94 94),Z2418,Z3531⟩,⟨⟨Z599,(R Z4161 u63 63),Z599,Z599⟩,Z1758,Z2681,Z3759⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),(R u57 Z2924 57),Z3920⟩,⟨(R (R Z1124 u82 82) u94 94),Z2261,(R Z3315 u120 120),Z3993⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4100,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1577 u63 63),Z2485,Z3614⟩,⟨(R u74 Z689 74),(R (R Z1842 u44 44) u52 52),(R u101 Z2729 101),Z3809⟩,⟨Z922,Z2048,(R u57 Z3111 57),Z3940⟩,⟨(R u71 Z1171 71),(R u101 Z2307 101),Z3339,Z4011⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
