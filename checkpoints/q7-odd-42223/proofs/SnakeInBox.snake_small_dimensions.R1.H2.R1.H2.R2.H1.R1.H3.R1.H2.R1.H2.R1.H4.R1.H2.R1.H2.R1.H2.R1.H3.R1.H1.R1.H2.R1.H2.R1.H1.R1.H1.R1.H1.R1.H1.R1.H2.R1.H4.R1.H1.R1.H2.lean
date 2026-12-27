import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2443103 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125354526933016) (lf 57349) (lf 57349)) (lf 1368103) (lf 53331750363153) (lf 9298240007368016167084)) (node (node (lf 1433735) (lf 15435874371) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 136904298930391) (lf 2039929)) (node (node (lf 5838675991) (lf 139653278580836) (lf 5838675991) (lf 5838675991)) (lf 4501275802401721630746) (lf 9298154428528259072156) (lf 3195157)) (node (lf 990879889489084556) (lf 1630279) (lf 1876164) (lf 3342685))) (node (node (node (lf 2483200005) (lf 125354795368476) (lf 2483200005) (lf 2483200005)) (lf 57177155076104) (lf 5839151123) (lf 110621361578709332567638062)) (node (node (lf 11879456909) (lf 15435874376) (lf 11879456909) (lf 11879456909)) (lf 7583703087) (lf 6376087579) (lf 68727731888189)) (node (lf 17593863929864) (lf 4228341807) (lf 123710025195679) (lf 3326241)) (node (lf 12819112095) (lf 647245) (lf 1108016365720617126) (lf 3252619))) (node (node (node (lf 40133852209157) (lf 126455380754476) (lf 40133852209157) (lf 40133852209157)) (lf 129205167038635) (lf 414377900465750036) (lf 62129789796432)) (node (node (lf 12013707411) (lf 16107823216) (lf 12013707411) (lf 12013707411)) (lf 417827) (lf 53332555767885) (lf 69827176415294)) (node (lf 87421711769747) (lf 12819308721) (lf 53332622934048) (lf 3277117)) (node (lf 53328528744465) (lf 1925339) (lf 7047258185) (lf 1695751))) (node (node (node (lf 112711552966797) (lf 136351925076026) (lf 112711552966797) (lf 112711552966797)) (lf 270240719472721932) (lf 52232641372183) (lf 1007667)) (node (node (lf 86321931657363) (lf 125358687682646) (lf 86321931657363) (lf 86321931657363)) (lf 4228276247) (lf 139103053766869) (lf 3252619)) (node (lf 33537319477269) (lf 1728707) (lf 7181475939) (lf 3244363)) (node (lf 2617548835) (lf 15906480269) (lf 139104396091627) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 138548666662936) (lf 1204359) (lf 1204359)) (lf 843815) (lf 101553901283135817486237712) (lf 9298240007367613317292)) (node (node (lf 927837191354318982) (lf 16643981379) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 123709622493337) (lf 136905708208312)) (node (node (lf 118208171548823) (lf 139653412798566) (lf 118208171548823) (lf 118208171548823)) (lf 104466155454618) (lf 53332690034719) (lf 3227927)) (node (lf 2214846491) (lf 98531217821735768159698950) (lf 61029942616103) (lf 3277151))) (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 32438747504683) (lf 14295916691) (lf 140203907735787)) (node (node (lf 14027071633) (lf 17046683720) (lf 14027071633) (lf 14027071633)) (lf 7583703057) (lf 14832853147) (lf 68727664771132)) (node (lf 7969822190145161576596) (lf 69823216705567) (lf 140202699612375) (lf 3195179)) (node (lf 14966579355) (lf 876623) (lf 7047274597) (lf 10201653272))) (node (node (node (lf 4899086345) (lf 139649520484396) (lf 4899086345) (lf 4899086345)) (lf 1053937981860438178) (lf 117112149942421) (lf 62129386946608)) (node (node (lf 14161207443) (lf 16913129596) (lf 14161207443) (lf 14161207443)) (lf 1532083) (lf 53332555702301) (lf 140204310257855)) (node (lf 120407060603027) (lf 12752191664) (lf 123710025212113) (lf 3277119)) (node (lf 10805829785) (lf 6241787981) (lf 8121032777) (lf 14228185172))) (node (node (node (lf 253969) (lf 1597512) (lf 253969) (lf 253969)) (lf 96768634470540) (lf 51682885550102) (lf 67076786634802)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 4161159190) (lf 139103322218709) (lf 3326211)) (node (lf 2213753419977885646860) (lf 55531042054213) (lf 7181459491) (lf 3178833)) (node (lf 3615787041520735256611) (lf 778319) (lf 139104127639725) (lf 17046757502)))) (node (node (node (node (lf 1597603) (lf 10469531676) (lf 1597603) (lf 1597603)) (lf 95668720124038) (lf 132506252353681) (lf 62129856929839)) (node (node (lf 2214731785) (lf 17046683715) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 1008925627905638552) (lf 8389615707)) (node (node (lf 1253401) (lf 138555109113976) (lf 1253401) (lf 1253401)) (lf 68723570860077) (lf 69825364451415) (lf 3195163)) (node (lf 2080595991) (lf 40136939708425) (lf 495453140528414758) (lf 3228003))) (node (node (node (lf 581639) (lf 13087637548) (lf 581639) (lf 581639)) (lf 10994520702001000833058) (lf 1744981) (lf 140203773485287)) (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 16174686383) (lf 999920078253867162) (lf 2072796)) (node (lf 1269787) (lf 12819325103) (lf 8265145767599913156766) (lf 3326251)) (node (lf 8191210140627843104918) (lf 1695949) (lf 66527500755017) (lf 11543830572))) (node (node (node (lf 10201669766) (lf 12482895930) (lf 10201669766) (lf 10201669766)) (lf 33538393350187) (lf 990910679573217476) (lf 132507057660081)) (node (node (lf 46730922074131) (lf 123159530176596) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 68725718556701) (lf 140204243140798)) (node (lf 120409073868947) (lf 12349472928) (lf 123709890961617) (lf 3227973)) (node (lf 10805813393) (lf 14832771277) (lf 7449960491) (lf 15033491552))) (node (node (node (lf 647199) (lf 14227767363) (lf 647199) (lf 647199)) (lf 129754184654988) (lf 8191327264458147414166) (lf 16510501042)) (node (node (lf 14295441557) (lf 131956428636256) (lf 14295441557) (lf 14295441557)) (lf 1515673) (lf 139103322218653) (lf 3326217)) (node (lf 88521223397517) (lf 46734412128261) (lf 57181383442500) (lf 3342673)) (node (lf 3020202019) (lf 1827023) (lf 139104396091597) (lf 10201096216)))) (node (node (node (node (lf 2483101701) (lf 13892812828) (lf 2483101701) (lf 2483101701)) (lf 3288653833) (lf 5839167571) (lf 69826438324327)) (node (node (lf 5436088337) (lf 14227767368) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 1794139) (lf 8523833403)) (node (lf 18143619751945) (lf 1423205656064114732) (lf 105785658228184424664121374) (lf 3178785)) (node (lf 6375858207) (lf 360328107062231048) (lf 135255904018630) (lf 3260783))) (node (node (node (lf 1630343) (lf 116559775957036) (lf 1630343) (lf 1630343)) (lf 102816082665643) (lf 51132995510293) (lf 9372026984762365821102)) (node (node (lf 5570224147) (lf 15302516836) (lf 5570224147) (lf 5570224147)) (lf 16174686353) (lf 53332555816989) (lf 69827243663423)) (node (lf 10404224882845128286226) (lf 17114325151) (lf 53332690051153) (lf 3309873)) (node (lf 53328528793625) (lf 1794255) (lf 62129454227529) (lf 1105987))) (node (node (node (lf 24740957888517) (lf 123157785346106) (lf 24740957888517) (lf 24740957888517)) (lf 33538393350157) (lf 990910679573102740) (lf 132507124760752)) (node (node (lf 46730922074117) (lf 136353669906516) (lf 46730922074117) (lf 46730922074117)) (lf 12349489300) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 981886983952621714) (lf 680003) (lf 1013431976714698912) (lf 3227975)) (node (lf 15100813465) (lf 15906480325) (lf 15906726059) (lf 15436144742))) (node (node (node (lf 1302673) (lf 15033172035) (lf 1302673) (lf 1302673)) (lf 7449485359) (lf 9076798001593970114710) (lf 17114783975)) (node (node (lf 17044108140563) (lf 126459138850916) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 139103053652125) (lf 3244303)) (node (lf 88521223348365) (lf 97926681115943859833552900) (lf 57181383196708) (lf 3178845)) (node (lf 6778363941) (lf 62127843418185) (lf 139104127590573) (lf 13892780056))))) (node (node (node (node (node (lf 155653) (lf 126454038577176) (lf 155653) (lf 155653)) (lf 319523) (lf 62127843385361) (lf 8855504637150434525356)) (node (node (lf 1433759) (lf 15436636262) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 123709622509721) (lf 16712122584)) (node (node (lf 5838659603) (lf 131956831289446) (lf 5838659603) (lf 5838659603)) (lf 4501284809600976371738) (lf 1826911) (lf 3227925)) (node (lf 990878240020267148) (lf 56630687899719) (lf 15839568068) (lf 3162463))) (node (node (node (lf 4630683653) (lf 126454307012636) (lf 4630683653) (lf 4630683653)) (lf 57177826181128) (lf 102157552558725185994768402) (lf 110621361578709332299202606)) (node (node (lf 14026940557) (lf 16107044936) (lf 14026940557) (lf 14026940557)) (lf 3288702993) (lf 4501428942933745877018) (lf 8389607516)) (node (lf 88520954929301) (lf 4228341791) (lf 140202833862871) (lf 3178789)) (node (lf 14966595743) (lf 745549) (lf 62129454243941) (lf 3187075))) (node (node (node (lf 4899020805) (lf 131952938975276) (lf 4899020805) (lf 4899020805)) (lf 102816082649251) (lf 50583239688212) (lf 62129789796400)) (node (node (lf 14161191059) (lf 16643981391) (lf 14161191059) (lf 14161191059)) (lf 417811) (lf 68725987057749) (lf 69826371108926)) (node (lf 102815008792731) (lf 12819308705) (lf 53332622835744) (lf 3309885)) (node (lf 10625473221738958618640) (lf 1053962173398220994) (lf 66528037642313) (lf 1105999))) (node (node (node (lf 112160656195725) (lf 138550948364346) (lf 112160656195725) (lf 112160656195725)) (lf 270242368941490188) (lf 51682885648454) (lf 811091)) (node (node (lf 10268876947) (lf 126458199326806) (lf 10268876947) (lf 10268876947)) (lf 3422871575) (lf 121510733455517) (lf 3260675)) (node (lf 51129505521685) (lf 1613893) (lf 6778806307) (lf 3260747)) (node (lf 2885984291) (lf 1695823) (lf 132507057873069) (lf 16912449543)))) (node (node (node (node (lf 1335431) (lf 139648178307096) (lf 1335431) (lf 1335431)) (lf 6912532515) (lf 101553901350691461298487312) (lf 1957999)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (lf 12819243183) (lf 136903762026649) (lf 16711876792)) (node (node (lf 711652314142883974) (lf 136355548954736) (lf 711652314142883974) (lf 711652314142883974)) (lf 104466155389082) (lf 69825498701911) (lf 3277079)) (node (lf 2214846487) (lf 963883583311200390) (lf 61029808365639) (lf 3318163))) (node (node (node (lf 73735) (lf 139648446742556) (lf 73735) (lf 73735)) (lf 32438613270563) (lf 14698602707) (lf 140203907735783)) (node (node (lf 14027202705) (lf 14227767375) (lf 14027202705) (lf 14027202705)) (lf 11216124826914795126800) (lf 14967070931) (lf 8389361724)) (node (lf 7969822186296669536392) (lf 8523341871) (lf 140202699612319) (lf 3244331)) (node (lf 12819095703) (lf 876611) (lf 66528037642343) (lf 10469212167))) (node (node (node (lf 4899151881) (lf 12482797626) (lf 4899151881) (lf 4899151881)) (lf 1053944579064430763) (lf 121510599237781) (lf 132507192107217)) (node (node (lf 12013756563) (lf 17046683727) (lf 12013756563) (lf 12013756563)) (lf 1466531) (lf 68725987057693) (lf 140203773386943)) (node (lf 120409073885339) (lf 12752191648) (lf 123710025212065) (lf 3350935)) (node (lf 123705863954585) (lf 6241755205) (lf 1925227) (lf 14362001415))) (node (node (node (lf 385041) (lf 1695811) (lf 385041) (lf 385041)) (lf 129754184655018) (lf 122610110882003) (lf 2023635)) (node (node (lf 14295408787) (lf 139652339056726) (lf 14295408787) (lf 14295408787)) (lf 3355754518) (lf 123709890928797) (lf 3350935)) (node (lf 3394471143134332141580) (lf 46734143692805) (lf 106993846205060452603936802) (lf 3211601)) (node (lf 11476983971) (lf 909391) (lf 139104396091621) (lf 85772107743256)))) (node (node (node (node (lf 106663500726406) (lf 13087506460) (lf 106663500726406) (lf 106663500726406)) (lf 126455515504774) (lf 1008921229322190992) (lf 69826572574823)) (node (node (lf 3288473609) (lf 17047249022) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 1117012018962530456) (lf 8389615675)) (node (node (lf 18143619768341) (lf 139654620758136) (lf 18143619768341) (lf 18143619768341)) (lf 68723570860061) (lf 69825364451359) (lf 3244315)) (node (lf 6375596059) (lf 44535120453641) (lf 468430992672604198) (lf 3162479))) (node (node (node (lf 1122439) (lf 11543314476) (lf 1122439) (lf 1122439)) (lf 10994736874783114616866) (lf 51132995625029) (lf 140203773485231)) (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 11879686289) (lf 1810525) (lf 16980476124)) (node (lf 32437673631771) (lf 12819325087) (lf 9371954918371161129118) (lf 3178801)) (node (lf 1318945) (lf 1679555) (lf 8121032807) (lf 12482723847))) (node (node (node (lf 1155085) (lf 13893058618) (lf 1155085) (lf 1155085)) (lf 33538124898341) (lf 990910679573217428) (lf 132507124990160)) (node (node (lf 46731190509587) (lf 125358553464916) (lf 46731190509587) (lf 46731190509587)) (lf 12416606357) (lf 68725718491165) (lf 140203706269886)) (node (lf 837756402579759250) (lf 1597507) (lf 123709890896033) (lf 3293509)) (node (lf 15100813469) (lf 15906513101) (lf 7181459499) (lf 15301640199))) (node (node (node (lf 647215) (lf 14228676692) (lf 647215) (lf 647215)) (lf 1433647) (lf 9076798002144061571222) (lf 17114800375)) (node (node (lf 14295474325) (lf 136354475212896) (lf 14295474325) (lf 14295474325)) (lf 2039993) (lf 139103053717709) (lf 3195149)) (node (lf 121506840682651) (lf 55531042021381) (lf 57181383442468) (lf 3227987)) (node (lf 6778298403) (lf 1958095) (lf 139104396091565) (lf 13087473688)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 3288637449) (lf 6107603027) (lf 69826438324271)) (node (node (lf 5436219409) (lf 14362001480) (lf 5436219409) (lf 5436219409)) (lf 8781505959783715651750) (lf 6376104027) (lf 8255266875)) (node (lf 17593863946260) (lf 1423205656064114716) (lf 105785658223678075989245982) (lf 3211553)) (node (lf 3468267126628559306774) (lf 468414498119122952) (lf 135255904018598) (lf 3285391))) (node (node (node (lf 1122313) (lf 117659287601196) (lf 1122313) (lf 1122313)) (lf 129204361732267) (lf 50583239802948) (lf 9372022478413690945710)) (node (node (lf 3025491222364862709779) (lf 15435874383) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1080961229026328720) (lf 68725718605909) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 140200551866543) (lf 53332690051105) (lf 3178813)) (node (lf 18143888220177) (lf 1925327) (lf 7584161893) (lf 1597575))) (node (node (node (lf 42334217805837) (lf 125356808634426) (lf 42334217805837) (lf 42334217805837)) (lf 33538124849165) (lf 1761367) (lf 132506990543024)) (node (node (lf 46731190509573) (lf 138552693194836) (lf 46731190509573) (lf 46731190509573)) (lf 1458324) (lf 123709890978005) (lf 3195139)) (node (lf 1286173) (lf 811075) (lf 1013431976446263456) (lf 3342663)) (node (lf 15100813457) (lf 13758931085) (lf 16040943787) (lf 16107044871))) (node (node (node (lf 1433745) (lf 15033983072) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 123709622509781) (lf 17114783959)) (node (node (lf 1677910035) (lf 131956697071716) (lf 1677910035) (lf 1677910035)) (lf 34638710399003) (lf 9298167940976811344076) (lf 3260687)) (node (lf 121506572181645) (lf 125908377247941) (lf 15839568068) (lf 3195229)) (node (lf 6778298373) (lf 62128917192781) (lf 130307497500845) (lf 116558433779736))))) (node (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (lf 385063) (lf 62128917192721) (lf 9298240007368015970476)) (node (node (lf 1695903) (lf 16107044931) (lf 1695903) (lf 1695903)) (lf 4058562945784431853606) (lf 136903762043033) (lf 16712122552)) (node (node (lf 5838725143) (lf 136354877866086) (lf 5838725143) (lf 5838725143)) (lf 102816351084699) (lf 53332690034775) (lf 3277077)) (node (lf 990879889489035404) (lf 98530627489893313900199942) (lf 1892455) (lf 3211615))) (node (node (node (lf 4630814725) (lf 131951865233436) (lf 4630814725) (lf 4630814725)) (lf 57177826164744) (lf 14430150867) (lf 110621361574202983892762670)) (node (node (lf 11879456905) (lf 16643981384) (lf 11879456905) (lf 11879456905)) (lf 7583703085) (lf 14967087323) (lf 8389607484)) (node (lf 119307817394325) (lf 8523341883) (lf 123710025162911) (lf 3309861)) (node (lf 10671579287) (lf 876621) (lf 66527500755045) (lf 3219847))) (node (node (node (lf 1677860873) (lf 136350985551916) (lf 1677860873) (lf 1677860873)) (lf 129205167055019) (lf 119311307530437) (lf 508967238012370992)) (node (node (lf 10403111059) (lf 16644694136) (lf 10403111059) (lf 10403111059)) (lf 3959840803) (lf 53332555767837) (lf 572024230268092478)) (node (lf 120407194837147) (lf 12416589985) (lf 53332488618016) (lf 3326269)) (node (lf 10625756950164884652048) (lf 1679437) (lf 8121098345) (lf 1695879))) (node (node (node (lf 112161729937549) (lf 139650460008506) (lf 112161729937549) (lf 112161729937549)) (lf 97318390292621) (lf 51682885648406) (lf 811059)) (node (node (lf 117108257235091) (lf 131955757547606) (lf 117108257235091) (lf 117108257235091)) (lf 4228177943) (lf 139103053766813) (lf 3285391)) (node (lf 51131384602653) (lf 46734412161093) (lf 7181492323) (lf 3293515)) (node (lf 6644080675) (lf 663631) (lf 139104127639781) (lf 16912539772)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 6912598055) (lf 132506252353741) (lf 62129856929895)) (node (node (lf 2214731789) (lf 16912449603) (lf 2214731789) (lf 2214731789)) (lf 16040468655) (lf 136904298930329) (lf 8523849851)) (node (node (lf 963857191877664902) (lf 138554572243056) (lf 963857191877664902) (lf 963857191877664902)) (lf 102816283967642) (lf 53332690001951) (lf 3326231)) (node (lf 4228128799) (lf 1035941177349128326) (lf 61029808136231) (lf 3342687))) (node (node (node (lf 188423) (lf 102266124582956) (lf 188423) (lf 188423)) (lf 58827831877675) (lf 14430134419) (lf 132507192058031)) (node (node (lf 7674638256168252833928) (lf 14228774996) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702701) (lf 14967070875) (lf 16980476124)) (node (lf 7969822190145161576584) (lf 8523341855) (lf 140202699579551) (lf 3260715)) (node (lf 14966579351) (lf 876635) (lf 62129454243913) (lf 10470088732))) (node (node (node (lf 79791760533807327459983364) (lf 13087752250) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1053944579064422562) (lf 119311307415701) (lf 132507192107185)) (node (node (lf 1220629) (lf 17047347326) (lf 1220629) (lf 1220629)) (lf 1466515) (lf 68725718556749) (lf 140204243271902)) (node (lf 102815008776339) (lf 12752126112) (lf 123710025179297) (lf 3178821)) (node (lf 15100813471) (lf 414375151351136268) (lf 7449960547) (lf 14362402902))) (node (node (node (lf 647185) (lf 1597519) (lf 647185) (lf 647185)) (lf 1062946280693907596) (lf 122610110881991) (lf 2023603)) (node (node (lf 10537345173) (lf 125359358771296) (lf 10537345173) (lf 10537345173)) (lf 4161060886) (lf 139103322218701) (lf 3178761)) (node (lf 3394471141484863324172) (lf 55530236715013) (lf 1876069) (lf 3244369)) (node (lf 12013854883) (lf 1712335) (lf 132507057823949) (lf 94568200896536)))) (node (node (node (node (lf 872488965) (lf 10469572636) (lf 872488965) (lf 872488965)) (lf 3288653861) (lf 1080978823360118928) (lf 62129856897071)) (node (node (lf 5435957257) (lf 647240) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 1117015867454570648) (lf 8523833451)) (node (node (lf 13745439023113) (lf 139654889193596) (lf 13745439023113) (lf 13745439023113)) (lf 68723570745373) (lf 69825364418591) (lf 3277083)) (node (lf 4228112407) (lf 44535120437257) (lf 495453140528185382) (lf 3211631))) (node (node (node (lf 1237127) (lf 11543371820) (lf 1237127) (lf 1237127)) (lf 10994736881380318601250) (lf 51132995624981) (lf 140203773452463)) (node (node (lf 5570207763) (lf 15034081376) (lf 5570207763) (lf 5570207763)) (lf 16174686381) (lf 53332555817045) (lf 16980476124)) (node (lf 32437539397651) (lf 17114325179) (lf 9371950412022486253726) (lf 3211569)) (node (lf 18144022470681) (lf 1794253) (lf 7047274569) (lf 12483354682))) (node (node (node (lf 24740957921293) (lf 116560715481146) (lf 24740957921293) (lf 24740957921293)) (lf 24741897609229) (lf 972894631594852500) (lf 132507124990128)) (node (node (lf 15944596496389) (lf 126458065109076) (lf 15944596496389) (lf 15944596496389)) (lf 1507506) (lf 105180088500219139439820828) (lf 1148553160883421374)) (node (lf 981871590655615122) (lf 565315) (lf 1013431976714764496) (lf 3342661)) (node (lf 10805780625) (lf 14027432077) (lf 549499634860179498) (lf 15301927012))) (node (node (node (lf 9961593105864873607174) (lf 14362001475) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 9076770979996205891734) (lf 16712130791)) (node (node (lf 954848893111279762) (lf 138553498501216) (lf 954848893111279762) (lf 954848893111279762)) (lf 16711622809) (lf 121510330736797) (lf 3162383)) (node (lf 121506572230805) (lf 97926090784102505085681668) (lf 468429893160960036) (lf 3277139)) (node (lf 55528357404707) (lf 1712209) (lf 132507057627309) (lf 10201137176)))) (node (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1409392645) (lf 1409392645)) (lf 26390829498376) (lf 5704933395) (lf 69826438291503)) (node (node (lf 2951695242168969035784) (lf 15033172040) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 1450033) (lf 6241869907) (lf 8255135803)) (node (lf 13745371906056) (lf 1423205656064000028) (lf 123710025195735) (lf 3277089)) (node (lf 10805829787) (lf 468418346611163144) (lf 130857387475110) (lf 3309935))) (node (node (node (lf 1140924421) (lf 123156845821996) (lf 1140924421) (lf 1140924421)) (lf 102815948431523) (lf 50583239802900) (lf 1974385)) (node (node (lf 10134659219) (lf 15436734566) (lf 10134659219) (lf 10134659219)) (lf 1466419) (lf 51133398294557) (lf 69827176546398)) (node (lf 10404369013426501156891) (lf 140200551866527) (lf 53332555735073) (lf 3195197)) (node (lf 53328528777241) (lf 1794243) (lf 66527500738633) (lf 589831))) (node (node (node (lf 9887797121270329483268) (lf 126456320278586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 270242368941539364) (lf 52232641470535) (lf 1007715)) (node (node (lf 10182981044251920580612) (lf 139652204838996) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1507476) (lf 139103322218715) (lf 3219847)) (node (lf 18143888236565) (lf 1614019) (lf 1013430876934635680) (lf 3162443)) (node (lf 8264866511433774596240) (lf 15906611405) (lf 130857723322538) (lf 16107233392))) (node (node (node (lf 1695889) (lf 15301640259) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 136903762043093) (lf 16577781975)) (node (node (lf 47830433718291) (lf 136354743648356) (lf 47830433718291) (lf 47830433718291)) (lf 4501284810151336230954) (lf 8265136760400524181660) (lf 3293455)) (node (lf 720662262378037388) (lf 116561924366530) (lf 1933541) (lf 3244381)) (node (lf 55528357404677) (lf 53331750395921) (lf 139104127393965) (lf 117657945423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136349643374616) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912598055) (lf 101553310987325458780586000) (lf 9298226494919463764140)) (node (node (lf 1695919) (lf 16107724912) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 136904298930389) (lf 136905708208312)) (node (node (lf 84023517438318590189256710) (lf 138553901154406) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 104466155454634) (lf 69825498701915) (lf 3211543)) (node (lf 1302559) (lf 98531217785703672605851654) (lf 61029942616135) (lf 3244383))) (node (node (node (lf 2508919334607006007301) (lf 136349911810076) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 1400875) (lf 14698586323) (lf 132507192090855)) (node (node (lf 11879587985) (lf 16912449608) (lf 11879587985) (lf 11879587985)) (lf 62125695672337) (lf 14832853203) (lf 68727664771132)) (node (lf 6789122479188201341064) (lf 69823216705583) (lf 140202833862815) (lf 3162411)) (node (lf 12819095707) (lf 745551) (lf 57731273498697) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 138550008840236) (lf 40133852274697) (lf 40133852274697)) (lf 129205167022243) (lf 121510330785941) (lf 508967238012370992)) (node (node (lf 12013723795) (lf 16912449615) (lf 12013723795) (lf 12013723795)) (lf 3959840787) (lf 68725987057741) (lf 140204310388927)) (node (lf 102814874558611) (lf 104465954111648) (lf 123710025212121) (lf 3211583)) (node (lf 10805829789) (lf 5436448837) (lf 7584161865) (lf 14227767303))) (node (node (node (lf 112161730035853) (lf 589891) (lf 112161730035853) (lf 112161730035853)) (lf 130304007577771) (lf 47834259308566) (lf 679987)) (node (node (lf 10537312403) (lf 136353804124246) (lf 10537312403) (lf 10537312403)) (lf 4161159206) (lf 123709890928845) (lf 3293443)) (node (lf 51131384569877) (lf 55530505183301) (lf 6913024035) (lf 3342667)) (node (lf 6644097059) (lf 647239) (lf 130307900350637) (lf 17046683655)))) (node (node (node (node (lf 1597587) (lf 102265050841116) (lf 1597587) (lf 1597587)) (lf 127005338427555) (lf 132505178579089) (lf 69826572574827)) (node (node (lf 5435957261) (lf 16913031292) (lf 5435957261) (lf 5435957261)) (lf 11745452199) (lf 1117015867454570708) (lf 8389615723)) (node (node (lf 963857191810515078) (lf 139654083887216) (lf 963857191810515078) (lf 963857191810515078)) (lf 33539064438813) (lf 69825498701855) (lf 3162395)) (node (lf 6375612447) (lf 44535120453701) (lf 495453140528414790) (lf 3195235))) (node (node (node (lf 319495) (lf 11543273516) (lf 319495) (lf 319495)) (lf 58827831861283) (lf 14698569875) (lf 140203907735727)) (node (node (lf 1204243) (lf 14362001487) (lf 1204243) (lf 1204243)) (lf 132503030849709) (lf 14698569883) (lf 2072812)) (node (lf 7969822190145161560200) (lf 11732696719070832476190) (lf 9371954918371161194702) (lf 3309867)) (node (lf 14966841503) (lf 12175328519692063703106) (lf 7584161895) (lf 11543085063))) (node (node (node (lf 9664798854) (lf 12482838586) (lf 9664798854) (lf 9664798854)) (lf 1417261) (lf 121510330671253) (lf 132507191877809)) (node (node (lf 15944596496403) (lf 117661971955796) (lf 15944596496403) (lf 15944596496403)) (lf 12550824099) (lf 51132995575837) (lf 140204243271870)) (node (lf 120409073901723) (lf 104465954111648) (lf 123710025113761) (lf 3195205)) (node (lf 10805813401) (lf 14027432133) (lf 8255299691) (lf 15033171975))) (node (node (node (lf 385055) (lf 1695939) (lf 385055) (lf 385055)) (lf 129753983303820) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 34088216215574) (lf 123709890863261) (lf 3211529)) (node (lf 88521223397525) (lf 55531042086981) (lf 55531981545509) (lf 3260753)) (node (lf 97867944738979) (lf 1695943) (lf 132507057823917) (lf 102264782405656)))) (node (node (node (node (lf 1409359877) (lf 10469629980) (lf 1409359877) (lf 1409359877)) (lf 2617548809) (lf 1728595) (lf 69826572574767)) (node (node (lf 3288604689) (lf 1695816) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 1117015867454554264) (lf 8523833435)) (node (lf 18143619768329) (lf 1423171021246398492) (lf 105784551419033653416149022) (lf 3326235)) (node (lf 6375596055) (lf 468418346611163204) (lf 135805726941351) (lf 3244399))) (node (node (node (lf 1368199) (lf 13892943916) (lf 1368199) (lf 1368199)) (lf 96218878664867) (lf 46734814781461) (lf 8855513644349823500462)) (node (node (lf 1812127763) (lf 15301640271) (lf 1812127763) (lf 1812127763)) (lf 132503030833297) (lf 68725987057755) (lf 2089087)) (node (lf 50031738724379) (lf 17114325167) (lf 1843297) (lf 3244337)) (node (lf 53328528793629) (lf 1925325) (lf 66528037642341) (lf 1597447))) (node (node (node (lf 42334217707533) (lf 117660227125306) (lf 42334217707533) (lf 42334217707533)) (lf 33538393350181) (lf 990909030104334484) (lf 1085498367919390896)) (node (node (lf 46731190542357) (lf 131955623329876) (lf 46731190542357) (lf 46731190542357)) (lf 12349489300) (lf 105181121531399715726917660) (lf 3162371)) (node (lf 981886983952629915) (lf 581699) (lf 1013431976714764448) (lf 3211591)) (node (lf 123705863905425) (lf 14832738501) (lf 16040960235) (lf 15435874311))) (node (node (node (lf 1187975) (lf 14362894422) (lf 1187975) (lf 1187975)) (lf 4228259887) (lf 9076798002144061472918) (lf 16712130775)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 16711622809) (lf 139103053717661) (lf 3211535)) (node (lf 121506572230797) (lf 97926681079912863791333380) (lf 55531914428452) (lf 3342675)) (node (lf 3020201989) (lf 53331750395977) (lf 139104127590605) (lf 10201194520)))) (node (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (lf 57177826181156) (lf 6107619411) (lf 110620845065368920025317422)) (node (node (lf 10805715085) (lf 15301640264) (lf 10805715085) (lf 10805715085)) (lf 3288719405) (lf 6376087635) (lf 2072701)) (node (lf 17593863946248) (lf 1564735) (lf 140202833862875) (lf 3293473)) (node (lf 10805829783) (lf 468418346611146760) (lf 135255433986214) (lf 3342703))) (node (node (node (lf 1677795333) (lf 125355869110316) (lf 1677795333) (lf 1677795333)) (lf 129204227498147) (lf 46734747664404) (lf 62129856716849)) (node (node (lf 10403094675) (lf 16107044943) (lf 10403094675) (lf 10403094675)) (lf 483379) (lf 68725718605853) (lf 69827176546366)) (node (lf 10404369013426501148690) (lf 1144019321196232862) (lf 53332622934096) (lf 3244349)) (node (lf 53328528777233) (lf 1925315) (lf 8121032805) (lf 1105992))) (node (node (node (lf 95118293082253) (lf 131953878499386) (lf 95118293082253) (lf 95118293082253)) (lf 216197523944275980) (lf 47834326425623) (lf 1007699)) (node (node (lf 10182981046450943836164) (lf 123159664394326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228276263) (lf 123709890977949) (lf 3227907)) (node (lf 18143888187405) (lf 1630403) (lf 6913040483) (lf 3195211)) (node (lf 1335331) (lf 14832738445) (lf 132507057873125) (lf 16643981319))) (node (node (node (lf 1302663) (lf 15302418532) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 119311441764505) (lf 1144050661371723990)) (node (node (lf 2080579607) (lf 138553766936676) (lf 2080579607) (lf 2080579607)) (lf 4501284810151336230938) (lf 9298167940976811278492) (lf 3326223)) (node (lf 990879889489084564) (lf 125358017388738) (lf 15839568068) (lf 3277149)) (node (lf 10773348923200854310916) (lf 62128917192777) (lf 9298240007368016167116) (lf 123155503644696))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x240a48bc66d05a9 0x23ea48cc5b70b4a 0x246648c88f90b56 0x246e1fd84c90a89) (w 0x2476232866705d1 0x247e10686150b21 0xb9a490c10108cd 0x8242c889238cca)) (q (w 0x249e0e9834c924b 0x1ba600386eb0dd1 0xd42494c6930d49 0x17ac357492b83aa) (w 0x1b7c3d08760925b 0xb6a497c007075e 0x24ce21e8931819a 0x11e249ac3d70af5))) (q (q (w 0x1b8436f49378856 0x1bda370c0070dbf 0x1c03a86db0f4a 0x24ee0fc85729273) (w 0x24c408e493d8abe 0xb624a0c101127f 0x10442ac494381e2 0x251e07682d8928b)) (q (w 0x15f24a4c6730d09 0xbcc342494b8bde 0x7340ed8088929b 0x254615a834c929f) (w 0x1bfa4a9c4cb0a81 0x1d6c375c0750dd6 0x255602f82708dff 0xbaa4abc4b30d55)))) (q (q (q (w 0x19941754959857e 0x3cc16d495b8b22 0x1064268843c92bb 0x258626886a692bf) (w 0x396072842908a5 0x16424b1c42508dd 0xb2c00949658412 0x25a628186bc92cf)) (q (w 0x42a4b5c50b0a81 0xb5a062c1a5018a 0xb520d2c2cd01d6 0x109423a496792ce) (w 0xbd4245868892db 0x25be33a86848d13 0x114a4b8c4f70d61 0x179c2be497389d6))) (q (q (w 0x1a0e33a868292eb 0xebc37b87a50ebd 0x1854306897780ea 0x25ee19286c092f3) (w 0x259a4bec2cb05a9 0x1a1a4b3c7bf10d2 0x5524bfc67708fa 0xb2c16d49818352)) (q (w 0x160c1eb86b49307 0x3c409549858bee 0x1cb63cd872c930f 0x213642687b50025) (w 0x26263e488ad0111 0xb52439c8730025 0x1e94394498b8592 0x26362fc86ae8e53))))) (q (q (q (q (w 0xb344c7c0e305ad 0x1c463d287109323 0x131422149938e0e 0x265e20c843e932b) (w 0x218a4ccc42708a5 0xc224cdc315061e 0x684044499d866a 0xccc044499f8516)) (q (w 0x157c2d285749343 0x269634986a69347 0x2224d3c68d0d49 0xb3c00949a98522) (w 0x8f413549ab85a2 0x26be2618544935b 0x26c619b83390111 0x26a24d9c0f305b1))) (q (q (w 0x26a6184830d0342 0x142c36049b5833a 0x268619889a0936f 0x26e6291867b0da1) (w 0x26ee19d833d0111 0xeba4dec5d30605 0x184c32049bf8ebe 0x270e19282e89383)) (q (w 0xbf24e2c6610d81 0x2541cb49c78d32 0x106423249c98736 0x6a425685329397) (w 0x273e2e68570939b 0x1b6a4e8c4050c91 0x157c2b949d38f4a 0x1b643ae83ae93ab)))) (q (q (q (w 0x29c14680888db3 0xae415880888ebb 0x2766313859893af 0x166436685230715) (w 0x115a4edc62b0cf2 0x1e6c3a449dd884e 0xbc44c547498df6 0x2786254815493bf)) (q (w 0x13844ee49e3817e 0x8242da822093bb 0x16a4104821e93cb 0x27a632e86a493cf) (w 0x11241be49eb8ae6 0xb401782ea93db 0x27c608088ea93df 0xe724f9c20905cd))) (q (q (w 0x15ca4fac5c707fe 0x27e635489f78cba 0x4724fdc04b1151 0x8242c949fd8096) (w 0x28064fd812093ff 0x280e102832105cd 0x1b6c36e86f700ea 0xafc07d80ff000e)) (q (w 0x281603082708dbb 0x1b961d786e50ec5 0x7dc11247638efe 0x28260308184940f) (w 0x6f4505c04b0241 0x283e1b48442941b 0x10fa508c369132d 0x283a509c5750cc6)))))) (q (q (q (q (q (w 0x80410f4a15898a 0xda42dc8578942f 0x286e29d811a9433 0xeba50ec55f0ae1) (w 0xffc2a247618ec2 0x28861b48a12943f 0x2832511c3ff073d 0x106421e4a2581ae)) (q (w 0x46c02286dc944f 0x1e8c37a4a298242 0xba2515c0750ed2 0x6a40ac4a2d8202) (w 0x28c615d834c945f 0xe6a519c0f31055 0xb5251ac45706c6 0x1bdc03a4a3785e6))) (q (q (w 0x28e630586568def 0x22251dc1bd0a89 0x164a51ec2b3055a 0xda450e4a3f8706) (w 0x3fc07d8938943b 0x290e32f843c9483 0x10fa522c4c30879 0x19bc22a4a4786d2)) (q (w 0x19bc16d4a4985b2 0x2936200839c9497 0xb6a527c4e10961 0x1d9c1d74a518592) (w 0x294e26586a68ecf 0x109424a4a558d26 0x18a52bc45708b2 0x19e43384a5987be)))) (q (q (q (w 0x19e4315859894b7 0x297e07d811c94bb 0xb9a530c1010239 0x1e843a84a63863e) (w 0x299633184628ea3 0x1b5e3d186d7000d 0x118a533c68d0d81 0x922534c41f0a0a)) (q (w 0x1ed40444a6b8bb6 0x29be34686a694db 0x29c633c862b0b35 0xb9c4f9820111de) (w 0x29d61ff864894e7 0x1efa53bc41908cd 0x16cc4504a798b92 0xfbc4ed4a7b8b92))) (q (q (w 0x166c52e803706be 0x27ca4edc62b0cf2 0x22f43698a7d863e 0x11ba53fc3f307e2) (w 0x298a540c4a7094a 0x10dc2ba4a838402 0x106421d44378cc6 0x224156834c950b)) (q (w 0x18bc3694a879362 0x152c0ed894f1362 0x18a42f186569513 0x14060ad85009517) (w 0xd32546c1b30699 0xc7c1a64a8f866a 0x1fa44d088649523 0x195a549c31f14ce))))) (q (q (q (q (w 0x12a41844a958bea 0x191a4d5c9ab152f 0x164a54cc4050552 0x1e6c37d4a9b88c2) (w 0xcbc3a480748df7 0x2a7615082a90e93 0x11c6238866b08ed 0x11de1fa860b0c8d)) (q (w 0xcfa54fc6310d9d 0x1c62550c07b00f2 0x70c551c6f50f46 0x19b423c4aa580ea) (w 0x2aa633e85a0954f 0x2aae3e6850308e1 0x2ab629f838f08c5 0x1b3a551caa300e9))) (q (q (w 0xc2433682cf14d6 0xac44eb81430616 0x10dc21d4aaf866a 0x145428889769563) (w 0x2ace19a86d28a23 0xc1a55ac1550611 0x7b43384ab78cda 0x2abe5578a8e83db)) (q (w 0x175c2ec8ab70d9d 0xf441ee8656956f 0x2aee34686a29573 0x29b255ec241060d) (w 0xf7c1364a6d90a6 0x129436843df87ba 0x1d7c3d28794957f 0x1c4a3afc3af0c3e)))) (q (q (q (w 0x1b7e09d80070dbe 0x222560c23d060d 0x1b4a157c2b7055e 0x193e29385590c9e) (w 0x267a561c5030d81 0x130c35140a7814e 0x183c1548976933f 0x23ea562c6410c92)) (q (w 0x6c2563c5bf0b8a 0x8241104ac98a42 0x2b361b4839a9597 0xbaa36dc6db000d) (w 0x941104acf8202 0x1c4e9870695a3 0x1bec03a49d3820e 0x2b4e08084648df7))) (q (q (w 0x290c3534ad58832 0x21742d8884e95af 0x2b6e2af859095b3 0x17343af4add8c26) (w 0x27cc17386bf040a 0x249e31e8927063e 0x149c36984770ab1 0xd406244779362)) (q (w 0x27361f889cc818b 0x29aa0bac17513c5 0xcc02849e38526 0xe361af838c80a3) (w 0xe2a31dc3f30c75 0xfc4297438b86be 0x14c61f885308a5f 0x18e229ac3f10a69))))))) (q (q (q (q (q (q (w 0xd741bf463987e6 0x14ce1f8853286ff 0x18da108c0370421 0xdc109463787e6) (w 0x43601a810c8427 0x43a085c0350215 0xfb4209410f806a 0x10561f684148827)) (q (w 0xdf2027c033009d 0xfcc3ae437d86ba 0x41e01681068ebb 0x101a205c3e50815) (w 0xc41c2440787ca 0xe1e0188386870b 0x1321c4c0310711 0xd541ba404d8056))) (q (q (w 0xde61aa837886eb 0x145a28cc3e90a31 0xfa428d451787d2 0x18961f586248a37) (w 0xdda30fc3eb0c3d 0xf94204437786aa 0x18861f586208813 0x108a2b5c35b0ad5)) (q (w 0xfac311442386b2 0x270e15f89c28c47 0x27b24eac5a513a9 0x109c52749ed86ba) (w 0x29ae15a8a8e949f 0x26d249ec5a91279 0xfac3af49b5810a 0x29060168a408ebf)))) (q (q (q (w 0x26aa535ca6b155d 0x1b8c00349ab877a 0x1e37380068dc7 0x1d2373c6f900e9) (w 0x1bf403a46f58dea 0xebe3b283ae80eb 0x108a37cc7750845 0x1dcc21146fd8eee)) (q (w 0x1d963c7856a8847 0x1e0a2b5c7910ad5 0x1e8c38747738f46 0x1c9e3d187268e1f) (w 0x1bd23bac7a30f25 0x1e9437946f58f46 0x1c063d287008de7 0x1d3a39ec7a50e79))) (q (q (w 0x1e943bd474f8f4a 0x1b6e3d286da8eef 0x1d923bdc7a5137d 0x1e843ac47658f4a) (w 0x1c0e3d087028eb3 0x108a384c7a10e11 0x1e842b544238f42 0x1dbe3cd876e8ad7)) (q (w 0x1b8a3c1c79b0f31 0x1e2c38f46e38f36 0x1d4e3c587528e3f 0x1d2003c78b000d) (w 0x1e2c1d740758f16 0x1bc63a586f0875f 0x1c5a386c74b0e19 0x1d2c39047178e96))))) (q (q (q (q (w 0x1cc63a587308e43 0x4a3a2c74b0e89 0xecc009435d86ba 0xd861b080128767) (w 0x4a1dfc3bf0025 0xd7c009435386a6 0xef61de801286bf 0x4a3a5c7b70025)) (q (w 0x21bc009478b90da 0x1e4643480128f1f 0x4a3c9c8310025 0x21fc00947999126) (w 0x1e8640980128f37 0x4a3d1c8830025 0x222c00947a590ee 0x1fce3f980128f6f))) (q (q (w 0x4a409c88f0025 0x221c009483190f6 0x3e00783c28027 0xf0a008c0110785) (w 0xd5c1c243c38f76 0xe1e1ab8386870b 0xe121c4c3570711 0xf9c1c3438587ce)) (q (w 0xe261f38388870f 0xe323c7c7c50f1d 0xfbc1c5438d87de 0xd4e3dc83528717) (w 0x1d2a1afc03906bd 0x1f0c3c5474b8052 0xf0e3e283c28f17 0x1e4a3c8c7bf0f21)))) (q (q (q (w 0x1fa43cc47938f62 0x1e6e3ea879a8f33 0x1e8a3d0c7ad0f41 0x1f343d247a38fb2) (w 0x1eb63e488728f4b 0x1fca3dbc7e10f6d 0x1f9440947bb8f52 0x1f463e888308fe7)) (q (w 0x26d2009c7dd0025 0xb436e481380fe 0x8f43c780888dbb 0xd7422b48318472) (w 0x21b633782cf10d3 0x1eb2437c50b14cd 0x5441de4873801e 0x21ee337845690ef))) (q (q (w 0x4bc093847f021d 0x134c347876090ff 0x220e35586a5097e 0x268404481430615) (w 0x222e2b18668910f 0x19a2447c66d0611 0xacc44348938ac2 0x21dc18449b5855a)) (q (w 0xf741ec845690ef 0x2abe1ed8456937f 0x2b7e16882cf0779 0x11c4239867d0719) (w 0x2b8e214845095c3 0x2b961688abd001d 0x2b9e1a9878b1271 0x21e445987cf1271)))))) (q (q (q (q (q (w 0x2bae2df88ec95d3 0x2bb633c86310b31 0xb9a577c2f305ad 0x2bce15f8af1840a) (w 0xaea57ac1f90449 0xf641be4af780f2 0xe2257cc5810afa 0x88257dc3e70dfe)) (q (w 0x88a57ec20303e2 0x2bfe5208205053e 0x27ca580c2a50c91 0x24544838b03864a) (w 0x2c1615f86730cea 0x2b82583c36b0885 0x2902584c0f71586 0x8a449c4b0b8406))) (q (q (w 0x4400787b6961b 0x2bce1908af2961f 0x2b5418f85030da1 0x2c144a64b11945a) (w 0x1ac44314b058d62 0x1e2428b4b05960a 0x2c2e1028b0a9627 0x27d2439c01110e5)) (q (w 0x2c2c1734b158096 0x4400787a0962f 0x44007884c9633 0x2c7616682d49637) (w 0x270a58fc97d109a 0x2c5e19282bf162e 0x19c2590c2f30d15 0x264c0834b238596)))) (q (q (q (w 0x166a4c9c0b70276 0x443c94b258c16 0x39c0ac4b27801e 0x8ca594c1850302) (w 0x1744595c0070e5e 0x2b362e08acc965b 0x482597c3fb12ed 0x3dc4e14b3181b2)) (q (w 0xb3407382d69667 0x2cde4be8013166b 0x1fca59cc36b073d 0x1e7430f4b3b8596) (w 0xc0c13e85d100ea 0x215a59ec6990d7e 0x39c3db4b3f95aa 0x2d0e06682dc9683))) (q (q (w 0x70418e873d0ded 0x2cc25a2c1bd0372 0x107421e4b31807e 0x2d26007879a968f) (w 0x20dc42185f1164d 0xa8c02a82629697 0x107407d80ba80ab 0x2d3601f822084c7)) (q (w 0x48408d80451481 0x2d4651288a4969f 0x8925a9c5c71149 0x4825aac04b0b8e) (w 0x2725abc0450382 0x143c4bb4b59880a 0x4ec1814b5b8a0e 0x1cbc38a823316bb))))) (q (q (q (q (w 0x1ad25afc0750df6 0x4044fe4b618be6 0x2d9647488a716c7 0x164a510c5c11441) (w 0x2d9e10485a90abe 0x2da63738759070d 0x2c163588b051221 0x1dea5b5c6130d7d)) (q (w 0xfdc5ad4b6d8c1e 0xfd42ac4b6f8802 0x12d4260876696e3 0x2dd61b4857496e7) (w 0x29d25bbc28d0c6d 0x3407a4b79854a 0x2df634c89b696f7 0x10f2064c0c90ce1))) (q (q (w 0xe7a5bfc0d7098a 0x1b643b44b8186d2 0xac08e4b838812 0x440094b85805a) (w 0x8042cd4b87801e 0xca43604b89843e 0x2e3630786429717 0x2e3e20d84b50879)) (q (w 0x1af25c8c5610ae5 0xb3416d4b938c26 0x2e5e1b7877a972b 0x10fa5cccb910af2) (w 0x10742b7c6690ade 0x2e6e0f981fb0db6 0x2e6c5c88b971425 0x10fc1b986da972f)))) (q (q (q (w 0x199c16282c7173b 0x185c35f4b97972e 0x2e8634c8327173f 0x192432183fb16d9) (w 0x19a25d1c2a516db 0x2e960f98563086e 0x2e9e34c850f1715 0x2d625d2c2c51749)) (q (w 0x19a25acc0450552 0x1af25d4c35906b6 0x1dea5d5c3eb07d2 0x2dc36f4bad8aca) (w 0x2a8e55181c4975f 0x2ec60c6818f0d81 0x10f421f83cb06ed 0x1bdc3a686db083a))) (q (q (w 0x65c5c54bb38dea 0x12845d74b8b8d32 0x78c18e83008943 0x128a0f1c2c503e2) (w 0x2ebe20d84b50a0e 0x2e5a5acc1c116b1 0x2e9436d4b97971e 0x2ed65cb80d101b2)) (q (w 0x2ede20d849b0879 0x1a645d88b8b0235 0x2eee3c285169773 0xd941c48bad0cd1) (w 0xe7c1ce841d01fa 0x1d6402589fd07fe 0x1bdc3738bb30db6 0x17145c78ba9170a)))))))) (q (q (q (q (q (q (q (w 0x2ef62fc86b2975b 0x130429e83551589 0x2e3c5d5843d087e 0xc7419282fe977f) (w 0xd6420e8ba30276 0x17140de8bbf0cce 0x1bdc38886f50e76 0x2ee434c8bab1742)) (q (w 0x2c5a5d1cb8f170a 0x10fa5dfc121007e 0x2efa5e0c35906aa 0x2edc28b4ba39746) (w 0xc9451686c1177f 0x2edc2514bc38d32 0x2f1620d8137097a 0x2eac19289f31679))) (q (q (w 0x2f1e09d8b3d8d32 0x19a41b785610ef5 0x1420e8bb3087e 0x2f0a5e4c6f71782) (w 0x17143244bcb8f0a 0x4845e6c099012e 0x1dfc26b4bcf808a 0xf2c21f44d78dca)) (q (w 0xb1c5d64bd1887a 0xc72002c0050006 0x174c1808643054a 0x2f4409d877b0b9a) (w 0x2e3c5e08b7f0cd2 0x130429f4bad8e22 0x80c0f44bd387f6 0x78e09d81e317ab)))) (q (q (q (w 0x78c51283771329 0x2e3c5e086db045e 0x88a0f1c711170a 0xc0c18e82e5054a) (w 0x2b442214bd78602 0x190417f853d05ca 0x2f5c11685d1063a 0x47409081bd0276)) (q (w 0x2f4c3bd81e3007e 0x2eb433184190a36 0x17145cb8711171e 0x1415f8b851782) (w 0x1cec2e28bc1172e 0x1e2437b86f50e9a 0x1dea002cb850df6 0x197c34d81e397a2))) (q (q (w 0x2e3c5e086f7000a 0x79410f4005970a 0xfc012822495a3 0x2eb61028222972f) (w 0xffc11182810c8d 0x150a5e9c2a10096 0xdda5ebc3e507d2 0x1d34445c2c51116)) (q (w 0x2f663b386d90dd2 0xc724dec9bd0cd1 0x2f6e3a286e90456 0x2f7615082830c85) (w 0x23ea5efc3610ce1 0xfac3234be18bf2 0x2e543cc4be387ca 0xac08f4be59306))))) (q (q (q (q (w 0x159c2c94be7805a 0x2ea615f8ba897d3 0xc0a5f5c04b0441 0x18443b04bed8ba2) (w 0x2fbe36d86e10dee 0x88a5f8c0e70f75 0x135a5f9c21f0032 0x101437b44d797a2)) (q (w 0x160a5b6c64916da 0x65408d4bf58bf2 0x2fe60f9857297ef 0xb0417581150445) (w 0xcac37b4bfb8406 0xc7c3674bfd865a 0x183c20c81e297ff 0x1b0435f8bb70a2e))) (q (q (w 0xd320f1cbc11756 0x17ac41f4c01853a 0x17cc5f04c039086 0x17c40088b4897c3) (w 0x2e1a5a4c8fb1172 0x17ac2fb8b879182 0x17cc2fe8b86980b 0x1140dd8120980f)) (q (w 0x302e20685589813 0x2d22606c2a30449 0x17ac3564b49980a 0x21ce4568872981f) (w 0x1fca608c05f1361 0x304e4648011001e 0xa04515ca2b080d 0x189260ac6430c92)))) (q (q (q (w 0x3e408d4c178f2a 0xc8c1744c1981a2 0x307607f82bf1837 0x229a60fcb570009) (w 0x2f4e4638c1f17a6 0xb6c59dc2cd1675 0x78e19281e2983f 0xdbc37b8bb51829)) (q (w 0x15e414080450cba 0x2d5410f82250ae6 0x2ed615281f90c86 0xbaa610c6110c85) (w 0xafc37386dd040a 0x47c02588a68dbb 0x8940f082229847 0x309e2e488a6984b))) (q (q (w 0x1a6c34e8bd10ecd 0x7ec1124c298cbe 0x17c5944c2b807e 0x2ca6293851f0112) (w 0x2a1a616c5230ab1 0x148c249447788ee 0x19241fa85590aba 0x1a045e9890d11ea)) (q (w 0x236c404890d122a 0x229c1fa8b3897a7 0x23a458585230ab2 0xb9c51682e90432) (w 0xd3447a831f057e 0x2454463888d000a 0x2f4c15482a1053a 0x16486880911b6)))))) (q (q (q (q (q (w 0x63459cc2bf05d1 0x145e9c0ff0236 0x19e436740059012 0x11dc15d8907051a) (w 0x88c47a834d0412 0x22c0228b591362 0x1f8c5fd86e10dba 0x1f9446488c7111a)) (q (w 0x14c06c80d1121a 0x35c41480cd030a 0xd346088846985f 0x1f94464829d054a) (w 0x30bc07f8c1a9823 0x20a40c282bf1822 0x245400280cd01ae 0x16486880911b6))) (q (q (w 0x231c5e7888d1745 0x1e2437b869903c6 0x1f8c5d08bcf0df6 0xafc18041e3918e) (w 0x1cec397831d0466 0x2e345d286d7000e 0x231c44687e3176a 0x3640688ba10d32)) (q (w 0x1c8c0ff400781ae 0x1b5c11282531747 0x2fec022830305fe 0x1c15f8b17064a) (w 0x1a64463888d0fc6 0x2c5a003c0d901a2 0x5fc09880070552 0x33406b80d91052)))) (q (q (q (w 0x1e463888d03c6 0x1c5c58bb11845 0x236c48680050d32 0x2c2c17440059012) (w 0x2f24370400785ce 0x2e6c10f8a210406 0x1b9c37b86eb1852 0xafc61580070642)) (q (w 0x7c4101821e83c7 0x29044fe8bb29737 0xd3415a88471736 0xafc003831f0642) (w 0x231c5c78b5703c6 0xbfa0f1c7e3111a 0x197c5a287110276 0x265417281f70dee))) (q (q (w 0x4741128bad087e 0xfc5cb8bf30242 0x2e3c5ab81e30006 0x78e15f88c70fc6) (w 0x193e1a6864f13ad 0x28b44a2852311d1 0x2324327831f1362 0x9441814b458fca)) (q (w 0x6f4155813b05fe 0x48438887331852 0x3ec37b86f50dd6 0xb9c17482750432) (w 0x78c14e834d063e 0x2d1447a8b8f16ae 0x231c44687e3057e 0xfc50341e38c7a))))) (q (q (q (q (w 0x281e5cd86e104a3 0x1b820f1c1e31229 0xd34373829d17f6 0xafc003831f0642) (w 0x1b4c3158906974b 0x23a4111852d0412 0xd34080829d13ae 0x1140e089b1023e)) (q (w 0x2d1447a8ba50116 0x78c06880d9057e 0x2324463888d0fc6 0x1a0f1c9150fca) (w 0xd3406c831f057e 0x1a40c389d717a6 0x2324463888d03c6 0x2f0a0f1c8090fca))) (q (q (w 0x1e24090813b037a 0x1bdc37d803f0e22 0x270c07d8b3d1482 0x80c34c86c1176e) (w 0xafc19282e7040a 0x2e5c1cf88a6968b 0x2f2c04b80990db6 0x2d140228b570242)) (q (w 0x270c17380fb0406 0x22343f182bf064a 0x187a5d2c63d118e 0x1ac5ed85d10f3e) (w 0xc0c4f986bf05fe 0x4c415f8325162e 0x34406c882902fe 0x22343f180cd01ae)))) (q (q (q (w 0x2ed634c863d118e 0x78c5da8bb91749 0x202446d8863000a 0x1ac46138b050d62) (w 0x15a43344005960a 0xc9435f41e3858a 0x21f43e98976960b 0x20bc4bb4ba5916e)) (q (w 0x25da41ac8350f5e 0x1bd25dacb851782 0x1b843bd80f90c22 0x101c3b6876b0ed2) (w 0x2f625e4c6490c86 0x15e433189771832 0xa8410d85731722 0x48401f80451792))) (q (q (w 0x1dea5e5ca0b0236 0x714551871b0c22 0xb1c20e80ba979f 0x101c01f876d0dc2) (w 0x62c0c489fd023a 0x19243218099179e 0x2f6e2b18bf897a7 0x2f6c5f38bc11795)) (q (w 0xd6c2b0892e9797 0x34406c84390ae2 0x2f2e5ed8be71796 0x2fe61f283eb0c81) (w 0x130c25d84cd1796 0x2b125e5c6930d46 0x4845dc80451456 0x30465d08be71416))))))) (q (q (q (q (q (q (w 0x484221803f06ed 0xc941734c239416 0x198c05d8bd8984f 0x15cc5c885790cca) (w 0x27f408e803f0436 0xaa4551818b0312 0x2e145e08bd30542 0x2e5c1bb40bb97b6)) (q (w 0x19043338bec9853 0x1da41bb8407087e 0x6540c886d70e9a 0x2f241508bb31832) (w 0xfc08d8a0b17ce 0xc0a5e4c121008a 0x7a2617c1950322 0x101c324821b0432))) (q (q (w 0x184461786f50ed2 0xb142b4822f0baa 0x46c5058be71792 0x1892308c121008a) (w 0x86433183850b26 0x192421f89970542 0x1d3420383770c82 0x1b643ce87570ed6)) (q (w 0x304430883af0ef6 0x484022803f1416 0x2f2615e82da8c23 0x30461ac83550875) (w 0xa84154819512ed 0x80c5fd82e705d6 0x14fa5fdc7670dd2 0xbb2618c3e507d2)))) (q (q (q (w 0x30ce0c5811d0432 0x6260c681890605 0x2f4c5e785d1058a 0x2f3e5fc8b850c86) (w 0x2f4e15480990c91 0x71261ac4cd0d45 0x174c36b81890e32 0x10d43348bfb0ad2)) (q (w 0x30d43518bd30976 0x3443498ba90626 0x3345e489ef01b2 0xc8c37086dc8313) (w 0x18422e9c2bf000e 0x2fe45e08c351796 0x184634986a30976 0x1b7640f80e70fa1))) (q (q (w 0x1c191832112ed 0x28a238cc045007e 0xfc45588710f8e 0xa843244c378242) (w 0x6e429e89771873 0x1d8e3b184d49877 0x19a419086eb0df9 0x3fc01f8569000e)) (q (w 0x48461b80fb0202 0x22ac43887c70236 0xbaa37ec3ad057e 0x1afa61ec11d0432) (w 0x30ec0904c3f8c1e 0x2d5c26384b70e32 0x30ee34986a3057e 0xe6a5d6c2a11759))))) (q (q (q (q (w 0x3fc08f4c418096 0xb2c3d64c438372 0x33416d82cd188b 0x1f9c4488976988f) (w 0x312e30d86be9893 0x2ee45a24c4d864e 0x10cc15f8668968b 0x2f62627c5610ae2)) (q (w 0x145c20c899701fa 0x46c09086c1007e 0x2ed40e283271416 0x1e143b387211772) (w 0x106c21d4bb98ef6 0x314604b812097b3 0x2d762e8871116b9 0x4a629cb950fa1))) (q (q (w 0x315616d82cd0596 0xaaa62bc2cb0f31 0xc941814c598e72 0x270c07d8bc698b7) (w 0x2d5c37d8715057e 0x31345d388ab0f8e 0xc945f686be978f 0x3340bf8131057e)) (q (w 0x22625e3c81b178e 0x14ec5f6c1210096 0x2d5c37583270d82 0x31365d388ab0f8e) (w 0xc0c03582030465 0xafc1928b3d05ce 0x3134066817f0262 0x206c5e387670e62)))) (q (q (q (w 0xc4418984c7096e 0x1f1c34986a50d46 0x2cf65d388ab10e2 0x18425e3c2bf13e5) (w 0x130c61a8bb917a6 0x313634986a30976 0xb6c62ec2cd0f75 0x316a62fc1df17e2)) (q (w 0xb2c3dd4c61857e 0x319616d82cd18c7 0x319e1b981fb1425 0x31a616682cb1099) (w 0x183c15082310ba9 0x19a2118c561171a 0xb6a635c41d0586 0x46a636c0cd18d2))) (q (q (w 0x25da637cbb101fe 0x2e7e3bd8bfd173e 0x11e2638c2e50445 0x20444bb4c738702) (w 0x158c3704c758f56 0x18a43664c778ec2 0x2ec21c857098f3 0x1a941898bcb0ac2)) (q (w 0x1a8c26684bb0986 0x30ca5e5cbf90d26 0xa841a68aa3063e 0x18445e98bcf053a) (w 0x130c3528313170a 0x1a4c35184cd0976 0x1b6a5e7c3ab17f2 0x78e1d586f703c6)))))) (q (q (q (q (q (w 0x130c352818917cd 0x62634986a317f2 0x1a610c2a11841 0x78c5e48c338646) (w 0x1b5c5d141e38756 0x309463dc2251747 0x30840f180450552 0x34406c84350312)) (q (w 0xeac5e58bcf019a 0x1a4c35186a50622 0x198c2c94bcb97f2 0x189410c843f179f) (w 0xfc320864906ee 0x27f408e8385080e 0x1bc0c7818b1396 0x1dac3ca874d038a))) (q (q (w 0x2ec5e987570e36 0x1844626877b0db2 0x1a941898b851782 0x1a8c26684bb0986) (w 0x2fea05dcbf90d26 0x2fe43b386e9058a 0x34406c81891752 0x133425d8bcb0176)) (q (w 0x175205dc6930d46 0x8bc1c285930c46 0x2ecc4cb82030ad2 0x1d543cf803f06ee) (w 0x1bac0908a0b0eb6 0x2e141d583a91546 0xea415f8c328313 0x62c505422f8756)))) (q (q (q (w 0xc84003461193fa 0xeac1d482bf0c47 0x2f2e4a289b0932f 0x2d1460e8af30311) (w 0x6265c283ab0752 0x7fc39180fb0dad 0x29cc4784b458756 0x228c4ed88a094e7)) (q (w 0xb9410488a914e6 0x2e5c21f839f0cce 0x88c1128c25168a 0x1e145ae86be93b7) (w 0xafc5e182e501f6 0x26404b822313b6 0x1a4022811d0242 0x6265c28c4f0312))) (q (q (w 0x1ef24edc5610ae1 0x29ce018802b0736 0x78e1d4899703c5 0x8944de829d1521) (w 0x1c8c38981ff0276 0x19a42b486d70dc2 0x1a402282bf0756 0x10d44ed8a7303c6)) (q (w 0x33406880d90872 0x1cc31141898312 0x2ca44a241e3857e 0xeae4a883371362) (w 0x22cc45f88171196 0x2ed441a83e30f86 0x78e5e08c1d03c6 0x2e140f18bab1771))))) (q (q (q (q (w 0x8920f1cc671782 0x25c163841d0ade 0x1143b081210dc2 0x2f6c63381e300da) (w 0x22fa0f1cbc1170a 0x2ed45d288351296 0x15a660e82bf1406 0x10fc33382e50605)) (q (w 0x7fc0018b970276 0x309411282230466 0x1cbc3928715012e 0xebc372811d0242) (w 0x1b40358069008a 0x78e5e081e30ad2 0xf941f383971129 0x79438c82208ad3))) (q (q (w 0x1b84162866903ce 0x2ea453985690ec2 0x34406c8439086a 0x133405d818903c6) (w 0xc4418984c30976 0x2ee34986a50d46 0x626349831312c1 0x78e1408279043d)) (q (w 0x79e163841d0cd1 0x1eb205dc0bb0009 0x3fc551456f81ce 0x1bf2311c2a1187a) (w 0x1bf65ab86490a7a 0x1c54389c13b1379 0x1c6637386fb0846 0x3fc07d8101063e)))) (q (q (q (w 0x1bf414e8c3d069a 0x12dc5ab8c3b1842 0x1a8c45588710f8e 0x1a4c35282bf0626) (w 0x1c9601f811c8dfb 0x8be37d822f01fe 0x20d60228bd30241 0x308426a822f0efd)) (q (w 0x8be41a83ad074a 0x48418f803f000d 0x188e14e8623069a 0x3ec2e98b0b15a1) (w 0x174e090811b007e 0x9cc5d08b2911b9 0x127433485d31546 0xfd41e485590ec6))) (q (q (w 0x20d411786230c92 0x21c43e386fd11a2 0xc4c40d86a31156 0xc4441c8c1d057e) (w 0x22b43e486930d4a 0x1c644bb422f988e 0x1a4c25b8b57098e 0x108c3878712893b)) (q (w 0xe9426a877d0ef2 0x1e0c3c444d5875a 0x174e24d85170c3e 0x26c446e86c10d7e) (w 0x135461b8aa30116 0x21c43e38693093a 0xc7c45587c9115a 0x1afc26a85d2893b))))))))) (q (q (q (q (q (q (q (q (w 0x26c446e8b3d0d82 0x1274066818500be 0x27cc07d8203040a 0xc7c51682e905ce) (w 0xad415f8c1d069a 0xc4418988391036 0x22b434986a50d46 0x2ec11788d70f92)) (q (w 0xacc23b40bb800a 0xc941a6880b053a 0x8be3fc87a9063e 0xc0c24ec0b70275) (w 0x2fc416581ef044e 0x1e9c37d871518ca 0x2dc226ac7eb0fee 0x202c3fe86410a46))) (q (q (w 0x30bc5c581050ba2 0x183c40545d3857e 0x22c154864308ee 0x8bc15f85d309aa) (w 0x127223bc7f90f52 0x1cc41198303185e 0x80423b87670e2e 0x1ffc11782e905ce)) (q (w 0x1a8c62f899f0976 0xc4c3f587f70fe2 0x1fb461a8af3057e 0x1e32117c6930622) (w 0x106408385170e1a 0x249c5c5866903ce 0x1ffc1d5880b0d82 0x1a8c4cf84bb099a)))) (q (q (q (w 0xba43fb87f10d26 0xafc15a834d063e 0x15020f3c7f90f52 0x201223bc18b032e) (w 0x1fb43f5822f03ce 0x1a943fd83110626 0x2ee00280bb0d26 0xd2c1a882b31361)) (q (w 0x140c2918b3e83cf 0x127609e8262845f 0x192410c818d05d9 0x3fc203811d0236) (w 0x31b441a86fb0c22 0x1a8c25d83af1842 0x30d4428884b0f66 0x1d043a1876f133e))) (q (q (w 0x1356127815b062e 0x135440784d10d45 0x116c1c4839c89ab 0x213c1fa84930096) (w 0x140c30c85590aae 0xeac4328a670d7e 0x12ec26688590dca 0x212c34086a3133e)) (q (w 0x1ed43f7885510a2 0xad41a6831f10a6 0xc5c39f87410eb2 0x135442f824f02b6) (w 0x213a1d5c8550fde 0x110c333800706d6 0x35c2688c09087a 0xd3418f83ab101e))))) (q (q (q (q (w 0x212c26a885f056a 0xeae3f7885510a2 0x2ff450380d11069 0x183c533877b0ec2) (w 0x1564281822f10ca 0x130c25d83f510b2 0xa9435186490c86 0x214442587b3186a)) (q (w 0x174e2b0893a89ab 0x1ed41178bcb0c9d 0x27f4614461190a6 0x281c20e80fb087e) (w 0x149459f46238ea2 0x51456446fd8a06 0x10344fe8b1b01ee 0x275c37e8559109e))) (q (q (w 0x1c3e42987b5069a 0x1c4e02583810739 0x124c1fa867d0b32 0x15642ab885d109e) (w 0x1afc281860b0c32 0x2c6a38bc7ef0d82 0x5fc2ac83d5028a 0x275c06686fd030a)) (q (w 0x1c5c18f834d0e1e 0x267c42c861110ca 0x135442f86810b96 0x1ed442988550fde) (w 0x31bc24e86e88dfb 0x15e4332843906e6 0x12765ed81f90ae6 0x188c151829f1769)))) (q (q (q (w 0x1a311c76118de 0x1ba415182c117fa 0x188c06880d9140e 0x184438a8865093a) (w 0x1b943b3877b0ec2 0x267c25d84cd10b2 0x214442587b30d46 0x203c37e84d510be)) (q (w 0x21541d5882d062a 0x77c42643ab8fde 0x2a1c39f81410dc2 0x1ed4127805f062e) (w 0x203c42587b310a6 0x281c1e387608283 0x2bf224ec2a50c92 0x1d3437483770096))) (q (q (w 0x24e226ac6d90ece 0x4641758afd040a 0x15140dc81c10226 0x216449d84d5078e) (w 0x20b424e885f0c22 0x203c0c2817f0282 0x33406b80d101b2 0x1a4421e843b10ca)) (q (w 0x197c350868d0d1e 0x141d586610cba 0x2154428884b0f66 0x18920a0c0bb0fde) (w 0x182c15086d314fa 0x15641fa86410c92 0x1844117879d10be 0x130c2668859075e)))))) (q (q (q (q (q (w 0x1984347869110ca 0x212c35289a70d56 0xacc4aa422f90a2 0x50411788548757) (w 0x2ee05d87ef000a 0x1e8a0a0c3630b01 0x227a117c82301ce 0x130c353449d9296)) (q (w 0x1a92308c69309ab 0x127441986238622 0x17142e485bf1146 0x127600280bb0d26) (w 0x1a862df85c9113d 0x10bc37ec2cd0ce1 0x17b42ef8b1a885f 0x172424e884e8e1f))) (q (q (w 0xc8437340bb8176 0xafc581449d8646 0x1c661928b7c8e2f 0x190c20283fb12f1) (w 0x173433447318c92 0x10140e089ae8ef3 0xb3416587b68efb 0x1e0e07382da8eff)) (q (w 0x1ed64068b350f25 0x10ea3e4c4bb0d4d 0x170441ac5710cc6 0xad41a8492786d2) (w 0x1a1433b849092ab 0x29024bcc68b0923 0xbac11181f70546 0x16d410489e515fa)))) (q (q (q (w 0x142c35e49978096 0x182c5ff82e6935f 0x1b3a4dec2090b22 0x19742b84a038c66) (w 0x29f61798b1e94e7 0x2a52543c0f114a1 0xbb215bc2b7081e 0xb0c36d4a958202)) (q (w 0xa944f34ac98582 0x91c0f74ad183f2 0x2c7e33086be9607 0x2ca601f80d50241) (w 0x1142063c0c7021d 0x67c0854b3d86fe 0x1bfe37f8384967f 0x1bfa5a2c2f30d0d))) (q (q (w 0x1bfe2c8858f040e 0x2d761c287590ec1 0xc225b8c1eb0491 0x2b025dcc2d1028e) (w 0xa3c5b84ac1859e 0x2f0e3ab838496e3 0xa5c3674bcb8db6 0x1c2c0834bf1852a)) (q (w 0xbac17386e3032a 0xb34165835c97f7 0xdfa524c2d91492 0x1a2a5ffc45307ae) (w 0x6f408d4c29891a 0x30ce2128670985f 0x287261bc0eb1099 0x10c457c4c3b8b4e))))) (q (q (q (q (w 0x311e1048ace987b 0x1ac2626c65f135d 0x171c3234c4f89c2 0xe0c2c74c5f87fe) (w 0x31b620c846298cb 0x199c0034c7d8706 0x32061c0846898ff 0x196c329828d0c75)) (q (w 0x28b43338464851b 0x10145974c838202 0x321634b86bc965f 0x163a643c4e108a5) (w 0x3dc2384c898cc6 0x32361b383969917 0x1142647c69712ed 0x1a546474c91884a))) (q (q (w 0x6b405e810a991f 0x150a649c47508de 0x17dc1be4c9587fe 0x168264bc5810afa) (w 0x19743514c998c56 0x327606684529937 0x254a56ec5a315b9 0x17641264c9f837a)) (q (w 0x16b44e04ca184d2 0x183c4bb4ca387fe 0x1a3c3524ca58c2e 0x32a61b18456994f) (w 0x25da655cc9b0ae1 0x14fa656c50d0a0a 0x12143454caf87fe 0x32ce24d875e9963)))) (q (q (q (w 0x1a9a65ac4b70ec1 0x32e625b8cb78d22 0x47a65dcac905d5 0x34408e4c7198e2) (w 0x34406c86da997b 0x2f22660c11d197f 0x3cc4b94cc3819a 0x4041c18a7692e7)) (q (w 0x331e3338466998b 0x1bda664c20905d9 0x130c2a04ccb9592 0x333e20b8a44999b) (w 0x10b408581ab0da1 0x3346291846f08e2 0xe0c233866705d5 0xbcc4a44cd38202))) (q (q (w 0x335e0d6810a99ab 0x32a266cc2170239 0x80c49c4ca98966 0x14545334939840a) (w 0x33761fa865899b7 0x1b4a387c8530e1d 0x253c31786570a9e 0x3386317865499bf)) (q (w 0x118a671c1450961 0x2442a14ce5979e 0x6bc3674ce7812a 0x33a631586790d9a) (w 0xde2539ca730d49 0x2543244ceb8036 0xf6c1be4ced8126 0x21842e4884e99df))))))) (q (q (q (q (q (q (w 0x71c0444cf194fa 0x178c1264cf383a2 0x1aca126c27104d2 0x164267ac4f90be2) (w 0x1b9a67bc27904ea 0x15142a0809b0332 0xcdc3674cf984ee 0x1d341ba4cfb8c6a)) (q (w 0x141455646d78dae 0x12e4283853e8a0b 0x32de25f8cb699fb 0x31da67dc67919f5) (w 0x141c2a04c778ac2 0x19942b94cff8972 0x340e33185709a03 0x290c3514d05887e))) (q (q (w 0x336666c82ea9a0f 0xd7c01a867b126d 0x200a49bc3bd0f4a 0x263a684c9f3145a) (w 0xcfa4c7c2cd05e2 0x20aa685c085010e 0x12c2686c8650626 0x2b0e20b865f1586)) (q (w 0x2c3a687c4c31a0d 0x344646285f10bc2 0x23142f285f7161d 0x163c32e86bc9a27) (w 0x15f268ac3830a16 0x206458c4d178bae 0x2c6616483089033 0x1682027c04f0259)))) (q (q (q (w 0x147c3684d198c4e 0xafc19282ee9a37 0xfcc1f886cc85df 0x157c2d185729a3b) (w 0x348628786c09a3f 0x1b3a691cbfd0dee 0x349e19b8d258c5e 0xd72694c2910491)) (q (w 0x34ae229845101d6 0x34b63cd80e71041 0x119a697c68d16d5 0x132c2a24bcf979e) (w 0x2ffc22a4d31837a 0x1b340d7853097ff 0x11b436641af8d9e 0x34d61ff8d309a67))) (q (q (w 0xd441a4833719e5 0xf4c05484129a6f 0x1af269cc6550cb2 0xdb44974d3b8d1a) (w 0x10041cf4d3d86ce 0x169c2af8a3e9a7f 0x35060a38182947f 0x28526a1c4010a85)) (q (w 0x184c68a4a1581ae 0xe41c545ad8b5a 0x35162f286ae8717 0x2d76285850716b9) (w 0xc32644cc8908cd 0x341e088771a52 0x239a43bc15105a2 0x1e62694c8d9084a))))) (q (q (q (q (w 0x1e626a3cb3512fa 0x35264668011001e 0x22a46a5c20919a5 0x2ffa6a6c2f51016) (w 0x353448b4d4f81e2 0x19dc47586751212 0x40461746738ce6 0x35362f486ae985f)) (q (w 0x35246a8c5df0af9 0x3556120830c9aa7 0x2dd62af85a716e9 0x332e022803f1995) (w 0x5fc6abc1470f31 0x218653e88609ab3 0x18a1c6c0390719 0xb246344a7d87b6))) (q (q (w 0x2b6656c886098d3 0x2c6a587c8c5161d 0x20dc5934b1b90a6 0x2f865f08c02964f) (w 0x301a601c5e51809 0x3cc2b74c058bd2 0x301e2f5857a8adf 0x2d2a409c0791025)) (q (w 0xc457d4b4b980a 0x2ebe34b8bae95f7 0x2c0a3c1c2cd0f05 0xb444364b03859e) (w 0x98e161826290db 0x29523e4c6910f91 0x205c63a4a558626 0x31264658c4898eb)))) (q (q (q (w 0x2d7236bc3550dad 0xfa45ad4b5d87d2 0x2b9e3a58ae696b7 0x144234ec69d1789) (w 0xd6463f451187d2 0x24e60178938978b 0x2cba63fc3e91959 0xfac6524b2f87ca)) (q (w 0x2dbe1f48b6e994b 0x332a656c3551a79 0x171c5bc4ccb8056 0x2f762dd8bdc9a7b) (w 0x141267ccbd719f1 0xfac5f74505883e 0x1cc65f1873097df 0x2b125f1cbe31829))) (q (q (w 0x2eac5cf4ac597f2 0x2ece5e08bb2973f 0x180630083b70c11 0x18261f783f30b39) (w 0x305601b80390b39 0x98a43bc00910ed 0xd5c5ae426381a2 0x356e0238a4c96bb)) (q (w 0xb5a5f1c02f17c5 0x357633680ed05e2 0x17726afc14b0961 0x358612085e30c4e) (w 0x358e2fa85e31825 0x2ffa592c2011649 0x2bd26b2c4251926 0x27144f94af58b82)))))) (q (q (q (q (q (w 0x35a60668a509acf 0x35ae02686f10eb5 0x35b62f685df1825 0x1aaa6b7c04b023d) (w 0xb244ae4d71898e 0x35d616582d69ae7 0x1ac26bbc5e10d5d 0x12cc55d4d7989ca)) (q (w 0x35f62ec83069af7 0x35fe369867b0a61 0x9a26c0c14b0611 0xbdc6144d838472) (w 0xd2c15c89b09853 0x9141834d8586a2 0x1d43ce42458662 0x362663482da9b0f))) (q (q (w 0x7046c5c045023d 0x1b0414186bc9b1b 0x364631486d29b1f 0x34126c9c87b05b5) (w 0x36562de8d0586d2 0x140c6cbc31f14cd 0x366e02880ac9b33 0x367632c83d30ca9)) (q (w 0x10f26cfc23704d1 0xcc41854da1882e 0x369619a83069b47 0x319a5a3c0d1168d) (w 0xb2416b4da781b2 0x60c04f80649b53 0x1245264dab82fe 0x36b61ee86b0949b)))) (q (q (q (w 0x17ec0084daf8d5e 0x17f42f480109b63 0x2c02f89a09b67 0x36de0808d6e9b6b) (w 0x2b026d8c5e71b61 0x26d41344db59b6a 0x36d6005823d1b6a 0x23626dcc2050c49)) (q (w 0x88a6ddc8d30b7e 0x2f044384dbd8096 0x1b045d8849b194a 0x7ec1b985789b7f) (w 0x3b416e4dc18b76 0x37166a588a29b87 0x15626e3cac71215 0x426e4c1d309e2))) (q (q (w 0x309a6e5c4f909ca 0x19e468e4c27857e 0xb0c07d82ea9a3b 0xfc41f98ab29b9b) (w 0x20644ae88ac9b9f 0x269c35183150986 0x1a341dc83bb0762 0x74c2ac4dd1916a)) (q (w 0xc542598dd39032 0xfc41d889a70d46 0x1a341dc83bb07da 0xbdc6584dd19ba2) (w 0x375648b86849963 0x2d9a6ebc0b105d5 0xbcc6ea4dd98706 0x2c6c1648dd09bb7))))) (q (q (q (q (w 0xeec1d88209184e 0x19b46e84ddd8772 0xfcc6ee88bd0b32 0x188a6e8c83707de) (w 0x373c4298ddd8d26 0x232441b8dd1119a 0x23041dc85ef1806 0x182650b86089ba3)) (q (w 0x182250bc9d51171 0x22e441b81f90b7e 0x182450b88bc8c13 0xa7415a883703f2) (w 0x22e41f683f30cb2 0x376c46288c11ba2 0x29fc15f88528c13 0x374c45a4a179b9e))) (q (q (w 0xfc41d8899f09a2 0x12cc1dc83bb07da 0x22c46db87f894ff 0x156423d84890366) (w 0x36de1f683f10aaa 0x36da668c67b19a1 0xda42bc4db789d2 0x22f41008aa89b9f)) (q (w 0xfbc1f989f305ce 0x374e22f85929ba3 0xc246efc17505b5 0x13f26f0c2c9010a) (w 0x251e16b894701e2 0x194a6f1c0bf05b5 0x182446083ed07e6 0x132c18a8a6e8c13)))) (q (q (q (w 0x374451688b09183 0x7ae0f582109bcb 0x1e3a6f3c98b10c1 0x37a651b82cb059a) (w 0x1ac24d9c2c91365 0x73c1a34deb9bc2 0x59c0b085409bdb 0x2b761048adc9bdf)) (q (w 0x225a6f8c2f11285 0x1fe244bc8c91b6e 0x342c6f2834b05e2 0x1adc17c82bf064a) (w 0x36de17882d49a17 0x3784333831f1ba1 0x35c513843d1162 0x20641648db70ff2))) (q (q (w 0xeec1f883ed1b92 0x1ac425983b10772 0x225e4648897115a 0x1fe250bcd1d142d) (w 0x342c19281d91bca 0x233444b8853057e 0x1b4c4664897942e 0xfcc50bc31f064a)) (q (w 0x34744664d0b87e2 0x374445e88b116fa 0x22d415f8d0b13e6 0xbc44a34b7d912e) (w 0x251e16483b90762 0x2b2445c81fb1a01 0xaa441b8d23131a 0x141c30b8b6d054a)))))))) (q (q (q (q (q (q (q (w 0x19844e286bf0a1e 0x21ac3e083e31bca 0x231430485c5116a 0xfc455988cd1bd2) (w 0x1ac44a387f907e6 0xee41d88b7d1636 0x225e46488970776 0x232444b831f1bd5)) (q (w 0xee41d88b7d1636 0xfcc55448978776 0xaa46df48b987de 0x334111843d0242) (w 0x3fc16d8c351996 0x80421282ed115a 0xfc433e88b908f2 0x21ac3e083ef07c6))) (q (q (w 0x2dac45e8de50cce 0x1a342e286bf0c2e 0x18246f488c5112e 0x22d46ef855887c7) (w 0xd0c1f188b110de 0x225c04283ed07e2 0x2334164898b063e 0xf8e3fc80c5066a)) (q (w 0xb6c0b788311461 0x21c042807d1772 0xc1c304863d0f8a 0x134468340878592) (w 0xfbe44b83ed81ae 0x554304c0bf14a1 0xee404280870f83 0x24e4175408787c6)))) (q (q (q (w 0x5640658de287c7 0x21e1dc8085010e 0x384435c2f105b9 0x21417c815702b2) (w 0x2c6a0abc0870772 0xee41d8815714a2 0x21e04380ed0776 0x1f02458c0ed10d5)) (q (w 0x55c58d8085010e 0x21e1dd83b90762 0x20620abc4d30d55 0x39c3fc88ad07de) (w 0xeec1d880e301d6 0xfbe16682db0772 0x37923e0c6050af9 0x25f417887f9142e))) (q (q (w 0xfbc1f883f30f1e 0x22b21f8c853057e 0xc321f9c95d14fe 0x20c41f882c9010e) (w 0xfbc3e2808500fa 0xfcc351407d87e2 0x1a3435283151032 0x21c164899d119a)) (q (w 0x1f441b889707e2 0x1f61d883b90776 0x11e2042c38308c5 0x1a6458240878216) (w 0xee622d84948763 0x13dc27084f31031 0x13d42718c128777 0x150a1f7c8db1052))))) (q (q (q (q (w 0x24321f8c5410792 0xfce5f088470bde 0x1e3e1e084e107dd 0x1eda3e2c5bb0ae5) (w 0x1f404447f983de 0x20c603e89a08113 0x253a41bc07d1351 0x1f44eb485380fa)) (q (w 0xabe03e82ae912f 0x29aa456c07d1525 0x1f454448b580fa 0x22f603e89b09173) (w 0x29a462c07d1375 0x1f400840a780fa 0x221e03e88868023 0x28f2464c07d1369))) (q (q (w 0x1f457248cd80fa 0x3e03e800e928f 0x79a327c07d0c9d 0x1f467941e780fa) (w 0x268603e8cde929f 0x34da4d4c07d1b09 0x1f46d849b180fa 0x26ee03e8db2936b)) (q (w 0x372a4ebc07d1b69 0x126c28d407d80fa 0x335c2374a178a8a 0x29ae16887d0947b) (w 0x47a53fc5031929 0x26344194a89832a 0x13944394a93914e 0x20aa559c6b10bd2)))) (q (q (q (w 0x11d2572c8f709e2 0x228a582c0350072 0xe6a5bec5c90b8a 0x443c84be195f6) (w 0x36bc2708b0e99af 0x443d14cdf8d62 0x25444204cf3801e 0x3c008835c9a17)) (q (w 0x1f4268ec37b0786 0x1e9269bc00f0022 0x19c26c2c00f0022 0x13846a4442d885a) (w 0x34742c04db189e6 0x10c41dd83ee9b67 0x36fe1e583969b6b 0x2c3a6e4c4f31a6d))) (q (q (w 0x16826e5c4e509f2 0x170c1cb4dd18c62 0x37962728d489bc3 0xc7c30585030da5) (w 0x37ae1c58a5c9bd3 0x357a6f9c0ab0ca9 0x443cd49ab9356 0x3c3dd4df5801e)) (q (w 0x37e66e588269bef 0x2c3a6fdc5290d99 0x2c3a6fec5ed0bbe 0x37fe42285f50bc6) (w 0x222700c3f5073d 0x1b52701c1d50392 0x14b43684e058a52 0x38262f385829c0f)))))) (q (q (q (q (q (w 0x37da705c3890735 0x38362798df78022 0x357a707c0eb17bd 0x1d7c35e4e11884e) (w 0x21bc46d4e139b1e 0x385e07187b69c2b 0x283a70cc37d180d 0xdfa558c3691562)) (q (w 0xf5c70c43db87b6 0x386e0f986e09c33 0xb40188a770f95 0x2da61f38b6894ef) (w 0x1e7c26c83ad0c3d 0x6fc6a147818f02 0x38760718bde9a87 0x387e016803108d1))) (q (q (w 0x3522710c3831029 0x142c2314e2389f2 0x38961ab835910ea 0x3792713cce70449) (w 0xd844344de58bc2 0x1084058846690d3 0x38ae3ca86209c53 0x1192716c09b0a85)) (q (w 0x2ab45424e2f8a16 0x339c1114e318832 0x38d60ca84649c67 0x210a71bc22703dd) (w 0x16b641d88330b5a 0x4aa71cc41708a5 0x19745c9412b8066 0x1dfc16d4b938b22)))) (q (q (q (w 0x38f61b489a29c77 0x164271fc66d05b5 0x123a720c6690d72 0xda44194e4388b6) (w 0xdcc2ba4e45907e 0x392656482e69c8f 0x392e30582010b39 0x1e42716c0971c59)) (q (w 0x393e2f48e4d801e 0x2a6a728c2c90ce1 0x16cc6b38cc91246 0x16d44524a9b8412) (w 0x3292729ca7b120a 0x1e8272ac68d186a 0xbc1764e5792fa 0x7e45584e59805a))) (q (q (w 0xb2470e82d69cb7 0x37262708dc89c3b 0x88c72ecbf30099 0x391e0fd8e469cbf) (w 0xb9a730ca5110c1 0x9d413c8e63963e 0x2b6e1048ada9ccb 0x16544ad83811915)) (q (w 0xb72645c2090b66 0x35540074e6785ea 0x1b0a734c2d1028e 0x17844394e6b8c26) (w 0x39be0d381549cdb 0x41a738c2f50d15 0x1afa739c419083a 0xe5a73acca5191e))))) (q (q (q (q (w 0x39e62dc8e7786d2 0x15f25c9c6131725 0x10945ff4e7b9806 0x2cce59984729cfb) (w 0x1d7c3cf83fd0dd5 0x19c273fcb2f0c3e 0x3c47334e81859e 0xc1c737830c9ccf)) (q (w 0x1a6458489c29cdf 0x3a0e2858cae9613 0x33962da838319c9 0xb72742ca5110b1) (w 0xfa43614e878dba 0x385c16e4e8987d6 0x26443d64e1792fa 0x16f45584e8b92fa))) (q (q (w 0x38c0768e569d1b 0xdfc6484e8f85ba 0x321e2138c869d23 0x3a4e4be89910fa1) (w 0x3a5616682cb0fa1 0x1e6274bc0491271 0x315a74cc97d1322 0x15e262bc2db0f06)) (q (w 0x141c3604e9b8796 0x17f43594e9d8d2e 0x37da750c4f91d3f 0x1abc2728ea38bc2) (w 0x110a752ccf50d62 0x2a5c27e4ea786de 0x301a754c6b11b5e 0x47a603cc0f1c32)))) (q (q (q (w 0xfec5f74e1999ce 0x1dc637887709d57 0x21f2558c5c11561 0x15de1ad83550aee) (w 0xe641cf85b10711 0x3ab616483068733 0x1e4a757cac9000d 0x39c0094eb1859a)) (q (w 0x3abc3308d229d67 0xb6a75ace89000e 0xb2440f89d70dba 0x3a1e4be8e869d6f) (w 0x3d226bc4d71485 0x17241124eb9859a 0x39c3f94ebb8096 0x3afe4eb8b409d7b))) (q (q (w 0x1ed2760caf9107d 0x262c43147b592fa 0x211475f88269d87 0x2d065a088269d7f) (w 0xb54166843101e9 0x26ec11f826e9d8b 0x1f60bd84e500fa 0x1f420bdc5cd0ebd)) (q (w 0x260c629423f859a 0x309c59286be98a7 0x3b1e2e088a4964b 0x25da55ac3c11569) (w 0xd6c2c74ec98aca 0x25f43cd4ecb86ae 0x133c1b7843a9d9b 0x259e4c889669d9f))))))) (q (q (q (q (q (q (w 0x2942681cd030881 0x28aa768c9d7045e 0x15c2515c0450096 0x4a769c35506b6) (w 0x20a276ac17f028e 0x7cc1104ebd9d7a 0x3b444204ed78406 0x7c43704ed19046)) (q (w 0x14442324ed983ee 0x3b7627886b09db7 0x393a76fc4ed1d3d 0xb6a727c8331376) (w 0x17840078ee181ea 0x1ac43578daf09ba 0x335a771c2c91dba 0x17dc5934cd7801e))) (q (q (w 0xc346f18e6e9dcb 0x3b9e30185d90592 0x1dc60268771080d 0x28b2774c24f1dcd) (w 0x17cc3574eeb857e 0x3bbe07681289ddb 0x3b52768ced110b9 0x197c26b4ed593ae)) (q (w 0xba226bc6950d2e 0x17141114ef19592 0x20845de880c9de7 0x11063318440977b) (w 0x7aa72bc9911cad 0xb2c4ae41eb851e 0x35b62f58d6c9deb 0x1e3a6b1c5f31ac5)))) (q (q (q (w 0x15b41f9478f8862 0x374633c8dd087e7 0x37ea54fc679153d 0x19ec7024dfb8cf6) (w 0x37262748dc89c0b 0x2b6a5b4c03116d1 0x275c6ac4adb8b52 0x31de1ad8c769ab3)) (q (w 0x28aa578c32b15e1 0xfac73f4a2b8056 0x135e34684d69cff 0x373a73ace891ce9) (w 0xf945154e898b7a 0x3bde4be87929457 0x398e10286171cc5 0x128a681c36f1a05))) (q (q (w 0x27141744ef98836 0x110a77dc1930322 0x31a416a437186e2 0x2ec433082e89dfb) (w 0x445ef4eff8316 0x2c7e58f8a2c97bf 0x3c0642586991751 0x3c0e018802f0b25)) (q (w 0xb72782c0eb0f75 0x19bc5ff4f0781e6 0x138c73442d985b2 0x26ec3594f0989ea) (w 0x3c3652584529e17 0x2c0c2ee82970425 0x354468e4297848e 0x2c0e2298459084e))))) (q (q (q (q (w 0x3a5a074c0e90f75 0x134c3af4e978086 0x29444eb856e9e1f 0x2c7c72582ec9e23) (w 0xdb41cd4b1f8202 0x126c20f84629c97 0x3c5602589e49e27 0x1e8278bc0eb0025)) (q (w 0x331c5164f19834a 0x3c6e1ed8458998f 0x25b2663c101198d 0x15942c74f1d8cee) (w 0x237c6a588ee9e3f 0x3ac3e84f21913a 0x15ee2f6857a9e47 0x3c964748d4b114d))) (q (q (w 0x102e37a87690815 0x3472793c0eb0f6d 0x1dfc4ae4f298932 0x11ec4b94f2b904e) (w 0x3cb606284b092e7 0x142c6414f2f88f2 0x20746a588229e63 0x3cd608089c29e67)) (q (w 0x17a47734f3791ca 0x3cee2ec830c9e73 0x384a05bc0b70235 0x2eee5d5877b1776) (w 0x2f6279ec0090f75 0x2b243344bd98976 0x3d064c5880e9e7f 0x39a27a1c7830f59)))) (q (q (q (w 0x20da7a2cd4100c2 0x3d1e0c1817f00be 0x3d265ec8c770ae1 0x271a7a5c5e11031) (w 0x15d2115c2c50456 0x1a3446342c598ee 0x12ec77c45759756 0x3641b84ef98d22)) (q (w 0x3d36498812086e3 0x35640c080bf0f31 0x13343554f4f80c2 0x21d43e589769ea3) (w 0x3d4e4fe88a88f97 0x3d5600582430111 0x257a4c0c4ad1301 0x22bc3e54f5781ae))) (q (q (w 0x2fde0c68bf68f97 0x3d660d484ad0a61 0x23d2753c4c11d4d 0x87a7adc82909de) (w 0x2f7a7aec5bb03f2 0x2afc27e4bdf801e 0x3d7e4dc867b1b5e 0x2dfa7b0c41b0879)) (q (w 0xf0c5ef4f638832 0x176c149863697bf 0x1abc2eb8bde9ecb 0x2dfc4124f679b5e) (w 0x3dae69e88a69ed3 0x229a7b6c3d90b01 0x12cc0c04f6f944a 0x14c42a081a90346)))))) (q (q (q (q (q (w 0x3d7c3584f718a06 0x3dce2f888189ebf 0x302a7baca251151 0x1b343148bdf09de) (w 0x302e249855697bf 0x29725ceccbf1739 0x1a0e341862b1a66 0x34ce2da82091b79)) (q (w 0x1b6a7bbc2c1125d 0xd942054f7983e6 0x1b42205c39b073a 0x14243734f7b8a56) (w 0x7f40fa86e1125e 0x157c2d18d1f123e 0x2d242f088fa83fb 0x178447845099806))) (q (q (w 0x14a479745a39a6e 0x30ec453491f8856 0x17f47274c0391fe 0x23146924e4f9066) (w 0x12cc68348c58112 0x2d2c2f088429a4b 0xa4c36a4b4b980a 0x5fa602c33b060e)) (q (w 0x1daa797c183013e 0x137c1e1476b9592 0x26d42c14f7d89de 0x3e064988d069eff) (w 0x130425a84390589 0x338e2958ce2858b 0x3e0e138805f0111 0x33d43588de50d5d)))) (q (q (q (w 0x3796073879899eb 0x1462734ce690f31 0x127e2338469093e 0x18127c2c42108cd) (w 0x35dc66f4f8787ba 0x3e2e27486b09f13 0x22922bdcd1d0af5 0x353466f4f8d9a6a)) (q (w 0x3e3e11c863699bf 0x23a27c8c6730d09 0x2acc3574f938202 0x126c2324ab39d42) (w 0x3e564ae880c9d43 0x35cc4314f978592 0xfac6c386209f33 0x3e6e1e585709b0f))) (q (q (w 0x39d24b9c42512e5 0x2a227cec3f90806 0x16c42c94a89831a 0x12240974f9f8706) (w 0x109c0ac412f81e2 0x138c2584fa18852 0x7e475d4fa3884e 0x3e9e0fc89ea9f4b)) (q (w 0xd40954fa98b7e 0x3eae33c859e8257 0x24ea7d6c0eb14a1 0x9dc6474faf8b82) (w 0x3d727d8c6bd0d86 0x4145b44f5d854a 0x181a7d9c46508c6 0x66a7dac3b50782))))) (q (q (q (q (w 0x144c19481b501f2 0x1dd436c86f50c4a 0x1b5c1ba81350e9a 0x190c3248229078e) (w 0x2d5468f8b910af2 0x16ec02a825d04a2 0xf043014229861e 0x9f435f46d7876a)) (q (w 0xc1a193c32705fa 0xc945844775848e 0x3ede2db85789613 0x3ee621e86630f89) (w 0x368e4a782391b45 0x3c7a7ddc8311af9 0x131c3b04f1f8c1a 0x1faa7decca70d56))) (q (q (w 0x13847064fbf9ae6 0xbfc0c986c09c1b 0x36044a343298652 0xbf41008e369f83) (w 0xaea17ec2bf05ce 0x38de03c85271b22 0x1ac27e1c0f30309 0x142c2344fc59c1a)) (q (w 0x3f264eb87ec9f8f 0x3f2e1838f650d9d 0x1a8a7e6c7510ed9 0xc543554fcf8d1e) (w 0xaa415089769fa3 0x3f5605f83089fa7 0x331c6448de908d1 0xa0c6654c898202)))) (q (q (q (w 0x8246648adb05d6 0x36f62da8dbc9bd3 0xb12583c0d9160d 0x369c5588a2101a2) (w 0x30741f14a218b82 0x33043ab4ab1857e 0x6645b48387008a 0x28b41018209040a)) (q (w 0x10642338ad505d6 0x11b41c54fd78202 0x3f6e34986689fb3 0x88a7eec20905d5) (w 0x3f860248fdf8552 0x3f8e30a82070b29 0x2cfa7f2c9bf1be9 0x41a05ec123017a))) (q (q (w 0x41e17582e7032a 0x48e0a58adf1e8d 0x2cfe00e80b10dc1 0x108420f8cad0ae1) (w 0x3f9e73388d69e8f 0x13c2428dd9119d 0xbdc44c834b0356 0xae415889890392)) (q (w 0xd440928aee809f 0xbdc34586850cda 0xbdc4b788d5009e 0x15f42f58e14809f) (w 0x19cc33b88d1119e 0x13c46986851852 0x13e17b8fe71cce 0x271c09981351619)))))))))) (q (q (q (q (q (q (w 0x20c2092c69905fe 0x4ce1a8834903aa 0xfdc36d80430739 0x2bbe52689770dee) (w 0x1bea586c4cb1fa1 0x28ba614c2a10552 0x7dc4974a2f895a 0x326c2b94e1583e2)) (q (w 0xa0c0818aee9fcf 0x159c2b2892305d6 0x29a42ca850d0cca 0x8241c18ce51f3e) (w 0x82457d4aef8b92 0x15e46548aba99cb 0x30d41b48f489953 0x151404d82249fd3))) (q (q (w 0xdda7f5c1c1008a 0xe0c6444fed8046 0x16e42b84c898b62 0x10a47bf83609fdf) (w 0x3fc6200853e9eff 0x2bfa7f9cb6908d1 0x50447c4aff95fa 0x1d5c1c48acd0736)) (q (w 0x116c44087d7197e 0x22840258e5315fa 0x3fde6d181809feb 0x1d43ca82a90c3d) (w 0x2cac39787291856 0x1afc07d85d10466 0x80c4e18c1d0606 0xafc34685bf184e)))) (q (q (q (w 0x32841d54729864a 0x1cbe466808900be 0x3bd4650c2cd0f45 0x35cc42e4ff992ba) (w 0x3ff6528885c9ff7 0x3dfa7ffc3630af1 0x28ea7bfc4270892 0x22c405d4a3b898a)) (q (w 0x400e1588348a003 0x2d3a802c67b0d9d 0x16fc509837317b6 0x269a803c0d703f2) (w 0xcac6255009862a 0x1dcc37a86d90a36 0x6c1e383770e9a 0x28ec1ca809501fe))) (q (q (w 0x26545c78a430a82 0x131406b81210236 0x217419a890886ef 0x3ee23a6c6930d1a) (w 0x254003477381ae 0x10f42a2801b0cce 0x22ec44081210886 0x13742f48cf2932b)) (q (w 0x28ee76f86b10d5e 0xb5213ac27515f5 0x29ba625c97d1942 0x2352650c4d10626) (w 0x11ec6684edf81ae 0x3ee64dc890899a3 0x26e2805c68d0e9a 0x3274604500d866a))))) (q (q (q (q (w 0x25dc259842508f6 0x55c65b86a711aa 0x30745798189194e 0x22ec44087d70626) (w 0x402c62582f11006 0x3fc0da811a993b 0x30845158120a01f 0x3294653864102ca)) (q (w 0x334604900f173e 0x2354212847b08a6 0x12cc26984d1097e 0xbc440188810fae) (w 0xbcc48285c50a6e 0x4034484900b1896 0x402c3518c9d10ba 0x1d5c1028cba9457))) (q (q (w 0xf8a64ec38716d2 0x327423386670842 0x403c4fe811d007e 0xbaa1f1c1011812) (w 0x22ec44089391792 0x312c17888030202 0x362e0dd8d8a9793 0x3546c58ab11ff9)) (q (w 0x4041f180cd019e 0x22043eb8a2b11c6 0x312c17888031176 0x200c60e8ffc9457) (w 0x24727fecc4b05e2 0x3fc08d8bf7031e 0x40440668ffca023 0x3ff662582f11006)))) (q (q (q (w 0x2cc4289860f1eed 0x299c35f82e91832 0x30d4484832d1762 0x25cc805900d11aa) (w 0x3fc42e8ffd11c6 0x22ec44087d7183a 0x208c62582f11006 0x2f4c5514f779456)) (q (w 0x814665811f17a7 0x22043eb82e905da 0x2a8a7fec5371176 0x332c111811f012e) (w 0x217480689090656 0x22043eb82df057e 0x24e216fc5371176 0x47c598804501a2))) (q (q (w 0xbac13f8bd30236 0x25cc46a8ffd05be 0x22ec44087d711c6 0x171429b82f11006) (w 0x208c62582f3120a 0x2f4a16fcf771456 0x2b2438d4ffd84fe 0x1ac15081c517e6)) (q (w 0x1f5c7fe82eb17a6 0x171429b88bb1102 0x28ac62582f3120a 0x38a45e4471b9eee) (w 0x12c0228017193a 0x1f5c08d811f019a 0x312c17888031102 0x814665893e9793)))))) (q (q (q (w 0x1c6c51682ed057a 0x22ec44082df1792 0x3ddc62582f11006 0xbcc5e6890485bf) (w 0x2eb4551471b9896 0x22ec3eb81170e36 0x200c17989050b8a 0x242238dcc4b05e2)) (q (w 0x1bdc42e8e63201a 0x1f5c0038eaf057e 0x1a8a5d6c8bb1102 0x2f4e05d8bcd8966) (w 0x11409080cd14a2 0x402c38d8b31175a 0x241429b81d31eee 0x238c4b988d505e6))) (q (q (w 0xbc440182df0202 0x2eb651588231896 0x192463880951481 0xcac76882a51736) (w 0xc7c4dc8909064a 0x235438d8b31175a 0xb7c08088e312e6 0x200c45d88811eee)) (w 0x24142e2853705e2 0x28ac4118c4b05e6 0x5bf 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8117522257818525302908),(3,23576488731953664933101572),(7,128657491853459),(8,128657491853475),(9,131952268165232),(38,9740205143287027277828),(39,1121480427371659326),(40,1245321),(42,270240719070011409),(58,14942214005766452543494),(62,9335047891933377831061),(66,463922444504809545),(67,609133602644441523648675905682),(68,95668115996806),(83,105015240040582),(91,144130033160716307),(93,8117522257818525302905),(94,10805764245),(98,10403119255),(99,117659757953175),(100,135251876831379),(114,990910679572750483),(116,7859042644861767557144),(131,10256777042040805589010),(133,86871620378770),(134,117658348617879),(135,117658348609682),(145,66499000594977138003837062),(146,11601539065221632208730023962013036218424718573572),(149,972878684850651271),(151,8301994201055736569992),(153,842274297200451718),(160,1876037),(171,68724644610077),(186,121506639339669),(189,277332120255001184419984195630),(196,68725181472797),(210,14295695507),(215,9408947493957122343126),(241,61029875048484),(243,1148519071660376198),(245,1400999),(246,135254024446115),(254,10323037393358142625342420772466886237406976147462),(264,11678310562),(265,15436464295),(276,10322981615629864253461523612702325127908795031558),(277,4685752250888431706147),(279,1035916984737120284),(280,49516319011099305715919216310248374306),(287,123157316124768),(290,129205167079599),(294,72844643613306031269232780),(296,468400752545701893),(305,46730989215763),(314,30830781559936236193562640),(326,9372031486712725946576),(331,1062978720112271523),(343,1085464828586475654),(347,1085498365838729361),(354,141574248110181199457729880137267545161732),(364,1026939476591968404),(367,1035951617742872678),(375,69822948098070),(382,6567775044054232301627),(403,4686022466866073976879),(404,4686022466866073976863),(425,10872832067),(430,108312768168070),(431,13355991186),(432,116009349562502),(440,414377900129853445),(442,11953868503918762827780),(443,16617317553994381932070259957719834630),(444,11953940565911115702276),(446,14228750533),(447,15302492357),(450,179226167279687),(451,179227241021511),(452,179227241136199),(453,1753287),(454,1884359),(460,98531918798011668768522248),(469,129753983197329),(471,14942340130748496445506),(472,8523726907),(473,112710814679174),(476,1117015867454062679),(477,1139539363417989148),(478,120407396073606),(479,129203489095814),(481,128657491853447),(493,15302434957),(495,995408229403304106),(497,252566065028783523282664194054),(502,68725181227033),(503,9298212976966775767068),(504,53332622811168),(505,1067479014090604588),(515,12396644407632368042000),(516,12396716465226405969936),(517,1248983304534814153702813461415362362280574982),(521,123159329734800),(522,131955422757008),(529,14647120165776485146642),(534,135254360080531),(535,16510574739),(539,3837377677628765667349),(544,445906946349367316),(568,999917878962077846),(571,53332488216599),(584,9187487474335127896216),(590,14610172621787475607558),(591,105785658228180025275039766),(592,1926992330709070757955680631570436),(618,563017030140862524),(619,314473947989597450677443067924),(640,9298154428528259072029),(642,3579082731498989232197),(644,1139541012483276900),(648,2576128491667288936085706539925510),(651,12913153249393756520478),(652,12913288357932669026334),(653,12913288357382577635358),(663,1144037465621479638),(664,1008928926708973726),(665,1144037465621479582),(666,1144036915530088606),(692,6979969092),(693,14647192232167689969698),(695,89070979162196),(698,16912474191),(699,15301369892),(701,8892384611749521432781),(721,76473302856242410617176160),(726,72543445158030259979558956),(745,58830852235309),(768,1135039063399366828),(772,12550627475),(776,563003285440004155),(783,13503521126143666995246),(784,13503584177088541573166),(785,68727664500781),(786,13503584176538450182190),(795,1080995317913796782),(796,1144046262788374702),(797,1144045712696983726),(807,77077913344507013080809606),(825,16712130686),(833,9408961009155191922903),(836,136905708183705),(846,409874299294556180),(848,15301812329),(875,1080994217999425708),(876,14352044320389790793794),(877,14499438098204019703812),(878,1008895386972848156),(879,1825580282690812405835944039596036),(880,14647012050793696116740),(881,14794586003383372529668),(882,14794766178158820032578),(883,14610172612439680614406),(884,15089733908562725355524),(885,15089787958356128956422),(888,3350793),(889,3219725),(890,14351918195407746891782),(891,14462598659850004201478),(892,14757800630218742456338),(893,14794640053176776130566),(894,16510501011),(895,18278994567686642974711633670398148614),(896,3219733),(897,3252501),(900,3252503),(902,3350807),(903,8892398122548403322938),(904,3219739),(905,896273505820680217),(907,8523669563),(908,69825498636347),(911,3318049),(912,3350817),(914,13745371906053),(915,3186987),(916,11602063207602565372585076900130549301517089972230),(918,3285291),(919,56221470858229714129232006),(920,2292169807874229045790472883388422),(926,3219773),(930,3350845),(932,311984466277949301900057903110),(933,10872832007),(934,1035932926045282406),(935,3219781),(936,3252549),(937,3318085),(940,3252551),(942,1076457628526428294),(943,277332120402588647808542720046),(944,14610298737421724516418),(945,2150173130585465956269840052797468),(946,14499618279578013556770),(947,15053020595190753755202),(949,1517749361730174980),(951,3285329),(952,237708971094869580593655521284),(953,34155881060794060893298713),(954,1058450378587521187),(955,3219805),(956,549500184615862322),(957,14499618272979467206722),(958,4612194978517299175441),(959,16644464760),(960,67793143081153682580200889057141964828),(961,1286291),(965,10872832079),(967,995415928467324956),(968,10872832072),(969,94568872820780),(972,139648849559678),(973,125355198398564),(976,89070912028700),(977,126454710026342),(978,117658617004118),(982,116559105376340),(986,101166612840476),(987,136350314676344),(989,89070643593240),(992,9298240005718412984492),(994,62129185767460),(996,68725584339004),(997,529870376669163829950157144080),(1000,123156175143008),(1017,138549337931900),(1020,9150386794763239178360),(1033,102816283893919),(1036,1053962173263609884),(1048,105015910989958),(1050,468429892758446148),(1051,6899884012822066233478),(1062,102265454215226),(1065,123706736386182),(1072,12483231802),(1076,8117526748223207784582),(1077,1253524),(1078,8117526761969183522950),(1079,572025878663061566),(1081,1053962173800874068),(1083,120409074008211),(1085,990909029164671124),(1087,527418073226944026499817291912),(1089,14610384299216769351709),(1091,6899866003371560403078),(1093,6571802793738510381642197017845764),(1095,135802438246554),(1097,549497985189953586),(1099,132503030710406),(1110,9371806256146506563642),(1112,1286297),(1114,9408924947917143515270),(1116,9408924968811958116486),(1118,140200551514246),(1120,572025878662717469),(1122,77078097883987200124780678),(1124,6899879515820582477958),(1126,97318390186118),(1163,2023608),(1164,1080990369707925609),(1165,508960089374457885),(1166,51682885484566),(1167,77078097789429203961692312),(1168,47834259308569),(1169,6644285478),(1170,60480119693374),(1171,55531511914569),(1172,8389099579),(1173,101166882168977),(1174,16980517093),(1175,2150158270771006118228631549427716),(1176,1458197),(1177,97862709583954),(1178,129757741818061),(1179,9408839397116543647830),(1180,23576488628359877917540356),(1181,57181383442477),(1182,6913040429),(1183,97858212773896),(1184,97862373548040),(1185,117110337847449),(1186,8892344075504718184593),(1187,8043699254927503499411),(1188,17114800312),(1189,16175112365),(1190,2040054),(1191,95668317429894),(1192,132503903248544),(1193,563003286043754525),(1194,132503500595360),(1195,14832083004),(1196,3959734294),(1197,495453140527923222),(1198,14295646365),(1199,562997787881611284),(1200,563017029335351325),(1201,9076798002144061595846),(1202,60480119693410),(1203,12349284424),(1204,122604070322286),(1205,572010485164728352),(1206,9076770979996407218326),(1207,16711999672),(1208,16980287645),(1209,123709488275613),(1210,15772459181),(1211,2150158270771006118235229424582662),(1212,1121519466746151064),(1213,69827176415291),(1214,1507491),(1215,136903627808952),(1216,122606016749714),(1217,1335444),(1218,16980418765),(1219,7969952807728494854280),(1220,954858789118541908),(1221,1532088),(1222,16980418733),(1223,1253523),(1224,12349284499),(1225,27204003916433218269806615),(1226,4665206777927744124488322595889172),(1227,255039224839792721726005420057),(1228,990912329042010260),(1229,1135009364772757533),(1230,140200283357338),(1231,68727664812117),(1232,631422266524052338778813243526),(1233,544992186539212836),(1234,68725651243067),(1235,8523849788),(1236,1148550408479965318),(1237,67103463608376591882887302),(1238,1062952328209211555),(1239,572024230268117079),(1240,1148519071861678214),(1241,117110539223197),(1242,1067479020399337635),(1243,572024229395619902),(1244,140202833797310),(1245,1139541012483776675),(1246,9408947420281722126386),(1247,1067470223769706644),(1248,572019282063188048),(1249,8523309078),(1250,69825297104947),(1251,4685752250888431747114),(1252,468414498119122961),(1253,51682885672982),(1254,139653010940059),(1255,499958389490360388),(1256,508963939007463441),(1257,1744450644276205706123557501714436),(1258,66527366520868),(1259,102815948365981),(1260,1108018015256764614),(1261,58830852235332),(1262,1139531116543770772),(1263,1532057),(1264,995382389537726610),(1265,131403183644834),(1266,56629748072456),(1267,56631627218980),(1268,8389419068),(1269,563007134804443172),(1270,116012168552597),(1271,409607),(1272,1144031961552199703),(1273,6912720946),(1274,508960089106333704),(1275,67626945257508),(1276,4612154448320146145316),(1277,139646432649225),(1278,40133852315668),(1279,57181517660230),(1280,1143983576732344340),(1281,1148553160681832623),(1282,1062962223813861533),(1283,982955825699088333880911085574),(1284,8117490725474308169876),(1285,40134322102292),(1286,436889297975713812),(1287,454914145604149268),(1288,454911396825079828),(1289,3837377677627759034388),(1290,3726679198787327729689),(1291,866596112242180292797012377630),(1292,508962288934920228),(1293,3579096243393221804052),(1294,468430992874053705),(1295,508960090381426720),(1296,250093207523070283723258929158),(1297,4169432588350818648072),(1298,436895897998303257),(1299,50583374045204),(1300,1582191375002926325305898174562308),(1302,47832916967449),(1303,122608030015634),(1304,8855292934978840821904),(1305,1144031413340717084),(1306,544758000333760900841534439432),(1307,2039986),(1308,1085497266528452719),(1309,1139537164662841446),(1310,609131789255712101704511185042),(1311,463926292795432998),(1312,193138595101796555179694358532),(1313,67626139820052),(1314,563003285440184340),(1315,454910297112125460),(1316,972894629849628806),(1317,1728660),(1318,468427692459999249),(1319,1139532766214004890),(1320,1532052),(1321,563017030140657693),(1322,68725986779165),(1323,74961665948361059875356820),(1324,121506505031821),(1325,140203236409522),(1326,140203907670214),(1327,13745237680136),(1328,47830433693704),(1329,12818202662),(1330,54432134520902),(1331,69827377741886),(1332,53332421566534),(1333,1008909132882002016),(1334,837765198806908986),(1335,69827377725500),(1336,140203907670182),(1337,563007134804508732),(1338,508963939007668272),(1339,14361993223),(1340,9060687977),(1341,15436030057),(1342,108312365498509),(1343,1004364845820747808),(1344,9076793500193768792262),(1345,12819161138),(1346,50583374045252),(1347,14295720089),(1348,34636696854536),(1349,9408924974308643963053),(1350,12752125985),(1351,140200283340960),(1352,11812470847),(1353,125902403469356),(1354,47832916869145),(1355,995415926924337330),(1356,508967238012510225),(1357,572023680042459198),(1358,311995044932295776713104932870),(1359,140203505017022),(1360,139650796044433),(1361,237708063293524588113074192390),(1362,193132549993065123368197554182),(1363,8191322758108935512214),(1364,1071983719337214118),(1365,7969885235041178214486),(1366,29319919527919614859747397),(1367,8117526774615312072845),(1368,193138595581371367049893380100),(1369,1139527265568399444),(1370,71031402507378471101235346),(1371,1148548212879507643),(1372,1085498366912733360),(1373,8523849820),(1374,1058450378587521197),(1375,1148553159742546110),(1376,104466155413667),(1377,8117553765421515694142),(1378,21103786602889484075227631108973903878),(1379,131956697145449),(1380,1769950940862922756),(1381,57181517152264),(1382,454910296508121096),(1383,47832111562777),(1384,62129320009773),(1385,51682885648409),(1386,51682885672985),(1387,563000536660934676),(1388,126456320303162),(1389,7382818917),(1390,69826572509285),(1391,120409074065542),(1392,8191327264458147020934),(1393,990910679573102739),(1394,9372085521654668328988),(1395,401136700218132736694684876804),(1396,554626153516774707917492453380),(1397,1026943868463816800),(1398,140203505017030),(1399,299612622925977309579923963910),(1400,8523235375),(1401,483375),(1402,454903697760428040),(1403,1080961229026328735),(1404,1876180),(1405,3763523139640452431888),(1406,57177624829960),(1407,2109563737374838586624049781211140),(1408,62129386946605),(1409,8892362088803448037524),(1410,1108004270019068039),(1411,414377899861417989),(1412,7969961829220125499451),(1413,23576488628357129474015236),(1414,68725986664477),(1415,1117021365079736440),(1416,9408947410934664937497),(1417,14757827656764711682078),(1418,508960089106333721),(1419,38386272762109987664297988),(1420,12752216218),(1421,1053962173263855674),(1422,1507475),(1423,8523287544604859547673),(1424,2040024),(1425,16510501027),(1426,9076838485606198132795),(1427,1053962173263740972),(1428,17594132406277),(1429,2150098839976533167854894152990724),(1430,2251510887994791519974630409420804),(1431,2292174757820739162940200003551238),(1432,46731391868933),(1433,74357129233564152391262267),(1434,12349317267),(1435,131953744650352),(1436,4161232918),(1437,16912900220),(1438,8412706208291128754380),(1439,119988322720104708374110214),(1440,1116981778029936668),(1441,1507349),(1442,16712122584),(1443,50583239335955),(1444,9335119983066211024996),(1445,1139541012483276844),(1446,468395254383583237),(1447,193138595101796559028119306244),(1448,9150125545847240499225),(1449,136347495833705),(1450,508946893288800281),(1451,53327991832593),(1452,508960085884674060),(1453,2576128492272046993798200480104454),(1454,38387305919409498479984711),(1455,747937150781231509090952775926875795875586614177655029766),(1456,139104395952301),(1457,47833654960148),(1458,1135024762163240980),(1459,6913040454),(1460,3763460089245669244944),(1461,572024230469492798),(1462,172882219850887987727203085382531168845830),(1463,2576128492272047016320048250077190),(1464,128654404575399),(1465,123314344747336099095494722),(1466,463926292661215268),(1467,1080995317913796785),(1468,508963939007668269),(1469,954852741670437013),(1470,16107118697),(1471,436895898602283033),(1472,3837377677628564643848),(1473,2271892346101135253292025345753104),(1474,1677885447),(1475,1080992568060772464),(1476,9076870067976986296356),(1477,69822948040727),(1478,572019282264522800),(1479,53332421550100),(1480,58830852235300),(1481,4685981958661636603942),(1482,1212563),(1483,468412297619120133),(1484,973052306676266550019525984292),(1485,57177826238499),(1486,7971237063815741353522026489462790),(1487,21103969166863673719611631572235714566),(1488,69826572148783),(1489,247607956756579826726766428164),(1490,564532698138107373520033136656),(1491,69825498406943),(1492,8187830331),(1493,8523825231),(1495,572010485097603098),(1496,69827175915551),(1497,136127071398036826470888273034426607255556),(1498,17614096571487847502423012084151386128),(1499,52232909922324),(1500,104466155282579),(1501,172883715394664809134922252139825038114846),(1502,9335043378983672840220),(1503,105784551419031454325391380),(1504,5704802324),(1505,215510050996295),(1506,3062510831093258780676),(1507,6912720955),(1508,8485961688899289071638),(1509,212947450041573385342862540804),(1510,14832083066),(1511,3837386685926659637270),(1512,46734747738132),(1513,64079931349030277865226361),(1514,441380254091870243),(1515,6510207008),(1516,68725584339012),(1517,6980149283),(1518,62129185480751),(1519,5172623588276587031735352511692957),(1520,2109623164542386594285947847835656),(1521,2292169805757834017139086525186064),(1522,17046863998),(1523,2147688455),(1524,468430990793293859),(1525,468414495971377177),(1526,954809302638600212),(1527,153826074712310752356334116195437035700228),(1528,140204242755751),(1529,57177826181125),(1530,139103590449325),(1531,34636696854548),(1532,7584153679),(1533,1744450649112204177523799582883844),(1534,14462819353826145992710),(1535,1026939476592181396),(1536,12751994929),(1537,1135032458745274453),(1538,9408947485158545965231),(1539,139104396026068),(1540,15944596488209),(1541,614086269754247217548077826200),(1542,468399102674214920),(1543,139104396026076),(1544,6174711875),(1545,1135035763589218428),(1546,15973802119),(1547,14462814868371346866222),(1548,382823562593116179),(1549,32438948716566),(1550,3959676953),(1551,16912646268),(1552,62129588469807),(1553,802215371997000541178473685012),(1554,57177826156552),(1555,8523309094),(1556,14794797696757195325446),(1557,468429889805164549),(1558,9408852908468738850976),(1559,436896994557108244),(1560,6510313551),(1561,135254360367282),(1562,68727664713805),(1563,959368986084155450),(1564,62129386946607),(1565,56631627522121),(1566,1876053),(1567,572024230469525566),(1568,468414498119122969),(1569,53328394526728),(1570,116560246227028),(1571,56630687711257),(1572,628911625031406149845175746576),(1573,15436546150),(1574,572017632325853267),(1575,16980336853),(1576,220690126978818056),(1577,15033598048),(1578,16107339888),(1579,139648514031742),(1580,14905473641656705450000),(1581,4686022466315714117658),(1582,98417163567128),(1583,508967237542551600),(1584,572024226845114394),(1585,98416492429336),(1586,4058752127208774099017),(1587,468429892288151557),(1588,1466426),(1589,67076786659347),(1590,51682885673030),(1591,572024224965926932),(1592,3837206520498537832456),(1593,9076798001593969721415),(1594,386269332112014665571836854288),(1595,250093812170447533423001124868),(1596,1148553161084854494),(1597,17281992349586865433764069115466661892),(1598,463922444504834121),(1599,2150175607069896720337866078683142),(1600,109407715909654),(1601,51682885484569),(1602,69826371108955),(1603,1139531116745236628),(1604,9408384469777471053849),(1605,8191327264452174004327),(1606,3837377674879584247878),(1607,2576170576490284032236265043787782),(1608,990910679707459780),(1609,74356907868128918665101461),(1610,508960090515644448),(1611,16980418772),(1612,9408947495606859382950),(1613,8389419100),(1615,563003286043729945),(1616,572025877857525789),(1617,572019281996030025),(1618,2576145827663652890332513010057222),(1619,8389484604),(1620,527425930801910036835859210276),(1621,563007134804705348),(1622,2150185509078721673959301611405318),(1623,508960090515800137),(1624,16711868569),(1625,2271904730338006225374926619557934),(1626,980486293957030778804621639746),(1627,68725584134173),(1628,68725987041340),(1629,14499438100403311394820),(1630,382819713698390024),(1631,118780098020886115820675078),(1632,973046562987099060803037364230),(1633,417813),(1634,463918596079820825),(1635,47833453936665),(1636,6912720918),(1637,23576488682411870344388617),(1638,563003286044188704),(1639,950328247362166804),(1640,9408852905719825481880),(1641,463918595274227737),(1642,2089209),(1643,128657491853384),(1644,225200324011540500),(1645,572025877991768095),(1646,132507124498513),(1647,1139547059462185080),(1648,1148550411969757359),(1649,9408830389920510238877),(1650,3173159761542971113488),(1651,53332622319625),(1652,140203907670175),(1653,11953940565911115702281),(1654,62129386430473),(1655,14228693133),(1656,12483108922),(1657,1053968771273293926),(1658,1144053409747542142),(1659,468430992672432175),(1660,119687235224564391571881990),(1661,17114652847),(1662,572010485097562141),(1663,572010485097168925),(1664,57181383057444),(1665,3837377681477190918164),(1666,468429892288585748),(1667,68725651447828),(1668,1035911483017904178),(1669,8892366575906641985580),(1670,9371783744745506840637),(1671,68725986992148),(1672,9335169526511678734456),(1673,9335169524312118607992),(1674,38387453524891685003911241),(1675,16040943845),(1676,9076883580983415718054),(1677,1148553160010981566),(1678,1053968221517553861),(1679,62129320009764),(1680,572024229395415071),(1681,970583378695953346030236467206),(1682,121504424173588),(1683,140204243296431),(1684,1117008714118381652),(1685,8117540287063797284998),(1686,1026909785482362908),(1687,572025879736934462),(1688,563003285104205849),(1689,56629748170777),(1690,4612194978516493901849),(1691,1053965472738410592),(1692,1085498367113822369),(1693,69827377872990),(1694,62128917127213),(1695,3837359656632179630088),(1696,8117409651884117090444),(1697,436900845800628241),(1698,16980467941),(1699,139650326044798),(1700,1144042962843959422),(1701,56630687899673),(1702,16980467885),(1703,1026939476592181401),(1704,16175161573),(1705,9372031482863361294462),(1706,1058448728716058778),(1707,9371788251645749715070),(1708,628940037776913478527738871934),(1709,3837359656632313913361),(1710,16577175705),(1711,8191345281055680061597),(1712,1085496718316232877),(1713,1085497816955330684),(1714,74357350594493037107789976),(1715,69825901346878),(1716,1531925),(1717,12064494896574430781444),(1718,1085497817693896828),(1719,40134322102294),(1720,68725986926652),(1721,14295720093),(1722,12349366420),(1723,16980517099),(1724,16980336797),(1725,14832099453),(1726,1067482317055287474),(1727,77078134763984893653794974),(1728,986392784549593245),(1729,842269899086995596),(1730,1053962173935091798),(1731,311994743918519630106273644550),(1732,1212474),(1733,15944596504593),(1734,53327991848977),(1735,69827176415279),(1736,1148550411903025342),(1737,120960574849172),(1738,544991085953884180),(1739,105011884302430),(1740,122608365330557),(1741,7674638256168722636940),(1742,132507124736176),(1743,792729753295806604),(1744,116004651442196),(1745,6899861494824130789510),(1746,140200283357354),(1747,468429892288192517),(1748,12550865044),(1749,8117486221324723634324),(1750,16980484301),(1751,2072781),(1752,9372085528807870210174),(1753,128658230165717),(1754,1053963823134769180),(1755,1458329),(1756,13503584176538450182183),(1757,1117018066141388884),(1758,463910897015111705),(1759,3837341646082565283910),(1760,62129185660933),(1761,12349317273),(1762,1080925490133000217),(1763,1117024664284954729),(1764,1139539363417989216),(1765,9335169522662313795704),(1766,2550341651),(1767,468429892288585764),(1768,1148547113099509926),(1769,31435871780660140518457367),(1770,2039992),(1771,27490341003283),(1772,56631627538505),(1773,249),(1774,8389091373),(1775,121507981541531),(1776,4464621016580968988740),(1777,11946647699),(1778,1144003376331268222),(1779,12349014074),(1780,255046176347722935584329744393),(1781,140203907670230),(1782,855785096082595993),(1783,436900844995321877),(1784,14295646361),(1785,1085498367919399057),(1786,1053967671761666148),(1787,1053962173263577112),(1788,9335169522662313492508),(1789,140203706245335),(1790,9150670558377631498360),(1791,9150670558376892497964),(1792,941309501624582152),(1793,95668317397126),(1794,1148548761561784510),(1795,1148553159339655327),(1796,129207985799341),(1797,98531291680774055216578568),(1798,9335106465120168116248),(1799,9076757448853137039494),(1800,8191345281055881388189),(1801,2576168110887181895000464695066690),(1802,2150158270771006118234680138547206),(1803,136351791128696),(1804,3579091706258489786385),(1805,119989614136312752498589700),(1806,9076640358561360322694),(1807,6308945927),(1808,702618172557680668),(1809,76776124651994073097543806),(1810,117656267792451),(1811,3837359668175709700113),(1812,47833453600787),(1813,14462814868921438257198),(1814,53332622581777),(1815,572010484829143062),(1816,3579091739247999885385),(1817,3837359668175709716497),(1818,423386199232077855),(1819,631420452729336914079523373215),(1820,990910679572709459),(1821,16644210808),(1822,4464575992130372706340),(1823,2023572),(1824,314468205850267247214774861862),(1825,1117015867454554199),(1826,1026915278745280556),(1827,468429893161099269),(1828,14499438113598524669956),(1829,3837377671030823256069),(1830,1053962173263659080),(1831,1139541012482949164),(1832,16510501051),(1833,16644882537),(1834,21104030014093995831937954097104289798),(1835,101165539991580),(1836,507911),(1837,3837377681477190885421),(1838,653663775470538105793900838921),(1839,79792941341618421117419536),(1840,9933094970),(1841,69826572173359),(1842,69823149514799),(1843,16711852185),(1844,628939433941256027261220659326),(1845,572019281996005438),(1846,76473450488741795987030100),(1847,8043622687135627444370),(1848,16711876761),(1849,10256772556582583205911),(1850,21103786568222931218296436754846187526),(1851,3837377677628564643910),(1852,4169419070955336572998),(1853,139103590629488),(1854,1026939476726423700),(1855,18445188629502782599727253331441336326),(1856,135254024609955),(1857,4685981954812607651913),(1858,123155235209274),(1859,123157651128348),(1860,544991085953884196),(1861,116560581828692),(1862,4464566979983315640356),(1863,12349284380),(1864,8412706208291262996684),(1865,123157651595360),(1866,15033852000),(1867,23576747004379048397914121),(1868,139650326012030),(1869,468429892825489444),(1870,69825498669118),(1871,139102986543277),(1872,418884798963662870),(1873,76473450488741795449733144),(1874,1139543207413219352),(1875,454916894383251476),(1876,76472823186837904337289372),(1877,1260143205206608170497214324796108801478541316),(1878,12752216234),(1879,973044447367040835991145332740),(1880,98417834737708),(1881,1080952981548081264),(1882,2576106199980947134700480538656772),(1883,1008909132478808092),(1884,954861537763459221),(1885,544975690307764249),(1886,1134996176539451420),(1887,9150427315611925577756),(1888,116559776088108),(1889,138550814146618),(1890,828748103544905813),(1891,136347495768165),(1892,17115818627134337308061783499775016966),(1893,60480119693379),(1894,125356674793572),(1895,454910297112158237),(1897,6980149315),(1898,594277716676922830830563393648),(1899,57181382926344),(1900,14647012056842285236230),(1901,21103644583929879178573505290618142726),(1902,16980385949),(1903,8486457093104435666965),(1904,954860988007645330),(1905,9335137992516516143256),(1906,76473302901284455144849452),(1907,594282856124491893223240073372),(1908,594282856124491893223239942189),(1909,47832917041177),(1910,16980517037),(1911,7969822190145430036630),(1912,14499438113597450928132),(1913,544997680540336136),(1914,14295523485),(1915,101166613676076),(1916,563001636575420442),(1917,69823149367323),(1918,1507386),(1919,69823149383711),(1920,12483289155),(1921,57181517660167),(1922,959355791273533464),(1923,14295695517),(1924,8154420250116200046739),(1925,1139531666634940579),(1926,120960776315028),(1927,20771459338869648520338351394306506781),(1928,102815948316756),(1929,51133398310982),(1930,56629748072473),(1931,1080981019430133872),(1932,959367886572584988),(1933,8412706208291128246413),(1934,9187451444438664528022),(1935,508965588745117766),(1936,1035951073959608345),(1937,1008923425392205920),(1938,1135024762163879961),(1939,1117009816449097848),(1940,1053968221181878363),(1941,136353737015324),(1942,8191345281055679774871),(1943,990878240020267153),(1944,572010484828979225),(1945,8486466129993457172505),(1946,69824827318297),(1947,8855400995527347101721),(1948,5132043912580255408612603745231004),(1949,1067482316853887130),(1950,89070643503128),(1951,118781463224089149433757700),(1952,101165539213340),(1953,116559105466452),(1954,66498963701488990584733843),(1955,17614380564842424918034218487638147078),(1956,20771297054827670775194088685573292036),(1957,76473450488741795449765916),(1958,97858682560520),(1959,5152276794909157971748676732952702),(1960,68725181620284),(1961,1143983576262557716),(1962,842267149502496912),(1963,562997787881611289),(1964,123160269340827),(1965,9298154421375527026716),(1966,62129185333286),(1967,9408979006509324681372),(1968,50583642480660),(1969,436896998315237401),(1970,131957436235947),(1971,1139545961695756466),(1972,72541305065485238146842649),(1973,1134975283402383405),(1974,15906676941),(1975,9297717512835426394137),(1976,554664543258038151509978128416),(1977,76473450488750592482312220),(1978,9371513496329519341593),(1980,118780688316698123323883524),(1981,1148553159608090783),(1982,1053966022695166087),(1983,8449568168489692340358),(1984,97864924233813),(1985,71333117394898520592588934),(1986,47833453608979),(1987,9298240007368016109740),(1988,1139547061341560952),(1989,16980386005),(1990,74958013042619520420913177),(1991,72544367774513752840708267),(1992,16711614590),(1993,1135024762163240983),(1994,959364588707872796),(1995,959369536510197788),(1996,1135024214622830650),(1997,468429893161164877),(1998,21103786568224442633843395268924653574),(1999,4464575990481239482406),(2000,959382731590189211),(2001,999919528094965914),(2002,4464566969535471919129),(2003,563007134804443181),(2004,563016480653279277),(2005,140203236311206),(2006,14295720083),(2007,55531914469421),(2008,21103725730898245409430911948840632326),(2009,30831076779917153740898320),(2010,1135037413527871660),(2011,544997684097351716),(2012,8486515702032803807334),(2013,8744815139667043287174),(2014,119688268264765362797035580),(2015,959369535167889432),(2016,61662227405365096003903635),(2017,990909026748571788),(2018,1139539362880618520),(2019,572010484829044758),(2020,6899816456628497383448),(2021,77078097879507242145243314),(2022,2761029),(2023,8389484636),(2024,68725651120157),(2025,2292174755704676234238831983050758),(2026,855786745484189843),(2027,26297272847406175583674374),(2028,14967054535),(2029,563003834994483250),(2030,6912622614),(2031,508963935047786504),(2032,508963937396768785),(2033,508963939410296879),(2034,586854309194414905551309930596),(2035,563007134804705316),(2036,20771662145633012702515886882157543428),(2037,3837359667075392675857),(2038,11953940561512800755733),(2039,508962289807335492),(2040,436900847076057105),(2041,252568180981036273154440478736),(2042,614087780652735823116874489877),(2043,66497819940297229514932358),(2044,126458132668518),(2045,1035945022820499514),(2047,108308875485220),(2048,8117522257818525343865),(2049,132503903338671),(2050,140203706212542),(2051,20106622170090204563557440514557190169),(2052,69827377340445),(2053,8486515702028441706598),(2054,140202833797307),(2055,17044376592404),(2056,47830836387860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2443103,get4 s2443103 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2443103 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32dc35385d11e1d 0x309c10289c70d7e 0x2ea38dc313057e 0x208c0e989731af6) (w 0x241417888810e36 0x402c16f8c4b05e6 0x3394205471b90ba 0xb9c4dc88bd0116)) (q (w 0x12c46a8c1d15e6 0xe344508a7b19a2 0x1f643eb871b1212 0x14dc17888031176) (w 0xb7c62582f3120a 0x102e42e82bf08b6 0x102c18f83251f71 0x6cc685440b90ba))) (q (q (w 0x27f408f8ff50e37 0x200c450804b05e6 0x208a4dccc4b05e2 0x6cc0e9812101ae) (w 0xb94111829d069a 0x228453d804b1372 0xb7c48182f11006 0xc7c62582f3120a)) (q (w 0x48418a871a9373 0x1c6e26880d70d4e 0x2284515c04b1e99 0xb2417888030366) (w 0x11c25d6cc4b0816 0x149418480c5818a 0x2eb41a68897071a 0xc7c4dc88d508f6)))) (q (q (q (w 0x240c62582f10fb2 0x26e620582c905be 0x6c40dd81431045 0x27f409080f71482) (w 0x88c10282db019a 0x22841288b9b0096 0xd34420829d112e 0x22ec44087d912a2)) (q (w 0x29ec16482f11006 0x24244dc8a670a06 0xb7c481840b201a 0x2eb662582f3120a) (w 0x3dc46a847b08e1 0x2284025811f0e36 0x74c411900b071a 0xbc44018bad0366))) (q (q (w 0x299c28182df1206 0x102c80689091372 0x35ec4a2471b9896 0x140c38d83431062) (w 0x403448489b914ce 0x240c62587d90816 0x3540e2440b85be 0x332c4fe871d023e)) (q (w 0x14545b486fb1272 0xcd441889090116 0xb0c15f820510ba 0x331c51682ed123a) (w 0x22ec44087d90fae 0x1c6e29b831f0202 0x137c2778e3719e5 0xd3432782b1112e))))) (q (q (q (q (w 0x238c38d87d903a6 0x200c16f89030816 0x127a4a2cc4b05e2 0x127e37d8b690f12) (w 0x208c0d989511289 0x4040228d8b023e 0x240c20588e30e36 0x312c178880305be)) (q (w 0x33c06a8ab0928b 0x12c08f811d1546 0xc841918945093e 0x22ec44087d71dd6) (w 0x102c47181010a6e 0x242462582f11006 0x33cc2738ee0893f 0x225c54b8e37029a))) (q (q (w 0x214c1a689510c9e 0x102c471871b0fb2 0xbc440182df1206 0xb24484899d1896) (w 0x23e2327c49f10ba 0x33cc46a85ed200e 0x26842a6851f1a56 0x19ac42081b31172)) (q (w 0x8e4121834d0da6 0xac43178d27048a 0x1f640ad864f04e6 0x238c38d88bb1102) (w 0x241416f89030816 0x312c178880305e6 0x217416489091b4a 0x74c45a464f893e)))) (q (q (q (w 0x127c42e864f1046 0xb7c48187d91212 0x225c0a18308893f 0x1c6c3ec81d3069a) (w 0x217416482df1206 0x102c47181011386 0x312c24f82f11006 0x208c49883e285bf)) (q (w 0x270c42e82c905be 0x102c4718101093e 0x200c45d88810fae 0x241a16fcc4b05e2) (w 0x2ed2205c2df1f16 0x2bcc604869d0ba6 0x284c42e836f183a 0x102c46a8ee301ae))) (q (q (w 0x24b447c85bf03f2 0x241417888031176 0x28ec4208c4b05e6 0x98a205c2df120e) (w 0x2bcc37386e1026a 0x13746a28cf2826b 0xb7c48386b109da 0x23542598772893f)) (q (w 0x102c4818f8b0d62 0x23e40fc82f11006 0x241c51d8841093e 0x208a205cc4b05be) (w 0xb7c483840b1dba 0x29040678ab085bf 0x7e45ed8055169e 0xc3c5948af30b7e)))))) (q (q (q (q (q (w 0x235420281348817 0xa942708b9b0a8a 0x17944818cf30b8a 0x22ec44087d70bd6) (w 0x6f45948c1d0966 0x4d420588f8826b 0x4d60de88bb1102 0x2f6c2708edf169d)) (q (w 0x17a447c891919e6 0x4d4420898d0be6 0x22ec4408af31652 0x3d8c1bb4135837a) (w 0x179467984e111aa 0x22ec44087d711f2 0xc7c4ca440b837a 0x12cc46a8ea901ae))) (q (q (w 0x4d442e82c9037a 0x1ac43578daf1046 0xbcc48282f11006 0x127e16f88ef1896) (w 0x127c2708f3919e5 0x102c2b6813510ba 0x1ac43578daf1046 0xbcc48282df11de)) (q (w 0x4d662582f11006 0x13843318b7f11a9 0x17844208cf31276 0x102c2df81350be6) (w 0x1abc6d786b11046 0xbcc48282df11de 0x4d662582f11006 0x2e743cb8d230c49)))) (q (q (q (w 0x198c32182051fd6 0x3d745ed8a070cba 0x24640fc893b054a 0x178447c88411206) (w 0x2d1c2e585e50bd2 0x25c427288d519e6 0x1abc6d784b3026a 0x22ec44087d70d62)) (q (w 0xbcc48282df11de 0x4d662582f11006 0xc544208ac10f45 0x3604184882302a2) (w 0x1a4c3a6885d0592 0x4d448386a30d56 0x21741648d8082a3 0x2672205c6930e9a))) (q (q (w 0x208a24fc2c90296 0x130c26588d51ff2 0x241c16f88ef02a2 0x24220a8ccf3026a) (w 0x193e42e874d156e 0x132c52a86a31576 0x2aec349864e8e37 0xb246d2464f8d46)) (q (w 0x40480288e28ee7 0x25dc0458d8d117a 0x1dcc42e8c1d15e6 0x22ec44087d90fae) (w 0xbc440182df11de 0x171456247a39896 0x299c35f85390c3e 0x131c60e8af3064a))))) (q (q (q (q (w 0x97a45cc68d096e 0x22e47fd405380a6 0xebc3ce87a31212 0x130c26384b711aa) (w 0x175c38d88230c9e 0x1f5c0a885cb0bb2 0xb7c47788bb1102 0xbcc48282f11006)) (q (w 0x54609a89071896 0x109447181011c5d 0x208c07989bf082e 0x2aec4cf84cb11aa) (w 0x200c16f88ef0d1a 0x3012327cc4b05e2 0x19ac2128fa10a62 0x60c43d81c7129e))) (q (q (w 0x208c0798fc3137e 0x1f6426184cb11aa 0xf741da82df11de 0x193c48483d907c2) (w 0x35cc7c088d48e37 0x1a8c349885d0592 0x3e3a3d1c9070e36 0x140c42086d30bea)) (q (w 0x1e8c4118c9f062a 0x1d3442e82c91b4a 0x1c6c35186ab0d26 0x5441db864f1212) (w 0xb7c4778135120e 0x54662582f11006 0x12c175876b0811 0x362c08f80cf1272)))) (q (q (q (w 0x18f40808c2f0a1a 0x1b4c33d8f6511c6 0x1f5c6d283350da2 0x6f459488bb1102) (w 0xcc431d464f8a06 0x2aec484471b8cae 0x151442e82c90c9e 0x6f42658a55193e)) (q (w 0x23bc09a89071046 0x312c178880305be 0xd0438d476b878a 0x54415a8a048e37) (w 0x2aec48347a38ed6 0x3cc52b48b9826a 0xf3c45c84c311aa 0x4d4483828d07a2))) (q (q (w 0xbcc17882df11de 0x1dac1db81511896 0x267c477428d9212 0x7404e48b985be) (w 0x3f4c0e08b57008a 0x183c652892f1cfe 0x1afc07d82030a0e 0xc944e18c2714ce)) (q (w 0x763468c1d15e6 0x7442e8d730ed5 0xf14484828d1206 0xb7c4778135120e) (w 0x22ec62582f11006 0x235204ec7d71102 0x1a3404e828d9172 0x27609a89071212))))))) (q (q (q (q (q (q (w 0x3f2c7b281431afd 0xb246d28335133a 0x3cc27a8a089173 0x20c03c88d50576) (w 0x1b4c281853115aa 0x2f240d9834d16ee 0x30741db88e30202 0x27431e88b910ba)) (q (w 0x200c16f83b50ed6 0x281248ccc4b05e2 0x5443ec852d119a 0x246648c876b013a) (w 0x25167b28b7704d9 0x251404e89190da5 0xedc3b5863d00c2 0xd04138491982a2))) (q (q (w 0x54462580611232 0x188c42049198ed6 0x217448c8693128b 0x4d4483863d1172) (w 0x2743b583b505be 0x3cc1bd8a569233 0x3ea425988d511f2 0x1a4c18886a709aa)) (q (w 0xb7c4778135120e 0x312c179890505e2 0x3dc436948f98ed6 0x5c446282930cf6) (w 0x6cc0e3894f03a2 0x22d46d28335133a 0x1e8c42048c58592 0x240c462885d11f2)))) (q (q (q (w 0xed43b5809d1232 0x27616f88ef0fb2 0x238c56a895d11a9 0x1b3c80285030cda) (w 0x312c17888031b22 0x1dae04e8cf30c52 0x1dac3d1c3410ca9 0x2740a88cf30c52)) (q (w 0x3e0c4a246299896 0x1f641a08339066e 0x253a3b5c85d0d26 0x2352462c34d19c2) (w 0x14ac1888fa309aa 0xad444b8841028a 0x1f64314876b118a 0x241c42e869302a2))) (q (q (w 0x312c16f88ef026a 0x235618882fe8c53 0x225c0d888410262 0x1f6432a8345056a) (w 0x140c30587a30d26 0x270c53386bf01ee 0x312c3148909064a 0x217434982bf02a2)) (q (w 0x2aea0d8c135120e 0x7600e8629898e 0x7448481510ed5 0x241c42e81b11206) (w 0x200c16f88ef026a 0x220445d8c4b05e2 0x14a4679476b8fae 0x1e8e33d8a030da2))))) (q (q (q (q (w 0x1e8c47181011791 0x2743ec81b3129e 0x240c00e8909183a 0x4d4483885d0362) (w 0xbc440182df11de 0x1f5c44088bb1896 0x14ac36947a38ed6 0x2cba47cccf316ee)) (q (w 0x317c3238b6914d2 0x3634375879f0c4a 0x19ec70349198202 0x23e42e5891911c6) (w 0x1e8c1a6829d119a 0x210400e89090ed6 0x6c448185c50c46 0x21743498c1d15e6))) (q (q (w 0x22ec44087d90fae 0xb7c4778135120e 0xbcc48282f11006 0x24220d8c09d1896) (w 0x22e405081851af6 0x91c44b82bb045e 0x33cc0a18241050e 0xd046c08309060e)) (q (w 0x312c16f87d9068a 0xb240ad8135120e 0x2e7a050c09d0362 0x1954481422f8c52) (w 0x141c287860b045e 0x24240458a670d7e 0xc7c3a683351062 0x172c122894f069a)))) (q (q (q (w 0x241c44087d90fae 0x54416f88ef026a 0x28605081b10592 0x10ac6af84e30519) (w 0x299c437850311c6 0x127c6c08909063e 0xb240508cf30816 0x23bc09a89070362)) (q (w 0x2aea04ec09d05be 0x23bc41180a18996 0x193c1fb88a082a3 0x6f42a281511212) (w 0x295442e8c9f0996 0xb2447788031046 0x2744118a5510ba 0xb7c4778135120e))) (q (q (w 0x1baa04ecc4b05e2 0x1d7c26385450382 0x1e7c283850f1cfe 0x1a644bd41358c3e) (w 0x6c61958e6282a3 0x1a8a117c2a504a1 0x2b5a123c691096e 0xad4462428d89a2)) (q (w 0x109423f845285bf 0xd4415c88308817 0x20c4801449f8696 0x18a624f81d1129e) (w 0xd441a582b31061 0x1d360b78da28c9f 0x1dae6528fb10c85 0x1aac263877b182d)))))) (q (q (q (q (q (w 0x1e7e1238ca7134e 0x6dc6528fb10c8d 0x142c26485431a86 0x6de1ff8cfd1d06) (w 0x2d5c5798afb1629 0xaa432447a3983a 0x49a401c4050faf 0x2441ce4823814a)) (q (w 0xb3c4c083089083 0xb444c0485d801a 0x21744f183070616 0x2392437c6cf0da2) (w 0x1fa2440c8051b8a 0x19f433d809d1cd6 0x22e6079817e9143 0xf0a45dcc150fb1))) (q (q (w 0x1ac46d785e509c2 0xbc409548c58d5e 0x2aac2a048e381e2 0x131401c8035144e) (w 0x6cc0e780cd0f42 0xd4178812d0256 0x238c3d687d10066 0x46a095c00b0012)) (q (w 0x286a471c0ff0372 0x114a477cad50202 0x14ec23284170ade 0x23bc08d87a11312) (w 0x2c0048101185e 0x12cc040807f00ee 0x23e618f888e91df 0x2040a88a6d1586)))) (q (q (q (w 0x1f52481c07f00ee 0x1acc2c485eb0ae2 0x1f943ee82e70cba 0x22844e286c10d86) (w 0x54453688f914ce 0xd8c04e87e9139a 0x25b4648867d0cf6 0x140c040807f00ee)) (q (w 0x162601c803508e2 0x130c450c6b10fc9 0x1624482c7ad11f3 0x12cc00580090fa2) (w 0x142c36887988b13 0x2624229841708ca 0x1dc00580090986 0x2284259808100fe))) (q (q (w 0x12cc00580090fa2 0x1fc298831f0f9a 0x1f3447780cd0202 0x3cf42c480090fa2) (w 0x2412450c00b0256 0x33425988a11332 0x3cf42c487cd11de 0x2c00487d10256)) (q (w 0x2447c87d09143 0x2c6247cc4b30016 0x56c0aa8907866a 0x23e44c480df1332) (w 0x47c00b86e30e0a 0xafc29d879914da 0x320c79882c10586 0x1dc3dc8029145a))))) (q (q (q (q (w 0x404259808100fe 0x243e887cd019a 0x114c482453b8016 0x33429d88a10cd6) (w 0x12cc2c487cd11de 0x4ac79e80090fa2 0x1984351453b8016 0x19e4104809c8b13)) (q (w 0x16241758b110e0b 0x1e6408086b10fca 0x2c0048ad50a16 0xc7c38286d09143) (w 0x162417482eb11df 0x162600580090f32 0x17943ea83690f7d 0x1abc27c84e50786))) (q (q (w 0x142c45085890fca 0x2b5454287a10a06 0x14ec00487d11ec6 0x2c0958f3d0202) (w 0x246c20281fc8b13 0x1f7404e85410a8a 0x6f461780cf0f62 0x172c2f485e11ba2)) (q (w 0x23141e187a10faa 0x1abc35884f312e2 0xa40058009190e 0xe401b87b90f86) (w 0x5544f0899883fb 0x29b463483350612 0x1dc004815b14aa 0x3f723d8c08100fe)))) (q (q (q (w 0x374404e82db057a 0x3c3427a84e30786 0x7f43f287b10f42 0x243e88039006e) (w 0x4ac79e81010a76 0x1fc2c489890016 0x39fa0fec0770102 0x13d42c683c30b96)) (q (w 0x114c17589af0952 0x197c20f83090f42 0xc7c0de84170cce 0x14fc2328a6d18d2) (w 0x3f1c196832b12d6 0x1fa428587191e62 0x1f443dc802903fa 0x3cf4080853b0012))) (q (q (w 0x16244c4800b0256 0x7f603b808100fe 0x273429984a502fd 0x19ec52584748787) (w 0x1e840d9807f0786 0x11c42818541037a 0x3cf429d8039006a 0x2400587d10256)) (q (w 0x1e820fec1fd0f9a 0x246178a270ade 0x1eb21e1c0cd0016 0x244b68c931b42) (w 0x33401c800b006a 0x10f425289028b13 0x15bc3f489cd0a66 0x6f42c487a10cf6)))))))) (q (q (q (q (q (q (q (w 0x1f3423885030a82 0xe401a80cd0786 0x3cf400487d100fe 0x7f429d800b0256) (w 0x7f60e08e188257 0xbac13f820916d1 0xee213fc101145a 0x5621dcc12b0d02)) (q (w 0x1fc004817f14a2 0x1a4c35143c381e6 0x12cc4ae8c690a77 0x125c1e184f70fca) (w 0x1f440de87a10256 0x6cc0058f3d0012 0x2a9c16d43c38d02 0x1ec60bf84ad0b13))) (q (q (w 0x109407983c309c6 0x6cc0de87a1092e 0x1f443408039006a 0x2c79e812b0012) (w 0x1ec21e1c3b90f9a 0x109401c803501e6 0x17bc15a82708f63 0xffc57f87dd0f26)) (q (w 0x2ca408f839f0802 0xd8c1bf8a790096 0x1a043dc87c314ae 0x1e843df8f3d0fa2) (w 0x1dc03180090016 0x22840668a0a9143 0x1f343df83c30f62 0x2c79e83b50772)))) (q (q (q (w 0x279413a82208f63 0x127213ac04b1d76 0x37c0038c690e06 0x100413a802112ba) (w 0x310c1cf839b01f6 0x29e40258a0b023e 0x56c0798a5706c6 0x1f0c01487b103ba)) (q (w 0x1a0403f80770f72 0x2c79e80090fa2 0xee43df84310786 0x112c25285888f63) (w 0x109401c80350f62 0x1ec61dc87cd0256 0x1622450c04b1595 0x12cc22585410a06))) (q (q (w 0x4ac2128039006a 0x243e883b90f9a 0x32643ee45898016 0x11e42818533192a) (w 0xe401b80350cfa 0x2c00487d100fe 0x3b244de47dd884a 0x25746348c1d15e6)) (q (w 0x1f9464f84b70f42 0x150c1f884010d62 0x11e428185330a82 0x1ee43e18029006a) (w 0x243e8807f0072 0x1f7404e84250016 0x23143368a2a918b 0x16243ee809d0b62))))) (q (q (q (q (w 0x1efc1e1800b1e7a 0xf0e3d883b90f9a 0x3d9a2c4c67b08f1 0x24dc23c86cd0cde) (w 0xd400487990cf6 0x1ec63e680390016 0x4ac34083c3092d 0x1a0421884968787)) (q (w 0x35cc3d047dd8256 0x23e666183c2918b 0x11c35f861d15cd 0x46c09082e10082) (w 0xb04330800b0012 0x6f446249038586 0x19f404e88f91206 0x262421284790f7e))) (q (q (w 0xd4281850f0fba 0x3cf400487d10072 0x29b41dc87cd0016 0x1dc04083c3057e) (w 0x1043df47dd80fe 0x23144c448f9823a 0x2b9c47c80d901aa 0x1b0419682e103fa)) (q (w 0x243e887dd1b1e 0xb04330800b1e7a 0xf0c15f8a6d0586 0x1f7603f80770102) (w 0x4ac3408c33092d 0xee43e6867b057a 0x2c00487dd0f32 0x3c443543b98786)))) (q (q (q (w 0x8823eec3b90787 0x49a049c21f0126 0xcc01a80ed05e2 0x19844cf48c5839e) (w 0xee446287a091f3 0x1f32481c00b0012 0xd420b84190b12 0x292c23c45898072)) (q (w 0x36dc1dc49058cf6 0x4ac3408e428773 0xf7427e412b8fba 0x1e6435886af0a52) (w 0xd423c850302a2 0x242600580090072 0x1f94484812b0f99 0x19b43378c6914aa))) (q (q (w 0x1f44481815b0772 0x4ae00580090fba 0x1f941dcc4b30d61 0x35c7ab843d0fbb) (w 0x257c3ee49038832 0x49c0668419087a 0x764019803505e2 0x1ea648187a90256)) (q (w 0x1f643ea8d170b39 0xe401b8cc506d2 0x12cc7be8a850f7e 0x1e844628f3d0256) (w 0x1f5600580090f52 0x302a3eec741062d 0x116c218812b0d02 0x2c79e8ad50a06)))))) (q (q (q (q (q (w 0x1e8446287d503a6 0x4ac004800b0f52 0x10561ea84148f53 0x243cc85230f61) (w 0x1bea3d8c7cd0016 0xa045df87891812 0x3cf406b8c1d184e 0x14dc3e180290016)) (q (w 0x1f943d881510762 0x1f5609587a90312 0x140c3ea848308e1 0x6243f287b102a2) (w 0x1f340958039006a 0xbc409647b18f52 0xcc01a848303b2 0x240ad8ee08fab))) (q (q (w 0x1f543d88c690862 0x1ec609587a90f9a 0x23161a6829d1a65 0x176c4f189510c71) (w 0x1f6433e85a1060e 0x29b463487bf118a 0x1fc03b8039006e 0x1f343ea8f3d0102)) (q (w 0x2c3d081d30f52 0x1ec409586b70012 0x2641b283988bb7 0x11c2e881210ef6) (w 0x1bec09d87bf0606 0x1e143c487590e22 0x3ec5db82810f0e 0x54419283b1177e)))) (q (q (q (w 0xafc60e89c3184e 0x1f0c3dc84d70052 0x22ea481c12b0a6e 0xe641b2877b0c32) (w 0x1f0c02381210132 0x1efc3058bb70f72 0x22ee3c387590f0a 0x48414080411c91)) (q (w 0x1c8445d81c50df6 0x2efc3c287890f1a 0x1ee426b86bf0052 0x4ac3df85370f86) (w 0xc7c3f28a6718de 0x135c48185db1dba 0x3cf429b87b90f86 0x4ac3d487cd0faa))) (q (q (w 0x2400587b10f42 0x2f7c20a8c2c89af 0x56433784b30302 0x162449b8479087a) (w 0x1e64291867b201a 0x1dc01c803509ae 0x74c3d487cd00fe 0x2c3d887a10256)) (q (w 0x148c48244158012 0x2c01a80090f32 0x2aa226bc7cd0072 0x2722c4c039006e) (w 0x182c3df8589118a 0x24426833f0762 0x1adc040807f0016 0x105406684d714a2))))) (q (q (q (q (w 0x243d887a103a6 0x1f3400587d51e7a 0x223a20ac12b0f52 0x1f940a88a6d115a) (w 0x140c4c087e91f16 0x11ec58284710cf6 0xd40048973084a 0x10544c4812b0072)) (q (w 0x11c603b808100fe 0x47c333804b04fd 0x40423284691b16 0x2c0d981d91e7a) (w 0x305433f44d78256 0x35cc0aa84270ce2 0x22b435e860b0612 0x5443468a6d18d2))) (q (q (w 0x262434080090fd2 0x1dc040807f082a 0x3fc79e458988e2 0x16cc0ec84d712b6) (w 0x3d9404e89510412 0x1b4436986790c16 0x267455a89810492 0x29b463483350ee6)) (q (w 0x1f34040807f00ee 0x2c3d0812b08e2 0x32243df44d78012 0x1f3400581d91e7a) (w 0x3cf22edc12b08e2 0x1c8600582f1188e 0xd2c79e831f1459 0x2c2ed8721025e)))) (q (q (q (w 0x1fc20a89890066 0x11c43e680770102 0xbc409745db8256 0xc4c352412f83b2) (w 0x135c3d8c6930f53 0x2c2c480090f42 0x346c6e88d1c89af 0x115c38287d907b6)) (q (w 0x74c2b78fc30bb6 0xe401b84d709d6 0x247418f84170b12 0x404232866705d6) (w 0x10544c4812f1e7a 0x4ac03b808100fe 0x11c43e6800b0066 0x135e0b1811e806f))) (q (q (w 0x199466582830b21 0x1c8410485b31992 0x3341f1811d2022 0x1f0c014898b14a2) (w 0x4bc79e81010f72 0x20403f84151312 0x1f34005812b00ee 0x204536803308e2)) (q (w 0x1e843d8807f00ee 0x29b2014c0090016 0x10544c480291ae6 0xa603b808100fe) (w 0x28b417588ef0f31 0x140c01482bf1386 0x3cf40808009006e 0x1fc20a8989025e))))))) (q (q (q (q (q (q (w 0xcc09580770102 0xa623887cd0016 0x4ac0148f8b0fc9 0x20403f84151312) (w 0x12ec7b0402980ee 0x4ae18f8bc6806f 0x4012097c2f305b9 0x3c422c4415866a)) (q (w 0xa417987e088e3 0x176e2c2867e8b13 0xe3233fc96f0139 0x161431d438d8b0a) (w 0x165e2cb809c8c77 0x272315c62b0139 0x167c04e45998b32 0x166e2cd809c8b3f))) (q (q (w 0x2722cec59d0139 0x161431b45a18b42 0x84e2c282128c6f 0x27233ac6750139) (w 0x19e404e467d8cfa 0x189e313809c8cf3 0x272318c6310139 0x18b404e46358c6a)) (q (w 0x83e107809c8c5b 0x272382ca5d0139 0x161453d472194b6 0x1efe2c28ad88f73) (w 0x2723e1caed0139 0x33a404e47cd9712 0x1f662c28d088fab 0x2723f2ccfb0139)))) (q (q (q (w 0x358404e47e99a32 0x22b66f5809c911f 0x394a45dca9f0139 0x161414b48c58b0a) (w 0x23be58f809c852f 0x272481c9d90139 0x16147994905964a 0x24662c28f209213)) (q (w 0x272341c6830139 0x3eac04e493794e2 0x25162c28fca813b 0x1c6a4afc5851ec9) (w 0xa43f045858b0a 0x10fa38dcb210053 0x2be43cd83691686 0x26243c884190b12))) (q (q (w 0x1c6c24084870f4a 0x1fc03b800b0012 0xa203bc0290102 0x1624088807712f2) (w 0xbd46ea802880ef 0x2c03b87bb0052 0x11f478e40778012 0xe60148039006a)) (q (w 0x261a03fc60b0b39 0xcc01a848b05ee 0xbcc33f40338052 0xcc3dd8d4b006b) (w 0x1dc01c87a50052 0x243c880090016 0xcdc36940098016 0x140c362400b8c5e))))) (q (q (q (q (w 0x16843d284790c16 0x27cc516820101ee 0xd841af8c271386 0x2434c8325057e) (w 0xce51e84748053 0x150201cc2a50c85 0x47203bc50f1762 0x206604804b15fe)) (q (w 0x2904245c38517d1 0x1b9c1758fd70eb2 0x87c110829f1996 0x3a222c4c5b30412) (w 0xc3c09246c583f2 0x244298a8e824b 0x130c1648f808e37 0x235c478890d0fc3))) (q (q (w 0x99c11c871a92d7 0x140c56a880484cf 0x214c1a5855905e2 0xbc4440471b8012) (w 0x1c6c14387e50692 0x99c7c3860507a6 0x235c4b5900d11ca 0xcd41648d7d0ee6)) (q (w 0xf7454b8b868e37 0xb246be871b0d62 0xb2451b471b866a 0xb3c168801290a7) (w 0x10944a2872092d7 0x241c1828f590cf6 0x21724a2c3350e36 0xd34143824912ba)))) (q (q (q (w 0x2adc4a282670a9a 0xcd438d8907060a 0x116407989808493 0xf741ec824915c6) (w 0x241c55b84ad170e 0x19e2124c3350e36 0x1b4c368826792be 0x3692124c3350492)) (q (w 0x842124c24912d6 0x3db430042878512 0x2404442898c0a 0xc1600488308113) (w 0x225a300c009106d 0x243ae46058012 0xabe00482ae8e37 0x22f23aec0091169))) (q (q (w 0x2405348318012 0x20de0048ae0814f 0xeca42ec009110d 0x2446443b38012) (w 0xd860048360910f 0xef21dfc009077d 0x241ae43bd8012 0x21b6004886c86bb)) (q (w 0x2b7a44bc0091199 0x2452448b58012 0x79e00481e6917b 0x34aa464c009129d) (w 0x244d448cd8012 0x253e00489b0928b 0x380a4b7c0091c1d 0x244d549738012)))))) (q (q (q (q (q (w 0x25ee0048e1c92f3 0x4ca434c00910d1 0x2458441338012 0x26260048da2930f) (w 0x3eea091c0090245 0x247fb49958012 0x1cbe004872e9343 0xb7a4d4c0091efd)) (q (w 0x2424f42df8012 0x18a60048628893f 0x1d32327c0090c9d 0x92442f40098012) (w 0x13cc2708b868493 0x25ac4ae8e6e8e9b 0x3cec2ec83c11bc6 0x19f433849ab92d6))) (q (q (w 0x1d3435849b1884a 0x4044fe88a29373 0x26ac4dc49bd91ca 0x25ac16a49b990be) (w 0x8f44eb8e6e937f 0x3eb400949cd801a 0xcc4109867c93b3 0x7bc3388ac1137a)) (q (w 0x8f4066896b1352 0x132c2ac88f08427 0xd1418586a31302 0xf841e982690682) (w 0x8f410985ff07ba 0xb6c07988250512 0x26ac4b582f1100a 0x34487890d0d1a)))) (q (q (q (w 0x217c4dc89bf13b2 0x95c11142138492 0x263c00942578442 0x4cc0e488968513) (w 0x3c420543d38c9e 0x25ae07e811c8817 0x2bea4c0c2390111 0xb3c53549ab8806)) (q (w 0x26f62598b609373 0x29024dfc3050611 0x2786090811d0376 0x280e4188f7b0111) (w 0x1672502cf2305b5 0x3bd411f4a098b1a 0x18ac366423f92ba 0x28ae1c085a09437))) (q (q (w 0x23d46a68dc90d61 0x26c41f188de946f 0x7e4114885887c7 0x178415288ed1dce) (w 0x372427085a30bca 0x20f435886af1b5e 0x207c3ff81df146e 0x22cc07980f11e46)) (q (w 0x10c447a87cf10f2 0x1ac447a422998a6 0x28de1788e928b47 0x8a447a8f5f11ed) (w 0x260c03e80f49477 0x168c11488f50fa2 0x87a03ec83d146e 0x3d845c889391fa6))))) (q (q (q (q (w 0xdbc1b98c09201e 0x28f62e280d71426 0x2fbc497827b0ba9 0x340c0f9800715d2) (w 0x21e44598a3d1b4e 0x3d848078c090f9e 0x10f433186671486 0x2fd4476427b8b8a)) (q (w 0x334221836304f6 0xb343c182db103e 0x23d441e807d015e 0x8a446885a30966) (w 0x97203eca370ffe 0x2c2c558831b046a 0x87c1128205008a 0x23b211ac2511736))) (q (q (w 0x1cfc11a81f91a8a 0x9445a386e10e56 0x1f3c43c88b31736 0x8a446884b30b8a) (w 0x1f41528a370ffe 0x139469b85cb02b6 0x8d62d188f509f2 0x1b6c18f8bfd1475)) (q (w 0x9445a3843d178a 0x289c46f8c091736 0xa9411a881f01ae 0x12cc51b87ff00fa) (w 0x21e445985c50b46 0x1f611488d10f9e 0x23b45758e5b1139 0x8a446888f5125a)))) (q (q (q (w 0x168c259807d11e2 0x8d60e486048453 0x23c477682291079 0xb7203ec8f500fa) (w 0x1f447982f30896 0xbcc24842298b46 0x1a2c114807d11e6 0x28dc03e88f305e6)) (q (w 0x8a60258af480fb 0x97615f8af3132d 0x9ee1798e9505a9 0x12461b485c10af1) (w 0x225c13281431341 0x18ac36745a3910e 0x23243ae45d58cf2 0x1d7618889a68e57))) (q (q (w 0xe2a3c1c9a700f9 0x177c2f68d371bf6 0x17b631587050afa 0xcd44f982bf10b1) (w 0x7544184887863e 0x3f6a0eac9450692 0x29044fe48f5857e 0x22cc43c82db019a)) (q (w 0x88c1408b5503ee 0x100c15286430096 0x170c51b87ff1602 0x77c41e827b11e6) (w 0x28ee478889d0596 0x216251ec6c51139 0x1b7416d82c91bba 0x292651d807d107a))))))))) (q (q (q (q (q (q (q (q (w 0x3f442688a0511a1 0x1f45248e951476 0x3f342034a05907a 0x3a1251dc3c706ea) (w 0x1f418a86a50d26 0x6ba524cf23107a 0x18ac3908425084e 0x20f449e81af8cf2)) (q (w 0x23b45028a490596 0x29243c188f69493 0x1e0e41e807d062a 0xe0438289a711ed) (w 0xd8c02585c90736 0x9ec4798581113a 0x281451b87ff00fa 0x3340fb80809493))) (q (q (w 0x22cc43c8c5313ca 0x20f418a8a490f72 0x28dc3ff889d0096 0x9ec479807d0f06) (w 0x1e0c11f881e8f07 0x17b451e88ec847f 0x8fc4688a05107a 0x3f5a2f6c27b11e6)) (q (w 0x3a123c1cd010d8a 0x17b43dcc8f70eba 0x23da51ec07d107a 0x256c196860b082a) (w 0x307407f88591992 0x28dc3ff85b30412 0x21ba524c27b11e6 0x1b9a395cd270e56)))) (q (q (q (w 0x295e5038223008a 0x2ba40f8825d0b11 0xa8c1a681b31662 0xbac07d8a57053a) (w 0x1cac42c82bf15e6 0x21e43e788870cf6 0x824502883d1166 0x1ffc11f88d10b66)) (q (w 0x292413d88f3146e 0x28f441e87b914b7 0x1b4c47b47b980fa 0x256c18f860b0d76) (w 0x2b5408085031992 0x16cc10487b911be 0x8fc46888f3147a 0x1ee651b87ff04f6))) (q (q (w 0x1ffa51ec3150519 0xa1248cca371232 0xa7c195861d04a6 0xfc0258bb30b12) (w 0x23dc4d38257008a 0x82448c8a4914b6 0x1f3c51e86dd03be 0x1ee406688b310f2)) (q (w 0x8fc46885b3127a 0x9ec4798a370ffe 0x3062129c83d00fa 0x384c4978bbb031e) (w 0x319c5ed85d30f06 0x23b457581f9186a 0x20f445988790f9e 0xdc3468a050c7a))))) (q (q (q (q (w 0x234412985ed11ee 0x33451b87ff047e 0x1f413d88f30f72 0x9ba11fc23f15f2) (w 0x5fa129c2410bce 0x367a142cf2f0c02 0x7522c4c8c902f2 0x2aea0eac2b505e2)) (q (w 0x1f446885ed89a2 0x1f441828fc08c03 0x1e0e11f89d700be 0x2cc450580d11fd1) (w 0x2f4c1a285888f73 0x207c34982f90dba 0x23cc46881891d0e 0x314c11f807d04f6))) (q (q (w 0x23440c4881f1162 0x180475b427b80fa 0x162611f827b10b2 0x180611f80610f05) (w 0x71c46488971b05 0x1f44304899c8dbb 0x8fc19a8ac11372 0x9ec42c858911ee)) (q (w 0x1f447848d4084f7 0x8fc4eb80f30c02 0x9ea2c4c2c904f6 0x2ca45a746019f5a) (w 0x6c43528abb02ca 0x3343ff88f70d1a 0x8f44c18a870ee6 0x22cc43c87d103be)))) (q (q (q (w 0x207c03e827b047e 0x207a2c4c6010b12 0x1a4c13d80f30f52 0x314c03e858910b2) (w 0x40446f4811c8b13 0x33dc4f046018202 0x228410481fb1b7a 0x207c3ff81df0096)) (q (w 0x33407980f11e46 0x16a413d88b310f2 0x182644e88ed0abe 0xd3420988871541) (w 0x34e46ce865914a2 0x2b6c6de860b053a 0x23b42c488f10412 0x1e0e3ff889d0c12))) (q (q (w 0x376446f847f1cf9 0x182444e88ed0f06 0xe445b3460984f6 0x252c11f478393ca) (w 0x8fe304858911e2 0x268a304c3f50cb5 0x1cdc15547838f06 0x6bc4784737812e)) (q (w 0x9ec11f8e950b12 0xbf619282fc835f 0xc4c7918e950d26 0x1f413d80f3103e) (w 0x1f40d788f680fb 0x1ffc1f1881e80fb 0x1f3c07880f318d2 0x8fc13d88b310f2)))))) (q (q (q (q (q (w 0x144203ec07d019a 0x6be35f86bd0656 0x348203ec07d18a5 0xc94482423f97ee) (w 0xfdc263854484f7 0x33e42638cb487c7 0xfac2c7458997ae 0x118c3e7c66307ce)) (q (w 0x1724025839c8fa3 0x207e2e18bf88fff 0x20f6008800f0f15 0x1f20e9c1d300f9) (w 0x120403e4487890e 0x1236246807c8903 0x1f2274c4e900f9 0x151c03e44898912))) (q (q (w 0x13c6278807c8a8f 0x1f2275c4eb00f9 0x13bc03e44ed89da 0x139e273807c89df) (w 0x1f2206c40d00f9 0x147c03e45238a46 0x1486290807c8a3f 0x1f2293c52700f9)) (q (w 0x152403e45258a4a 0x152e2a5807c8a93 0x1f22a7c54f00f9 0x154403e44118822) (w 0x154e2a9807c8aa3 0x1f2241c48300f9 0x153403e447b88f6 0x7660ec807c8a9b)))) (q (q (q (w 0x1f226dc4db00f9 0x137c03e44dd89ba 0x147628e807c89bf 0x1f20e6c1cd00f9) (w 0x76c03e41cb8396 0x75e0eb807c83b7 0x1f22aec55d00f9 0x155c03e45558aaa)) (q (w 0x15662ac807c8aaf 0x14ba03ec55b00f9 0x14dc298452f8a6e 0x14ce29b85328a63) (w 0x1252209c5370825 0x14dc27d44958a6e 0x13f629b84fc89f7 0x77227fc53709fd))) (q (q (w 0x14dc24b41dd8a6e 0x123e29b848e892f 0x3f8229bc4e31c21 0x16bc7f1455b8b8e) (w 0x1cae19a872a90b3 0x3bfa2bdc3b50af5 0x1a641944879831a 0xc9e34c83268653)) (q (w 0x1daa1bbc1bd06ed 0x18b432c476b97f2 0x76c443c0890c0a 0x22762aa855d0346) (w 0x30c2450c5c517f1 0x13a435848b38966 0x237e29186cc91a3 0x1ac46d784dd1079))))) (q (q (q (q (w 0xb54166878a91db 0x230c478c2f312fa 0x207e40f88be91e7 0x2e944798895125a) (w 0x1cc1d083a700e2 0x230a479c3a900da 0x3a044b748f7806a 0x1f2c455867d084a)) (q (w 0xf941cb846306d2 0x1c403683e907ce 0xea41d383a100e6 0x23cc44a88f70b7a) (w 0x2eac32f869910a2 0xec442847cb85b6 0x1f2e3e583eb0592 0x207a428c5e1117d))) (q (q (w 0x16f473b48f3980e 0x2e9247bc3e707ca 0x225445588f711e6 0x1cc1d083a700e2) (w 0x207a479c3a900da 0x1ac4270883d0bc2 0x22544798daf0d5e 0x20f458a8850903f)) (q (w 0x399c27484e10fee 0x1a0c456485187ce 0xf9473c46838cf2 0x325c5d248f387ce) (w 0x22ac34188bf11e6 0x36bc35886af10a2 0xe84039807100da 0x232c44a83a9074e)))) (q (q (q (w 0x207c461406d8f96 0x1f3c042406d80da 0x22bc038c5b107d2 0xfa41f387d080e7) (w 0x22dc2d388948743 0xea62d7806c874f 0xe9c1d4892d117d 0x1b445783a100da)) (q (w 0xe9e45986b080db 0xea61d38d7711d9 0x1a1a2d3c4ed0d69 0x19dc17986838902) (w 0x1f2c45088c28f97 0xe9c1d488bf00da 0x155c054855480db 0xea60368574874f))) (q (q (w 0x22fc5fc85c71129 0x1c142ba88ca8b8f 0x22541c5807100da 0x121c23d88c3115e) (w 0x139c2aa40718b8e 0x19ac5ff4575881a 0x2c8446147cf81e2 0x2241218da48fa3)) (q (w 0xb2c079819d02a6 0x114c1d384b1001a 0x109c26d8557119a 0x19e433d807282a7) (w 0x232c0a9883d18f2 0x1c43e885750752 0x1c12038c8950b8e 0x148c457838b0742))))))) (q (q (q (q (q (q (w 0x1c42e483a91196 0x230c24387d080e3 0x1c62e3889500e2 0x11a2039c1d90251) (w 0x16f444a41538202 0xe862128720833b 0x15d616682cb0f15 0x16c445f83a11159)) (q (w 0x15d41cb88950b86 0xd8c44a83a91196 0x22ba1d4c3e707ca 0x115c20b842508c6) (w 0x12cc265881701e6 0xfa41f383e50a7e 0x1b603688c700e2 0x15a21d4c3a90b01))) (q (q (w 0x22dc0ce806d06c6 0xbcc4bf406d8752 0x230c23e8b44833b 0x1a2446143a980da) (w 0xf9c0a943e580da 0xf9445787f707d2 0x16d468a41538752 0x19cc33a8677115e)) (q (w 0x1c41f5889502a6 0x2be4036c06d1186 0xce429386d280e3 0x1b447b88aa82a7) (w 0x1c445b88f11186 0x2d0c683406d912a 0xea6257867080e3 0x2ea1f2c4ab0ce1)))) (q (q (q (w 0x18021f3c4311a4a 0x17c18243e980da 0x19941718f9e87d7 0x199417185928957) (w 0x15a60418af6895f 0xe5c1cf804915f5 0x15d65d08ba707fe 0x14422e3c2a516a9)) (q (w 0x18065e0841917a2 0x274a33ac40d0ab9 0x309c4e187190406 0x1c860368a288d13) (w 0x2a723c5c06d1481 0x1b444147d180da 0x205e0368b5e8fef 0x2d3a40fc06d162d))) (q (q (w 0x1b4373483d80da 0x1d8603687608dcf 0x1bd2428c06d1615 0x1b403a46f580da) (w 0x1bde03686f680eb 0x1baa37dc06d0df5 0x1b43b346eb80da 0x1dee036877a8ecf)) (q (w 0x1b62372c06d0dc9 0x1b41d746d980da 0x220e0368bb4875f 0x1d8a44ac06d1731) (w 0x1b44bb476380da 0x22ae0368bfc9143 0x1a457c06d1765 0x1b4551400780da))))) (q (q (q (q (w 0x1276036849c9167 0x265a45bc06d16d9 0x1b437f48bf80da 0x1d2603687488dff) (w 0x24e2461c06d1789 0x1b469148c780da 0x23b60368b729197 0x332a478c06d1959)) (q (w 0x1b455248f380da 0x24160368c7691ef 0x3aba48cc06d191d 0x1b474b493980da) (w 0x24be036892e92df 0xb124bbc06d1e91 0x1b470a42c580da 0x26760368a20932f))) (q (q (w 0x4924dcc06d1705 0x1b47d8412580da 0x28160368ab093a7 0x3f4a510c06d1bd1) (w 0x1b46144a2980da 0x28f60368fbc946f 0x2bba520c06d1e8d 0x1b400e4a4980da)) (q (w 0x1ca60368728803b 0x2021bbc06d06ed 0x1b43cf408180da 0x6de03681b68f3f) (w 0x278209ac06d0269 0x1b412e49e180da 0x295e0368a5684bb 0x22ca036c06d0f71)))) (q (q (q (w 0x1b8437340918122 0x296e6a588988f73 0xdd252eca1f1131 0x1d443b04a6b8e9e) (w 0x2352538c37514db 0x60a46ac2bf064a 0x286a53ccdab155e 0xae41a64a1b8cf2)) (q (w 0x3dd44154a7b83b6 0x17846a484e509ba 0x243c35886af1b5e 0x2a744b888dc953b) (w 0x2a8e496890e953f 0x2a9627384db1a91 0x136c553cd511b65 0x76c0e688869553))) (q (q (w 0x3c41788128910f 0x2aae26e88728253 0xa12557c2730111 0x3d143d642858296) (w 0x275c164856f050a 0xd240ed8304850b 0x7344c0456f8c9e 0xcd45478a7b04d6)) (q (w 0x19ec29186d09303 0x104441886d29563 0xa440444ab78c96 0x195c2fa88728523) (w 0x2c28f854f1516 0xad40e680890c5e 0x17d42f188728017 0x20c4005834c8a9f)))))) (q (q (q (q (q (w 0x137c2ac400b856a 0xc4c4d24a8b83a6 0x23745478855134b 0x236c25982b51576) (w 0x2a2c40d855909ba 0x296c3fd4a8b83b6 0x18f418f804f809e 0x1a1433b88cf0cfe)) (q (w 0x204c3024a5b85e6 0x204e336849f0692 0x204c42a8325009d 0x335446e863d14b6) (w 0x1a1433b88cf0cfe 0x104432b404f85e6 0x296e0e9834c9027 0x1e2a561c2f11d15))) (q (q (w 0x2bf40fb829f0546 0x8240258f151b7a 0x295416f881a9597 0xc7c1a6809f0016) (w 0x1c5c15f88dd13e6 0xc14208858495af 0x28340d98981069a 0x90440d80cd1416)) (q (w 0x2154788898b14a2 0x236c138826b15ae 0xa7441c892d0bde 0x2b0c3fd8dbd1596) (w 0x236410485b310e2 0x27f22c2c899009e 0xaf456187fb1262 0x2264104858505d6)))) (q (q (q (w 0x2606208807c8b0b 0xb0c33480b905d5 0x2374346861911e2 0x2f6c2b884991bf6) (w 0x20e415a86550a9e 0x1f1c56d893b0c16 0x236444c82090b66 0x1614469855f009e)) (q (w 0x24f441c4ad791b6 0x7e441c4ad98be6 0x195414e82b5043e 0x2b5c56d860b15b2) (w 0x8242d9858511a6 0x2aaa2c2c04f11b2 0x1abc3588daf0bc2 0x2b5e2f88e6c9557))) (q (q (w 0x1abc6d785e910e5 0x19743e24ad991b6 0xa140aa47c58d46 0x6a45288175017e) (w 0x366446e40bf895a 0x1ac20bac0bf120e 0xa1646d8ad9094a 0x2b7e0e681db0111)) (q (w 0xb2414281750611 0xabc32b40bf817e 0xa1642988d882eb 0x1b4418382670da5) (w 0xb24157c33504cf 0x4044ad4853817e 0x1fec570c2090b66 0xa144298a1b03aa))))) (q (q (q (q (w 0x19ec46786d30c16 0x2fe05f83350da2 0x6f40d88b291d69 0x22c4c582f10ff6) (w 0x206c46b831f060a 0x2acc7768a9709ba 0x21c446d8ad90d62 0x2fc46e82c90f8e)) (q (w 0xf4e17883d2850b 0x1a8c0b2816717d9 0x206c46e868d134e 0xa141e987fb1e22) (w 0x2a2c00540bf817e 0x2e2a7851f156e 0x233a142c04f11b1 0x1f9433d8209159e))) (q (q (w 0x12cc05d88c91a4e 0x2c52a881b0d46 0xafc34981d50ff6 0x1b7a005c0bf10aa) (w 0x15cc62d80250172 0x15842e889cf0cd2 0x74c80043d3857e 0x12cc1e9875f098e)) (q (w 0x270c1d886a31716 0xc4c10282031036 0x237438b89a7184e 0x21c414285bf0016) (w 0x2fc42a86930f8e 0x153c24c863d11a6 0xed41e085fe8017 0xf4e4948854850b)))) (q (q (q (w 0x740e9454f817e 0x2aec69784b30176 0x206c19288b10ff6 0x21c446e854f0626) (w 0x235c05f88550f8e 0x18d42cd401d8016 0x1834514454f8cf2 0x9a2398cadb0e62)) (q (w 0x153c2ff828f07c2 0x91c26387311176 0x23240e983450686 0x1a7c3e388710176) (w 0x12cc00e88d30b6e 0x2fc42a86930d46 0x225a005c00b11ae 0x2c0f3894f038e))) (q (q (w 0x7405f8855183a 0x1ea440d400b8222 0x2fc42a86930016 0xcdc15683488017) (w 0x1fec17881e712e6 0x1eb2005c01d0016 0xbcc58e401d931e 0x25f43d6800b11b2)) (q (w 0x2be400588d905e6 0x1c8406786da8017 0x2bcc5ed81fb0dee 0x6f42a28405183a) (w 0x16dc3e388710ff6 0x1e24516851a851f 0x2cbc3728ba10642 0x2e42190cc1d057e)))))))) (q (q (q (q (q (q (w 0x15142a08321051e 0x2b0c3fd81bd1236 0xa3e3e388710b6e 0x3a2a190c1bd14b9) (w 0x236419087fb05ea 0x235c05f8855051e 0x12642fc88d30be6 0x206c35884dd0966)) (q (w 0x17f42f488731566 0x1abc005c00b11b6 0x9ac0d08290851f 0x4002148c271013e) (w 0x2ea190c2ad1192 0x3d0a2a7c35105e2 0x232440d826b046e 0x2c190854f1036))) (q (q (w 0xc4c40d86a30966 0xa3c46d86930d4a 0x195a147c0bf10aa 0x20c44f984110c56) (w 0x104432d4321863e 0xa3c66a88d88a9f 0xbcc38b867e8bfb 0x2fc42a85fd11ba)) (q (w 0x11ba05fc28f11b2 0x20c41a4428f8a46 0x17f60e681db112e 0x1662390c313196d) (w 0xe5451d47318716 0x15e43248ced0036 0x16dc0fc82a5044a 0xdd43a788ca872b)))) (q (q (q (w 0xfec202801b0cba 0x89449d857907fe 0x16dc1ca81b10c92 0x1e723d4c2a503f2) (w 0x6c31283750ea6 0x174c2bc83ff07f6 0x1924321822503c6 0xa940fc85b7072a)) (q (w 0x1ea63d4875395a2 0x235c05f88390f8e 0x376c46c485391a6 0x28aa429c853129f) (w 0x13c4294a2b8402 0x29766ec88d29477 0x233a545cddd10a9 0x22644298a5d0b0a))) (q (q (w 0x137427688728b0b 0x29764dc8544919f 0x236c559cad70d5d 0xf1c4dc4ab790a6) (w 0x174c2bc8feb0a8a 0x139440d81bd1d76 0x2adc24c86b10966 0x7e42df863d10e2)) (q (w 0x2aac05f883911a6 0x28ec46c885311b6 0x15141e388a0956f 0x27dc03b85d30af2) (w 0x286c40d88dd037a 0x1ac425984a509ca 0x16143e388710932 0x2aac46981f90b7e))))) (q (q (q (q (w 0x28ec46c885311b6 0x20e455b82a3053e 0x236c4298ab3017e 0x245c62286709557) (w 0x263c3578ad7094e 0x236c42982f10d62 0x2152555caab0ff6 0xc54188881b0c52)) (q (w 0x19e439583d28c53 0x18a42c289a711ba 0x20e44298aab05e2 0x1cac54543d3817e) (w 0x214c05f88390cf2 0x602545caab0b0a 0x21740a1822700a6 0x206c42a83450966))) (q (q (w 0xc5418886290d46 0xac415c81f9134e 0x1a34469829d0c0a 0x71c199834c80a7) (w 0x299c1028cb2844f 0x18a634682e70d7e 0xa8c6c680b1140d 0x91c450876116ae)) (q (w 0xc7c196832b14b6 0x1a8c3328e9b0c52 0x36ec0fc893b0ba6 0x1f1c43883151036) (w 0xf4c3fd88d30c7a 0x2a2c46e80530d1a 0x214c51d85851556 0x23744d380bf1072)))) (q (q (q (w 0x14e57c8aab1516 0x196205fc51f1435 0xc1418343d38822 0x214e25985588b0b) (w 0x155628183f50aa9 0x89242ec5b118c9 0x3fba01ec2a9007a 0x12245ff4a3b9936)) (q (w 0x2aae3bd8e2a9517 0x1ba425e84cf0ecd 0x158c01080d30876 0x34142bc89db0cc6) (w 0x133e2de83690ae2 0x3524513837709b9 0x1ac46d785e50966 0x240444887e70d5e))) (q (q (w 0x35cc415456381ae 0x2ade2728e229567 0x2b5e33782cd0065 0x80c3c58cbd118d) (w 0x89411082a10552 0x238c4414ad99886 0x10740688bd1171e 0x2ba60228fde95c7)) (q (w 0xa843c58cc10ded 0x310c56c822303e6 0x2b662dd8ae91b4e 0xbb42a0819911e5) (w 0x45408c82c505d6 0x3a9c4718a28858b 0x2e4457182c5171e 0x2ba46d382a10436)))))) (q (q (q (q (w 0x190a162cad90b76 0xbb2571c6491d56 0x2b8c5c7811517ba 0x1b8456c8ae90dce) (w 0xb1410f81f31b9a 0x2f92162c5bb1b4e 0x1acc6d88e09089e 0x7ec5a64ad98bf2)) (q (w 0x35346d886b095c7 0x275c5dc879895d7 0x13d42718d4895db 0x2bde4eb8d5695df) (w 0x2bb61d5830515d9 0x5f257fc9d71bc9 0x129457f897907d6 0x2bb41ee8d49094e))) (q (q (w 0x1b721f5caf71312 0x356436ec98902e2 0x2b4044497987d6 0x26264eb8f4e815b) (w 0x268402f88b5137d 0x244c48d490296 0x39a2004c3eb12f2 0x275c00483b70782)) (q (w 0x160c1598a7c8013 0x9042f3825304d6 0x6d4463822084a7 0x5b40b580d50232) (w 0x391c1b7892e8233 0x2f6c351865d0ae2 0xb045ea416b9f9e 0xfae370890503e6)))) (q (q (w 0x36c1b984411c8d 0x26fc0a680888883 0x1d2449c414d85a2 0x24e644887e70dee) (w 0xb9c07d82030db5 0x231a4bccac91de2 0x2144067811f036a 0x21224c4c20313c2)) (q (w 0x12c11182a5131a 0x1d6424549a19152 0x40407f86e70f16 0xa840128be08917) (w 0x171401f8bf30442 0x14fb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8117522257818525302908),(3,2435249468396026331140),(4,1144017121300422782),(5,130306356387924),(7,128657491853459),(8,128657491853475),(9,131952268165232),(14,116559105433684),(20,9076527747677605552153),(25,74356907868128918665101458),(26,2039910),(27,68725584338964),(28,62129789796397),(30,508963934913568773),(38,9740205143287027277828),(39,136905372631124),(40,1245321),(41,1736788),(42,270240719070011409),(54,2535603289261842370909832317444102),(56,101163459117141),(57,7969822186296669536352),(58,1823983139865886726),(59,572024229395660831),(62,999917878492004448),(63,108862792130662),(64,257513593502739959818945200132),(66,463922444504809545),(67,609133602644441523648675905682),(68,11678236816),(72,29015916919841163728461830),(73,57177155076113),(78,140201021456486),(80,69827377766429),(83,12819243169),(86,62870636657588969543925896),(91,144130033160716307),(93,8117522257818525302905),(94,10805764245),(95,1148550410828300384),(98,8191327264457341755544),(99,117659757953175),(100,135251876831379),(114,990910679572750483),(116,7859042644861767557144),(131,10256777042040805589010),(133,86871620378770),(134,117658348617879),(135,117658348609682),(140,141572752099849524860429128881588421132300),(145,8117553783566545166484),(146,172874409784457452459618103428583107117060),(148,972894628239057046),(149,12818636859),(151,2039956),(153,102816686669977),(154,1416267479901598589648196869684263702346539014),(160,1876037),(166,102816015343760),(168,8523595835),(169,140203705753696),(171,68724644610077),(181,2535558722513401713640234784276486),(186,8892402629995650195614),(189,277332120255001184419984195630),(196,68725181472797),(206,16711868629),(210,14295695507),(215,2576168110282718917629258481401862),(216,8523751471),(219,2576145825548291009967390495842310),(229,88521357598816),(230,10805829728),(233,10805813344),(234,140203907195033),(235,88520954880096),(236,10805780576),(237,10805715040),(238,5940563246247708852321),(241,61029875048484),(243,140200081989792),(245,1400999),(246,135254024446115),(254,436900842579345425),(263,96218475946086),(264,11678310562),(265,1080994216991916090),(275,102816149659805),(276,454903697760428057),(277,4685752250888431706147),(279,508963935517614085),(280,49516319011099305715919216310248374306),(282,132503030735001),(287,4686022487205159837716),(290,129205167079599),(291,8389402715),(292,1148549862280527930),(294,72844643613306031269232780),(296,468400752545701893),(297,1058471819064221852),(299,468407899371388936),(302,3800358078244809187353),(305,46730989215763),(307,9408920463560983142578),(314,2454429079564622146519452040241168),(317,1107955335509622843),(319,26296793227547862072762384),(322,1135039063399366875),(323,11879637154),(324,131952268222576),(326,562996686692261908),(327,77078097771412606093410400),(328,1062954527232467105),(331,1062978717226393703),(343,1148549861274509490),(347,1085498365838729361),(354,2292162378420161774127325269663750),(364,1026939476591968404),(367,9408924974857191792797),(375,69822948098070),(382,6567775046807037902907),(386,12819325072),(400,77077913394030665123233842),(403,571990141984718895),(404,571990141984718879),(425,10872832067),(430,13221773458),(431,13355991186),(432,14161297554),(440,414377900129853445),(442,11953868503918762827780),(443,247617327481424532669510918150),(444,11953940565911115702276),(446,14228750533),(447,15302492357),(450,179226167279687),(451,179227241021511),(452,179227241136199),(453,1753287),(454,1630311),(458,4464621028127384698925),(460,98531918798011668768522248),(464,1148536116775108710),(467,999920078052008032),(468,135254628515995),(469,129753983197329),(471,1824016129241743426),(472,8523726907),(473,13758644370),(476,2072669),(477,1139539363417989148),(478,14698168466),(479,15771910290),(481,1745049),(489,1085498363892342880),(493,15302434957),(495,995408229403304106),(497,563003284903239712),(498,135254897287346),(499,56220954254799714638274580),(500,3800484190579717251092),(501,8052366703741283948811615025020932),(502,68725181227033),(503,9298212976966775767068),(504,53332622811168),(505,1067479014090604588),(515,12396644407632368042000),(516,12396716465226405969936),(517,120960709206169),(518,132505178579040),(520,132505178087520),(521,114912656490593),(522,140203706212539),(529,14647120165776485146642),(534,135254360080531),(535,16510574739),(539,3837377677628765667349),(544,3837377681477190524933),(568,990910679573102745),(571,53332488216599),(573,119311441764448),(576,136903762042976),(577,119311441272928),(579,136903762026592),(580,119311307055200),(581,141574579910053045044782404648479039209476),(582,136903761535072),(583,1117012018962530401),(584,55531042054180),(586,1117012018962038881),(587,1117012018827821153),(590,1783460091014545414),(591,132503702012064),(592,1926992330709070757955680631570436),(597,4464575984432985825303),(599,468430990793400343),(615,36573732668491526794616838),(618,563017030140862524),(619,3431225015844542259208),(621,121510733455456),(622,139103053766752),(623,121510732996704),(627,121510330736736),(628,139103053717600),(629,121510330343520),(630,139103053652064),(631,121509793472608),(632,139103053258848),(637,9298154428528259072097),(638,8154442781860312612961),(639,9298154428527721807969),(640,9298154428528259072029),(642,3579082731498989232197),(644,1139541012483276900),(648,2576128491667288936085706539925510),(651,12913153249393756520478),(652,12913288357932669026334),(653,12913288357382577635358),(654,122610245099616),(655,140202699612256),(656,122610244640864),(657,140202699579488),(658,122609976205408),(659,140202699120736),(663,1144036915530088545),(664,1004422578033639521),(665,1144036915529629793),(666,1144036915530088606),(667,999919528095211677),(669,8389361723),(675,122610379333728),(676,122610379268192),(677,122610378874976),(678,122610110439520),(679,1085497264380715104),(680,121510599204960),(681,121510061940832),(682,990910671720538193),(683,999920078052130912),(684,999920077515260000),(685,62127306227729),(686,990910679237263456),(689,76776124165538783961522201),(692,131953275011231),(693,14647192232167689969698),(695,842274297200615520),(698,2576145825548475522451271160725563),(699,15301369892),(701,1085496168426414285),(706,102816283967632),(708,8032143720095996018362022384369670),(715,135805726416998),(716,135255903748198),(717,135255903486054),(718,130855172620390),(719,135253219131494),(720,1108016363505762406),(721,990894734238392477),(723,139104060285024),(726,72543445158030259979558956),(739,508946893087473689),(745,58830852235309),(746,140203907334246),(749,1144050661371592807),(758,69827377668125),(766,1148519071660384352),(768,2576128491667288976607106325151750),(770,16174686366),(772,132506990280785),(776,563003285440004155),(783,13503521126143666995246),(784,13503584177088541573166),(785,68727664500781),(786,13503584176538450182190),(787,132507192090726),(788,21104030011616605038850567326860296242),(789,140203907735654),(790,132507191599206),(792,140203773485158),(794,140203772993638),(795,1080995317913337959),(796,1144046262788374702),(797,1144045712696524903),(807,102816686645408),(825,16712130686),(826,8892321554207039815776),(828,17114783846),(830,16577650790),(831,16711614566),(833,1121531561575383136),(836,2576106199980836382177894621822980),(846,409874299294556180),(848,15301812329),(866,544991085953884205),(875,1080994217999425708),(876,1751958535203815490),(877,14499438098204019703812),(878,102815948349597),(879,1825580282690812405835944039596036),(880,14647012050793696116740),(881,14794586003383372529668),(882,1806001730732261442),(883,1783450743219552262),(884,15089733908562725355524),(885,1841997538375368710),(888,3350793),(889,3219725),(890,1751925545827958790),(891,1765436344710070278),(892,14757800630218742456338),(893,1805968741356404742),(894,16510501011),(895,2231322579063310909995677365960710),(896,3219733),(897,3252501),(898,140203907399782),(900,3252503),(902,3350807),(903,8892398122548403322938),(904,3219739),(905,896273505820680217),(907,8523669563),(908,69825498636347),(909,131403519107230),(911,3318049),(912,68725584125981),(914,13745371906053),(915,3186987),(916,1416267481396797530829512234263658628699594758),(917,1148553161084461228),(918,3285291),(919,6862972516873744400541),(920,135255903879270),(923,14610325736477352624161),(926,3219773),(930,3350845),(932,38083487868848175575072774),(933,10872832007),(934,9335133493865295290480),(935,3219781),(936,3252549),(937,4649124504258904490029),(940,3252551),(942,69827377455149),(943,277332120402588647808542720046),(944,1783483732595408962),(945,262472305979671137239836409884),(946,14499618279578013556770),(947,1837526928123854914),(949,21103786602890693369982127211265785862),(951,3285329),(952,237708971094869580593655521284),(953,17114292394),(954,1058450378587521187),(955,3219805),(956,549500184615862322),(957,1769972933713297474),(958,4612194978517299175441),(959,16644464760),(960,67793143081153682580200889057141964828),(961,544992186539253796),(965,19948973277232295430979588),(967,995415928467324956),(968,10872832072),(969,94568872820780),(972,139648849559678),(973,125355198398564),(975,37783027499562017965441070),(976,89070912028700),(977,279805280065951815174897999892),(978,117658617004118),(980,4464621028126579073030),(982,116559105376340),(984,8389091357),(986,101166612840476),(987,136350314676344),(988,163421989087109479419942584324),(989,89070643593240),(991,102261628657722),(992,9298240005718412984492),(993,140203504746598),(994,563012082607030308),(996,68725584339004),(997,16711868512),(998,9076869998157863714852),(999,1112514466783338649),(1000,38085332565780143012036614),(1002,140203907080294),(1003,62129386946577),(1004,684603774048124978),(1006,1801473389945520156),(1008,102812726599765),(1010,17114194022),(1012,9076883580981200863334),(1017,138549337931900),(1019,1783494176345128989),(1020,9150386794763239178360),(1023,544979540276461593),(1025,62129387085841),(1033,8892402629993502482528),(1035,91300921726202770879453206208573086057853776417652742),(1036,1053962173263609884),(1039,4685770264734903435268),(1041,55617118570335098304102545),(1048,17114325136),(1050,468429892758446148),(1051,999917878962176150),(1054,19948973277236143855927300),(1056,3837283095438648680465),(1062,102265454215226),(1064,2435145871860567244804),(1065,999913477223743581),(1068,62129319755823),(1070,4464607518428148457545),(1072,12483231802),(1076,990909026882715794),(1077,1253524),(1078,990909028560691348),(1079,9408947467566359871644),(1081,1053962173800874068),(1083,120409074008211),(1084,8523096095),(1085,990909029164671124),(1087,527418073226944026499817291912),(1088,1080981568514556007),(1089,2150158272886626212480041504374800),(1091,1085481870210941024),(1093,6571802793738510381642197017845764),(1095,1085496715363328102),(1097,549497985189953586),(1098,118780799154817694094082084),(1099,11879686302),(1102,8892321554207240667232),(1104,262470491963644309505084358662),(1109,1765480877145587718),(1110,140203907530854),(1111,16617074130405028361817667588107321348),(1112,1286297),(1113,29015916919841163728519174),(1114,14698373299),(1115,21103786602891600064301792292342317062),(1116,990909026748571802),(1117,140203504681062),(1118,118761551495316),(1119,31132533376976529127743513),(1120,572025878662717469),(1121,373832855610064900),(1122,16643858535),(1123,2435145874609010769924),(1124,11678261405),(1125,118479416344720865287602182),(1126,990910679573217442),(1127,9335106465120100548692),(1128,16980287584),(1130,4686036011749816508442),(1135,1148553160883363936),(1137,53328394526740),(1142,15053020599040051159106),(1143,7305482666422590488601),(1144,262473817026188621641226010630),(1145,2435199926601437618185),(1146,68726054076475),(1147,13903864545800483934175238),(1148,68725986992179),(1153,1108018015256494182),(1154,30529029805961730265759748),(1155,17114292378),(1156,7895909081719305895961),(1163,2023608),(1164,314473947251642101741538902022),(1165,508960089374457885),(1166,51682885484566),(1167,77078097789429203961692312),(1168,47834259308569),(1169,6644285478),(1170,60480119693374),(1171,55531511914569),(1172,8389099579),(1173,101166882168977),(1174,16980517093),(1175,262470491963644302907209203716),(1176,1458197),(1177,97862709583954),(1178,129757741818061),(1179,140203907137638),(1180,628911623260320535095277649924),(1181,57181383442477),(1182,6913040429),(1183,97858212773896),(1184,97862373548040),(1185,117110337847449),(1186,140203907285152),(1187,8043699254927503499411),(1188,17114800312),(1189,16175112365),(1190,2040054),(1191,14228062292),(1192,132503903248544),(1193,563003286043754525),(1194,132503500595360),(1195,14832083004),(1196,3959734294),(1197,495453140527923222),(1198,14295646365),(1199,131957435752551),(1200,563017029335351325),(1201,9076798002144061595846),(1202,60480119693410),(1203,12349284424),(1204,122604070322286),(1205,391826912818913288),(1206,9076770979996407218326),(1207,2693521893779491143689),(1208,16980287645),(1209,11678261401),(1210,15772459181),(1211,2535558722513143396163458997207044),(1212,14499438113597652254724),(1213,1107988325019697305),(1214,1507491),(1215,136903627808952),(1216,8892330561403274535008),(1217,1335444),(1218,16980418765),(1219,972895731105914939),(1220,163421989271572420405701443588),(1221,1532088),(1222,16980418733),(1223,1253523),(1224,12349284499),(1225,27204003916433218269806615),(1226,1067482316853887120),(1227,262470491963644308955798323206),(1228,990912329042010260),(1229,1135009364772757533),(1230,30528955996465789231374342),(1231,68727664812117),(1232,628950012964240106385465196569),(1233,544992186539212836),(1234,68725651234845),(1235,8523849788),(1236,1031441426817589397),(1237,279805279660100927555956490270),(1238,1062952328209211555),(1239,572024230268117079),(1240,118211795632230),(1241,117110539223197),(1242,1067479020399337635),(1243,572024229395619902),(1244,277330608654923735874344075280),(1245,1139541012483776675),(1246,139104395567197),(1247,102816283836560),(1248,572019282063188048),(1249,8523309078),(1250,69825297104947),(1251,4685752250888431747114),(1252,468414498119122961),(1253,51682885672982),(1254,981887535050760355),(1255,499958389490360388),(1256,508963939007463441),(1257,2576138394884965890809283632824326),(1258,66527366520868),(1259,102815948365981),(1260,1080981021107961968),(1261,58830852235332),(1262,1139531116543770772),(1263,1532057),(1264,163421989087104979668874362884),(1265,131403183644834),(1266,56629748072456),(1267,56631627218980),(1268,8389419068),(1269,563007134804443172),(1270,116012168552597),(1271,409607),(1272,1144031961552199703),(1273,6912720946),(1274,508960089106333704),(1275,67626945257508),(1276,4612154448320146145316),(1277,139646432649225),(1278,40133852315668),(1279,57181517660230),(1280,1143983576732344340),(1281,1148553159607959696),(1282,19949452852044165630001156),(1283,982955825699088333880911085574),(1284,8781541983078880698407),(1285,40134322102292),(1286,436889297975713812),(1287,454914145604149268),(1288,454911396825079828),(1289,3837377677627759034388),(1290,3726679198787327729689),(1291,866596112242180292797012377630),(1292,508962288934920228),(1293,140203907596390),(1294,468430992874053705),(1295,508960090381426720),(1296,31133566394633660336881673),(1297,4169432588350818648072),(1298,436895897998303257),(1299,50583374045204),(1300,279806488733471972926903533574),(1301,1108016357062533159),(1302,47832916967449),(1303,122608030015634),(1304,8855292934978840821904),(1305,1144031413340717084),(1306,544758000333760900841534439432),(1307,1806005576271118342),(1308,1085497266528452719),(1309,4612194980716792586308),(1310,14610384309663740477500),(1311,463926292795432998),(1312,2150192940044241323002223600615430),(1313,67626139820052),(1314,563003285440184340),(1315,454910297112125460),(1316,36573806509518714212728838),(1317,1728660),(1318,468427692459999249),(1319,1139532766214004890),(1320,1532052),(1321,563017030140657693),(1322,68725986779165),(1323,17281302703093895436697666842106413062),(1324,121506505031821),(1325,104465417085024),(1326,18611342116594985533689393480256978960),(1327,13745237680136),(1328,47830433693704),(1329,12818202662),(1330,54432134520902),(1331,69827377741886),(1332,53332421566534),(1333,14499519186090680950788),(1334,1463728159052103746),(1335,69827377725500),(1336,262470492258837264976979705860),(1337,563007134804508732),(1338,508963939007668272),(1339,14361993223),(1340,66498779337630495162974356),(1341,132503903019104),(1342,20106865601097827829163066474599940101),(1343,1004364845820747808),(1344,9076793500193768792262),(1345,12819161138),(1346,50583374045252),(1347,14295720089),(1348,34636696854536),(1349,8412674679791175237728),(1350,12752125985),(1351,140200283340960),(1352,11812470847),(1353,125902403469356),(1354,47832916869145),(1355,995415926924337330),(1356,508967238012510225),(1357,572023680042459198),(1358,9372085469426926395417),(1359,9372085486470296371225),(1360,139650796044433),(1361,1144053408941981808),(1362,9371999953267587006560),(1363,132506520862933),(1364,1085493419110473824),(1365,311994743918519654298616873006),(1366,29319919527919614859747397),(1367,10604380207),(1368,140202162503776),(1369,1144031415890853916),(1370,71031402507378471101235346),(1371,9372085528807869751422),(1372,1085498366912733360),(1373,8523849820),(1374,1058450378587521197),(1375,1148553159742546110),(1376,104466155413667),(1377,14228332628),(1378,21103786602889484075227631108973903878),(1379,131956697145449),(1380,1769950940862922756),(1381,31435871668058602411859991),(1382,454910296508121096),(1383,47832111562777),(1384,62129320009773),(1385,51682885648409),(1386,51682885672985),(1387,9076770979995400429720),(1388,9372085526058553942142),(1389,7382818917),(1390,69826572509285),(1391,11678261344),(1392,544996034964283417),(1393,468429889134075909),(1394,9372085521654668328988),(1395,401136700218132736694684876804),(1396,508963935047852049),(1397,1144053407868625022),(1399,9371999953267587260542),(1400,8523235375),(1401,483375),(1402,454903697760428040),(1404,1876180),(1405,3763523139640452431888),(1406,57177624829960),(1408,62129386946605),(1409,8892362088803448037524),(1411,414377899861417989),(1414,68725986664477),(1415,1117021365079736440),(1416,9408947410934664937497),(1417,14757827656764711682078),(1418,508960089106333721),(1420,12752216218),(1421,1053962173263855674),(1422,1507475),(1424,2040024),(1425,16510501027),(1427,1053962173263740972),(1428,17594132406277),(1429,2150098839976533167854894152990724),(1430,2251510887994791519974630409420804),(1431,2292174757820739162940200003551238),(1432,46731391868933),(1433,74357129233564152391262267),(1434,12349317267),(1435,131953744650352),(1436,4161232918),(1437,16912900220),(1438,8412706208291128754380),(1439,119988322720104708374110214),(1440,1116981778029936668),(1441,1507349),(1443,50583239335955),(1444,9335119983066211024996),(1445,1139541012483276844),(1448,9150125545847240499225),(1449,136347495833705),(1450,508946893288800281),(1451,53327991832593),(1452,508960085884674060),(1453,2576128492272046993798200480104454),(1454,38387305919409498479984711),(1456,139104395952301),(1457,47833654960148),(1458,1135024762163240980),(1459,6913040454),(1460,3763460089245669244944),(1461,572024230469492798),(1463,2576128492272047016320048250077190),(1464,128654404575399),(1466,463926292661215268),(1468,508963939007668269),(1469,954852741670437013),(1470,16107118697),(1471,436895898602283033),(1472,3837377677628564643848),(1474,1677885447),(1475,1080992568060772464),(1478,572019282264522800),(1479,53332421550100),(1480,58830852235300),(1481,4685981958661636603942),(1482,1212563),(1483,468412297619120133),(1485,57177826238499),(1487,21103969166863673719611631572235714566),(1488,69826572148783),(1489,247607956756579826726766428164),(1491,69825498406943),(1492,8187830331),(1495,572010485097603098),(1496,69827175915551),(1502,9335043378983672840220),(1503,105784551419031454325391380),(1504,5704802324),(1505,215510050996295),(1509,212947450041573385342862540804),(1510,14832083066),(1511,3837386685926659637270),(1512,46734747738132),(1516,68725584339012),(1517,6980149283),(1521,2292169805757834017139086525186064),(1522,17046863998),(1523,2147688455),(1525,468414495971377177),(1528,140204242755751),(1529,57177826181125),(1530,139103590449325),(1531,34636696854548),(1533,1744450649112204177523799582883844),(1535,1026939476592181396),(1536,12751994929),(1537,1135032458745274453),(1539,139104396026068),(1540,15944596488209),(1542,468399102674214920),(1543,139104396026076),(1544,6174711875),(1545,1135035763589218428),(1548,382823562593116179),(1549,32438948716566),(1550,3959676953),(1551,16912646268),(1552,62129588469807),(1553,802215371997000541178473685012),(1554,57177826156552),(1555,8523309094),(1557,468429889805164549),(1559,436896994557108244),(1562,68727664713805),(1563,959368986084155450),(1564,62129386946607),(1565,56631627522121),(1566,1876053),(1567,572024230469525566),(1568,468414498119122969),(1569,53328394526728),(1572,628911625031406149845175746576),(1574,572017632325853267),(1575,16980336853),(1576,220690126978818056),(1578,16107339888),(1579,139648514031742),(1580,14905473641656705450000),(1582,98417163567128),(1583,508967237542551600),(1584,572024226845114394),(1585,98416492429336),(1587,468429892288151557),(1588,1466426),(1589,67076786659347),(1590,51682885673030),(1592,3837206520498537832456),(1593,9076798001593969721415),(1594,386269332112014665571836854288),(1596,1148553161084854494),(1597,17281992349586865433764069115466661892),(1598,463922444504834121),(1599,2150175607069896720337866078683142),(1600,109407715909654),(1601,51682885484569),(1602,69826371108955),(1604,9408384469777471053849),(1605,8191327264452174004327),(1606,3837377674879584247878),(1608,990910679707459780),(1609,74356907868128918665101461),(1610,508960090515644448),(1613,8389419100),(1615,563003286043729945),(1616,572025877857525789),(1617,572019281996030025),(1618,2576145827663652890332513010057222),(1619,8389484604),(1620,527425930801910036835859210276),(1621,563007134804705348),(1623,508960090515800137),(1624,16711868569),(1627,68725584134173),(1628,68725987041340),(1629,14499438100403311394820),(1631,118780098020886115820675078),(1633,417813),(1636,6912720918),(1638,563003286044188704),(1639,950328247362166804),(1641,463918595274227737),(1642,2089209),(1643,128657491853384),(1644,225200324011540500),(1645,572025877991768095),(1646,132507124498513),(1647,1139547059462185080),(1649,9408830389920510238877),(1650,3173159761542971113488),(1651,53332622319625),(1653,11953940565911115702281),(1654,62129386430473),(1655,14228693133),(1656,12483108922),(1658,1144053409747542142),(1662,572010485097562141),(1663,572010485097168925),(1664,57181383057444),(1666,468429892288585748),(1667,68725651447828),(1670,9371783744745506840637),(1671,68725986992148),(1672,9335169526511678734456),(1673,9335169524312118607992),(1678,1053968221517553861),(1679,62129320009764),(1680,572024229395415071),(1684,1117008714118381652),(1686,1026909785482362908),(1688,563003285104205849),(1690,4612194978516493901849),(1693,69827377872990),(1694,62128917127213),(1695,3837359656632179630088),(1697,436900845800628241),(1698,16980467941),(1699,139650326044798),(1700,1144042962843959422),(1701,56630687899673),(1702,16980467885),(1703,1026939476592181401),(1704,16175161573),(1705,9372031482863361294462),(1706,1058448728716058778),(1709,3837359656632313913361),(1710,16577175705),(1713,1085497816955330684),(1714,74357350594493037107789976),(1715,69825901346878),(1716,1531925),(1717,12064494896574430781444),(1718,1085497817693896828),(1719,40134322102294),(1720,68725986926652),(1721,14295720093),(1722,12349366420),(1723,16980517099),(1724,16980336797),(1725,14832099453),(1726,1067482317055287474),(1728,986392784549593245),(1730,1053962173935091798),(1731,311994743918519630106273644550),(1732,1212474),(1733,15944596504593),(1734,53327991848977),(1735,69827176415279),(1737,120960574849172),(1738,544991085953884180),(1739,105011884302430),(1741,7674638256168722636940),(1742,132507124736176),(1747,468429892288192517),(1748,12550865044),(1750,16980484301),(1751,2072781),(1752,9372085528807870210174),(1754,1053963823134769180),(1756,13503584176538450182183),(1757,1117018066141388884),(1758,463910897015111705),(1759,3837341646082565283910),(1760,62129185660933),(1761,12349317273),(1763,1117024664284954729),(1765,9335169522662313795704),(1766,2550341651),(1767,468429892288585764),(1769,31435871780660140518457367),(1771,27490341003283),(1772,56631627538505),(1773,249),(1774,8389091373),(1775,121507981541531),(1776,4464621016580968988740),(1778,1144003376331268222),(1779,12349014074),(1782,855785096082595993),(1783,436900844995321877),(1784,14295646361),(1785,1085498367919399057),(1786,1053967671761666148),(1787,1053962173263577112),(1788,9335169522662313492508),(1789,140203706245335),(1790,9150670558377631498360),(1791,9150670558376892497964),(1792,941309501624582152),(1794,1148548761561784510),(1796,129207985799341),(1797,98531291680774055216578568),(1798,9335106465120168116248),(1801,2576168110887181895000464695066690),(1803,136351791128696),(1805,119989614136312752498589700),(1807,6308945927),(1808,702618172557680668),(1810,117656267792451),(1811,3837359668175709700113),(1812,47833453600787),(1814,53332622581777),(1816,3579091739247999885385),(1817,3837359668175709716497),(1818,423386199232077855),(1820,990910679572709459),(1821,16644210808),(1822,4464575992130372706340),(1823,2023572),(1824,314468205850267247214774861862),(1826,1026915278745280556),(1829,3837377671030823256069),(1830,1053962173263659080),(1831,1139541012482949164),(1832,16510501051),(1834,21104030014093995831937954097104289798),(1835,101165539991580),(1836,507911),(1838,653663775470538105793900838921),(1839,79792941341618421117419536),(1840,9933094970),(1842,69823149514799),(1843,16711852185),(1848,16711876761),(1849,10256772556582583205911),(1850,21103786568222931218296436754846187526),(1853,139103590629488),(1855,18445188629502782599727253331441336326),(1856,135254024609955),(1860,544991085953884196),(1861,116560581828692),(1862,4464566979983315640356),(1863,12349284380),(1864,8412706208291262996684),(1868,139650326012030),(1869,468429892825489444),(1870,69825498669118),(1871,139102986543277),(1872,418884798963662870),(1873,76473450488741795449733144),(1874,1139543207413219352),(1875,454916894383251476),(1878,12752216234),(1880,98417834737708),(1881,1080952981548081264),(1884,954861537763459221),(1885,544975690307764249),(1886,1134996176539451420),(1887,9150427315611925577756),(1888,116559776088108),(1889,138550814146618),(1890,828748103544905813),(1891,136347495768165),(1893,60480119693379),(1894,125356674793572),(1895,454910297112158237),(1897,6980149315),(1898,594277716676922830830563393648),(1899,57181382926344),(1900,14647012056842285236230),(1901,21103644583929879178573505290618142726),(1906,76473302901284455144849452),(1907,594282856124491893223240073372),(1908,594282856124491893223239942189),(1909,47832917041177),(1910,16980517037),(1911,7969822190145430036630),(1912,14499438113597450928132),(1913,544997680540336136),(1914,14295523485),(1915,101166613676076),(1916,563001636575420442),(1917,69823149367323),(1918,1507386),(1920,12483289155),(1921,57181517660167),(1922,959355791273533464),(1923,14295695517),(1925,1139531666634940579),(1926,120960776315028),(1929,51133398310982),(1930,56629748072473),(1931,1080981019430133872),(1932,959367886572584988),(1933,8412706208291128246413),(1935,508965588745117766),(1938,1135024762163879961),(1939,1117009816449097848),(1940,1053968221181878363),(1941,136353737015324),(1942,8191345281055679774871),(1946,69824827318297),(1947,8855400995527347101721),(1951,118781463224089149433757700),(1952,101165539213340),(1957,76473450488741795449765916),(1958,97858682560520),(1960,68725181620284),(1961,1143983576262557716),(1962,842267149502496912),(1965,9298154421375527026716),(1966,62129185333286),(1969,436896998315237401),(1971,1139545961695756466),(1972,72541305065485238146842649),(1973,1134975283402383405),(1975,9297717512835426394137),(1977,76473450488750592482312220),(1980,118780688316698123323883524),(1984,97864924233813),(1986,47833453608979),(1988,1139547061341560952),(1990,74958013042619520420913177),(1992,16711614590),(1993,1135024762163240983),(1994,959364588707872796),(1995,959369536510197788),(1996,1135024214622830650),(1997,468429893161164877),(1998,21103786568224442633843395268924653574),(1999,4464575990481239482406),(2002,4464566969535471919129),(2003,563007134804443181),(2006,14295720083),(2007,55531914469421),(2009,30831076779917153740898320),(2010,1135037413527871660),(2011,544997684097351716),(2015,959369535167889432),(2018,1139539362880618520),(2019,572010484829044758),(2020,6899816456628497383448),(2023,8389484636),(2024,68725651120157),(2026,855786745484189843),(2027,26297272847406175583674374),(2028,14967054535),(2030,6912622614),(2034,586854309194414905551309930596),(2035,563007134804705316),(2037,3837359667075392675857),(2038,11953940561512800755733),(2039,508962289807335492),(2040,436900847076057105),(2041,252568180981036273154440478736),(2047,108308875485220),(2050,140203706212542),(2052,69827377340445),(2055,17044376592404),(2056,47830836387860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2443103 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec7048aa508a1 0xa9446e8849084a 0x27d41b18b9706d6 0x29f41028ce50736) (w 0x23ac2e2803f01fe 0x189432249f58202 0x5060a0839e8c8b 0x7cc48085910c7e)) (q (w 0x3c542b3804b0b8a 0x82444882a10f16 0x63449c4a7d9152 0x22446e68a051992) (w 0x47408f80210412 0x2be4794876695db 0x18fc2c885650b02 0x24041cc897507f2))) (q (q (w 0x1bac0fd80250eb6 0x212457680ff14fa 0x36f457482a1054a 0x1f9c1048d4b1e2a) (w 0x22a402585c51122 0x27d457189008b23 0x27d62c888a90b8a 0x1a8c1bc84330cd1)) (q (w 0xe7448a83f90d26 0x240449c89a10736 0x2b2411081e503e6 0x1bdc4fa87550f16) (w 0xa841548afb0dd6 0x12c2e288910fce 0x40407f85911152 0x10b6166842c86f3)))) (q (q (q (w 0x2c4a2c8c6e50f11 0x183c3aac1970dca 0x1a3453386bf05d2 0x46c048811c9273) (w 0x268617c80ba8123 0x38b24fac97d1e31 0x7641a74a7d8a16 0x142c53e8e3295db)) (q (w 0x88476c82aa95ef 0x150c39983930446 0x2bdc47b86f50dce 0x119408182e50b92) (w 0x1eac408811108c6 0x26dc196850b1b1e 0x88c12b82aa95ff 0x7a40f88316960b))) (q (q (w 0x1a9458280430dc2 0x198c20c85d10f02 0x24644d78aff0c3e 0xfc43a087330f3a) (w 0x1bac3738c950a82 0x23dc37d86f500ea 0xb8417287eb15ee 0x1c6428581010206)) (q (w 0x1eac4088a490b92 0x1fa57fc32b065a 0xbac03fc9af0402 0x2bfc23286670cbe) (w 0x1eac4088a490a16 0xf257fc45b0716 0x2464497875f004a 0x39fc29f839f0796))))) (q (q (q (q (w 0xb9c140820312de 0x1a5c34a81050206 0x26dc48e86c3138a 0x20442e48a4915fe) (w 0x14fa57fc50b0f56 0x23c2a14b098132 0xe04504408d811a 0x182c17384630402)) (q (w 0x26dc36189c50cbe 0x262c3df408f8a16 0x1ac42f08e0c8f7f 0x271640289b78d5e) (w 0x162c4d74a098ff6 0x374c720458b8cba 0x198c2c584629617 0x2c2c1754b138a16))) (q (q (w 0x199c17084649617 0x16cc5898b0b05c3 0x2c5e047850b0412 0xbac32f838100fd) (w 0x404170846508d2 0x1fe58b808f0a16 0x2c7e47b84d90a81 0x2c9629f81650a85)) (q (w 0x9846f78027071e 0x1ccc1558b1f00b2 0x22ac37a88c70eee 0x142c4b7822514fa) (w 0x9e047832b065a 0x1662858a7d1c4d 0x187c1d285d1004d 0x108420f89af16d2)))) (q (q (q (w 0x272c23284690cbe 0x1fc58b869f05ca 0x1d43ce845b1c4a 0xcb42858e1f00b2) (w 0x274a013c08f0656 0x132448c877b0ef2 0x14fc2a188f719fa 0x116c712845f0726)) (q (w 0x187a1c7c50b1c3e 0x198c4d781e90ba2 0x1b6c1c784630cbe 0x1e7422d8e250086) (w 0x10e2858e1f00ea 0x2c7c2048b2504c1 0x26bc30f83a50ba2 0x31b4534865f002a))) (q (q (w 0x10c5b48fb3009a 0x88410f81030556 0x1da43ce802705d6 0x1d43bb86ed0e66) (w 0xcb402c88ab0dea 0x1fc58b869f0656 0x142c04782e11c3e 0x7dc57e86da802b)) (q (w 0x397c013c21b0556 0x3ecc7e3842105ca 0x1bb4455850b16d2 0xcb419586f50e66) (w 0x5b429e81688087 0xc6402e839700b3 0xfac22f8b9b19d6 0x6417586db01ba)))))) (q (q (q (q (q (w 0x1c043a786f312de 0x107c09f84190e7a 0x16200cc4210e22 0x8400f839f0632) (w 0x88c463802503ee 0xe942e88b1f0032 0x26bc013813f0c3e 0x197c20c8421083e)) (q (w 0x1cf438886e70a16 0x1e7437a87330eee 0x132448c401980ea 0x14fc2a1866911ee) (w 0x88c36d839303ca 0x40c172802717e6 0x10c00c846508c6 0xc9445586f50e66))) (q (q (w 0x116c712832b065a 0x6628582e11c3e 0x14fc2a181bf09b1 0x15040b484d88087) (w 0x187c1d280430132 0x34fc1c387590f2e 0x7dc010801f0632 0x1ddc36d813f004a)) (q (w 0x7e67387110e7a 0xe943c080250dd1 0x187c6a18ff11a7e 0x7c3ab8795070e) (w 0x197c210841f135e 0x80c4e5846508d2 0x6457b8ce705ca 0x23c195832d064a)))) (q (q (q (w 0x389403f8b170d3e 0x542858e1f08b6 0x6dc47b8c94802b 0x142c70f845b1c4a) (w 0x14fc26488f68033 0x183c6528b2f07e2 0x3ecc5348c4d003f 0x116c712801916d2)) (q (w 0x54401850b1c3e 0x2c5c047832b065a 0x277c504401580fe 0x167200cc5c519e2) (w 0x10e10082e51902 0x106404783250031 0x17343b2875680b3 0x118c334838703ca))) (q (q (w 0x1ae4021821d00b2 0xb8403f8b170c16 0x542e485bf011e 0x10e2858ce714fa) (w 0xff429f84c10031 0x118c1c387570ef6 0x26bc32f86970d2a 0x23c192850b0086)) (q (w 0x116c712807f162e 0x62021c0150b92 0x17240218b6918da 0xcb4192850b002a) (w 0x1fc58b808f0656 0x665848540802b 0x3eca021c0c11fa9 0x6420c843b155a))))) (q (q (q (q (w 0x1abc54b850880b3 0xa74324405d8d62 0x170c047831f069a 0x142c64a81b307fe) (w 0x19a424a8e3880ff 0x26cc07985cd05e2 0x12dc26380531c26 0xb8455d84b30986)) (q (w 0x1ae4285845b162e 0x2094442890d011e 0x217c00a868100fe 0x1fe047832500fe) (w 0x190206ecd3b1219 0x3742e1813f87fe 0x1fe00a850b00fe 0x202206ec2f11bd9))) (q (q (w 0x50c30280dd15a6 0x218c41482c90612 0x142c4d78d3b0cbe 0x23c1928015063e) (w 0x2140bd866881bb 0x12dc2638453082e 0x1ae41958abb0966 0x23c170845b1c4a)) (q (w 0xc940798f990a16 0x1fc06e863d002a 0x1a0422d82f1092a 0x8c463407f811e) (w 0xbac29e8421073e 0x47408f81fd08ca 0x2aec2e4804b0202 0x5419688db0ff6)))) (q (q (q (w 0x23c170845b1c4a 0x130c02c40dd8a16 0x37456a8c7d1012 0x142c1788aff00fe) (w 0x1fe00a808f0656 0x2aec2618e8b01b9 0x73c77740dd80fe 0x2b544e5880901ee)) (q (w 0x5428580dd11b6 0x116c340848f00fe 0x1fc7a0807f1e0e 0xb7203fc08f064a) (w 0x25f416a82c9186e 0x236a06ec08f064a 0x1fc00a80dd0142 0x4040de8d6e81bb))) (q (q (w 0x5405082f11012 0x1314718416980fe 0x5a403f850b01ba 0xf1c48c866880ff) (w 0x10ec00c853f0b16 0x10642628c6d00b2 0x116c712832b065a 0x142c04782e11c3e)) (q (w 0x161c2c68b0a80b3 0xcac1968b691626 0x1efa06ec50b05c2 0x2aec2c9880905e2) (w 0x7c20483a51cfe 0x118c53482e50cc6 0x5419280dd1f8e 0x14fc22d8e2500fe))))))) (q (q (q (q (q (q (w 0x1bd43b48541037a 0x142c70f832b0032 0x236a00fc08f065a 0x34ec4318809150e) (w 0x142c2a081bd003e 0x16400a808f064a 0x3c46178808803f 0x7f47f94169819a)) (q (w 0xbc44048101162e 0x236c164816905ae 0x16400f84cb10c6 0xcac19683250a16) (w 0x7e03f8015011e 0x7f423482e104fd 0x26cc17888090202 0x166431882911b6))) (q (q (w 0x4040fe80dd08d1 0x7dc36d41698a16 0x1a9418b825f03c2 0x1d5c39e877b0ba2) (w 0xbac210858d070e 0x1d820b6ce1f08ca 0x17341c3817b8eb2 0x5b422f86690b16)) (q (w 0x23453e84c7096e 0x1fc19280dd0032 0x116c712868d003e 0x142c69d808f05c2) (w 0x3767df87fa811b 0x5a4178816d8fde 0x1fc00f80591a76 0x23c192832d002a)))) (q (q (q (w 0x26cc3f541698a16 0x250a0dbc7fb0fde 0x370c407881b0592 0x4040468fc6837f) (w 0x1640b481bf036e 0x23c19683250a16 0x16600f807f002a 0x1fe41488b11011)) (q (w 0x7c00a8c6d011a 0x7e285805915aa 0x1fbc3f58fc901d1 0x1084081846480b3) (w 0x210c2d1885e811b 0x1a543bc408f904a 0x5a61788e5681d3 0x3b9a0dbc49f101d))) (q (q (w 0x20642f085e90bca 0x36bc35786b109ba 0x4044e1880f003e 0x24ba0dfc1690fd6) (w 0x1140e241e18582 0x33408e811b2022 0x1d0c38f810114a2 0x7c12786a5062e)) (q (w 0x6fc414868d101e 0x5a43f581011386 0x7a6459811e837f 0x3aec025829f0546) (w 0x85c19582ec83fb 0x33408e8cd911e6 0x21e40fec1fd05b6 0x203440a804b023e))))) (q (q (q (q (w 0x1eac408801f037e 0x4044e1880f0592 0x22e20dfc1690fd6 0x10442ac85350296) (w 0x74c113834d060a 0x50c45c422789d6 0x13ac0e982270c0a 0x3bd45ca8868844f)) (q (w 0x986275825f81e6 0x22213fc4930aad 0xe9c36681a10c66 0xc6633d85230aae) (w 0xe3e27684dd170d 0x2221c9c42906c1 0xa3a0e5c1d70396 0x75e23d84250cf6))) (q (q (w 0x14c2147c5d70b35 0x8ac09243eb894a 0x8ae1408620824b 0x16821fec4110ab9) (w 0xea4258445f8716 0x49615f81248753 0x2e605c81010845 0x2112039c48900e5)) (q (w 0x1fb2211c7ed1cce 0x10ea231c8451ce2 0x10642618af91c8a 0x108e21188391076) (w 0x123e4198dd9107d 0x121442384230919 0x108e42287ed08c6 0x2114231c48d1ce1)))) (q (q (q (w 0x123c33f44858fda 0x1236658883b05ee 0x123433f892d0b59 0x108c3f682f71962) (w 0x211217bc485108a 0xbd417b88491292 0x190a17ac7ed108a 0x352c41942f7842a)) (q (w 0xbcc422442385ea 0x20ec211867e890b 0x1a2c24288450902 0x3b92211c845090a) (w 0x1ac427284818bca 0x289441944858d5e 0x1abc24084e11072 0x203421182f50d62))) (q (q (w 0x2cd477b4481890a 0x20e2242c84505e6 0x1ac45a584e1142a 0x20fc21182f50d5e) (w 0xbd6242880d0902 0x6942258d750f25 0x36bc30183c109fa 0x18f459086af0d62)) (q (w 0x1204211883305ea 0xbd6242884505e6 0x379a240c2cb0f25 0x2114179848594aa) (w 0x1ed421182f5108e 0x324217ac84505e6 0x10442ac442388f6 0xd240e68604891b)))))) (q (q (q (q (q (w 0x17245f5448f8696 0x161e302834c89b3 0x1af435f832d0a2d 0x76417889448a2f) (w 0x16362d989648b17 0x192467680990241 0x88a2d1ca370df6 0x181454845ad853a)) (q (w 0xbd46ca8ec08b9b 0x375a310c8330862 0x8411046338586 0x1a443b04017802e) (w 0xb2c758467f8d1e 0x188406682db0d17 0x10d621a86688c43 0x122441d8c890fd9))) (q (q (w 0x20ea35cc2f508f6 0x136c59346ed9912 0x122458146f389ce 0x1c0607882f5003e) (w 0xbd441787af1491 0x1cce28180848e3f 0x19ac1bd8b2718f2 0x114c22c8999082e)) (q (w 0x2124382871f0912 0xe2c41d80f10e02 0xff404447018816 0x1f5449b8bf10396) (w 0x1224229866b1bb2 0x72e078840b1076 0x20ec0e5871f1159 0x72e380883f0816)))) (q (q (q (w 0x7c1fec4891e19 0x20ec07881cb1092 0x1ad20e5c2f50816 0x157c31247019696) (w 0x23c238fc57113b6 0x12242338a690206 0x3c7c1b184591482 0x28fc1c18fef0416)) (q (w 0x86c1ce47438abe 0x5947ca477787fe 0x1e061ff8c950a7e 0x31fc37b868f1e7d) (w 0x1ebc22e82a90a1a 0x15cc3bb8781105e 0xffc3208a7504f2 0xd9c1b682f50b86))) (q (q (w 0x1dde1d7879c88bb 0xd9c22e85610c4a 0x9e43cf8247003e 0xffc320882f14ea) (w 0x1dda22ec2f50b86 0x28ec38f89db098e 0x21ec22e471f8b86 0x190413c871f06c6)) (q (w 0x7c1ff8a75048e 0x211c0788743105e 0x72c42185c30d62 0x1ebc17a840b1076) (w 0xff6078883f07fa 0x1f0a22ec0f11e19 0x364c1b183970706 0xffc2e180f10716))))) (q (q (q (q (w 0x7c42481cb1086 0x102c41d845d0912 0x3c46c9474385ea 0x32c178887e8eef) (w 0x203453c81cf19c6 0x19c4436882d14aa 0xe7c1c1803b0cf2 0xd8c2228d1d072e)) (q (w 0xffc42487430eee 0xff422e8489003e 0x170c358884701e2 0x102c41d81cb1086) (w 0x32c24041cb85ea 0x12c448f838d0742 0x1a0424a85290cf6 0xe8621382f50396))) (q (q (w 0x2c8c3c980cb0ce1 0x32e213851f0962 0xe8406586b90cf1 0x1043dc40cb9332) (w 0x119c08e89c90842 0x334c105820d2022 0x16c441d81010706 0x20bc3d786790cf6)) (q (w 0x304240404185ea 0x32c06680410ce2 0x109c1b181cb0fda 0x109c34586708083) (w 0xdec31e87c08183 0x3cb441b40cb8d62 0x109c23d83a18a3a 0x140c6cb8d8087fb)))) (q (q (q (w 0x2aec265880d0a6e 0x176c38b882d07fa 0x2124423866d0d02 0x3d52205c2f50396) (w 0xc1c53d8793029e 0xc9441688770612 0xe2c477801f063e 0x210c205867d1076)) (q (w 0x30433686b10196 0x1fb468e80411092 0x364a020c2f50396 0x1042c040c1819a) (w 0x59c0b2811a8083 0x11940cc85188197 0x1e14080814f945a 0xd9c211877b1076))) (q (q (w 0x197c348857106c6 0x269c35286610cba 0x20fc2de882f194e 0xbd40e587ed0082) (w 0x53a205c6b1108e 0x404330865f0d1a 0x1a8c0658762829f 0x4043bd8785029e)) (q (w 0x107c75086a28197 0xe4449f414f8d22 0x107e3348467057a 0x105c22b80cd13f9) (w 0x53c065868f083e 0xd9c211883b0202 0x10c4417857106c6 0x1fb4020883f0b7a)))))))) (q (q (q (q (q (q (q (w 0x1ac442382f50396 0x85c1cf441f8816 0x32c1e48e9b0796 0x16f4080814f05d6) (w 0x35941c08c408197 0x11ec211867d06c6 0x158464d80cb1076 0x102c20f86650abe)) (q (w 0x20fc2de8431105e 0xbd40e587ed0082 0x20b2065c6b1108e 0x3544c4414f9dd6) (w 0x307457982eb1166 0x85e08f811d057e 0x1cac10089591059 0x21246448679013a))) (q (q (w 0x116c00f81010716 0x27617a81cb0fda 0x9d437b8ae31ef1 0x12c1cd8d3f19ca) (w 0x23241398d6f01f6 0xd8c1ed81850366 0x295440680f308ae 0x16f441787af183a)) (q (w 0xbd40e587ed107e 0x20ec21286b1108e 0x283204ec041013a 0x35cc406840b9262) (w 0x20b416481cb0fda 0x373204ec0cb013a 0x1d9c36d8b91042a 0x1bac37b836d06ce)))) (q (q (q (w 0x2f6c1548c43073e 0x29d432082790096 0x27442183ff048e 0x20fc2de882f0f5e) (w 0xbd40e587ed0082 0x10606586b1108e 0x2765c985031915 0x20b2065c8311461)) (q (w 0x3bc16e441f866a 0x6c090444585e2 0x66a1bac3750046 0x117607f8efb0a1e) (w 0x1de2240ce5d1de5 0x11ec22945198b9e 0x16dc5394537884a 0x1a4c20f85d48b9f))) (q (q (w 0x40141f586d2883f 0x32a041c083066e 0x1b4c1f580790346 0x32e3588083200a) (w 0x6a625681a90a61 0x53e18f8335029d 0x20f2256cdf10fd9 0x24c24545db9652)) (q (w 0x2b2414181f305d6 0xe143ab89790db6 0x82456d8b671b9a 0xb8417546b98b7e) (w 0x122445e42e1952a 0x1bcc020474381e2 0x23444d388468de7 0x22ec55886ec8eef))))) (q (q (q (q (w 0x11ec18c477985ea 0x21243bc814f1076 0x1bcc0e587ed0eee 0x1de4256414f9066) (w 0x212441683350592 0x12cc3538a6f0d26 0x1bcc4688847029e 0x2a1c416414f9066)) (q (w 0x72e222880d14aa 0x203418cc68b12b9 0xffc0e587ed1a62 0x1bb20e5c833029e) (w 0x2124395841f0cf6 0x3e5a17ac2f50d1a 0x37c43f682f514a6 0x210c0a788330592))) (q (q (w 0x24a441641cb8396 0x2d2c35741cb8396 0xf04270804085eb 0x1ac4423404185ea) (w 0x6f450f441f8396 0x11141e187ec888b 0x107c25984f7101a 0x53c0e588470082)) (q (w 0x1a2c16a414f9066 0x70440b41cb85e2 0xcb422e441f8a8a 0x188441c445d8372) (w 0x2720a7c14f095b 0x2762e286130412 0x14c2345c8c705d5 0x1bb636686cf0672)))) (q (q (q (w 0x20dc2918abb1091 0x40441d842508f6 0x282c08e816501ee 0x1fb4205804b1262) (w 0xc4c41682c91be2 0x1020a7c14f1066 0x20cc25984e9088a 0x211c0e587ed0d62)) (q (w 0xc64256880d029e 0x1dd2020c6211072 0x109424a414f859e 0xc6620186488397) (w 0x1162201c69904f5 0x15620e5c4570396 0x7c3fe440b8a06 0x1d4c48044599016))) (q (q (w 0x188600f88e4895b 0xbf2379c2a713a1 0x37cc20942fd8d32 0x1dde23d89868eeb) (w 0x150a3bcc4b50875 0x141c642449b8936 0x126e24d85448f03 0x2a2a28cc5190ef5)) (q (w 0x1ff23c9c42501e2 0x258a3d7c7fb08f6 0x41437347b588f6 0x26408f41058dc2) (w 0x20823dcc047073a 0x1efe46988ff12e2 0xeea3bbc4250eed 0x1a1a3e0c6b11a9a)))))) (q (q (q (q (q (w 0x7641a547c3890e 0x3fac4dc47d585e2 0x2036346899e8fdb 0x5aa40bc0d1125d) (w 0x20b62618b47048e 0x5ae351869102d5 0x20be30985af0071 0x1552419c7590dcd)) (q (w 0x1a8c32086bd0966 0x26ac1cf45558d1a 0x20e602585b9159a 0x1e2a15ac2b50081) (w 0x8244b2895b0ace 0x20fe19a86ce9077 0x2412421c3f50ab1 0x3fbc06c80d1099a))) (q (q (w 0x1064508843b17b2 0x17045c0443b86d2 0xda441a45c18096 0x211e0fc8040908b) (w 0xcb445588c71975 0x363c00c86f69093 0x145628a86c090db 0x21fe15f8325138d)) (q (w 0x164601b8591177d 0x242456c4c70d45 0x12ec49780d117ee 0x22e66d38c3509a2) (w 0x114c1b184b31955 0x26442048bd88aa 0x63c0c5891c9083 0x63e2868e348317)))) (q (q (q (w 0x2062286c5c314e9 0x3d6a464cc1309e2 0x13ea464c8c909da 0x22a2478c3b3077a) (w 0x171a48fc0cd141a 0x24dc451493f83f2 0x252c02049438b92 0x25261c988cc928b)) (q (w 0x385a4b1cb411b51 0x2d4c485496f85e2 0x82410089371313 0x44007835e9333) (w 0x266666a899886bf 0x2d4c4858dfd0af9 0x244449689889357 0x209c50688a4935f))) (q (q (w 0x3344cf88d901e6 0xb244ef82db100e 0x1c6433e88e69367 0x8244d9886104f6) (w 0x266448989af0d1a 0x271e4b088269367 0x272607880ed11b2 0xe2c2cf8d5d138d)) (q (w 0xbc44e4807311b2 0x3dc22d8101100e 0x192c42986a880e7 0x166c3168adf0afa) (w 0x1cc473867d0a3a 0x25144e1868d0622 0x26bc4d582090402 0x1ce4cc89131366))))) (q (q (q (q (w 0x196c2ac85210c09 0x144056459f910e 0x15742ac84890a42 0x18b4326864b15be) (w 0xe2c113859d00ce 0x136c1da88b51362 0x93c2be8af900a3 0x26cc039894510c2)) (q (w 0x26ac10489990402 0x13b458740679312 0x3b1c47e407389ba 0x82401a8067015b) (w 0x13e02788d680cf 0x26c2113cda910c1 0x9ec42783b58592 0x226444d88a70d1a))) (q (q (w 0x172410089431152 0x9ee10480670b8a 0x172413d867d1135 0xa22033c20900ce) (w 0x1e5213dc2f112fa 0x19a4074861f0eca 0x1a3417282e30d7e 0xa2626e8df481d3)) (q (w 0x66a147c67d051d 0xcb423b8efb10f2 0xb2402e42e38a1e 0x33ac1cb405d91fe) (w 0x2d7442c4397873a 0x143c37f856516b6 0xffc20283fb0a16 0x2f0a285c5af0c26)))) (q (q (q (w 0x24642c7877b031e 0x81c32e865f0d2a 0x142c5c986c30d7a 0xffc20283fb0f02) (w 0x220a0c7c5af0c26 0x3644768b8f06e2 0xdc618a8fa6840f 0x102285c5ef0081)) (q (w 0x3bd462e458f96c2 0x16be3f580f305b6 0x37da15bc2b70081 0x35dc2f7c4dd09da) (w 0x35142f7461f8d62 0x3534423465f8d62 0x197c40086b10bde 0x17bc50c87f48bdf))) (q (q (w 0x187c402865f1002 0x17bc46887fa8bdf 0x1bac64687668bdf 0x33f40e1461f95f6) (w 0x2d6c450871d192a 0x3f120e1c3ff0df6 0xa9c45b465f9a9a 0x2e845d38e9d1cea)) (q (w 0x1e9c3d446c38b6e 0x17ba37fc9c50862 0x12945998681092e 0x11643588daf09fa) (w 0x15e23b2c5ef0d6e 0xfec1e6887f04aa 0x16dc36184c106de 0x10ac27e4255864a))))))) (q (q (q (q (q (q (w 0x3a943588daf0eca 0x10ae2f786b708b2 0xfec1e6825b0af1 0x1b0c12a84c106de) (w 0x201212ac3250b6e 0x1bfc3fd82550856 0x9562f787a70fe2 0x2dac3fa83690ae9)) (q (w 0x201419286990b6e 0x17bc00a87fb0856 0x95612a80410cbe 0x156c1c082010b39) (w 0x1e040e1860b149a 0x1f5a0e1c3a3075a 0x96e1ff861f07fe 0x70c12d83a51589))) (q (q (w 0x21e42a141c387fe 0x1fc40d881c30a1e 0xffc2db80150f4e 0x1fd465185ef0fea) (w 0x13f212dc5ef0387 0x318a1d2c6b11b5e 0x10ae2538671085e 0x2b4410f8201051d)) (q (w 0x202c37681f9054a 0x175c2f785b704aa 0x10435785e1100a 0x1fbc6d78df71a9a) (w 0x253440344599002 0x96c403445988b2 0x202c402898b05e6 0x3d9c6fb883f0bc2)))) (q (q (q (w 0x11641648daf0d5e 0x10ac358425b9002 0x96c6a28df68857 0x17dc49a44598856) (w 0x10ac358825b08b2 0x10ae01c804084b7 0x2004496898d100a 0x1fba22cc5b315b6)) (q (w 0xc7c19a87d9057e 0x263433d80cb0ffa 0x32e12d85ef125a 0x202c309892d1009) (w 0x102065c60b0196 0x184c4028eed127a 0x1fec0668a268a1f 0x24f4020865f05b6))) (q (q (w 0x1ac433d84b30ffa 0x32c400850f1016 0x32e12d866d08b2 0x1fec22cc4c31265) (w 0x202c33d8ad712da 0x198c64585031a76 0x163433282eb01ee 0x32c40485950702)) (q (w 0x1eea287c5b30412 0x1c1c08380af1306 0x131c3f5877b01e6 0x125c64d84b70996) (w 0x1fc4340845b0a1e 0x163433282090aca 0x1fd2287c0cb1012 0x1fc428787fd1492))))) (q (q (q (q (w 0xa8c450450f8f4e 0x279411181ff04ee 0xc058843f0722 0x1b643838723020e) (w 0x65425d84cd0ef6 0x16cc4f9820905d6 0x18cc5fd40038706 0xe0c001843d002e)) (q (w 0x1fc43fa85b30412 0x15942b386630f4e 0x25a440540038cca 0x1ff43d781d71916) (w 0xc3fd87f50706 0x19742ca83810a1e 0x32c4048adb0b1a 0x1e2a001c2090b66))) (q (q (w 0x44c00b8c7104ee 0x2fcc5e541ff822a 0x27a42c6443f9b7a 0x40455888e08a1f) (w 0x240449182eb063e 0x15d610486650abe 0x20f22fbc38d03ad 0x11ec594805301ae)) (q (w 0x1af441085031916 0xd342ba81b303a6 0xa74470831f0cba 0x4042ca843f04ee) (w 0x16342b387d312b6 0x24941048dcd10fa 0x5c505461f8b66 0x16243ac86e1070a)))) (q (q (q (w 0x1d439c8b048b13 0x187c2c481c1022e 0x40407f843f04ee 0x256c2ca85670aca) (w 0x1f4c6e6858d124a 0x8242d98adb10fa 0x326a2c4c0030a1e 0x9451181c502ca)) (q (w 0x5c1c282211416 0x1e2c38e8759007e 0x10fc1508a370dce 0x159c3e9810101fe) (w 0x2b6c4ad859515d2 0x16246e68ecb0b1a 0xc10485b30a1e 0x20840d98b288a1f))) (q (q (w 0xaa43c58a5b069a 0x159c43e829d0542 0x19941758923063e 0xbac080843f0412) (w 0x21f410485b31b9a 0x16542b386650fa6 0x2b6c2c682090b66 0xffc012839e8b13)) (q (w 0x1d6401f83850442 0x10fc15086e71076 0xb408080ff0ace 0x3b2c2c6859515d2) (w 0x16cc2c48dcd12b6 0x81c3df45898412 0x7fc41d86eb141a 0x3fc0168adb124a)))))) (q (q (q (q (q (w 0x1512103c20912b6 0x81c0e08401137a 0x8244ad8acb0082 0x9dc56d88ff11f6) (w 0x5c5ab4207924a 0x1d5c3ad86db0dd6 0x100410383848803 0x159c2b2843f04ee)) (q (w 0x1654016810101fe 0x24944ad8ecb0b1a 0x162410485b31b9a 0x309c02e885a840f) (w 0x249418f858d0aea 0x2b6c2c482090b66 0x176001850f040e 0x229c2748c0f1145))) (q (q (w 0x15f456583f2840f 0x16cc451888512b6 0x24b402e80030412 0x12f4441450f80ba) (w 0x35c604843d17a2 0x12f452d8828897b 0x3fc21f829d04ee 0x24944ad8595063e)) (q (w 0x198c2b385651b9a 0x22343f188db0b1a 0x16cc10480030a1e 0x34744a38ab4897b) (w 0x160c4a886dd06f6 0x11d402083f30cda 0x3dc56585250a3a 0x24944ad8c8b063e)))) (q (q (q (w 0x8242d9871710c6 0x2434446800300ba 0x75c48a847b084a 0x12f410388e9071a) (w 0x314527420780ba 0x11ec2be85090a3a 0x81c2748c0f11ca 0x1742b684bd071a)) (q (w 0x81e4c68040818b 0xdee1048dbd054a 0x75c23d809d1151 0x2761bd838d1136) (w 0xe1407f82a11065 0x256c2b38031087e 0x3734765858d0b2a 0x75e2d9820915d2))) (q (q (w 0xc02e809d15f1 0x25d479488a0813b 0xe641fc8af90b02 0x10441d8759004a) (w 0x3fc56582a10dce 0x12c6de8f150aca 0x1740eb858d12b6 0x16cc001820915d2)) (q (w 0x31404e888d0fc6 0x228425f86a2813b 0x20ec012839f07f2 0x7fc09082a11166) (w 0x15940258dbd1e2a 0xb407f865d0ace 0x16344928ae903ae 0x8242d9895b1d96))))) (q (q (q (q (w 0x75e03a8c58818b 0x25c50580171745 0x3c5456581d7012f 0x3fc01682090b66) (w 0x5c628437b84ee 0x1d6c36d86eb007e 0x3fc1bd83850eae 0x824016843f04ee)) (q (w 0x24942b3837b8b66 0x256c765858d0b2a 0x15b410485b31b9a 0xc04e80c500ba) (w 0x288c012883a813b 0x1742b6837b012e 0xe145658f150096 0x249421f82770802))) (q (q (w 0xb407f858d0ace 0x2b8404e85951b9a 0x16cc4ad80031d96 0x24b444640038412) (w 0xe344b6405d910a 0x20a04bc47f0cf6 0xd244b981c90e36 0x20e35882f10696)) (q (w 0x1abc54b8d7d1be9 0x27616486b11b5e 0x249418f80830005 0x277c42d40c58b66) (w 0xc06289010e2e 0x291446940c595b6 0xbc416e80cd01e2 0x23fc2c686630006)))) (q (q (q (w 0x21a2062cadb018a 0x2b0c4c7897d01e2 0x135435384b305e2 0xdee2fc842a8393) (w 0x25f44c7835d0b05 0xdec13d439985e2 0x25f43f983990bd6 0x16cc00182f1131e)) (q (w 0xc0e48399818a 0x229a0e4c58d0cba 0x236c04b88e91492 0x10ae4c6890c87f3) (w 0x31225ec27703ad 0x209225fc0411296 0x217c2158a551162 0x1202215c04113be))) (q (q (w 0xe14202875b0de2 0xe12240cc5f0c8e 0xaa4375875b027e 0x4fe2d9848104ee) (w 0x14fc2a1816511ed 0x128c25c831c8903 0xbec2408b2f048e 0xaa451b87d10e82)) (q (w 0x2fcc5d142fb84ee 0x40c23082fb043e 0x444215813f003e 0x165456d8ecb0006) (w 0x8244ad8195005a 0x198c32e85b3124a 0x3142c685650ace 0x25f2062c4bf0392))))))))) (q (q (q (q (q (q (q (q (w 0x377458d413f85e2 0xecc1df839913be 0x314001813f077a 0xc0888bfb015e) (w 0x16cc4ad802d1d96 0x16342b386650412 0x13217dc0c503ee 0x118436d86ef19ce)) (q (w 0x7dc17d8a490206 0x165476580030222 0x16342b3895b005a 0x8240e480c504ae) (w 0xc441cc42fb8b66 0x256c0ca802d0e92 0x9dc04981c9018a 0x249410482fb043e))) (q (q (w 0x131c18d43998b66 0x2dbc1c883cd0992 0x1c5c35e83850ece 0x1d6c1cc801f0f02) (w 0x96437d86eb0e82 0xbec10f809304ee 0x3b2c0e480c504ae 0x256c0ca802d0b2a)) (q (w 0x19742d989250412 0x150a062c58d0aca 0x16cc49241c9942e 0xbee1c1859484b3) (w 0x2e1a18dcd45071d 0x123a1c7c5e70bf6 0xe66492831f05e2 0xece2d98003018a)))) (q (q (q (w 0xbc4215c9550081 0xecc472446183b2 0x82417d88a28767 0xe6400142fb8b66) (w 0x3141d982fb0b66 0xc7c178834685f7 0x3140ec829d04b2 0xbec2d986430006)) (q (w 0xe6617881e685f7 0x256a1d9c31f0fa9 0x88c01d812d01ee 0x96418f834f053a) (w 0xbec24182090b66 0xc17880c503b2 0x309c458882a8007 0x10201dc1890412))) (q (q (w 0xec0ec83991bba 0x329c3e48aaa8077 0x207212cc3111ea2 0x296c240c7eb0202) (w 0x1b4c2918527112e 0x254225fc60b0947 0x12fc415890f03a6 0x62418f82590082)) (q (w 0x19a42b381fe84b3 0x2ba4624841b006e 0x183410485b31016 0x377402084a30006) (w 0x62401d8259186a 0x309c57980030c16 0xc8c18f820905d6 0x1a4c5d482bf13e6))))) (q (q (q (q (w 0x7fe0ab88a08077 0x2ba425183130e42 0x1fd212ccddd0082 0x1c840ab88a10ab6) (w 0x10412c84a30626 0x182c104860d1bba 0x181452d87ea84b3 0x12fe40286d30a4e)) (q (w 0x329c52b82a31b0d 0x373425180410622 0x182c12c87b1097e 0xc7c4f78c2715e6) (w 0xafc17589f30646 0x9663498ba90412 0x22a44a88acb0081 0x36f445444bf83a6))) (q (q (w 0x16cc25f890f06f2 0x1ec441544bf8412 0x16cc12c880b097e 0x8241758c270006) (w 0x2ea415f89f3063e 0x122409442598d26 0xbac07b805303b2 0xec12c84bf857e)) (q (w 0xecc4f9403b8412 0x25c40024259857e 0x20ac57281d30767 0x13c41d944d5922a) (w 0x3e4c40443b383a6 0x148c24083b30a1f 0x1021d9c4d50da6 0xd342f4829d14ae)))) (q (q (q (w 0x1ac46d7854b1b0a 0x373408088750d5e 0x27bc1758af30bde 0x143c28f8523057e) (w 0xafc17586d30a46 0x158c1b78c4889ab 0x172c604869d0886 0x13740298d4901ae)) (q (w 0x1ac44688daf0966 0xecc26a880b122a 0x182c2d9803b04b2 0x309c57982f90006) (w 0xc8c18f820905d6 0x243a12cc2bf13e6 0x17842f28041095a 0xe946a4843115d6))) (q (q (w 0x2a721d2cdaf0d5e 0x14c3c480d70b46 0xe9424c84e10a36 0x56c35884b30a82) (w 0xffc24d43a5837a 0x2ba448d848b1142 0xece0de82090c1a 0x202c48a81010749)) (q (w 0x8241758c2715e6 0xafc4f9832313de 0xe962d9825914aa 0x32c0de83b90a81) (w 0xc30586d30a06 0x96415f89f3063e 0x181466e44ad874a 0x1b4c281852d0a86)))))) (q (q (q (q (q (w 0x23a459483b3121a 0x20244468101037a 0xc30583a5095a 0x27bc10482eb15e6) (w 0xafc4f98323063e 0xe962d9825914aa 0x18fc1d9cbf30915 0x8245748543192a)) (q (w 0x91c2638c74895b 0x2ec12f84d59052 0x183431f853f0966 0x143c44280268a1f) (w 0x1bdc11182210e72 0x6cc0e0811700ea 0x143e00182090b66 0x158e0228e2d18e1))) (q (q (w 0x15961ab835b0b25 0x4ec0258b050601 0xeb434d85d10812 0x361c39c87690e22) (w 0x12b403a86f50dee 0xafc2a183f10ac6 0x4ee10485650646 0x1480289710901)) (q (w 0x143c29f869f0966 0x1ce4013863d0c7e 0x1d437b82230442 0x4ec0d981c1022e) (w 0x182c6e686d30a06 0x309c57982f90006 0xc8c18f89ef05d6 0x159412c82bf13e6)))) (q (q (q (w 0x9e1d285b30412 0x1fac4ae866d0d9d 0x1d44cf87fa80eb 0x202203ac60b0d26) (w 0xc01380750196 0x96415f89f3063e 0xffc1d94027874a 0x82457485650c7e)) (q (w 0x45c1bc822280eb 0x1bec3c480750392 0x2bcc0018a9f15d2 0x16cc4f9832313de) (w 0xbac08083a51056 0x309c013880b057e 0x88a03ac2590412 0x16cc0d981171802))) (q (q (w 0x2e428c40cb8412 0x1e1c3c284c70986 0x4040e485450936 0x2e429c86a28173) (w 0x245434980cb0276 0x9c4058dcd00ea 0x309c5798003074a 0xc8c18f89ef05d6)) (q (w 0x159412c82bf13e6 0x22c4013c5b30412 0x9c1788b4280eb 0x1e1c28d80188197) (w 0x39cc38587090df6 0x45e5138b8f087a 0xbac57984c50196 0x44412c832313de))))) (q (q (q (q (w 0x20ac15f89f3004e 0x1d61048c2700ea 0x82461383c311b9 0x1fca03ac02700ea) (w 0x27bc1fc40cb931e 0x159415f82eb01ee 0x20c2d98a550412 0x96415f89f3063e)) (q (w 0x45a09dc075004e 0x44409d84c51686 0x27bc4f9832304b2 0x82461382bf05d6) (w 0x45e01382f115e6 0x25c40e8a491029 0xbac07b89ef1036 0x16cc1048565057e))) (q (q (w 0x9c03a81171162 0x1a4c4cf409784b2 0x22c4180c8290277 0x1d408b8083012e) (w 0x27cc18f8259004e 0x17343604075857e 0x30fa041c5030a4a 0x184c00140978d2a)) (q (w 0x1b844458138822f 0x1c44011815d0166 0x642a086e70e9e 0x21b45c78779195e) (w 0x1af430b8baf00ee 0x106c28386970746 0x9a613480408033 0x39664880e506b9)))) (q (q (q (w 0x39211cc2390081 0x148c2ab40e588fe 0x35e417a432388f6 0x9ae135804085eb) (w 0x3aca1bcc3ab0081 0x35c51343a393ae 0xeae14c8636874b 0x235a1d6c9ad0081)) (q (w 0x105c22c43b387da 0xfc60888ad70ce2 0x9dc3c581f103ad 0x88c47c800705d6) (w 0xe046ad88c709b2 0x310c5a38b0707e2 0x22143ed84c3092e 0x2df433c81110d02))) (q (q (w 0xfc646b88a30096 0xaf415f82af10bd 0xd3446385ac855f 0xfe6003831f1512) (w 0xfe404588311561 0x148c157804b110a 0x10260688a5e87f3 0x2c1c1cf84b31085)) (q (w 0x74c29183f906d6 0x12c2048b7d07e2 0x235c1d988251146 0x140c1578b1087e3) (w 0x19e41f888e515aa 0x267c46b42af91ae 0xfc6157890f0d1a 0xfe61578abb121d))))))) (q (q (q (q (q (q (w 0x23ea1d1c3a31da9 0xb940fe44598d8a 0x3a44fe449b865a 0xe041cd84330872) (w 0x126c35f860b0b42 0x2bf43468201040a 0x95c35240e98096 0x14540fe42578096)) (q (w 0x3a433e88e50202 0x11642b682570936 0xe8c02088a316fa 0xfe425980bb0592) (w 0x243c34683f103a6 0x1f6c1d98825055e 0x3a646b8111110a 0xa7c3708a890dcd))) (q (q (w 0x2bf40fb8cc90546 0x12c78a8acb1b7a 0x66419741fd8412 0x164c1c28ad50d76) (w 0x1d1c3ab8665057e 0xa8c52b42af8506 0xabc17580ff0f16 0x37340fb86db0506)) (q (w 0xe12197c1f10412 0x248c17685930202 0x7c436d8757065e 0x7c61048dcd03ee) (w 0x33241758ac9055d 0x24c0f1803f0916 0xc0fe81f10442 0x7c610485b31b9a)))) (q (q (q (w 0xabc65f87250db5 0x8246e682eb0582 0x12c04d8140855f 0x3fc5448cc88283) (w 0x287447d814103ae 0x228c0258dbd04f2 0x16cc104800303e2 0x235c44287db01d2)) (q (w 0x5060228c0c81d3 0x239400a831b0d61 0x5633c867d121e 0xb7416a8eb31d71) (w 0x4a18dc11112fa 0x30e16986710186 0x298450583891081 0x35e473d432f8096))) (q (q (w 0x44462a80c316f6 0x3a448680150636 0x23ec74488a2802b 0x1372061c8d7002a) (w 0x2d2c35882f51ed2 0x5447d80c303f2 0x30e46b80e9121a 0x198c2b883691145)) (q (w 0x5456388fb0186 0x3a448686af11ae 0x20f439b843e802b 0x217c52880cd07d2) (w 0xc2d987170c3a 0x1f6c44286e116ce 0x3022061c2091b9a 0x307441286e701ae))))) (q (q (q (q (w 0x1abc12482f515e6 0x7cc37080c3121e 0x8240f885731b9a 0x22143ed855f1b4e) (w 0x7c410340c38b66 0x30c47d88850fb6 0x235c074890d002a 0x30e33d88de802b)) (q (w 0x54074c27b1009 0x926331893a802b 0x118c48542f5887a 0xe8e59b88248637) (w 0x239408089c3121d 0xc6c4028de70f96 0x335400a890b05e6 0x209218dc0151216))) (q (q (w 0xc6c1798b37090a 0xece00a890b121a 0x102159c2b30081 0x17cc02043e98bf2) (w 0xfe62fa804087e3 0x102219c5e30081 0x17ec020427184e2 0x186030804088b3)) (q (w 0x102136c26d0081 0x93c125426f84de 0xaee12782ba8497 0x102032c24f00c9) (w 0x93c301423d847a 0x126e1278606890b 0x102256c5e70081 0x904020450f8bd2)))) (q (q (q (w 0xab615680408483 0x102132c2650081 0x8ec0204237846e 0x17e02f80408477) (w 0x10228ac24f13c5 0x225c02043df87be 0x79e0f380408a33 0x2dc2292c9510081)) (q (w 0x934020453f849e 0x15d61278876849b 0x1022c4cac10081 0x26ec020458d936a) (w 0x168e6b180408b2b 0x1022d6cbf50081 0x337c02045cd9aaa 0x178e78580408ba3))) (q (q (w 0x3ed2091c1230081 0xb7c02045e7849e 0x17a6397804085bf 0x1022f5c24f10dd) (w 0x223c02045f38c9e 0x17e66a680408beb 0x1022fdc9a90081 0x7540204603957a)) (q (w 0x181e4e6804083ab 0x1022b4c24f0ad1 0x93c39542918522 0x18de56c80408c3f) (w 0x102327ceed0081 0x2c020466995d6 0x94e12980408017 0x1022b7c56f0081)))))) (q (q (q (q (q (w 0x5d402046959d3e 0x26004804082eb 0x1022fec5fd0081 0x93c36b46978f82) (w 0x14612780508d3b 0x102127c65f0081 0xe64020438f871e 0x10625180408733)) (q (w 0x1a1433b8f6311c9 0x242c179827b100a 0xbcc1d18431002a 0xe8e21880151216) (w 0xf661ec83dd08a1 0x20e2251c58d0af9 0x3ac5ca465f86d2 0x1af60788f048d0b))) (q (q (w 0x2022361c3930ce1 0x181c1c946d79e4a 0xdcc06c8a128db3 0xbc463482d686e7) (w 0x1074069843c8dbb 0xafc23b8c1a883b 0x2d605a86f8887b 0x11de1a582350265)) (q (w 0x11dc09982b90609 0x1a946b8867e8267 0xc140ed849e88ef 0xd441488348893f) (w 0x1bb60e981848523 0x2192378c23904d5 0x35c50046f58012 0x149409588648df3)))) (q (q (q (w 0x22443f381f10012 0x22a2095cddb1226 0x1d5c1c48045159a 0xc7c4bc8a2d000e) (w 0xc444a285251202 0x245444887e7057e 0x74c095863d153a 0x2be448046ff91ba)) (q (w 0x1bfc43280090d8a 0x1be441588a91662 0x1bfe6ed891311ba 0xf1c21c867f0d51) (w 0x1d5c1c487ff0736 0x22443f386e10db6 0x172431e8a9d122a 0x10e60258ddb1226))) (q (q (w 0x2bf41018a630a49 0x40437f84390582 0x12c505811f0812 0x74c09588a90b92) (w 0x237459886f91056 0x47a095cddb1226 0x23ac080843993f6 0x4ac27580f30a6e)) (q (w 0xf6c21982708df3 0x109429b8455154a 0x33408088eb08f6 0x22a40258a0b023e) (w 0x11564a2812b056a 0x27c237fc8d10255 0x282c08f80cd0a6e 0x1aa425988a90096))))) (q (q (q (q (w 0x1be441583150256 0x1bfc48a869308aa 0x2b2c4d888ea8df3 0x1724025811f0202) (w 0x219416488911152 0x376c48984550df2 0xd8c0e5412b8256 0x23742bc80f30966)) (q (w 0x27dc416882b0d46 0x22443f3811106e2 0x72e0fc89130b7e 0x12c26c8851023d) (w 0x7e42df81411122 0x33d44158b291152 0x244c09581cb122a 0x33c08d41cb9bb6))) (q (q (w 0x18f455140fd81fa 0x24520e5c1cb1202 0x115609581cb161a 0x8646e681e105d5) (w 0x312407f8c43007e 0x23720f0c8910fce 0x37744cf88651ae6 0xf8c45442198d1e)) (q (w 0xa7c12381e087c7 0x27ec62146f98546 0x22443b387e70dd6 0x40416082ea8dff) (w 0x26e401f81c9125e 0x37344cb8ebb043a 0x1f9c37f806f040a 0x1bfe44886e50f12)))) (q (q (q (w 0x281c66680670439 0x40407d851b132e 0x1bfc03480451b1a 0x1f9c3b086e50f12) (w 0x245410c86f91122 0x115441583e3048e 0x4ac31e81cb122a 0x2514033cddb1226)) (q (w 0x1ae41048ae280d3 0x91c09541cb8b7e 0x2a7433488dc8433 0x19c31e8219122a) (w 0x26e407c81c88433 0x3f45ab8a0b0236 0x16fc5ed892f019e 0x18dc41589011652))) (q (q (w 0x1e243f3891519ea 0x4ac03382190dca 0x224431e8ddb1226 0x7240cb854281f3) (w 0x2d5c505811b1372 0x146a07ec6e50f12 0x268c705421d832e 0x254c06f802106da)) (q (w 0x12c08f80b1043a 0x1c0c3ac80fd1152 0x86437287890ec2 0x3e4448863d0256) (w 0x376c48985bf11ba 0x240206fc4390202 0x1fb206fc0df00d2 0x130c2df892703e6)))))))) (q (q (q (q (q (w 0x35c349831681f3 0x3e461186ab0d46 0x130c2a28b47125e 0x37c54e8b31122a) (w 0x1d843b387510e8a 0x19c44887e70432 0x18f46ed89130256 0x3e62618fce81bf)) (q (w 0x18f40958a9d122a 0x132c5198d9281fb 0x276c7e783630966 0x4ac03489010b7e) (w 0x3f446e8ddb1226 0xfc46d886b28433 0x86448a43e38b96 0x19c07e88dd07c6))) (q (q (w 0x24042df8caa80cf 0x131c2a283c700d2 0x37c6ed89130256 0xfdc454406980ce) (w 0x33d441584c90a8a 0x19c06f8069122a 0x6f446840678256 0x1a60338cf51056)) (q (w 0x18f40348a9d11b9 0x37e6a88aa480d3 0x3f644888c70445 0x20ac27784df1aa5) (w 0x35c04089448257 0x244c2e48b071122 0x2374454812b1bb6 0x124a06fc4b301be)))) (q (q (q (w 0x4ae2ae85590a3a 0x108c2ae83631c01 0x165c1f2421988f6 0x181445a80510cb2) (w 0x85c290850b10ca 0xfd404c85590b3e 0x109c22b8363073e 0x3544066857b1a92)) (q (w 0x23ac0808d4b023a 0x1f9c02585c90432 0x37c03381b31122 0x244c61e88dd1152) (w 0x33c4b540519bb6 0x369c204897681bf 0xda4493804b099a 0x1f9c13088dd1152))) (q (q (w 0x245402889010b7e 0x9866ed891300d2 0x13441f1c9271151 0x1a448a80511202) (w 0x7e425e82ec87ef 0x35408c88c701fa 0x4740b0815f02ba 0x6d444887e70202)) (q (w 0x47208cc0df0376 0x23ac080811902c6 0x2374454804b0432 0x18f4130882b07ee) (w 0x14448085bf0366 0x4666ed891300ce 0x5760fc831513f1 0x9ac1208aa114b1))))) (q (q (q (q (w 0xd342758aa504e2 0x20ac0ae82b50866 0x16fc0d98aa509d6 0x1a448a80511202) (w 0x12cc6ed891300ce 0xf8c46e42618232 0x240408c84b304c2 0x12cc12f405180a2)) (q (w 0x2443286930d46 0x4644cf88dc8233 0x46600488650d26 0x312414f8205043d) (w 0x174c2bc8fe70796 0x91c2df811903f2 0x6e40e081bd1056 0x1a448a805100ce))) (q (q (w 0x2aca08ccddb1226 0x97e0288067037a 0x44c06c86610d15 0x130c5a38d070d46) (w 0x3774432825f11ba 0x24540e081b91122 0x2514033805100d2 0x1cd2028c1191202)) (q (w 0xfc155848b1976 0x884049821f0056 0x16cc104856503c6 0x33240cc8a2080cf) (w 0x2e8c21f810108ca 0x37342b2803f0436 0x19942c982c10cce 0x4046c640698412)))) (q (q (q (w 0x9e420081d7070a 0x164c0348c430446 0x37342b286650582 0x140c2b140698412) (w 0xd3436987490366 0xbac18f81950506 0x182c104806913e6 0xc45b387d280d3)) (q (w 0x14431e80688063 0x1d42d980c5056a 0x22c20940698062 0x9e40eb86591b3a) (w 0x18f40258dbd1886 0x19a049c60b0412 0x314018809300d2 0x1492033c2b50c7a))) (q (q (w 0x1a618f8c710366 0x22ec16f83f919ad 0x22c44d88311bf6 0xafc4338007145a) (w 0x18ac33c883f109e 0x24c18f85d48127 0x213c0fd8a55102a 0x18ac33c883f113e)) (w 0x6cc5f381d68127 0x1a42928e2d04ee 0x140c18f8c430c7a 0x1a6315831f0da6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8121073767),(2,8117522257818525302908),(3,2435249468396026331140),(4,1144017120226426924),(5,130306355658796),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,131955623403632),(11,57177154953221),(12,314470925711973434597417959430),(14,116559105433684),(15,69827109331031),(19,83571004727355),(20,9076527747677605552153),(24,15301664775),(25,74356907868128918665101458),(26,2039910),(27,68725584338964),(28,62129789796397),(29,563016480787791931),(30,508963934913568773),(32,631421358132258358566949453847),(33,104466155217043),(38,9740205143287027277828),(39,136903425654868),(40,139654150995993),(41,1736788),(42,270240719070011409),(44,64380908375745644525223960),(46,125902403797059),(47,86321394720812),(48,112710479093804),(50,112159850864685),(51,596756012356395825125413715993),(52,5172611167465946394054247170908168),(54,2535603289261842370909832317444102),(56,101163459117141),(57,9335169522662313492576),(58,8121016379),(59,572024229395660831),(62,999917878492004448),(63,138546786828312),(64,257513593502739959818945200132),(65,72846008848000171574771808),(66,463922444504809545),(67,609133602644441523648675905682),(68,11678236816),(70,6308945939),(71,72543666541468893273489436),(72,237698391296649339973652348934),(73,42374030990897114110950063635681288217),(75,69826572542014),(78,1139536062802518116),(80,69827377766429),(83,12819243169),(86,136354743648361),(90,14757800630218742456341),(91,144130033160716307),(92,171523084367174775449963292670292104781847),(93,8117522257818525302905),(94,10805764245),(95,1148550410828300384),(96,120960574849045),(97,140203706212448),(99,117659757953175),(100,135251876831379),(101,138549337989244),(110,842256698839367704),(111,391829112177713160),(114,990910129817010329),(116,16107044888),(124,68726658179157),(126,5152044031651266536041196564840452),(130,1764733057506782404837633412874244),(131,10256777042040805589010),(133,86871620378770),(134,117658348617879),(135,117658348609682),(139,69827109462119),(145,8117553783565471350828),(146,21102833225642081428195769750598500356),(148,972894628239057046),(149,614084758486256202720308559968),(151,2039956),(153,132503702012057),(154,1416267479901598589648196869684263702346539014),(157,68725986992187),(159,1335449),(160,468399102674280465),(166,102816015343760),(167,129205368479907),(168,8523595835),(169,140203705753696),(171,68724644610077),(174,4612154448320146022429),(180,10470236188),(181,309516445619311729872044441606),(182,684593326741225496),(186,8892402629995650072620),(189,1472735358306844738),(196,68725181472797),(197,47832916828191),(199,38387564200849228025053190),(206,16711868629),(210,14295695507),(212,122609909063777),(215,2576168110282718917629258481401862),(216,8523751471),(219,8892159393830839730204),(223,702631368979046428),(225,626443603745565767413919391768),(228,105785658232683075817701406),(229,299612623073546755270968025094),(230,10805829728),(233,10805813344),(234,140203907031084),(235,33851730937318614556082182),(236,10805780576),(237,10805715040),(238,5940563246247708852321),(240,42205544712253747175551798334185480208),(241,61029875048484),(243,140200081883180),(244,1947225221502151393064159774048262),(245,1400999),(246,135254024446115),(248,36573806455463971932807174),(254,257522660704736070957957005318),(255,20771337592406454152395485511367655430),(259,16980418604),(263,96218475946086),(264,11678310562),(265,1080994216991916090),(267,237704436995645056946127568902),(268,544758604907405215795451076616),(270,12913288357382577635351),(275,101165002850362),(276,454903697760428057),(277,13503584177088541573159),(279,508963935517614085),(280,49516319011099305715919216310248374306),(282,132503030735001),(283,96218744381484),(284,102816082649132),(285,129204361715756),(286,102815814148140),(287,4686022487205159837716),(288,129205167022124),(290,129205167079599),(291,8389402715),(292,57181383319597),(293,1053944579064422445),(294,72844643613306030530854956),(295,1139527813914001432),(296,468400752545701893),(297,1058471819064082476),(298,626472014424690940880812990488),(299,37783433336925643281317913),(300,66527366479931),(301,139104730939416),(302,3800358078244809187353),(305,46730989215763),(306,97318255829036),(307,9408920463560983142578),(308,96768432898092),(309,129754184630316),(310,1062946280492335148),(311,129753781731372),(312,129754184384556),(314,2454429079564622146519452040241168),(317,16107380848),(319,614085362986068507580593012832),(322,1135039063399366875),(323,11879637154),(324,76473192193794016136691808),(326,562996686692261908),(327,1067482318732836966),(328,129754721550380),(331,1062978717226393703),(342,11879702572),(343,18445148067155827933347979800581685254),(345,11879456812),(346,16174686252),(347,1085498365838499884),(349,1080961229026099245),(354,2292162378420161774127325269663750),(364,1026939476591968404),(368,423386196278976534),(369,69825498677279),(375,69822948098070),(378,3837377681477190656020),(379,508967238012035109),(381,117655865245799),(382,801730352392929339),(384,9297861628023502495772),(386,12819325072),(396,508963937396850705),(397,131955623329888),(400,77077913394030665123233842),(401,9408830387721688318048),(403,571990141984718895),(404,571990141984718879),(407,98531291680766905169379345),(425,10872832067),(430,13221773458),(431,128657491853511),(432,14161297554),(440,563007134804320285),(441,3837377677625611460613),(442,97926090784102505085403161),(443,247617327481424532669510918150),(444,129752909357100),(445,9335119980310385508456),(446,14228750533),(447,15302492357),(450,179226167279687),(451,179227241021511),(452,179227241136199),(453,1753287),(454,1630311),(455,8855504634400983613484),(457,14295916706),(458,4464621028127384698925),(459,802216581217963559589350285382),(460,140198471213100),(464,66499000725604620498567264),(465,131948912320597),(466,414379000178384921),(467,999920078052008032),(468,9076798004343353262258),(469,1080995317913477223),(470,1062952328209129516),(471,1824016129241743426),(472,8523726907),(473,138554572963952),(474,118211795705958),(476,2072669),(477,1139539363417989148),(478,14698168466),(479,15771910290),(481,1745049),(489,1085498363892342880),(492,1067471873238515917),(493,15302434957),(495,995408229403279404),(498,135254897287346),(499,56220954254799714638274580),(500,139104127590444),(501,1004424227301081185),(502,68725181227033),(503,9298212976966775767068),(504,139104396091436),(505,1067479014090604588),(508,132507057627180),(510,8117553798962392268896),(513,135248453877819),(515,12396644407632368042000),(516,46730922057736),(517,990906277969002591),(518,132505178579040),(520,132505178087520),(521,114912656490593),(522,140203706212539),(526,50583239368723),(527,50193212575245512841942828905628990325199801614541547930202030086),(529,990910129817288800),(533,132503500488748),(534,16510541971),(535,16510574739),(537,132507057872940),(538,4501446957881608257557),(539,3837377677628765667349),(541,309519165702383344790020497414),(542,53332488445983),(544,3837377681477190524933),(546,4169401060404647665689),(556,130307497500716),(558,69825498177561),(559,1108016364579504230),(560,132501419589676),(561,16711360608),(568,990910679573102745),(571,1783494178425552956),(573,119311441764448),(576,963856092365029399),(577,119311441272928),(578,8855504637150434525229),(579,136903762026592),(580,119311307055200),(582,8892330563602297790560),(583,132503903338592),(584,55531042054180),(586,1117012018962038881),(587,1117012018827821153),(589,9298226494919463764013),(590,1783460091014545414),(591,1085472526107607136),(592,1926992330709070757955680631570436),(593,125908712448044),(597,4464575984432985825303),(598,130307900350508),(599,468430990793400343),(607,689103525183447078),(615,36573732668491526794616838),(618,5111553489452591292478504759951376),(619,3431225015844542259208),(620,544975689636675609),(621,121510733455456),(622,139103053766752),(623,121510732996704),(627,121510330736736),(628,139103053717600),(629,121510330343520),(630,139103053652064),(631,121509793472608),(632,139103053258848),(637,9298154428528259072097),(638,8154442781860312612961),(639,9298154428527721807969),(640,9298154428528259072029),(642,3579082731498989232197),(644,1139541012483276900),(645,132507057823788),(646,544997683828957232),(647,139104127639596),(648,2576128491667288936085706539925510),(650,131403116462125),(651,105785695238774409134817366),(652,11879563308),(655,140202699612256),(657,140202699579488),(658,132503903141932),(659,140202699120736),(663,1144036915530088545),(664,1004422578033639521),(665,1144036915529629793),(666,1144036915530088606),(667,990910129816895584),(669,8389361723),(671,128654337433645),(675,122610379333728),(676,122610379268192),(677,122610378874976),(678,122610110439520),(679,1085497264380715104),(680,121510599204960),(681,121510061940832),(682,65286680295196780871352416),(683,999920078052130912),(684,999920077515260000),(685,62127306227729),(690,57181517406246),(692,131953274904621),(693,14647192232167689969698),(695,842274297199984684),(698,120409073803309),(699,15301369892),(706,102816283967632),(707,132503903142046),(708,104466155331628),(709,140203907031136),(710,1067479020399255596),(711,139104395952172),(712,20771337607270500295418612381288480788),(714,1139541012483694636),(715,135805726416998),(716,135255903748198),(717,135255903486054),(718,130855172620390),(720,1108016363505762406),(721,1085497816954929196),(723,139104060285024),(726,139103590449196),(727,117108189134872),(736,454910296977907737),(739,508946893087473689),(742,1058448728715903020),(743,4612231016111485255740),(744,1139547059461750828),(745,58830852235309),(746,140203907334246),(749,19948973277236144124403732),(753,1139531666634858540),(755,1135037413527871533),(756,6862972510826162004012),(757,9408947467566359740461),(758,69827377668125),(759,139098422247448),(761,102816686538796),(762,1085496715362746412),(763,1148536116774494304),(764,16980467756),(765,1031441426817392684),(766,1148519070854545452),(768,2576128491667288976607106325151750),(769,1058450378587521068),(770,16174686366),(771,981887535050678316),(772,132506990280785),(776,563003285440004155),(783,1148553161084461101),(784,8855400995527951515745),(785,68727664500781),(786,13503584176538450182190),(787,132507192090726),(788,21104030011616605038850567326860296242),(789,140203907735654),(790,132507191599206),(792,140203773485158),(793,2550308883),(794,140203772993638),(796,1144046262788374702),(797,1144045712696524903),(802,7423673909982476873281310869028910),(807,16980516908),(815,2292164855509203143578287109029913),(820,1144053407868239916),(825,16712130686),(826,8892321554207039815776),(828,17114783846),(830,16577650790),(831,1783494180170465346),(833,1121531561575383136),(834,1745043),(836,2576106199980836382177894621822980),(837,19949120833168836994924548),(842,139102986543148),(843,139102515462172),(846,1080994217999425581),(848,15301812329),(862,117108861214744),(865,135254225862818),(866,544991085953884205),(875,1135024764043100263),(876,8043739798869021966380),(877,14499438098204019703812),(878,10268868666),(879,1825580282690812405835944039596036),(880,14647012050793696116740),(881,14794586003383372529668),(882,1806001730732261442),(883,1783450743219552262),(884,15089733908562725355524),(885,1841997538375368710),(886,990878239617548384),(888,1062952328209227820),(889,508963939007438865),(890,1144000625471078444),(891,1765436344710070278),(893,1805968741356404742),(894,16510501011),(896,1139531666634440748),(898,140203907399782),(902,3350807),(903,8892398122548403322938),(905,896273505820680217),(907,8523669563),(908,69825498636347),(909,131403519107230),(911,1405117108797755350533764832281955302239649838),(912,68725584125981),(915,3186987),(916,1416267481396797530829512234263658628699594758),(918,3285291),(920,135255903879270),(921,1004359347591594057),(926,3219773),(929,117110337642592),(930,3350845),(932,38083487868848175575072774),(933,10872832007),(934,9335133493865295290480),(936,3252549),(937,4649124504258904490029),(938,262472306053458114634186244119),(940,3252551),(942,69827377455149),(943,277332120402588647808542720046),(944,1783483732595408962),(945,262472305979671137239836409884),(947,1837526928123854914),(949,21103786602890693369982127211265785862),(951,3285329),(952,237708971094869580593655521284),(953,17114292394),(954,8892402629995717558369),(955,968391026396627003),(956,436899197338927172),(957,1769972933713297474),(958,4612194978517299175441),(959,16644464760),(961,544992186539253796),(965,19948973277232295430979588),(967,995415928467324956),(968,10872832072),(969,1026938926835900512),(972,139648849559678),(973,125355198398564),(975,37783027499562017965441070),(976,89070912028700),(977,279805280065951815174897999892),(978,117658617004118),(980,4464621028126579073030),(982,116559105376340),(983,8006571527915635900440),(984,8389091357),(986,9076798001594171441248),(987,136350314676344),(988,3837251568588969656337),(989,89070643593240),(991,1026888891472969756),(993,1121531561441165408),(994,563012082607030308),(997,16711868512),(998,9076869998157863714852),(999,1112514466783338649),(1002,12751937632),(1003,62129386946577),(1006,1801473389945520156),(1008,102812726599765),(1010,17114194022),(1012,9076883580981200863334),(1017,138549337931900),(1019,1783494176345128989),(1020,9150386794763239178360),(1023,544979540276461593),(1025,62129387085841),(1030,69827377766485),(1033,8892402629993502482528),(1035,17614096571487242670524277350796935172),(1036,1053962173263609884),(1039,4685770264734903435268),(1041,55617118570335098304102545),(1046,309516445619334247870181351430),(1047,69826572509229),(1048,17114325136),(1050,468429892758446148),(1051,999917878962176150),(1054,19948973277236143855927300),(1055,140204243271867),(1058,468429892758446153),(1060,314456719578899073581644300292),(1062,102265454215226),(1064,2435145871860567244804),(1070,4464607518428148457545),(1072,12483231802),(1076,990909026882715794),(1077,1253524),(1081,1053962173800874068),(1084,8523096095),(1085,990909029164671124),(1087,69823015378986),(1088,1080981568514556007),(1089,2150158272886626212480041504374800),(1097,549497985189953586),(1098,118780799154817694094082084),(1102,8892321554207240667232),(1104,262470491963644309505084358662),(1109,1765480877145587718),(1110,68727664812109),(1111,16617074130405028361817667588107321348),(1112,1286297),(1113,29015916919841163728519174),(1114,14698373299),(1115,21103786602891600064301792292342317062),(1116,766339071354826790256640472530438381370033809210992672774),(1118,65289853518002669700841573),(1119,31132533376976529127743513),(1120,572025878662717469),(1121,373832855610064900),(1122,16643858535),(1123,2435145874609010769924),(1124,8634071641868808749084),(1125,118479416344720865287602182),(1126,990910679573217442),(1127,9335106465120100548692),(1128,16980287584),(1130,4686036011749816508442),(1137,53328394526740),(1143,7305482666422590488601),(1144,9298154425226368270433),(1145,2435199926601437618185),(1146,68726054076475),(1153,1108018015256494182),(1154,30529029805961730265759748),(1155,17114292378),(1156,7895909081719305895961),(1163,2023608),(1165,508960089374457885),(1166,51682885484566),(1167,9371617095064672772121),(1168,47834259308569),(1169,6644285478),(1171,55531511914569),(1172,8389099579),(1173,101166882168977),(1174,16980517093),(1175,262470491963644302907209203716),(1176,1458197),(1179,140203907137638),(1180,21104030014089462360118908337300946994),(1181,57181383442477),(1182,6913040429),(1183,508962288129384473),(1184,97862373548040),(1186,16175112236),(1188,120960776315042),(1190,2040054),(1191,14228062292),(1195,14832083004),(1196,3959734294),(1198,14295646365),(1199,131957435752551),(1200,563017029335351325),(1201,9150427334856198258716),(1202,60480119693410),(1203,12349284424),(1207,16644251768),(1212,14499438113597652254724),(1213,1107988325019697305),(1214,1507491),(1215,136903627808952),(1216,8892330561403274535008),(1217,1335444),(1218,16980418765),(1219,972895731105914939),(1221,1532088),(1223,1253523),(1224,12349284499),(1225,27204003916433218269806615),(1226,1067482316853887120),(1227,262470491963644308955798323206),(1229,1135009364772757533),(1230,30528955996465789231374342),(1231,68727664812117),(1232,8117522243524337016891),(1233,544992186539212836),(1234,68725651234845),(1235,8523849788),(1240,118211795632230),(1243,1139543211171315736),(1247,102816283836560),(1248,572019282063188048),(1249,8523309078),(1253,51682885672982),(1255,499958389490360388),(1258,66527366520868),(1260,1080981021107961968),(1261,58830852235332),(1262,1139531116543770772),(1263,1532057),(1264,163421989087104979668874362884),(1267,56631627218980),(1269,563007134804443172),(1270,116012168552597),(1271,409607),(1272,1144031961552199703),(1273,6912720946),(1274,117110337667100),(1275,67626945257508),(1278,40133852315668),(1279,57181517660230),(1281,1148553159607959696),(1282,19949452852044165630001156),(1283,982955825699088333880911085574),(1285,40134322102292),(1286,436889297975713812),(1287,454914145604149268),(1289,3837377677627759034388),(1290,3726679198787327729689),(1292,508962288934920228),(1293,140203907596390),(1295,508960090381426720),(1297,4169432588350818648072),(1298,436895897998303257),(1299,50583374045204),(1300,279806488733471972926903533574),(1301,1108016357062533159),(1302,47832916967449),(1303,122608030015634),(1306,544758000333760900841534439432),(1307,1806005576271118342),(1308,1085497266528452719),(1309,4612194980716792586308),(1310,14610384309663740477500),(1311,463926292795432998),(1313,67626139820052),(1315,454910297112125460),(1316,36573806509518714212728838),(1317,1728660),(1318,468427692459999249),(1320,1532052),(1321,563017030140657693),(1322,68725986779165),(1326,18611342116594985533689393480256978960),(1328,47830433693704),(1330,54432134520902),(1331,69827377741886),(1333,14499519186090680950788),(1334,1463728159052103746),(1335,69827377725500),(1336,262470492258837264976979705860),(1338,508963939007668272),(1339,14361993223),(1341,132503903019104),(1343,1004364845820747808),(1344,9076793500193768792262),(1345,12819161138),(1346,50583374045252),(1350,12752125985),(1351,140200283340960),(1353,125902403469356),(1354,47832916869145),(1355,995415926924337330),(1356,508967238012510225),(1357,572023680042459198),(1362,9371999953267587006560),(1363,132506520862933),(1364,1085493419110473824),(1367,10604380207),(1368,140202162503776),(1371,9372085528807869751422),(1372,1085498366912733360),(1373,8523849820),(1375,1148553159742546110),(1377,14228332628),(1378,21103786602889484075227631108973903878),(1379,131956697145449),(1380,1769950940862922756),(1381,31435871668058602411859991),(1383,47832111562777),(1384,62129320009773),(1387,9076770979995400429720),(1389,7382818917),(1390,69826572509285),(1391,11678261344),(1393,468429889134075909),(1395,401136700218132736694684876804),(1396,508963935047852049),(1398,855785096082563168),(1399,9371999953267587260542),(1400,8523235375),(1401,483375),(1402,454903697760428040),(1404,1876180),(1405,3763523139640452431888),(1408,62129386946605),(1411,414377899861417989),(1414,68725986664477),(1415,1117021365079736440),(1418,508960089106333721),(1420,12752216218),(1421,1053962173263855674),(1422,1507475),(1424,2040024),(1425,16510501027),(1428,17594132406277),(1429,2150098839976533167854894152990724),(1430,2251510887994791519974630409420804),(1431,2292174757820739162940200003551238),(1432,46731391868933),(1436,4161232918),(1437,16912900220),(1438,8412706208291128754380),(1439,119988322720104708374110214),(1440,1116981778029936668),(1441,1507349),(1443,50583239335955),(1444,9335119983066211024996),(1445,1139541012483276844),(1448,9150125545847240499225),(1450,508946893288800281),(1451,53327991832593),(1452,508960085884674060),(1457,47833654960148),(1458,1135024762163240980),(1459,6913040454),(1461,572024230469492798),(1463,2576128492272047016320048250077190),(1466,463926292661215268),(1468,508963939007668269),(1470,16107118697),(1471,436895898602283033),(1474,1677885447),(1475,1080992568060772464),(1478,572019282264522800),(1479,53332421550100),(1480,58830852235300),(1482,1212563),(1485,57177826238499),(1487,21103969166863673719611631572235714566),(1488,69826572148783),(1489,247607956756579826726766428164),(1491,69825498406943),(1492,8187830331),(1496,69827175915551),(1502,9335043378983672840220),(1504,5704802324),(1510,14832083066),(1511,3837386685926659637270),(1517,6980149283),(1521,2292169805757834017139086525186064),(1522,17046863998),(1523,2147688455),(1533,1744450649112204177523799582883844),(1535,1026939476592181396),(1536,12751994929),(1537,1135032458745274453),(1539,139104396026068),(1540,15944596488209),(1544,6174711875),(1545,1135035763589218428),(1548,382823562593116179),(1550,3959676953),(1551,16912646268),(1552,62129588469807),(1554,57177826156552),(1555,8523309094),(1557,468429889805164549),(1559,436896994557108244),(1562,68727664713805),(1564,62129386946607),(1565,56631627522121),(1566,1876053),(1568,468414498119122969),(1569,53328394526728),(1575,16980336853),(1578,16107339888),(1579,139648514031742),(1583,508967237542551600),(1584,572024226845114394),(1587,468429892288151557),(1588,1466426),(1589,67076786659347),(1593,9076798001593969721415),(1597,17281992349586865433764069115466661892),(1598,463922444504834121),(1601,51682885484569),(1609,74356907868128918665101461),(1613,8389419100),(1615,563003286043729945),(1616,572025877857525789),(1617,572019281996030025),(1619,8389484604),(1620,527425930801910036835859210276),(1621,563007134804705348),(1627,68725584134173),(1628,68725987041340),(1631,118780098020886115820675078),(1633,417813),(1636,6912720918),(1639,950328247362166804),(1641,463918595274227737),(1643,128657491853384),(1644,225200324011540500),(1645,572025877991768095),(1654,62129386430473),(1655,14228693133),(1663,572010485097168925),(1664,57181383057444),(1666,468429892288585748),(1667,68725651447828),(1670,9371783744745506840637),(1671,68725986992148),(1672,9335169526511678734456),(1673,9335169524312118607992),(1678,1053968221517553861),(1679,62129320009764),(1680,572024229395415071),(1684,1117008714118381652),(1686,1026909785482362908),(1688,563003285104205849),(1690,4612194978516493901849),(1694,62128917127213),(1695,3837359656632179630088),(1697,436900845800628241),(1698,16980467941),(1699,139650326044798),(1700,1144042962843959422),(1701,56630687899673),(1703,1026939476592181401),(1715,69825901346878),(1716,1531925),(1717,12064494896574430781444),(1718,1085497817693896828),(1722,12349366420),(1723,16980517099),(1725,14832099453),(1726,1067482317055287474),(1730,1053962173935091798),(1732,1212474),(1733,15944596504593),(1734,53327991848977),(1737,120960574849172),(1738,544991085953884180),(1741,7674638256168722636940),(1747,468429892288192517),(1748,12550865044),(1750,16980484301),(1751,2072781),(1754,1053963823134769180),(1756,13503584176538450182183),(1757,1117018066141388884),(1758,463910897015111705),(1759,3837341646082565283910),(1760,62129185660933),(1763,1117024664284954729),(1765,9335169522662313795704),(1766,2550341651),(1767,468429892288585764),(1772,56631627538505),(1773,249),(1774,8389091373),(1775,121507981541531),(1776,4464621016580968988740),(1778,1144003376331268222),(1784,14295646361),(1786,1053967671761666148),(1787,1053962173263577112),(1788,9335169522662313492508),(1789,140203706245335),(1790,9150670558377631498360),(1791,9150670558376892497964),(1792,941309501624582152),(1794,1148548761561784510),(1801,2576168110887181895000464695066690),(1805,119989614136312752498589700),(1808,702618172557680668),(1812,47833453600787),(1814,53332622581777),(1821,16644210808),(1822,4464575992130372706340),(1823,2023572),(1829,3837377671030823256069),(1830,1053962173263659080),(1831,1139541012482949164),(1832,16510501051),(1834,21104030014093995831937954097104289798),(1835,101165539991580),(1836,507911),(1840,9933094970),(1842,69823149514799),(1843,16711852185),(1850,21103786568222931218296436754846187526),(1855,18445188629502782599727253331441336326),(1856,135254024609955),(1862,4464566979983315640356),(1863,12349284380),(1864,8412706208291262996684),(1868,139650326012030),(1869,468429892825489444),(1870,69825498669118),(1873,76473450488741795449733144),(1875,454916894383251476),(1878,12752216234),(1885,544975690307764249),(1886,1134996176539451420),(1887,9150427315611925577756),(1889,138550814146618),(1890,828748103544905813),(1894,125356674793572),(1895,454910297112158237),(1897,6980149315),(1899,57181382926344),(1901,21103644583929879178573505290618142726),(1908,594282856124491893223239942189),(1909,47832917041177),(1912,14499438113597450928132),(1913,544997680540336136),(1914,14295523485),(1916,563001636575420442),(1917,69823149367323),(1918,1507386),(1920,12483289155),(1921,57181517660167),(1926,120960776315028),(1929,51133398310982),(1930,56629748072473),(1931,1080981019430133872),(1933,8412706208291128246413),(1935,508965588745117766),(1939,1117009816449097848),(1941,136353737015324),(1946,69824827318297),(1947,8855400995527347101721),(1952,101165539213340),(1957,76473450488741795449765916),(1958,97858682560520),(1961,1143983576262557716),(1966,62129185333286),(1969,436896998315237401),(1973,1134975283402383405),(1975,9297717512835426394137),(1977,76473450488750592482312220),(1984,97864924233813),(1986,47833453608979),(1988,1139547061341560952),(1990,74958013042619520420913177),(1992,16711614590),(1997,468429893161164877),(1998,21103786568224442633843395268924653574),(1999,4464575990481239482406),(2002,4464566969535471919129),(2003,563007134804443181),(2006,14295720083),(2007,55531914469421),(2011,544997684097351716),(2023,8389484636),(2024,68725651120157),(2027,26297272847406175583674374),(2028,14967054535),(2030,6912622614),(2034,586854309194414905551309930596),(2035,563007134804705316),(2037,3837359667075392675857),(2038,11953940561512800755733),(2047,108308875485220),(2052,69827377340445),(2055,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2443103 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4405d84a51435 0xde42f484331dea 0xadc33c883f03a2 0xafc00340c58c56) (w 0x286a089c80f1022 0x44a08ccc9f0a06 0x31408c882103f6 0xce441883370116)) (q (w 0x24c02580690baa 0x18ac33c883f0222 0x2bcc0eb40698d42 0x203c3d58ebb183a) (w 0x18f40458119102a 0x2bcc71681d68127 0x203c3d58ebb183a 0x1b4c2818c9f102a))) (q (q (w 0x20fc31e80931062 0x312049c62b0cf2 0x175419c8831066e 0x44403380690126) (w 0x206a033c94500a2 0x10240fe406993ea 0x63c4e040938096 0x30ec40a40c58b4a)) (q (w 0x45c41541199042 0x209440c8a97066a 0x24b43588d451b5e 0x4641648ddb104e) (w 0x376c03a88268233 0x206208cc119101e 0x8e456f418f8a3e 0x203c15a8773151e)))) (q (q (q (w 0xbc43f5802703e2 0x376c41388110f56 0x1d44074195891e 0x209c0ca83350333) (w 0xcd41a541959bb6 0x7640f38ddd101e 0x17ca0f3c1191052 0x9640f8880f0bfa)) (q (w 0x79c3f588110f56 0x33220f3cddb104e 0x10448481fd855e 0x203c3058335082a) (w 0x1fac01d800303e2 0x20942d581e705e2 0x209c40887ab032a 0x65608c88291bb6))) (q (q (w 0x1eac484848103f9 0xc2d987eb1022 0x22820f3cddb104e 0xf142a08ef90372) (w 0x381436a88190a06 0x183430a81e70cf6 0x209409882410efa 0x19c19a89070ee6)) (q (w 0xc0f8880f0c16 0x1eac17887eb004e 0x46441484c31022 0x376c413882b032a) (w 0x65403a8f40832b 0xb720cacddb104e 0x1e820f3ce571d8a 0x1d143b341fd859a))))) (q (q (q (q (w 0x133425d8259862e 0x18643468abb0d4a 0x1fac00181f10e2e 0x20a40ca81e705e2) (w 0x209c40887ab0232 0x12947a541199bb6 0x286c35886af1b5e 0x85444a8820832b)) (q (w 0x10f4321837b0dee 0xafc2e282e715e6 0x22c366831f0c16 0x126450184a5157e) (w 0x209c40887ab09fa 0x1f9433c84311bb6 0x20520f3c4b30232 0x143c41082158d8a))) (q (q (w 0x79c26e88c91a8a 0x209434f8ddb104e 0x65435786b11b5e 0x19f420141e78232) (w 0x376c41381bf103a 0x203c0f3882b0232 0x97e34d889283cf 0x17aa130c3ff1bc1)) (q (w 0x129c40c4277866a 0xaae3588d451b5e 0x46433c827703cd 0x39441eb89ec855f) (w 0xabc5de8a510b5a 0x208408c81e70cf2 0x19f41558e50855f 0xabc41581bf103a)))) (q (q (q (w 0x209c0f381191042 0x5a43f541e79bb6 0xaae493881482d3 0x79e0f386b10966) (w 0x20ac157c1bf1039 0x376c41386790cfa 0x20a4261892685bf 0x24ea1bcc81503ce)) (q (w 0xcd42ea437b9936 0x1a34349882b101e 0xf160f388290232 0xbc40d9806d0fd5) (w 0x1eac1e2848f069a 0x209c2df81e71052 0xad21e2c8151bb6 0x376c41383c5042a))) (q (q (w 0x3e9c18881b6878b 0x16fc15a8341014e 0x209a053cddb104e 0x299a0dbcddb042a) (w 0xf2e20882158816 0x2ec54783051056 0x10c40db842b05e2 0x376c41380a7063e)) (q (w 0x1b2053c1e71052 0x20c440a882b0d1a 0x6cc0ec81db0fd6 0xaac25983c5014e) (w 0x79c41487ab06f2 0x376c41385bf104a 0x1b461e882080db 0x29e293851880db)))))) (q (q (q (q (q (w 0x6de2db8b431a09 0x24ba038c4c300e1 0xa945808b9b07f6 0x2d1c34780d90b8a) (w 0x130c4cf82471a0e 0x1b40b488110f56 0x79c4148ddb104e 0x24e445c856a8557)) (q (w 0x281c1618c6b01f6 0x1a3461a87611736 0x183c30b83798976 0x46440887ab0c86) (w 0x5a40368abb0556 0x209c0df81e71052 0xaae03682a51bb6 0x1b46ed85c5104d))) (q (q (w 0x9da155c2ab078b 0x203c155882b0cf2 0x79c41481191bba 0x1b440538a8e8557) (w 0x20a2053c33515be 0x29c1ebc1e70fc2 0x46433c87730472 0x79c18043e38556)) (q (w 0x2ec3f28ade8603 0x209c08c84310222 0xf8c40783011bb6 0x7641cc411982d2) (w 0x1a8c259811882d3 0x20a41f1880f0d26 0x101a08cc82b03ce 0x2e341b486410136)))) (q (q (q (w 0x1dbc37289db0c1e 0x1a8c18b84bb0e82 0x1a3461a89a7133e 0xe7c0128ba28137) (w 0xaa404c8b55184a 0x282c20488791166 0x1fac0d888150096 0x29444ef83d7019a)) (q (w 0x1eac17c83c50136 0x1b408c88291022 0x2aea04dc2ab03ce 0xafc19289390976) (w 0x1a3461a8811037e 0xc044148ddb104e 0x1b408c809b101e 0x1a6034806d83ce))) (q (q (w 0x364a04dc18f1435 0x26c4157411986c6 0x1d8c1e48dbe831f 0x16c435581e79e26) (w 0x204440e88151c42 0x376c4138ca700da 0x1b440d882b0bee 0xabe4a288248557)) (q (w 0x3dca180c4270db1 0x1e821ccc6ad0bc2 0xf16036881b01d6 0x1c147cf822b10b9) (w 0x38843cf422b8c7a 0x170c61c8641072e 0x1e74115882507fe 0x19742638751075e))))) (q (q (q (q (w 0x1a943558a3d1056 0x116c40a838b134e 0x32e42b6806d1022 0x8ae6ed8827194e) (w 0x135436a81b914fd 0x30e432082a70c16 0x1a7c1ff850d0b86 0x209c6ee880f066a)) (q (w 0x187c41242a79bb6 0x205407287eb054e 0x20ac259867b1d02 0x37744d386ab101e) (w 0x8ac40e8425194e 0x26c2072c06d1036 0x17244fe84811596 0x209c40880cd102a))) (q (q (w 0xb246f887eb1bb6 0xb2416d806d1036 0x394115c311101e 0x1614159826a81cb) (w 0x1142153c23d059e 0x2bec1b1845b092a 0x2c5415480751446 0xbc43f5804b183a)) (q (w 0x143421389f51872 0x206425983ff0b86 0x116425686a3104a 0x203c349857d0a16) (w 0x376c413806d1036 0x19c21cbc81501ca 0x206421382df116a 0x1b440d825308b2)))) (q (q (q (w 0x20721d7c0e5072e 0x20ac19a8e051492 0x190430583af1946 0x1164412881907fe) (w 0x94c40887ab0a16 0x20542e480e5072e 0x29421d7cddb104e 0xebc15383c5878a)) (q (w 0x29a072c39701ca 0x203a053c2770fca 0x39416f80a71252 0x260c2248b2284ef) (w 0x1a1416f85830f42 0x1e821cbc06d1036 0x12b440c84271646 0xc44342839708b2))) (q (q (w 0x1b440d880f04ee 0x29e07282df014e 0x209c0c782cb03f9 0x20ac036881b1bb6) (w 0x269c15540a7814e 0x63e11580a701ca 0x20aa0fec49f091d 0x8ae18f833514ce)) (q (w 0x3c7c0f38c9b13fd 0x2ac440e88151c42 0x3940368811066a 0x376c41380a70b56) (w 0x155423d82fa83cf 0x206c0f3882b0c26 0x29c2d580e500da 0x209c0cc8ddb104e))))))) (q (q (q (q (q (q (w 0x63c15780a71bb6 0x29c6a28828814f 0x3941dd86b081cb 0x29c414806d1036) (w 0x17545418936814f 0x3960538821127a 0x27cc1fc84330135 0x26e072831f0642)) (q (w 0x182c25f804105d5 0x2ac42ea82fb0412 0x1b415f80e50136 0x1dca020cddb104e) (w 0xd3449e8adf0472 0x29c41083350baa 0x26c020880e8137 0x149c31586d28083))) (q (q (w 0xae4302893d1062 0x29c4108041056a 0xcd459c880e8083 0x182c4b2409b863e) (w 0x19ec2ea86cf0abe 0x20846ed88270b7e 0x377441440e5814e 0x20c415b8ab90732)) (q (w 0x18ac6fd83390c0a 0xcd440782bf13e6 0x3a420c7c0e5063e 0x1b440d869f09fe) (w 0x6544144199814e 0x20643f48fd90332 0x8046fd8a1b031e 0xafc4f982e70c56)))) (q (q (q (w 0x39418f8335101e 0x1ac2072c0410cf6 0x206c4148d771b6a 0x19c3f5418f80da) (w 0x63c6ee86b703aa 0x6566ed88270082 0xcd436981a9120d 0x1040728195101e)) (q (w 0x18ac3058ada8083 0x10605388210082 0x10441586990d49 0x20541b689ce81cb) (w 0x3ec28381350dbe 0x16fc57982030e52 0xec44e18c270e2e 0x27d417887eb02a2))) (q (q (w 0x18f4036881b0622 0x1eac40880a71042 0x20ac6ed8827174e 0x2072072c0e50082) (w 0x206c07281bf0eee 0x209c020882b00da 0x108a072c18f1bb6 0x2074195832d09aa)) (q (w 0x18f440881bf0c52 0x24f42e984b30d3e 0x199434686a31d36 0x37c43f581411276) (w 0xd8c072880f0592 0x20ac2df81f90af2 0x1b440d818f0082 0x376c41380a71042))))) (q (q (q (q (w 0x3941e2880e832b 0x654072880f0b12 0x37340f9892e8333 0x78c30d84c71856) (w 0x232c35182790502 0x75639e868d1d3a 0x269a0f3c47b1301 0x1eac3f581d5062e)) (q (w 0x16fc0ca80e51022 0x1a3435f80a71042 0x209c020882b031e 0x140c0f382f11bb6) (w 0xc141a1822b0116 0x20740348199063e 0x203c036881b037e 0x63c6ed882701ca))) (q (q (w 0x1492020c0411056 0x234440d406995be 0x14e43b540e580da 0x131c45b8ac50552) (w 0x63e0d8824708ba 0x324c1c08c411029 0x108c29b847b06c6 0x1eac55d84b3031e)) (q (w 0xbc43f585b71022 0x1044128add05be 0x207421280a71042 0x376c41389f5037e) (w 0x2bea0c7c06d1036 0x205458a83ff0fae 0x63c41480e508ba 0x1fac56e81bf0362)))) (q (q (q (w 0x20942db89f505e2 0x209c05388210082 0x396036881b1bb6 0x20843d587a90d2d) (w 0x20946ed8827014e 0x63e036881b0082 0xc5c17c849d0225 0x2ba4370873f08ee)) (q (w 0x2f6c4088dcd15c6 0x27d417887eb0b6e 0x20a403687a91036 0x209c0208825031e) (w 0x1eac05388211bb6 0x336421080b48227 0x135437d8b9104be 0xafc60e8a050d46))) (q (q (w 0x81412385b70d26 0xbc43f5811310a2 0x20a4036881b13ea 0x209c0208825031e) (w 0x1eac05388211bb6 0x2bc3d040b59022 0x1dcc39f823d0dc2 0x204405a880f062e)) (q (w 0x16dc5ed80e51056 0x104412806d0f52 0x29c4108ddb104e 0x310c51440b58f56) (w 0xfc5c887c51d36 0x6562db81fb1856 0x6664f5879f05ed 0x6540cc88030169)))))) (q (q (q (q (q (w 0x1fac0898209040a 0x20443d589f505e2 0x91c2db806d1036 0x63c4148041104a) (w 0x376c41380a71042 0x2b7c28c834c816b 0xcd413382390a4e 0x22f2089c2c90ee6)) (q (w 0x1194066854d082e 0x1464048809b069a 0x148c293881d0902 0x307440d85b70a06) (w 0x203c57981690fd6 0x20a403687a90226 0x29c4108825031e 0x39441580b50f56))) (q (q (w 0x6566ed88270082 0x18d43218adf1801 0x12020ccc6d30c16 0x66404d83430646) (w 0x9c35184b3032a 0x27d4089880f0d26 0x20a405a87a902d2 0x16dc072882b031e)) (q (w 0x29c4108041104a 0x376c413806d1036 0x3bac43140278f56 0x5aa020c80911d2) (w 0xbcc7c8406d89a2 0x29e45880268137 0x1a5205ac09b1225 0x74c01340e589da)))) (q (q (q (w 0x219405d81890227 0x1b20b4c0b511ba 0x9c268806d883a 0x202c41681690012) (w 0x2d42df88910fce 0xbc474c416b91ba 0x656028880b031f 0x3342e58aef1b25)) (q (w 0x34c44fe81e1004e 0xd9c1b6880b0f16 0xaa438f818f06c6 0x29d412386411872) (w 0x2f6c454889107fe 0x24042df8195121e 0x34320ccc0b5122a 0x12cc27586ab14a2))) (q (q (w 0xa8407e41bf9b26 0x3fc07d81bb13c2 0x3cc4fe8a0b004e 0xd8c1b681bf019a) (w 0x16fc4878bdb1122 0x65405a88a90096 0x59401340fd9202 0x6ee06680f31416)) (q (w 0x29441ed86ed1a19 0x173c25981bb037e 0x240440580fd1476 0x24540ca890f1152) (w 0x3f60c78199016a 0x9c25988b102d5 0x22443f384cf124e 0x22a405a88dd1202))))) (q (q (q (q (w 0x240407e88dd0d8a 0x3f605a89151152 0x144487893f0cd2 0x202a0b5c8a91202) (w 0x5ae46e816b0786 0x5ac45486c50169 0x289426e41959202 0x36bc55b8d49004e)) (q (w 0x63c40585f90d62 0x22a407e816b032a 0x6f450f88a881fb 0x2adc6a4802709ba) (w 0x1ac44c28d450966 0x202c028890f01fa 0x343c46e416b831e 0x202c48f8be4832b))) (q (q (w 0x3cc0ca4199831e 0x2f940668199004e 0x1bd20cac16b122a 0x22443f3803b03e2) (w 0x2d40b58915032a 0x1c7419781c48077 0x66637486e30eb6 0x12cc0b4822f0011)) (q (w 0x102407f8199160e 0x22a402589fd1416 0x379446e81df0076 0x65444887e701e6) (w 0x17140b58915004e 0x2d44058051121e 0x245452883e68013 0x23740ca81d302d6)))) (q (q (q (w 0x4047a9403b816a 0xec275853711d6 0x202c01381950012 0x240668c568013) (w 0xbc46a34009804e 0x36e2004c0270012 0x281c3ca8dcd0412 0x32dc3fb86430ef6)) (q (w 0xc541528157194e 0xff44f889fc8077 0x1e64153858d1152 0x6546b48253154a) (w 0x1714342803b02b6 0x63c4058051121e 0x3f40b589150012 0xee3f38891016a))) (q (q (w 0x2401d87b110c9 0x237201dc16b122a 0x63c405803b07da 0x26004816b122a) (w 0x2a6201dc4eb004d 0x1463cb86e70c4a 0x2d60e08ced0241 0x317a077c0ef004d)) (q (w 0xa2435840fd854a 0x22072c5f901ca 0x13140134169817e 0x5ae06680ed144e) (w 0xd720c7c60515d9 0xc4430841959646 0x6fe4ae80268333 0x22da079c0f3004d)))))))) (q (q (q (q (q (q (q (w 0x13b46c241c58362 0x376c24941d389ba 0x7863628cd683ab 0x2d2426e84e9119e) (w 0x376c31e84dd1a22 0x1abc1f885f11aee 0x13a446741e78d62 0x94e0fc8e3c8457)) (q (w 0x67c05e85370219 0x43626e86b0817b 0x67e42d8f3511c1 0x160211dc23b0bb9) (w 0x17b4453425f889e 0x1fd2133c8a303ce 0x2ac444d83a50b16 0x79c45384d1066a))) (q (q (w 0x9dc0c4884e84ef 0x99c00481e7114e 0x138c01342679146 0xa260f388a684ef) (w 0x9a155c5c916fa 0x35b448642af89ca 0x376c05642b78a12 0xb7e1888860815b)) (q (w 0x1fe217bc1eb0bb9 0x372c35842fb8efe 0x130c01389111aee 0xbc40994321898a) (w 0x6160c280268267 0x242a191c77f05a9 0x2fc6ff432f8a9e 0x194a05fc0091216)))) (q (q (q (w 0x35ec2ac43978eea 0x10440ed80830733 0x12d400c40838d1a 0x4dc7ce889e8033) (w 0xafc192832905fe 0x6c43248ee910b6 0x2b1c0ad87d310fa 0x1ac426e88fb054a)) (q (w 0x79c07286af1b5e 0xd440878822826f 0xbc44c781d91062 0x289c40080cd0faa) (w 0x30c0a988e1074a 0x175c09b80090187 0x1abc6d784b3090a 0x234c0f380e50d62))) (q (q (w 0x1424357413791a2 0x242eb80c282a7 0x37d409b86990d5e 0x13b426e802711a6) (w 0x1ac425984f109d2 0x4de29180088187 0x3d32194c3c70af1 0x6444c9421b8436)) (q (w 0x1fbc02c8122875f 0x13cc34a4059804e 0xeee6ed88888247 0x160a1e2cddb100d) (w 0x147c00443c98892 0xf8e6ed87de87af 0x2cb21f3cddb1149 0x31c06443f184fa))))) (q (q (q (q (w 0x122423840c7821e 0xb8608082e08193 0x25ba1fbc6a10159 0x376c68844019bb6) (w 0xe3e285838e8817 0xc0220acddb1bf9 0x15b415b43018592 0x10866ed8dfe856f)) (q (w 0x3e22211cddb1d7d 0xb459f44399bb6 0x10fe1678606887b 0x1afa224c32d1df5) (w 0xad404744558d1a 0x11663368ad6811f 0xe2238c41b0ef1 0x16ec58040398b76))) (q (q (w 0x12061aa8a7088ef 0xc82245c5c31445 0x6340c543219bb6 0x63672c8ef08317) (w 0x399213fcddb04fd 0x1e3c02c432b8656 0x125672c897880b3 0x9d224ec5b51595)) (q (w 0x2e1404842758b92 0x49618781248123 0x2224fcbc10b21 0x19e400444ad8cf6) (w 0x12f63658008896b 0x2225fc6c70011 0x18bc00444d58c56 0x1396364800889c7)))) (q (q (q (w 0x2219ac3350011 0x14b400444eb8c6a 0x1436294800889e7 0x2219bc3370011) (w 0xcf400443398672 0xcee19d8008867b 0x2228dc52b0011 0x149c004451d8c62)) (q (w 0x148636980088a3f 0x22291c6cf0011 0x1b3400445278da2 0x2636a80088a53) (w 0x18e2295c6b70a69 0x1adc31d452d8d6e 0x14be35b852e8a6b 0xcfa299c6b70a65))) (q (q (w 0x51c013433f8d6e 0x5260a48026828f 0x9a0b8c171004d 0x51401341438286) (w 0x5de0bb8026828b 0x9a0b9c173004d 0x13e4013414b8296 0x13d627a802689f3)) (q (w 0x9a030c061004d 0x39c01340ed81da 0x386070802681cf 0x9a27bc4f7004d) (w 0x74401341cf839e 0x5e60bc802683a3 0x9a0b7c16f004d 0x71c013405f80be)))))) (q (q (q (q (q (w 0x137e26f8026838f 0x9a277c4ef004d 0x5fc01344f189e2 0x60e0c1802682ff) (w 0x9a0c0c181004d 0x56c0aa402782fa 0x18e0ad806282ab 0x13fa07ac15b01e9)) (q (w 0x56c27e417d82b6 0x56e0ad81dc89fb 0x149a0eec6730d05 0x176a1d5c5290756) (w 0x4dc1c544ff8362 0x14e628e85290b42 0x14822a1c1470b99 0x6b4299454f8c16))) (q (q (w 0x178c1c9447588ea 0x10941ec8e908727 0x12cc0ae803a8a67 0x15760668a608aab) (w 0x8f421f814b0619 0x15ae2ec82708ac7 0x1b822bdc05f0309 0x2f8c3b68bb11832)) (q (w 0x27dc5ed8329080e 0x28641528f5d08ee 0x7e42df81411b4e 0x160e02f8180880f) (w 0x109423d8137106d 0xc0c25086c08b17 0x273c3af44a18d32 0x28c209458d8502)))) (q (q (q (w 0x37d40f08b0e8b23 0x376c32780531b5e 0x17841cb41e1980e 0x79c0f083b70c4e) (w 0x15cc767890483c3 0xabc21b841d0882 0x193c35881f90966 0x1ef444f849907ee)) (q (w 0xe5e44c81e1180e 0x193c35884b305e9 0x22641cb83f7076f 0x216a1cbcc07113e) (w 0x1dc09984378d12 0x10743e9880106d6 0x283c2218bc11486 0x79c02984c5144a))) (q (q (w 0x110e15786b086d7 0x167e74681f90c9d 0x200409982e3086d 0x14c608859f0fa6) (w 0x15409242e383ce 0x7e4430830f064a 0x23f4403864f0266 0x34c17188890fbe)) (q (w 0x13141b580db01ae 0x79c6ed80530886 0x1561cb81e1180e 0x132402d83670799) (w 0x3a741168b6f0ebe 0xec40a8887f064e 0xaf4634830f064a 0x13dc00f87a51362))))) (q (q (q (q (w 0x1af202dc3530e96 0x21a406680f3141a 0x335c007801100b6 0x1abc2f885090bc2) (w 0x193c0f384390c7a 0x15602a8c4f00aa 0x16e29f85150b35 0x34e2f8840f0cad)) (q (w 0x178406dc35f0b31 0x34c35886af094a 0xce419b86050112 0x12d426a85230a52) (w 0x111c16d40d380aa 0x2442092c2cb03da 0x13cc1c541e185be 0x181419c85210b32))) (q (q (w 0x13ea116c4d5096a 0x12942a48211024a 0x19642918529066e 0x12d426a822d1572) (w 0x26c4297412581a6 0x8b6165854909f6 0x5f60be81bf09f5 0x23fc15ec75d10b5)) (q (w 0x229c3ae884e85bf 0xf1216fc2df148e 0xb8e47e88a50b82 0x9c20b80cd05bd) (w 0x26540d581a7106e 0x26c40298501069a 0x15441c5808900ca 0x8b40be85530822)))) (q (q (q (w 0x442cc85df0866 0x494069820f0596 0x154a032c6590caa 0xa5432c834d0826) (w 0x196032821100f6 0x7b4108807b0825 0x69e0f6821082fb 0x194253817d0cb1)) (q (w 0x6ac239873082fb 0xd341828295067e 0x5f42a984110aa2 0x49403284a5094e) (w 0x2d9440440658cb2 0xbc416d80cd134e 0x5f612f8af8824b 0xf4a092c66d0249))) (q (q (w 0x165c0f585850572 0x1e46ef422d8cda 0x304a12fc585061a 0x124c03e42959576) (w 0x26fc1a182df8822 0x129425484db152e 0xb240f38ddb052a 0xf7425981fd0266)) (q (w 0x75617881d4861b 0x1ec03c833f14f5 0x218c79a88e8864f 0x12cc0f38abb1012) (w 0x1f21cbc2f106d7 0xccc208852b03aa 0x9146be899515be 0xe5c164830d0782))))))) (q (q (q (q (q (q (w 0x7f4747836a83ab 0x2be42f341fd83aa 0x79c0d0842b048b 0x1e4c08741a1891e) (w 0xdae2df837a861b 0x12940d681290a01 0x14020d6c1d900fa 0x19440d684890342)) (q (w 0x79c74783510c0a 0x14820d0c1d907ba 0x12d406d41ad89c6 0x2b7c21540db82d2) (w 0xce419b8088872f 0x103e089835087a7 0xf4c2568adf05bd 0x376c2908529066e))) (q (q (w 0x16043a1837c85bf 0xa64247437d8936 0x10de55d84d4882f 0x105c1cb44438006) (w 0x175c0f3837d072f 0x2aa424d437d87ba 0x175c0f383dd072e 0x105e280840e872f)) (q (w 0x2c7407a8d750779 0xe5c326841709be 0x3d60f383dd06fa 0x142a1bec4b3086d) (w 0x365458388ff0102 0x14c06b88a70556 0x223460984db09be 0x79c6ed88091222)))) (q (q (q (w 0xbc42eb83dd0966 0xc1be439781ea 0x105e1cb860b06fb 0xcd407b895910c1) (w 0x124c256852708f2 0x2b7c03e8209071a 0x218221bcddb09c6 0xa4c18584478e2e)) (q (w 0x175c21b85350532 0x129c25484a50c96 0xa4e07a82f1082e 0x10bc02d821105f5) (w 0x249c47e405b9646 0x19f4452805b0a16 0xa4c26a862d03aa 0x12cc6ed84a7082e))) (q (q (w 0x16e02980f50bae 0x376c02d837d161d 0xe5c2eb860b07ba 0x136c2218b0e80b7) (w 0x182c2eb839700b6 0x16e1ee84b31bb6 0x12cc0f3829501b5 0x3d61ee84db00b6)) (q (w 0xa1c03242939206 0x10940f683be852b 0x16c149859b0716 0x49416a429381ea) (w 0xec0f3825f1336 0x3d42ec84330cda 0xa4c07ac4b50cfa 0x10a407a8670824b))))) (q (q (q (q (w 0x140207ac125059a 0x154c207842b048a 0x3d41ee81e70ca2 0x91607a8af8824b) (w 0x97e47f86c5114d 0xf4c55d82939222 0xad415c8245091e 0x79c6ed81250cb2)) (q (w 0x3d4029805b0966 0xad46bd8292824b 0x376c0f380f500a6 0x91425a8522848b) (w 0x916092805b0682 0x7f433e80650b35 0x79c2f3850105be 0x49417880f507ba))) (q (q (w 0x16c12286590a92 0x7f66ed82e280cb 0x1ffc60983811501 0x2aec4048911114e) (w 0xd341e981d50cfa 0x10442a880650866 0x91432c83f50aa6 0xf7425981e71bb6)) (q (w 0x49417880f500b6 0x129c0f6829480cb 0x19f42cc859b06be 0x1942ef80db03aa) (w 0x3d402d83dd024a 0x79c55d8c0280cb 0x2312092c0650966 0x229a0eac0651bb6)))) (q (q (q (w 0x20243f1888d0126 0x142c0ea84b31576 0x24e03281e7024a 0x168a092d0090a15) (w 0x2aec15b88ff127a 0x24c02984db0c7a 0x24e0f384b300ca 0x24e04982f10341)) (q (w 0x2b7a0d0c71710c5 0x149a0d6c54b035a 0x136c57c41d5895a 0xf040f383dd0936) (w 0x91423082de848b 0x14a426d84a5097e 0x916252805b0a42 0x157c7d742958126))) (q (q (w 0x23f42108065114a 0xa566ed8295082a 0xa6609b84ad0f69 0x3d215cc3350a41) (w 0x335c14c87a51bb2 0x37d41af8011001e 0x3d626d83dd0866 0xb7e2598fd10075)) (q (w 0x12b429440f581ea 0xe4453242e3826e 0x140c110893b0af2 0x12d429c85290402) (w 0x7e417188e9127a 0x304c2d188ff0bae 0x136c35080f5114e 0x3d614a81e707ba)))))) (q (q (q (q (q (w 0x23fc46d85bd1089 0x20d402942fb914e 0xda4029437d8966 0x213a1bec0f506fa) (w 0x5a42af88f514a2 0x33420c82fb19ae 0x226c44c84b3144e 0xdf41ee805b05c6)) (q (w 0x5a614a81e701ea 0x4e21c8ce3f0a51 0x1c5435481910622 0x24bc37186911df2) (w 0xe4428184650162 0x10643de886703ea 0x8c06682e31136 0x275403240b186de))) (q (q (w 0x2a1451382fb0162 0xb8c44d84b31132 0x172c14a837d00b6 0x5a41e085010866) (w 0x1a840f380f507ba 0x19fc35140b1852a 0x12ac173820b0dc2 0x119c7148521063e)) (q (w 0x19463e83830a06 0x1064542802306ca 0x12cc17188e1144e 0xbec14a887d0fa6) (w 0x227c0f384b3052a 0x16c05880f511a6 0x19626d80528047 0x142c03282df10e5)))) (q (q (q (w 0x1961ee80230bbe 0x19415b84db11b5 0x19601181e70c7a 0xc4428182b90e1d) (w 0x142c20c8957010a 0x79c609806500b6 0x177c1ee824519ae 0x6ac08540658046)) (q (w 0x11bc23c84830a42 0x3c1af8137095a 0x361403280da810b 0x440078361010a) (w 0x8c2ef805b048a 0x147c302402387ba 0x24c011405b8a42 0x8e6bd802280cb))) (q (q (w 0xe2a042c0650ca9 0x12243e787e90f26 0x87c1008ebb1012 0x24442df88a70ada) (w 0x2c60fc81e71bb6 0x1ffc2128d4f1011 0x229c2b683810716 0xdb40c588c681b7)) (q (w 0x13641cf80df023e 0x23a440481010096 0x15b4446867d0f9e 0x3d60fc85bf114e) (w 0x2024613813310c5 0x3d43f4820109b2 0x195c1fa855101b6 0x7e4058829d0546))))) (q (q (q (q (w 0x229c6ed89110076 0x139c26d8c130c4e 0x47a058c1e700ca 0xbdc29c40db82c2) (w 0x304c31380b1096a 0x1940f384e709b6 0x3d625982fa8163 0x2c46ed89110ada)) (q (w 0x3c5445340b183ce 0x202405881f90217 0x42441b413983ce 0x195421285490c0a) (w 0x376430588e90ca6 0x229c48880650006 0x236c2448ddb03ce 0x244405888a704a6))) (q (q (w 0x2c609c81e71bb6 0x2942084c0f31495 0xf6c0c2413981e6 0x3cc084c10908ae) (w 0x218a0c8c03b02d3 0xf1c24041ab94a2 0x44c78d818483eb 0x26fa105c03b08f6)) (q (w 0x16243f982d1028e 0xc1a122c05f060a 0x25f406542538472 0xa5626a85228197) (w 0x148c1a784eb0575 0x12c24542b7852a 0x23f42dc88a48573 0x9a215dcac71b8e)))) (q (q (q (w 0x4dc29342d18ad6 0x31a429d87f285bf 0xbde16582cd0966 0x11407d8ed70dc5) (w 0x229a17dc6fb1b1a 0x1d41a7c389149a 0x294437488630eb6 0x16fc44687e303e6)) (q (w 0x12543ab834e86cb 0x40444682e50412 0xd3c1b28220869f 0x3634022810101f6) (w 0x392c463434f8b7e 0x3fc080822104ea 0x3ca1b2c04b01f6 0x31a416d821b037a))) (q (q (w 0x21443c5822315e6 0x12c1b281fb03e6 0x15021bec88d114e 0x1c340834389837a) (w 0xe463ab875b1592 0x164c332856717f5 0x18cc00b8391070a 0x1a8a00bc5b30412)) (q (w 0xc221c8c5111f36 0xabc6fa43978286 0x1abc3588daf0a1e 0x260c5ca879a877f) (w 0x94e19d8252878f 0x227a19dc33d072d 0x34d444f433d9416 0x14a42a38686872f))))))))) (q (q (q (q (q (q (q (q (w 0x11ac1f543dd8ce6 0x19cc29486870ce2 0x36bc34e84fc882b 0x3b3220bc6b10d5e) (w 0x106646981a5834a 0xd4425980ab0429 0xaf418281db1576 0x377442d40ab863e)) (q (w 0x2ac15ec335042b 0xc544d385228157 0x123c2b481130e36 0x245c05583490696) (w 0xd2c1568ade8157 0xc4c4d344338692 0x234c3bb88e0886f 0xafc0898ca1145a))) (q (q (w 0x2b7c19b833110b6 0x30d424f4331863e 0xb740d280cd11a6 0xafc5168151012e) (w 0x216c1e981870d26 0x17cc47d82b30a32 0xc7c198842b06a2 0x234a055c0ab0866)) (q (w 0xb740d280cd1a1e 0x2c6442d40ab8156 0x69646688d2830f 0x85a198c777033d) (w 0x1f4c44f804b1b16 0x110e470810110fa 0x22842388fed006d 0x2c5444f44678efa)))) (q (q (q (w 0x11ce0798da888d7 0x4044e580990c01 0x2c041288379107a 0x6c408b82a5171a) (w 0x23ec43e87d3158e 0x22204cc68d0d46 0xdda1bcc9bf0286 0xfc425043779ec6)) (q (w 0x25c24f80d907e3 0x30740a8820301f6 0x3cd44e183250762 0x30d415f875d184e) (w 0x31ea23cc5ed0d1a 0x120657482a90406 0xc5c0f284350d4d 0x214439e8ac90442))) (q (q (w 0x45424086f70f16 0x17b40d8868d01b2 0x145a18bc0ff01f6 0x1a343758e550f1a) (w 0x299c04b849e886b 0xdc21a8ae905ca 0x30d40d880ff062e 0x46a07fc4790d1a)) (q (w 0x24ba048c0911762 0xbb404b85130406 0xcb45d884490336 0x114479868a8337) (w 0x11424081e8808b 0x24406880d90336 0x40407f40918362 0x17b43468c350122))))) (q (q (q (q (w 0x94440b80988123 0xa945cd84bb171a 0x1f4c61a80911576 0x376c47e88fb10fa) (w 0xc5409c40998d1a 0x1a346ee86a510b6 0x2122068c09911a6 0x362c4fe80df01aa)) (q (w 0xe2c080804b11de 0x1f4c29b88e1113e 0x23f447d811710fa 0x180c42d40d99bb6) (w 0x139c4d28df505ee 0x37e34f84b309b6 0x53c13483e10bfd 0x216a07fc3ad047a))) (q (q (w 0x3ac3cd80ff086e 0x220a07fc0df01b2 0x2d5c46980f9006e 0x307452a80cd01e6) (w 0xde34988ad15e6 0x141413a414f9306 0x23d423381e5162a 0x2e3c20d8751197e)) (q (w 0x228402886f708e2 0x1d426180f90efa 0xd740a48df480a3 0x6140bf8d9300c2) (w 0x3e62e586a30966 0x6120a4c4b50ce1 0x5fa030c4f500c2 0xb3417b8009145e)))) (q (q (q (w 0x12646fa81490a3a 0x191a004c4b50d3e 0x2cbc0e08d8d0172 0x1840048a291142) (w 0x1444698a4b01f2 0x2bcc4568037029e 0xafc03a8a55183a 0x21f43e982f90d26)) (q (w 0x1e6a004cddb11fa 0x12b40d440b99f5a 0x71207cc5210a46 0x182c12380f908ba) (w 0x824170414f8c86 0x148c28188e1096a 0x182c068852105c6 0x66e47d82a50c86))) (q (q (w 0xb240cd814f0611 0x1f4c1528ddd10b6 0x166a0a7c8fb10fa 0x173411c81eb0a5a) (w 0x66e33e82c90616 0x1d845ab843d16b1 0xc9410180971cea 0x66c42d8c271386)) (q (w 0x6c412388ad11c2 0x1a3400f845d022e 0x53c47d887d0fa6 0x148a0cdcddb11fa) (w 0x7440e3808909d6 0x1d400481a9896a 0x53c6ed88fd11f6 0xd320c3c1870336)))))) (q (q (q (q (q (w 0xcec28c808903a2 0x227a0cdc2c904a6 0x234c6c983630572 0x24456817300a2) (w 0x1a4c60e8af3006e 0x21f43e9819b10b6 0x53c6ed88fd11f6 0x8401e4009830e)) (q (w 0x25c73a8b2b16ae 0xc94630820301f6 0x6c422e8c271386 0x8634688ad048e) (w 0x14641a6816f14a1 0x24010885b0286 0x21f43e981870262 0x37d2004c14f11f6))) (q (q (w 0x1d426f84ef0a3a 0x147c42d80bb0a42 0x64446980910336 0x24089834d0a32) (w 0x44443e87d3029e 0x266ed88fd11f6 0xe9428f81d511c1 0x149a010c5ed09a2)) (q (w 0x182c0018037896a 0x14628f803d8a42 0x36407585890f35 0x14421b80df10b6) (w 0xd3428c802111a6 0x860048ddb11fa 0x94a028c69f01fd 0x4dc22140918592)))) (q (q (q (w 0x216c03a84eb0a42 0x376c47e80510122 0x624048885a80a3 0x2b7c02888d30bda) (w 0x240558021068a 0x149c4af84b48043 0x227a028c521060e 0xe5c01040d9888a)) (q (w 0x260a7800911f6 0x29ec1a682b106f1 0x6fc46940218226 0x37e34682c9133e) (w 0x37c010c2c90041 0x37e00489a7062a 0x3fe0a181130b0d 0x12d42a681f10349))) (q (q (w 0x90c29185210cd6 0x1f4c56f81ad09c6 0xc1c6ed88fd10fa 0xc26a414f8592) (w 0x53c2c3416f8c16 0x5bc29080f90a3e 0xb246ed88fd0612 0x228206fc00901be)) (q (w 0x36320a7c2a3048e 0x2e6c450892f01f6 0x281a0a7c14f04a2 0x53c14f82051b9a) (w 0x4dc290414f8ec2 0x37e06f821482e7 0x1094786854b106d 0x35c07b88d308f6))))) (q (q (q (q (w 0x12c505811f019a 0x61e08981b3113e 0x40408f804b113d 0xd340d9818711c2) (w 0x61e00480df056a 0x23f40c3880d00cd 0x69600480df1bb6 0x34c427a83cf1b25)) (q (w 0x2a61fa80a90826 0x2aec259837f1b25 0x234c054865b07f2 0x227c50580cd034a) (w 0x19c15a834d0366 0x376c47e800901be 0x6ec0844009830e 0x269c55d84b30996))) (q (q (w 0x37e19581d68153 0x88a084c2f705b5 0x227a0c3c8c701be 0x2ac00483430152) (w 0x6944cf88d2834b 0x2bec23541a58d1a 0x2bcc47d8a2d035b 0x22c15f8075183a)) (q (w 0xaf41e9885b00ce 0x376c47e81a5066a 0x2cc20d2c009063e 0x162c46981891166) (w 0x2bcc174800701ee 0x69443e87d3183a 0x28b447083d30116 0xc7c19a885b057e)))) (q (q (q (w 0x8c32b41898012 0x5bc20881bb8ab2 0xfd438987e8838b 0x80432b8df5113e) (w 0x8c26f84ef0cfa 0x2ec38b8c271942 0x444041830510b6 0x182c0d283430682)) (q (w 0x2ac004831f08aa 0x376c47e88d30312 0xc1401188128107 0x444041819f04fe) (w 0x182c0d283430682 0xc7c360850308aa 0x2ac0c4868d0012 0xc14198885a8107))) (q (q (w 0xd0404181bb0822 0x115430581a50686 0x2418f86c10a06 0x20e05581890d1a) (w 0xe042ce81eb04d1 0x28c44f804b073a 0x216c182839907ea 0x2dac4698191086e)) (q (w 0x20c47d80d10132 0x1154360860b0a06 0xd0c0d281890d1a 0x2ac004831f0682) (w 0x266ed88fd0d42 0x20e290851f031d 0xd2c1a883390c09 0xb6204cc2f1039e))))))) (q (q (q (q (q (q (w 0x2002055c0f10912 0x1e6a068c00910d6 0x200406880e3027e 0x131420c40098012) (w 0x38e0de833c81a3 0x1a7433785cb1fc9 0x33c35982db125e 0x2ca45cd80e3019a)) (q (w 0x20040de8ac7054a 0x12e446980d105e2 0x1f4c25984c50992 0x23fc6ed88fd10fa) (w 0x3b32068c8fb0012 0x20020c4c2f1131e 0x23ec068818901b2 0x7c427088d281a3))) (q (q (w 0x4cc35788010a12 0x1f4c03a885b0d62 0x18f46ed88fd10fa 0x2447f80d101a6) (w 0x366302892a81a3 0x200419c83d305e2 0x1f4c0b781f10a42 0x34c6ed88fd10fa)) (q (w 0x142427088d3094a 0x23fc358863d0d5e 0x2e8c10f418f8012 0x46c150820501f6) (w 0x77c4c180cd0bb6 0x454022419f9652 0x120408081ac822b 0x38c0678115023e)))) (q (q (q (w 0x2ca403a8c1d15e6 0x17140c48801037a 0x376c47e88fb01a2 0x216a071c7d310fa) (w 0x234c0cf80e30172 0x6f443e87d306ee 0x23ec2e281891002 0x2e66ed88fd01a2)) (q (w 0x23fc42d83350139 0x193c05c409d8012 0x2e600488ff01a2 0x1c5c400813310b5) (w 0x21f43e9818f03e2 0x2447f864f01a6 0x243df8ddb11fa 0xefc47f40d18172))) (q (q (w 0x1e2c4fe40e38012 0x2bcc04e4115915e 0x63e06888fb0362 0x63c08a822f01c5) (w 0x234c0ef88e316ae 0x3b40798d2d1002 0x21f43e983c7019a 0x34405c8ac711f6)) (q (w 0x1ac205ccddb11fa 0xc3c27840d189e2 0x23f404e86b10186 0x2447f80b91bb6) (w 0x8bc5cd8114813b 0x35c0d8900f1812 0x1f4c27484f111a6 0x6244008ac710fa))))) (q (q (q (q (w 0x79c47d809d054a 0x23f400488ff0172 0x2447f86b11bb6 0x23fc05c80e4813b) (w 0x149a004c09d0012 0xf4c1a6409d866a 0x30e19a85228173 0x54a071c2cf0ac5)) (q (w 0x147c28c40e5989e 0xd2c19c8518822b 0x8f4478415386a2 0x60407088f08313) (w 0xc2c11e8265004e 0x73c1a385190286 0x13ec0c483de81c3 0x614013814b028e))) (q (q (w 0xfdc6e7418180be 0x9620c4c1f9114a 0x3f3c1b786910d26 0x2220c7ccab0d46) (w 0x14e20cfc0910676 0x10c407a41a5896a 0x6b60c786aa81eb 0x22e20eac5ef1011)) (q (w 0x78c2e9800710a2 0x369c0a08b9b043e 0x190c3e289f71a02 0x229a0f1c5bf03f2) (w 0x25432241e59f4a 0x1bbc3ca804d00d6 0x1ae268815c809b 0x18a04acfff0191)))) (q (q (q (w 0x28b44734063881a 0x57633987c28193 0x201a0cfc2c9033d 0x22920f4cddb0802) (w 0x7ae47387df0876 0x2e20cdc3350335 0x242c05f82b5065e 0x239c0808fdd03d6)) (q (w 0x170205fc1130012 0x366a10ac07d07ea 0x9c2121c1110aa2 0x160c0738159050a) (w 0x146402f8243030a 0x66c089833907a6 0x229410a85270c7a 0x2fc09b84ad0226))) (q (q (w 0x14c0cd8861057e 0x376c004891103d2 0xcbc0118558842b 0xad41a683d30822) (w 0x2fc09b82151216 0x24440cd8861057e 0x7a40898ddb00a6 0x2fe08981908047)) (q (w 0x8e08981910045 0x2210aca19114d 0xcd401041898312 0x90e6ed81888043) (w 0x572011c02300a6 0x644011415d85e6 0x45402840238226 0x24456f8069069a)))))) (q (q (q (q (q (w 0x236208ac3350592 0x946349831312c2 0x7f2129cadf0699 0x94443042598c12) (w 0x8c04d8911022a 0x7e424888a484a3 0x2404d88d904a2 0x162c05e855684a3)) (q (w 0x57412840bd826e 0x40426b8a6082bb 0x2c3c28e82e284cb 0x11ec05e84e709b6) (w 0x12c13286a884ff 0x21843498313114a 0x44413f88e7022a 0x352c14c88e6850b))) (q (q (w 0x8c14288a5071a 0x7a40ae891104a2 0x7e42aa80948047 0x12d41e982b6812b) (w 0x4a403c830c850b 0x25203cc1d90912 0x9444038009015a 0x256011815d1222)) (q (w 0xa9448584d50b41 0x12c1108af50402 0x7e445283f70716 0x44413f84b50012) (w 0xf5c2148154815b 0x149c33883090a3e 0x24f4056427f8592 0x57401180950012)))) (q (q (q (w 0x147c2a7402384a2 0x25614e85190c86 0x1a9405d84b3031d 0x1fc43f786930b7e) (w 0x146420780ad85e2 0x45402981130672 0x574056843282bb 0x2fc08a80530226)) (q (w 0x1ff2056c0230012 0x14745c3415d826e 0x182c27384db0006 0x54a0c7c5210aae) (w 0x1fba0a9c1d905e2 0x2b408a81530f62 0x12d428e8522815b 0x2b40a981d484a3))) (q (q (w 0x54e6ee87ee815b 0x132158c335014e 0x225411285d31b82 0x7e42df87c50976) (w 0x20140b7805a809b 0xd3414e89e7009a 0x44c0fc87fb0d8a 0xac405381910fe2)) (q (w 0x2405680230226 0x1b143e28266809b 0x16e0fc805309a2 0x16c0c8c98f00f1) (w 0x54c004802307a6 0x54e02680ad066a 0x43a02dc05b0011 0x263c094851f026e))))) (q (q (q (q (w 0x4a624481d9031e 0x20e0b782f10105 0x16c21883950252 0x1aa02dc0230012) (w 0x12d414a406b8b7e 0x1ac1ca8805127a 0x8c026815300b6 0x8a026c009015a)) (q (w 0x16e056804d04be 0x75402d819111b5 0x236a02dc04d07a6 0x13405686810526) (w 0x1e4142406b8046 0x2b4403582f1131e 0x1340ea81d90012 0x20c486406b815a))) (q (q (w 0x1340ea805b00d6 0x44c1a6404d8046 0x1ae2df837080b7 0x14c05d84b30359) (w 0xf4c0ed8335017e 0x1e600485bf1da6 0x140c09b8c8310ad 0x136c1688b1a8107)) (q (w 0x1f42ab83d10146 0x584355407d83b6 0x12c4fe8265023e 0x11ec42b884f0202) (w 0x20c1f6805300fa 0xc7c08880790f62 0xce428c83d3066a 0x16a03cc023009a)))) (q (q (q (w 0x1f600485bf012a 0x8142ed80cd1e19 0xb840d9854b0a9a 0x4dc28c8857069a) (w 0x25608a85030a3e 0x2b6c14e84eb04a5 0x254290860b0c86 0x16fc7698bdb0f62)) (q (w 0x1e403e83ed00a6 0x1e60048023009a 0x75c6158ba9000d 0xafc3498c1d15e6) (w 0xc7c2df8e590106 0x30ac442800680fb 0xafc60e8af303ae 0x1f472c81c510be))) (q (q (w 0x146419a831f0b7e 0xf4c0ed808b0672 0x24456f407d8012 0x2f6c2ed4083869a) (w 0x14c26880d71822 0x21d437040918b7e 0x40407d86e703be 0x302408d900f1292)) (q (w 0x2ca40488f0d019a 0x6cc02d813717ce 0x2b7c139854d0a96 0xf428f8519069a) (w 0x8c03c800900fa 0x78c3d44079809a 0xa9419a884b0f66 0xe430585231bba)))))))) (q (q (q (q (q (q (w 0xe60fc89d5096a 0xe2c2d082011245 0xc7c2df893d1276 0x1f609b84bd09ca) (w 0x5423d8555074d 0x16fc6808a2d11ca 0x18140dd409183f2 0x24f4048841109aa)) (q (w 0xce41e981db00fa 0x119203ec039063e 0x2394048c1010492 0x2b3c44d40958b7e) (w 0xe2c2d0820109b2 0x5bc49e8d01096a 0x4dc04a81f90b7e 0xe600480390a06))) (q (q (w 0x1f401c893d006d 0x1e402680230012 0x218c5948a04806f 0xd340418d8b0366) (w 0x2474046831f00b6 0x4dc28c88e90202 0xe644685030a3e 0xdcc07b858b11b5)) (q (w 0x23a400382e903f6 0x218c04582bf145a 0x223418f833507a6 0xe401e80078b7e) (w 0x13401180370012 0xf62df80908073 0x24281813711d2 0xe40268023006e)))) (q (q (q (w 0x243415281e480f3 0x1e4003852102de 0x8c02680370072 0x4c40bf40078012) (w 0xd240e6871a8047 0x139c05e40378696 0xf6459e403988f6 0x1e625682de809b)) (q (w 0xafc2eb82e30191 0xbcc35786b100e6 0xc7c43082f10bde 0x21a03ec007066a) (w 0x3c256813706c2 0x17e42ca835f03a6 0x13c406b8a2705ea 0x1ac40298daf0966))) (q (q (w 0xbc42f7810d0d5e 0xce4468807d158e 0x1f600381e70012 0x360aa800d0a29) (w 0x74a041c5d70909 0x17e44398087874a 0x12cc27884dd09da 0xbc42f788d10d62)) (q (w 0x22e003807d00f2 0x1ac427680830d5d 0x1c03e852303ce 0x2b44440408d8116) (w 0x79c004808d096a 0x1c03e807905e2 0x36bc04140798116 0x1ac41ee807d8d5e))))) (q (q (q (q (w 0x20e03c800703ce 0xdc290854b0d61 0x4b412d40378696 0x14a40638547145a) (w 0xb8c3588ad1096a 0x218448588e7057e 0xce419a831f0012 0x1f41718083014a)) (q (w 0xf4c0ed83510566 0x1c0f38079006e 0x49c06682f48107 0x22e0528991021e) (w 0x22c2f780d705e9 0x1f41718083158e 0xd4425984f10566 0xf4c0ed86b100a6))) (q (q (w 0x2446880370672 0x1e03c800703ce 0xdd201bc1470f75 0x15cc263856114da) (w 0x1e61238fe70af2 0x15147e781f51955 0xd9408f4083848e 0x2d2a045c5bf0096)) (q (w 0x23635786b1055e 0x190c36d82830ded 0x287c726409197b6 0x28e6ed85d0812b) (w 0x30245c78b9114b9 0xdbc2628a25037a 0x16fc0fc80d71426 0x2b61b78834814b)))) (q (q (q (w 0x2f62af81190ae1 0xf4a063c4f70d61 0xef2064c33901b2 0x263c17882d50596) (w 0xd2411a834a81b3 0x7e44ea40c98192 0x1ac4157840a821f 0x68c38d41278d5e)) (q (w 0x30c293834b0692 0x63437b4129866a 0x7441e9412d8e92 0x55649e800882a7) (w 0x54e1a4815306a1 0x5be1e981c70695 0x6367f3853d00f1 0x7e43e284c30ea5))) (q (q (w 0x1f8c26788a6831f 0x376c4884191911a 0x13c23e8530838b 0xe8c19c82f30d0e) (w 0x148c294869d1216 0x71435780d300fa 0x75e0aa84b5000e 0x1354061819910c1)) (q (w 0x8c17f4199896a 0x12cc14a831f0686 0x1a4c0aa84b50d52 0x3cc15f82dd01e6) (w 0x66446c869f03c2 0x30c4308ddb000e 0x75c0aa84b509aa 0x21840f0869314a6)))))) (q (q (q (w 0x1c6ed84d50186 0x75c34f8155096a 0x8c4a6890a8047 0x322011c155096a) (w 0x267445340c985e2 0x240fc80070333 0x34c06488090fc6 0xc7c54641d782aa)) (q (w 0xa8c1be82e90116 0x7e415f8fa5053a 0x236c453888d0b7e 0x218c064880903ae) (w 0x1c06984d50186 0x3260048155096a 0x14c421281a7051d 0x148c2948339066e))) (q (q (w 0x1ac4627807d0e9a 0x32448680150d5e 0x8c0aa84b5000e 0x32458680988193) (w 0x6e40454099800e 0x1ecc4278141029e 0x377412384c70fde 0x7e41bd8ed30ba6)) (w 0x135406180990b7e 0x3240048155096a 0x4cc0070046 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8121073767),(2,8117522257818525302908),(3,15301853280),(4,1867876),(5,130306355658796),(6,72241361272592638654390301),(7,128657491853459),(8,128657491853475),(9,131952268165232),(10,131955623403632),(11,299612622520081379363544801286),(12,38387564173824331994382342),(14,116559105433684),(15,69827109331031),(16,1085470322989989916),(17,1026889992327004205),(19,720660612707876892),(20,9076527747677605552153),(24,15301664775),(25,74356907868128918665101458),(26,2039910),(27,6899811951929358254104),(28,7933059331125880537184),(29,121510329843740),(30,4464566981082961256473),(32,9298122885734654246974),(33,104466155217043),(34,163421988939513011031286816772),(38,8744783632614144254162),(39,136903425654868),(40,8855437058964016480382),(41,1736788),(42,139104395190374),(44,542282118115259716059657371672),(45,104465416585244),(46,125902403797059),(47,79724055724060),(48,7859236301294742634524),(49,8892271975024424648733),(50,132507057758304),(51,72842429774304462967767065),(52,1085471975478657068),(53,563016480653156381),(54,309516445619311729872044531718),(56,101163459158101),(57,9335169522662313492576),(58,8121016379),(59,572024229395660831),(60,20771297054831297773995845960799092761),(62,1139542663160954925),(63,138546786828312),(64,257513593502739959818945200132),(65,2535558722513586190087621781487620),(66,1085498366912495712),(67,5132029052463305347795264423043097),(68,11678236816),(69,299612017577529188042607370256),(70,139095737466908),(71,8117364591142791118876),(72,153824911860896186488150136545273058476036),(73,1085497817156280416),(74,579421832369728193284859985952),(75,69826572542014),(76,1085492862978490413),(77,2039934),(78,135254829916286),(80,69827377766429),(81,139102516084780),(82,2454448891139608042941136354123801),(83,1253404),(84,564565039117558013823273213977),(85,1026937825378115680),(86,468429892758446157),(88,8892326007222152462381),(90,4169432588347597029393),(91,144130033160716307),(92,96767761842302),(93,8117522257818525302905),(94,8117526740523673247845),(95,125358620540956),(96,120960574849045),(97,135255903658110),(98,314473344153958019308737544198),(99,16980287516),(100,1026889992595439661),(101,138550814384252),(104,16979329052),(105,16980516966),(108,1794201),(109,2250633395127130955784),(110,842256698839367704),(111,38387527064137560246845446),(112,5111692164127754290796168309211164),(113,102815276302364),(114,139102516019300),(115,10000424988),(116,16107044888),(118,10268876828),(119,117108257234972),(121,14295408668),(122,9298185955369011847253),(124,1071961175321722977),(126,508967237542551597),(127,8892186430271944130588),(130,1764733057506782404837633412874244),(131,10256777042040805589010),(132,16913244308),(133,1134975282730795033),(134,16980336736),(135,66527366520877),(137,10805313564),(138,102812793700396),(139,69827109462119),(140,120960574455877),(145,139102516781100),(146,8892398122542295916573),(147,139104395132956),(148,135252481081470),(149,614084758486256202720308559968),(150,2555747035676417763600629181235204),(151,2039956),(153,16174768281),(154,1416267479901598589648196869684263702346539014),(155,122609975935072),(156,14295719964),(157,68725986992187),(159,1335449),(160,468399102674280465),(161,102815008776220),(162,120407194820636),(163,102814740275228),(164,115460667326566),(165,120409073868828),(166,102816015343760),(167,170158797841024168218033510713954098421766),(168,8523595835),(169,101166881947676),(170,15301664813),(171,68724644610077),(173,5940563244048148340765),(174,8227932473293496041496),(180,1026941675615027228),(181,689132663114227797),(182,684593326741225496),(183,828749752275288092),(184,88521089064988),(185,1071974921565880416),(186,8892402629995650072620),(187,121506437898268),(188,88520686411804),(189,1472735358306844738),(190,15369740437),(191,990879889287708700),(192,41874982201103597483019781765073305628),(193,990876590350106652),(194,990879888884989980),(195,172882053697311748425865249639916411863044),(196,1117018059967209517),(197,5838741535),(198,20771297054831297774036381657993609241),(199,38085775548876930488737837),(200,9297717526030640128029),(202,135254024691858),(204,623959260226918910838419169286),(205,102812793274396),(206,16711868629),(207,842252303611559964),(208,1135009369202589799),(210,1058437180353724512),(212,855772448342982684),(213,138548398227514),(214,309516445619311729872044654620),(215,2576168110282718917629258481401862),(216,8523751471),(219,6788946816809212485705),(221,596759038213111577154568560736),(223,14295646236),(225,626443603745565767413919391768),(226,16912449656),(227,10805829660),(228,105785658232683075817701406),(229,299612623073546755270968025094),(230,10805829728),(231,10805780508),(232,10805714972),(233,9335106465120234766422),(234,83571205996568),(236,10805780576),(238,1121514517064302688),(240,9298276008119836844077),(243,16980516960),(244,983064),(245,614082941629124511522670419993),(246,135254024446115),(248,36573806455463971932807174),(254,1026904285977944144),(255,20771337592406454152395485511367655430),(259,16980418604),(261,8412683688639361450012),(263,96218475946086),(264,11678310562),(265,1080994216991916090),(266,9297717521632593616932),(267,237704436995645056946127568902),(268,544758604907405215795451076616),(269,801667674190118937),(270,12913288357382577635351),(275,101165002850362),(276,454903697760428057),(277,1139539363417030740),(278,9113777042738260000864),(279,508963935517614085),(280,49516319011099305715919216310248374306),(283,96218744381484),(284,102816082649132),(285,1071986469458272300),(286,102815814148140),(287,4686022487205159837716),(288,129205167022124),(289,125352379326509),(290,9298001263803823915036),(291,8389402715),(293,1053944579064422445),(294,72844643613306030530854956),(295,1139527813914001432),(296,129205367980134),(298,626472014424690940880812990488),(299,37783433336925643281317913),(300,72846488521901680949657685),(301,139104730939416),(302,3800358078244809187353),(303,9298185902042496278573),(304,4464621025926817824836),(305,46730989215763),(306,418882596047626248),(308,96768432898092),(309,129754184630316),(310,1062946280492335148),(311,129753781731372),(312,129754184384556),(314,299607484105728151181204856848),(315,121510733455388),(317,16107380848),(319,74356797075061836507512861),(323,11879637154),(324,132499473432648),(326,562996686692261908),(327,1067482318732836966),(328,129754721550380),(331,1062978717226393703),(332,968391031161602144),(339,129754922770476),(341,68177841954912),(342,11879702572),(343,139103053766684),(345,11879456812),(346,16174686252),(348,4464621025926817808409),(349,136355549839465),(354,2292162378420161774127325269663750),(368,51682885287961),(369,130856313143392),(375,69822948098070),(379,16913244339),(381,66629662909410894724977289504667779076),(382,801730352392929339),(384,117112149860396),(386,12819325072),(396,508963937396850705),(397,131955623329888),(400,1085433487404277845),(401,16644505720),(403,1085469774509498464),(404,468429892020183076),(410,12819325054),(411,12819226750),(412,12819095678),(415,860289795087384703),(423,5111533687853014394432309948456964),(425,10872832067),(430,13221773458),(434,2454429084098093947556312972976144),(437,563016480653541421),(443,30226724541558283177238534),(445,563007134804705325),(446,41875002327516131388465558092815458320),(450,179226167279687),(451,179227241021511),(452,436900847075696665),(453,1753287),(454,1630311),(455,1067479020398837804),(456,11602063208964359515170906937417545549282594127878),(457,9335043413076117970988),(458,4464621028127384698925),(464,66499000725604620498567264),(465,131948912320597),(468,9076798004343353262258),(469,9076879076833427964007),(470,1062952328209129516),(471,3320801258230648078359),(472,8523726907),(473,138554572963952),(474,118211795705958),(475,9335137925988612743188),(476,2072669),(477,983107),(478,14698168466),(481,1745049),(482,10201530392),(484,1062975420436734101),(485,596753595759243292466389712958),(489,12818972798),(491,122610244370528),(493,15302434957),(497,983047),(498,135254897287346),(499,983112),(500,139104127590444),(501,1004424227301081185),(502,68725181227033),(503,9298212976966775767068),(504,95042822369422605874849095378625755881316057891258372),(505,1067479014090604588),(507,1867881),(510,8117553798962392268896),(512,1253496),(513,135248453877819),(515,21103948884452559132068150620683706374),(516,46730922057736),(518,132505178579040),(520,132505178087520),(522,616566078804676088113855971425),(523,76473413554717945667887133),(526,50583239368723),(527,50193212575245512841942828905628990325199801614541547930202030086),(528,1085497816954896428),(529,842255051987976220),(533,132503500488748),(534,16510541971),(535,16510574739),(540,139104395894904),(543,119859318120492),(544,3837377681477190524933),(546,4169401060404647665689),(547,102263105192039),(554,69827377872958),(556,972895730301034648),(558,69825498177561),(559,1108016364579504230),(560,132501419589676),(561,16711360608),(569,117110539223068),(570,4990024949650259334720143267717217),(571,62129185620013),(573,119311441764448),(578,8855504637150434525229),(579,136903762026592),(582,8892330563602297790560),(587,1117012018827821153),(590,3800358078243869499415),(593,125908712448044),(598,16577650814),(599,468430990793400343),(602,16576921702),(615,36573732668491526794616838),(618,132507191197798),(620,544975689636675609),(621,121510733455456),(623,121510732496924),(625,132507191599230),(627,121510330736736),(628,139103053717600),(629,131403384602726),(630,139103053652064),(631,121509792972828),(632,139103052759068),(633,122609976205438),(635,139103053717532),(636,139103053651996),(638,8154442781860312129565),(639,314470924568014060809686818836),(645,132507057823788),(646,122610245099646),(647,139104127639596),(648,2576128491667288936085706539925510),(652,11879563308),(653,122610244640894),(655,122606217838688),(656,130856783429758),(657,135255903682686),(658,132503903141932),(659,135254829940862),(660,135255903944830),(661,1004422578033639551),(664,1004422578033639521),(665,8744783632614144270549),(666,1076488965479981159),(667,990910129816895584),(673,8670811985640207777820),(682,66801010409690796976242733),(685,62127306227729),(686,81919454945288),(689,842270997792260124),(690,57181517406246),(692,131953274904621),(695,842274297199984684),(698,120409073803309),(699,15301369892),(701,8117288049746173591580),(706,102816283967632),(708,104466155331628),(709,968391027940376672),(710,18611443545977187062477295853588987943),(711,139104395952172),(712,114912656466017),(716,135255903748198),(720,1108016363505762406),(723,139104060285024),(727,117108189134872),(739,508946893087473689),(742,1058448728715903020),(744,1139547059461750828),(745,58830852235309),(758,69827377668125),(762,1085496715362746412),(764,16980467756),(765,1031441426817392684),(770,16174686366),(784,8855400995527951515745),(785,68727664500781),(790,132507191599206),(807,16980516908),(815,2292164855509203143578287109029913),(825,16712130686),(826,8892321554207039815776),(830,16577650790),(834,1745043),(846,1080994217999425581),(862,117108861214744),(865,135254225862818),(866,544991085953884205),(875,1135024764043100263),(877,14499438098204019703812),(878,10268868666),(879,1825580282690812405835944039596036),(882,1806001730732261442),(883,1783450743219552262),(888,1062952328209227820),(889,508963939007438865),(891,1765436344710070278),(894,16510501011),(896,1139531666634440748),(907,8523669563),(908,69825498636347),(912,68725584125981),(915,3186987),(916,1416267481396797530829512234263658628699594758),(918,3285291),(921,1004359347591594057),(929,117110337642592),(933,10872832007),(934,9335133493865295290480),(938,262472306053458114634186244119),(940,3252551),(942,69827377455149),(943,277332120402588647808542720046),(952,237708971094869580593655521284),(955,968391026396627003),(957,1769972933713297474),(959,16644464760),(961,544992186539253796),(965,19948973277232295430979588),(968,10872832072),(977,279805280065951815174897999892),(978,117658617004118),(980,4464621028126579073030),(982,116559105376340),(983,8006571527915635900440),(984,8389091357),(987,136350314676344),(988,3837251568588969656337),(989,89070643593240),(997,16711868512),(998,9076869998157863714852),(1002,12751937632),(1006,1801473389945520156),(1008,102812726599765),(1017,138549337931900),(1025,62129387085841),(1030,69827377766485),(1033,8892402629993502482528),(1039,4685770264734903435268),(1046,309516445619334247870181351430),(1047,69826572509229),(1050,468429892758446148),(1060,314456719578899073581644300292),(1062,102265454215226),(1070,4464607518428148457545),(1072,12483231802),(1076,990909026882715794),(1081,1053962173800874068),(1085,990909029164671124),(1088,1080981568514556007),(1098,118780799154817694094082084),(1102,8892321554207240667232),(1104,262470491963644309505084358662),(1109,1765480877145587718),(1110,68727664812109),(1113,29015916919841163728519174),(1119,31132533376976529127743513),(1120,572025878662717469),(1121,373832855610064900),(1123,2435145874609010769924),(1125,118479416344720865287602182),(1128,16980287584),(1130,4686036011749816508442),(1137,53328394526740),(1145,2435199926601437618185),(1146,68726054076475),(1154,30529029805961730265759748),(1165,508960089374457885),(1168,47834259308569),(1171,55531511914569),(1174,16980517093),(1175,262470491963644302907209203716),(1176,1458197),(1182,6913040429),(1184,97862373548040),(1186,16175112236),(1188,120960776315042),(1190,2040054),(1191,14228062292),(1201,9150427334856198258716),(1203,12349284424),(1207,16644251768),(1213,1107988325019697305),(1214,1507491),(1215,136903627808952),(1217,1335444),(1219,972895731105914939),(1221,1532088),(1223,1253523),(1227,262470491963644308955798323206),(1230,30528955996465789231374342),(1231,68727664812117),(1232,8117522243524337016891),(1233,544992186539212836),(1234,68725651234845),(1235,8523849788),(1240,118211795632230),(1243,1139543211171315736),(1249,8523309078),(1260,1080981021107961968),(1261,58830852235332),(1262,1139531116543770772),(1264,163421989087104979668874362884),(1267,56631627218980),(1271,409607),(1273,6912720946),(1275,67626945257508),(1278,40133852315668),(1282,19949452852044165630001156),(1286,436889297975713812),(1290,3726679198787327729689),(1292,508962288934920228),(1295,508960090381426720),(1298,436895897998303257),(1301,1108016357062533159),(1306,544758000333760900841534439432),(1307,1806005576271118342),(1308,1085497266528452719),(1311,463926292795432998),(1317,1728660),(1318,468427692459999249),(1320,1532052),(1322,68725986779165),(1328,47830433693704),(1331,69827377741886),(1333,14499519186090680950788),(1335,69827377725500),(1339,14361993223),(1341,132503903019104),(1344,9076793500193768792262),(1350,12752125985),(1353,125902403469356),(1354,47832916869145),(1355,995415926924337330),(1357,572023680042459198),(1363,132506520862933),(1367,10604380207),(1373,8523849820),(1377,14228332628),(1379,131956697145449),(1383,47832111562777),(1389,7382818917),(1391,11678261344),(1393,468429889134075909),(1395,401136700218132736694684876804),(1400,8523235375),(1401,483375),(1402,454903697760428040),(1404,1876180),(1405,3763523139640452431888),(1408,62129386946605),(1414,68725986664477),(1415,1117021365079736440),(1418,508960089106333721),(1421,1053962173263855674),(1424,2040024),(1425,16510501027),(1428,17594132406277),(1437,16912900220),(1440,1116981778029936668),(1443,50583239335955),(1448,9150125545847240499225),(1450,508946893288800281),(1451,53327991832593),(1452,508960085884674060),(1457,47833654960148),(1459,6913040454),(1466,463926292661215268),(1468,508963939007668269),(1470,16107118697),(1471,436895898602283033),(1474,1677885447),(1478,572019282264522800),(1479,53332421550100),(1480,58830852235300),(1485,57177826238499),(1487,21103969166863673719611631572235714566),(1488,69826572148783),(1491,69825498406943),(1504,5704802324),(1510,14832083066),(1511,3837386685926659637270),(1517,6980149283),(1523,2147688455),(1535,1026939476592181396),(1540,15944596488209),(1544,6174711875),(1545,1135035763589218428),(1550,3959676953),(1551,16912646268),(1552,62129588469807),(1555,8523309094),(1557,468429889805164549),(1559,436896994557108244),(1562,68727664713805),(1564,62129386946607),(1568,468414498119122969),(1569,53328394526728),(1575,16980336853),(1578,16107339888),(1584,572024226845114394),(1587,468429892288151557),(1588,1466426),(1593,9076798001593969721415),(1609,74356907868128918665101461),(1613,8389419100),(1615,563003286043729945),(1617,572019281996030025),(1619,8389484604),(1620,527425930801910036835859210276),(1627,68725584134173),(1633,417813),(1636,6912720918),(1639,950328247362166804),(1641,463918595274227737),(1643,128657491853384),(1645,572025877991768095),(1654,62129386430473),(1655,14228693133),(1663,572010485097168925),(1664,57181383057444),(1671,68725986992148),(1673,9335169524312118607992),(1678,1053968221517553861),(1679,62129320009764),(1680,572024229395415071),(1684,1117008714118381652),(1688,563003285104205849),(1694,62128917127213),(1695,3837359656632179630088),(1697,436900845800628241),(1698,16980467941),(1701,56630687899673),(1715,69825901346878),(1716,1531925),(1717,12064494896574430781444),(1718,1085497817693896828),(1730,1053962173935091798),(1732,1212474),(1733,15944596504593),(1737,120960574849172),(1738,544991085953884180),(1747,468429892288192517),(1748,12550865044),(1750,16980484301),(1751,2072781),(1757,1117018066141388884),(1758,463910897015111705),(1766,2550341651),(1767,468429892288585764),(1772,56631627538505),(1773,249),(1774,8389091373),(1784,14295646361),(1787,1053962173263577112),(1788,9335169522662313492508),(1792,941309501624582152),(1801,2576168110887181895000464695066690),(1805,119989614136312752498589700),(1821,16644210808),(1823,2023572),(1831,1139541012482949164),(1832,16510501051),(1836,507911),(1840,9933094970),(1843,16711852185),(1850,21103786568222931218296436754846187526),(1855,18445188629502782599727253331441336326),(1856,135254024609955),(1863,12349284380),(1864,8412706208291262996684),(1870,69825498669118),(1873,76473450488741795449733144),(1875,454916894383251476),(1878,12752216234),(1886,1134996176539451420),(1889,138550814146618),(1897,6980149315),(1901,21103644583929879178573505290618142726),(1909,47832917041177),(1913,544997680540336136),(1918,1507386),(1920,12483289155),(1921,57181517660167),(1926,120960776315028),(1930,56629748072473),(1931,1080981019430133872),(1939,1117009816449097848),(1941,136353737015324),(1946,69824827318297),(1947,8855400995527347101721),(1969,436896998315237401),(1973,1134975283402383405),(1975,9297717512835426394137),(1984,97864924233813),(1986,47833453608979),(1990,74958013042619520420913177),(1992,16711614590),(1999,4464575990481239482406),(2002,4464566969535471919129),(2006,14295720083),(2007,55531914469421),(2011,544997684097351716),(2027,26297272847406175583674374),(2037,3837359667075392675857),(2052,69827377340445),(2055,17044376592404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2443103 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc4239862310bd 0x326c7d741a7802a 0x174c0a741b98996 0x12dc2638c4303af) (w 0x69c402804b06d6 0x1f6c45189f70372 0x16fc0648099110a 0x240fc80070046)) (q (w 0xb2c14385a08047 0x1a1c20a846d02a6 0xce4452853105e6 0x1a7429185291432) (w 0x1c357807d0d62 0x18f40fc8155096a 0x7e410a80230012 0x244204cc0230012))) (q (q (w 0x14c07980c7025e 0x105c00340998132 0x2442064c0230c7a 0x12d406481a7929a) (w 0xa3a04cc09902aa 0xfac4d882cb0422 0x148c2948339066e 0x36bc03e86b1090a)) (q (w 0x55425a80070d5e 0x2640d380230c7a 0xdea04cc155096a 0x242dd80530986) (w 0x32601180070132 0x4bc4038b551149 0x7e406480f3014e 0x2c340118009054a)))) (q (q (q (w 0x1f3204cc0070132 0x7e40aa84b500fa 0x18f400482a50b76 0x1c0118f6b0046) (w 0x240118099031e 0x37e43584023800e 0xabc439407d8bf2 0xacc0b785188133)) (q (w 0x12941d540c982a6 0x15cc4f78904825f 0x19b412d416f9a02 0x36627e80d905aa) (w 0x7a403e8b510015 0x1abc6ed80070146 0xbc46fb407d8046 0x1ac42fc80c9055e))) (q (q (w 0x183400140a39b5e 0x2f6c1b784b5125e 0x1fc43d38441083a 0x364178883504b6) (w 0x2c27e80150932 0x12cc3578daf0c9e 0x93a051c0a30d62 0x2405180230786)) (q (w 0x193c03e8ac7000e 0x10140e440a38046 0x2b9c7eb87890382 0x2d1c4938bdb05f6) (w 0xd4c6d38af3183a 0x4400782bf0e96 0x234157800b1636 0x36bc2fc84f70336))))) (q (q (q (q (w 0x3e35884b30d5e 0x2dfc60880911185 0x1e2451b80b5168e 0x2ca410e802d032e) (w 0x3d8c24c83890236 0x2c27e801501ae 0x252005c1bd0966 0x2c627874d0022)) (q (w 0x2b1c051800f037a 0x1ac46d784b300fa 0x24357864f0bf2 0x32a005c023000e) (w 0x46404800f85e2 0x1e2c502407d8016 0x12c0f984091a7e 0x369c5798369133a))) (q (q (w 0x22343f1808d914e 0x3cc60f40918b7e 0x218c0488053012b 0x2466ed89110336) (w 0x22341a7837d1409 0xdf408d40a38b7e 0x6aa05ac5bf16ae 0x2d406680cf0146)) (q (w 0x6f45948f6f11b6 0x2466ed89110122 0x32e15981d10301 0x24005809100f9) (w 0x1eda005c023000e 0x1f615982ad029a 0x1b626585bf00d9 0xc2a048c2b502a5)))) (q (q (q (w 0x30e445040d982e2 0x1e40c68b910382 0x276a03cc5b7048e 0x46e45086f714d6) (w 0x5360e0853d1872 0xb1c18180b3016d 0x190c497827d0506 0x53408d82a11842)) (q (w 0x2f6c416807903f6 0x1a8c4568803048e 0x6b203cc5b70d26 0x1a4c3f740b39da6) (w 0x16fc0d680dd0d46 0x1fea05bc7f103d2 0x29c05b84c30b5e 0x1c00580230012))) (q (q (w 0xcd42c4801c816f 0x26946348df110aa 0x7626582f100e2 0x1b43fd86bd05b5) (w 0x1fbc19a82c90b12 0x743f887a7134a 0x1c0f480b70996 0x7601180090016)) (q (w 0x9c402f81790171 0x17c138406d856a 0xd0c2bd407187a6 0xf9429440b787a6) (w 0x10844f984b509aa 0xafc04882d300da 0x1b618f819b10c2 0x2dc01384a90841)))))) (q (q (q (q (q (w 0xd0c02f806d00e2 0x1b604882b507a6 0x2d040bc823704d1 0x38fc29140719bb6) (w 0x2e61fa81fc8123 0x22427180710121 0x1b41a681c703a2 0x8c6ed890b056a)) (q (w 0x12b4286852680db 0x2460d1852680e3 0x746ed8b51000d 0x2694430414d80da) (w 0x5c6265833502a7 0x3c9c52a858910c1 0x38fc04841799bb6 0x398417c824c8123))) (q (q (w 0x2440ad807b013e 0xd3408881791306 0x1b40a688d902e2 0xad4003800b003a) (w 0x1b60118ddb1216 0x9c13b86fd02b1 0x23640798a4b016e 0x17c4f984b50276)) (q (w 0xc7c19c83d30686 0x66c43082bf0192 0x12cc05e40279bb6 0x3cc34985bb0d46) (w 0x6a402fcddb11b2 0x66c43080270276 0x1c011800b00da 0x146c258407b8012)))) (q (q (q (w 0x1464587814504ee 0x94403d834d00c2 0x23640798a4b00be 0x66c43080270276) (w 0x376c00580070012 0x67a013c06d0046 0x130c059405f8196 0x1b46ed8f8c80c3)) (q (w 0x1c00e80270016 0x540798c54804f 0x9c005802300ce 0x1e8a036c01d000e) (w 0x1d403c804b14c2 0x343c3d680e310aa 0x3cc07388e3170a 0x1e62df8ed3019a))) (q (q (w 0x1a4c03dc99f00a5 0x24402f88548123 0x1e42df80610d3e 0x12cc08c89da80bf) (w 0x22b435189ef1142 0x1a4c15f8af3183a 0x200c6c482471da6 0x1b403c805f0b7e)) (q (w 0x9c004800b0046 0x276202fc01d000e 0x5442f83350b12 0x18626589a500ce) (w 0x1841f68a1f0105 0x17c26581bd1652 0x2c00e80270b7e 0x1e00480070046))))) (q (q (q (q (w 0xd3418481430c09 0x7602788d88017 0x8e485843911b1 0x35aa013c4c10159) (w 0x8841c282a30036 0x1860aa80d280bf 0x29c03088c10389 0xe8c0274061800e)) (q (w 0x13e030890b1cce 0x16a409380d7076d 0x714011800901a6 0x8e6ed804f078a) (w 0x2362030c007101a 0x269c0f08ddb0272 0x8c34f8ddb00c2 0x1c0119009000e))) (q (q (w 0x18606380528047 0x89a036c1c50746 0x1a7c1d980f31bba 0x8c48582f300da) (w 0x25fc79b821280db 0x7141d186af00a6 0x8c003890b05e6 0x1b4460804f078a)) (q (w 0x2e3c0bd4023800e 0x2dd45b38017070a 0x1abc1578ea2802f 0x29c40486b11b5e) (w 0x1b609e8262809f 0x1e6372892f0e2a 0x20e011810f0011 0x1543f181990011)))) (q (q (q (w 0x7e4041804f000e 0x9d451a40838012 0x394443140918096 0x16fc0a0837d1386) (w 0x10940fc810b0cfa 0x18446d801f11d2 0x8c004804f0106 0x1c406804f800e)) (q (w 0x3b407987fa80c3 0x27e05387fa8107 0x109465440ad80c2 0x7e400f85bf0ffa) (w 0x8c04180ad014e 0x184004804f000e 0x131c11f81d680c3 0x21c43e38abb096e))) (q (q (w 0x1a0406680f31b76 0x8c003868d0012 0x34044f7814e815b 0x11742bb85bf0ba6) (w 0x7e455d84b7098e 0x8c004804f00c2 0x174c00b404f800e 0x157c781802703f2)) (q (w 0x3c040b580090b4a 0x34c09982dd000e 0x8c004819105e2 0x43c0694017809e) (w 0x8c00480171012 0x1c2628a6e802f 0x5e0278017062a 0x8c0048c110149))))))) (q (q (q (q (q (q (w 0x5e00b804f098a 0x1e0c5b3805f13cd 0x16940fc82091346 0x17e0038009003e) (w 0x1863fd89b71011 0x109423f89871d85 0x17c02a88db11d2 0x1841788007003e)) (q (w 0x1b0a00bc0170046 0x72a02fc2c91d02 0x157c78182090aca 0x22c45340a58b4a) (w 0x1540a08009111a 0x6f40fc81550b7e 0x1c0118009002e 0x5e0278b0d009e))) (q (q (w 0x5c01183c30029 0x109404888a2809f 0x13dc00f845d11ca 0x228a048c01501e6) (w 0x2440288850116 0x20140a08091037a 0x2b1c003890d009e 0x8c00b800903f2)) (q (w 0x32a421286208123 0x13c4028b0d015a 0x540fc84310122 0x240118017158e) (w 0x376c4854017800e 0x8e00b81c503ce 0x13e00b81e704be 0xbc402780ab00a5)))) (q (q (q (w 0xf32048c01703aa 0x57c0b183670652 0x62c01e88b30a22 0x6cc08e821911d2) (w 0x22343f1808b06ca 0xa8c14f804b03f2 0x16fc00385d31f4a 0x13c02988a70012)) (q (w 0x5c0f380910162 0x243201ec0230012 0x8c01e801511a2 0x2ac46c4023802e) (w 0x1c2688a6e807b 0x8c34f813303c2 0xf41788e8f1bb6 0x5c6ed880705e2))) (q (q (w 0x1c8048022807b 0x1232027c2f11d1e 0x50c182808b8a56 0x115c3f7842701fe) (w 0x5fc35283db0622 0x20c01d820b030a 0x373c029868d0226 0x7e42df80070fea)) (q (w 0x24011803d009e 0x2401e806b002e 0xccc045403d8046 0x109c430800b060a) (w 0x40443d84571386 0x14dc0c288e707b6 0x1c089803b01e6 0x90c46c8017007a))))) (q (q (q (q (w 0x181432d400b9bb6 0x3a4433a840d039a 0x1554027c47b0a66 0x23641fb80090046) (w 0x22e00b8ddb0486 0x3b6a048c4d30d51 0x5043318561053e 0x12c0808faf15ea)) (q (w 0x1a3418a81f90122 0x22c4738009000e 0xf41dd83e30016 0xf9c6ed802307ee) (w 0x98c0c980788017 0x174c0b787bd1c26 0x1b145ed8da70aee 0x12ec26681f90b7e))) (q (q (w 0x2aec6ee868d127a 0x2c00380230012 0x5a4029400b807a 0x44c55d84b30016) (w 0x40240118007002e 0x2c82005c023000e 0x5c18d890b090e 0x2fc18d403d8016)) (q (w 0xf4035800b002e 0xcfa005c0090046 0x1f541a885690516 0xbc44c581d905e2) (w 0x8e0c488d8802f 0x2c31e82bb16f1 0x8c48888d1114a 0x22941148806807b)))) (q (q (q (w 0x218401182c91be2 0x2401e82a50eba 0xd2011c0070016 0x2c00481f91a3e) (w 0x1bc46540238046 0x27dc5c88895173e 0x3b4c00c86f3004e 0x2c31e8ac7000e)) (q (w 0x8c3d480230012 0x9e00481f90016 0xca4676801b0ee1 0x101c23b82250af2) (w 0x8c31e8ac70f52 0xa9400481f9000e 0xbc779401b8016 0xa9401180270056))) (q (q (w 0x5c00340278016 0x5e013800b0c7a 0x3b4c015c02f080d 0x5c0ea8395043e) (w 0x2401381f9054a 0x1c011863d158e 0x1ddc020403d8016 0x1ea020c863064a)) (q (w 0x1e9c00d406b8d1a 0x2b1c01e806b1da6 0x2c31e80090046 0x87a00dc017000e) (w 0xa940fc83950056 0x18f456380071da6 0xae004800b0046 0xac3fd8dcf0035)))))) (q (q (q (q (q (w 0x18f4563806b002e 0xf400580070046 0xe5200bc00903f2 0x8c00b8431004e) (w 0x262005c0090016 0x11d4237401789f2 0x2034003401b9502 0x9e55d80068047)) (q (w 0x11a410686190721 0xe0c51f885d0f72 0x1c2de868d0abe 0xbb2015c1010012) (w 0x14440d788ab0502 0x9943bd8e13008e 0x29bc6538157196e 0xac08080070d1a))) (q (q (w 0x29ec11c85848057 0xf6164800b00d2 0xc7c1a183cb0609 0xad42b78007007a) (w 0xa24451403d8016 0x1b9c0fd8e1a808f 0x27f4807836501f6 0x24c42df8b851812)) (q (w 0x234444688a70362 0x1a600480070592 0x1c03488d10081 0x1fca034c0bf03aa) (w 0x13c7d68093075a 0x1c0258a6111d2 0x24c400582b511a2 0x11c16488d1121a)))) (q (q (q (w 0x11c0208006808f 0x1c02023c1d500d2 0x1a402384e9189e 0x40c08240478016) (w 0xbb41618848809f 0xf6c137406985d6 0x1360058451009a 0x3eda027c04f00d1)) (q (w 0x1ebc02781fb06da 0x7bc100855b009a 0x6c416d86bd047a 0x1fbc3fa83010592) (w 0x2f6c76984ff0f4e 0xc4c259816502ce 0x10c400589a71576 0x11c00480070b7e))) (q (q (w 0x1ae1548318809f 0x132027c04f017d 0x2c4a48301047a 0x27f407d8186809b) (w 0x2c06f8c2b0096 0x1be00485bf000e 0x3c04037881f109d 0x403c06f8c2b009a)) (q (w 0x3c340668c09170a 0x242df80070016 0xd4c037879080f3 0x3c04037884e80f7) (w 0x2e14807807b087e 0x2c06680eb1812 0x269417b82db000e 0x1a7c03c84b309b6))))) (q (q (q (q (w 0x228a03cc047009e 0x1ba03dc88500de 0x213a045c89b10ea 0x3cd408089fd007a) (w 0x2e14807807b0116 0x1c023804f1812 0x36a01ec07908f6 0x215c025802b0202)) (q (w 0x1d7a015c7b3109e 0x2bcc1d88157194e 0xac18987210e2e 0x13c01e8d691e02) (w 0x1e423d8007008e 0xac22581088057 0xae023869f00f2 0x7b201ec31305f9))) (q (q (w 0xc0411e81ef045a 0xb2c003803d0fde 0x21402640798016 0xc3f787af0c16) (w 0x1c00487171bb2 0x163203dc7f50862 0x1c8461383b102ae 0xd8c52887ef0626)) (q (w 0x1e435e87f11b26 0x201400582b500f6 0x242df8007009e 0x1fba03cc02b008e) (w 0x139c4d28df70bea 0x1ec03c84b309b6 0x2c0158805056a 0xae05f804f008e)))) (q (q (q (w 0xac6ed88d11221 0x9940b08a6e808f 0x239c080811d023e 0x1c452804b08f6) (w 0x3c9c26d843e809f 0xc040278bff009a 0x13600581e91bb6 0x2fc02687b110c1)) (q (w 0x1492015c02b008e 0xf0c0154047860a 0x2e3415488aa8057 0x1c49786db012e) (w 0x13e2678008809b 0xbc400481b712cd 0xac0058461002a 0x1ee5ed804c80f3))) (q (q (w 0x22e5c280090b7e 0x1ad2048c4d1004d 0x24e453810d1c9e 0x43427685f919ad) (w 0x24e6ca88a70126 0x75406b80090016 0x1e600385ed00f2 0x1e603c802b00a5)) (q (w 0x30741d8820307e1 0x270c6138325057e 0x13c45a387e310c6 0xac00580050966) (w 0x16fc0ea8da700f2 0x24a002c009000e 0x240898185019a 0x3d40058079048a)))))))) (q (q (q (q (q (q (q (w 0x1e4089800501a2 0x14068888c800b 0x1e4053400580f2 0x1b92002c0050127) (w 0x1c004872d0462 0x26600587dd0016 0x12ec04c80931341 0x2aec7698bdb0966)) (q (w 0x1e4089802b0d4a 0x1a3400485bf186a 0x212049c005000e 0x16c18f84550c16) (w 0xac05d8015056a 0x1c03c81130016 0x5202dc093000a 0x24c02d82f10856))) (q (q (w 0x2c01580790226 0x182c28181ba80b7 0xc7c208845514ce 0x2c15a834d008e) (w 0x5400380790226 0x16c04980050056 0x1ac2002c02b00a6 0x376c48885f900e6)) (q (w 0x1ce002800b00b7 0x307432f40798122 0x201c45281eb08b6 0x2bc438b8009000a) (w 0xc6c15f800700e6 0xad412c40738056 0x4aa042c0050016 0xac03c81130172)))) (q (q (q (w 0x2c042842100ca 0x1ce002886100e6 0x51c0a5843f0f6d 0x5dc134408582fe) (w 0x90421f85cd00fa 0x21427784df161e 0x2c03982c90846 0x376c00280790226)) (q (w 0xac4a780050802 0x8e0118005800a 0xae164842305b5 0x80c07d8e7f083d) (w 0x270c1d880971d3a 0x2bc438b800b184e 0x1a641928d21057e 0x21841dc8007000a))) (q (q (w 0x24443ef88890056 0xae0f4800b0046 0x244401581271215 0x2854452402b8046) (w 0x7a4002802b0012 0x8c03f402b9bb6 0x1e606686dc80e7 0x1f612d867d0ff9)) (q (w 0x1400381c30011 0xac039807900ff 0xbc40768da880f3 0x21409f884c810b) (w 0xb040834091815e 0x225438340938406 0x24e2db809303e6 0x24c02680850f65))))) (q (q (q (q (w 0x3a9c5c78091003e 0x1fc03c8c671782 0xac00480050b6e 0x1cea026c073000e) (w 0xbfc119831d0e4e 0x183c28383af18c2 0x54419289c30406 0x7c15f8c270762)) (q (w 0x2e8434c80230016 0x13400280070056 0x263c0278790809b 0x131460882f112fa) (w 0x1360158005009a 0xbc44be897b0f65 0x29dc01882ef0cfa 0x1c026802d005e))) (q (q (w 0xb403f8808805b 0x3bf2016c02b0046 0x200c463402f85e2 0x1c54036804d800a) (w 0x11740d882fb058a 0x1c00c802d1b4e 0x1401580090b6e 0x270c07d804c809f)) (q (w 0x2e9c0168da7184e 0xac00480050b6e 0x246c045404d800e 0x131420e81bd01ae) (w 0x369c00c804d009e 0x2400285b7005a 0x2f0200cc0070056 0x1c00c8f011ad2)))) (q (q (q (w 0x2e1466189ee8033 0x229a00cc02d0032 0x11746b48b5700de 0x1c00280190056) (w 0x234431402d8046 0x242df8073005a 0xae01580050046 0x14005864f0745)) (q (w 0xae015802d8032 0x1f8c3ed803100a9 0x1c01180190056 0x3dbc01180108057) (w 0xb400280230056 0x3044259858e8023 0x2c008888d110a 0x39d2008c0230032))) (q (q (w 0x200c04c8ba7064a 0x6c44568bdb048e 0x1c34685bf0d4a 0x9a00cc009000a) (w 0x16341d840238966 0x131c01b87ef184e 0xf6c0c18027096e 0x260c0118d9306c6)) (q (w 0x1fec404801901e6 0x140038011014e 0xae00481e90b7e 0xac3e383c30f4d) (w 0x17e400b402b8022 0x5e008800b0d62 0x115a016c011013d 0x6141ed89dd0726)))))) (q (q (q (q (q (w 0x13dc00581cf01de 0x19f412a8058806f 0x7c28787fd1bee 0x13dc01b81230d66) (w 0xac34f81e9005a 0x2c00280070012 0x3840c083048057 0x215415a808305e2)) (q (w 0x7a408b807511ae 0x1400387fb039e 0x1b72026c00b0022 0x13401580ef00ea) (w 0x5b2026c1e90056 0xac0f4801100ea 0xdc016404d809a 0x45c402402d809a))) (q (q (w 0xb43fd84f70b1e 0x44003804d03d2 0x253a015c02b0016 0x364136402d8022) (w 0x146418280890472 0x38ea01bc1c703a2 0xb4026c0f31bb6 0x13e0088052805b)) (q (w 0x200c000881f0131 0x6412388ad17b6 0x142df868d0d4a 0x21a2000c0070012) (w 0x660bf81471306 0xa6c0a3820f10d1 0x84c31682390616 0x74401b8089060a)))) (q (q (q (w 0x8c0478019038e 0x6601580010016 0x71c0e88aaf15f5 0x12c054839b1a7e) (w 0x12cc6c98363109e 0x7c2df8019004e 0x1c004800508ba 0x7ec2b940198056)) (q (w 0x4d439485610dbe 0x3a7472c820301f6 0x309c4e1815115e6 0x16fc00583250762) (w 0x1c004800508ba 0x8c07980188047 0x24ba000c02b0002 0x9c0f984b7098e))) (q (q (w 0x2b8c6e684d90c32 0x82456d80a50062 0x142df801f0002 0x6003802b0012) (w 0xe7c1be853d023d 0x229c1b1804b1a7e 0x16fc00284b31b26 0x7ec7f540198012)) (q (w 0x270c07d837d0146 0x242df8007000a 0x150c1f781828047 0x91416487f3028e) (w 0x260c00c802310c6 0x4005801101e6 0x6015802d009e 0x600080c7002d))))) (q (q (q (q (w 0x4443881391e01 0x9a000c001000e 0x5e00080050996 0xd3c463837d00d1) (w 0x2ca405a80cd019e 0x20240de845d0b7e 0x4400b88db0fc6 0x1400380090002)) (q (w 0x246c401811a8033 0x4422e88a30362 0x33fc5f38b290b7e 0x1c0048001037a) (w 0x140c6394023800a 0x61c33e8d43149a 0x2ca42df800b11ca 0x3dc50680cf17ce))) (q (q (w 0x40de804b023e 0x14004845d003e 0x246c03d4027800e 0x2f9c59485bf004e) (w 0x283406781bd19fe 0x400380050012 0x8c50680cd1496 0x8e002800101a6)) (q (w 0x1c004801f0395 0xb2410d4027800a 0x217c015cdbd09b2 0x193c03a8209004e) (w 0x6f45f38023018a 0x2400580190002 0x2012000c007000a 0x44000807f00c2)))) (q (q (q (w 0x1642000c0190d3e 0xf0c000400587aa 0x40088ac2800f 0x16f46204001800e) (w 0x41aa83570012 0x1fc2003c00110ce 0x443880070786 0x174448840018022)) (q (w 0x40058ddb002e 0x60008011129e 0xcd413f40078ada 0xe2c2868aa68013) (w 0x12d426a85990a52 0x6d4096400b8002 0x362c10b811f01aa 0x46025810114c2))) (q (q (w 0xb6c33680291099 0x5e4c1868514a2 0x294434289831099 0x2f34434401981e6) (w 0x260c34280190d26 0x140c170402381e6 0x84c1e48670804f 0x295442f82c914a2)) (q (w 0x405084b50016 0x30bc1da889a8053 0x29544278a51019a 0x6f42658029143e) (w 0x217c10982a68053 0x5c78b82cb007a 0x2016c001128a 0x402401640318afa))))))) (q (q (q (q (q (q (w 0x3dc3dc8216805b 0x239414c858b0702 0x217c0258af30022 0x243ed8b7d1146) (w 0xa401684b50016 0x80401284d88023 0x77c0f789e10736 0x1e9457d823d0096)) (q (w 0x403c60488571136 0xfc7c28044804b 0x4044fe811d070e 0x31a44d88024805b) (w 0x55c73a4025819a 0x9418983250e42 0x403c3738759005a 0x5c0668b851812))) (q (q (w 0x171480486850362 0x12cc43440178022 0x260c3428d89134a 0x24bc0678080805b) (w 0x55c65b87b3109e 0x37741178ca71736 0x52201bc2a5062a 0xf600085fb18d2)) (q (w 0x1c845798ca703fd 0x3024807803d0626 0xdc01680cd170a 0x5c25a80090b8a) (w 0x4601180290022 0x5e79382cb1361 0x5c47340299c76 0x229471d80cd16c6)))) (q (q (q (w 0x7bc275824a802f 0x4400b402d88be 0x109c21781948023 0xde4c187f2802f) (w 0x28341b184b30181 0x9201ec2b9088a 0x10417c8a510aba 0x4440d88095007a)) (q (w 0x251448685c50d0a 0x9600088a70096 0x19c201bc685006d 0x12d401b85fb1676) (w 0x88a012c001004a 0x12c58a860b1456 0xf615288a70c86 0x7c4748b3b1361))) (q (q (w 0x4445288040807f 0x1134700889c8083 0x15f42c0806506c6 0x202022c0010096) (w 0x11448685c703ee 0xaac04a8041019a 0xf201fc03f114e 0xea201ec5c5096a)) (q (w 0x1061eb84db084e 0x80418f8a9511d1 0x1160d282511362 0x40417582010059) (w 0x114609803911d2 0x10416d80eb0fe6 0x2443182bf0222 0x243401e8b3b096a))))) (q (q (q (q (w 0x9404a803f0016 0x39d2005c0111222 0x19c2008c4d319b6 0x42012c2c90602) (w 0x126418f8abb00d6 0x19f421f85890ffa 0x1fbc52880250d7a 0x170c0d880230f62)) (q (w 0xf0c0f487a70fea 0x46000894501d2 0x19f42018e510fdd 0xb600f87fd084a) (w 0x4c406e88d50fdd 0x3cc01d811302fe 0x1a9201cc68d0862 0xb401c803b862a))) (q (q (w 0x441e1868d100e 0x1ec401140118016 0x8e25a80250fde 0x29440798b0d0011) (w 0x12d40118ddd0fde 0x2600580110786 0x2440480f1006d 0x142c00040098016)) (q (w 0x462bf80008017 0x2011c5810001 0x24b400040258bca 0xde6898000805b) (w 0x201ecd6d0001 0x3474000403f87e6 0x11610380008083 0x2027ca930001)))) (q (q (q (w 0x3514000405595f2 0x186251800080b3 0x2034c38f0001 0x174000406b87d2) (w 0x1b600380e480bb 0x2003c00706ed 0x5f4000406f824a 0x2601a80088003)) (q (w 0xed443a40738d3e 0xd5c47a89211096 0x1cc3f8835b06b2 0x1e62e48c4080e7) (w 0x1acc1ae844f1305 0x1ac008806b0d0a 0x10b4591801280d7 0xb4472867d084a))) (q (q (w 0x2d6402b89968027 0x3a7404b80fb0282 0x213c19289c3103e 0x8bc33e84251ca2) (w 0x4c5bc87bd1136 0x1ac0168b7d003e 0x7c03e40138012 0x2446880090026)) (q (w 0x218416489408027 0x12c01488e70e32 0x23440098807114a 0x5c02040138012) (w 0x12d40188023004a 0x2212004c0130012 0xd5c43380d304c2 0x2224039888d06aa)))))) (q (q (q (q (q (w 0x1cc44688d10012 0x1e443340098012 0x22009c35506ae 0x9c2004c3c3006a) (w 0x2402a401799de 0x7e02c8df88013 0x8a012cdad0b4d 0x7c358402386c6)) (q (w 0xb3407382d6803f 0x212c3d980068053 0x27ca003ca5510aa 0x1aec30e856511e6) (w 0x242d980030412 0x1dc52880cd0242 0x327c0de84cb0d1a 0x13cc0064007800e))) (q (q (w 0x30c756830900e2 0x12b41648335013a 0xd61788966801b 0x15e56f83450de1) (w 0x1c600483c1025d 0x1fc2039cca30011 0x28e422a40138026 0x1494023831f0822)) (q (w 0x1241114077856a 0x2410488ab0546 0x198c39985208093 0x12bc1738f9f063e) (w 0x242d88383179e 0x1ee11d8cd680f3 0x1ec03c823b1b09 0x5d4208840d0112)))) (q (q (q (w 0x228c03c88e480f7 0x4dc28f806900f6 0xc305852107ae 0x2392034c0090412) (w 0x114a03dc8e903ce 0x109423e801b1926 0x5c008401b8cee 0x643f08898802f)) (q (w 0xf9c0048075109e 0x2c153879080fb 0x2304003884f0d0a 0x1f445183e700ea) (w 0xf9a003c0090fea 0xd40048007022e 0xd66778010800f 0x5e00582b5002d))) (q (q (w 0x2403a8019002a 0x242c79580168033 0x5b200bcddb0032 0x1d455d84c304ae) (w 0x82400385b50d1a 0x2200cc009002e 0xc847c0407d888e 0x1f4164813911b2)) (q (w 0x1f203fc2f31216 0x1fc6ed897d12c6 0x28400380730032 0x1da003c0a1014e) (w 0x1fd200cc00b00ae 0x1ce00487bd03e2 0x33246b38a9b0ea9 0x1cc12b87a70092))))) (q (q (q (q (w 0x14c25d8c350ef6 0x4c2d9868d1576 0x2400186190412 0x4e412b884e8093) (w 0x5c03a80490072 0x16cc003868d0412 0x84c01840398012 0x262c00c83b30063)) (q (w 0x18c13840198d3e 0xc9c00582b50cae 0x1d4003801910be 0xec00480030c16) (w 0x204a00cc0390d1a 0x8e412080470a6a 0xad4135829100ae 0x111c01cc0090016))) (q (q (w 0xee0048ddb1216 0xff2023c13900a9 0x4414b8041089e 0x10600482c905b6) (w 0xb6c0038f2700de 0xa3400e40498592 0x242c16d80cd0092 0xc541648d4b11ce)) (q (w 0xf9c6ed807d008e 0x1c00c83c50076 0x1d0c02a40198012 0x6600c82f1000e) (w 0x2201dc009022e 0x41fe4047905e 0x1546ed8f2700c2 0x334c43088e714a2)))) (q (q (q (w 0x11c6ed81e90e2e 0xec1f38209000e 0xc8a000c0090032 0x423182f10076) (w 0x193c4514001800e 0x6f40154007914e 0x66004880910c6 0x64327806b0029)) (q (w 0x1d41048017000e 0xb445140078012 0xe40d04017914e 0x40038045121a) (w 0x6fc02940078012 0x218c00c81f10592 0x82401687e31012 0xc400a402b8012))) (q (q (w 0x16c403a85650056 0xae0048209002e 0x10403283a10079 0xb416d80eb0fe6) (w 0x109423d838d08b2 0x68400440318012 0x22340f880530062 0x40ea802d0fc6)) (q (w 0x1b400a40318012 0x1ec0188039921a 0x1c01581d51a96 0x1e0048001002e) (w 0x1f2c1d1801b0039 0x71401688811216 0x24000838d000e 0x3c016827a800f))))))))) (q (q (q (q (q (w 0x45c003c001000e 0x15d41de400f8012 0xbcc4be8cd710c2 0x13c02c8daf0e2e) (w 0x6e00488a7114a 0x289446c80fd00d5 0x243098807003e 0x6e00d81c51bb6)) (q (w 0x94086805919ad 0x1f2c36b401d914e 0x7200fc0091222 0x75402d82a51b7a) (w 0x1c00082090036 0x1002000c009001e 0xd2000c001001e 0x9c4004838d0532))) (q (q (w 0xc22003c00b056a 0x213c164833501f2 0x12b4212805e801f 0x4440801510be) (w 0x198445f40158012 0x36f4033827904ae 0x2410485b30006 0x1ff425680c28037)) (q (w 0x1e400d80258fde 0x403a800f002a 0x4c001860b0412 0x9c44d400f8012) (w 0xcd400685210037 0x226a010c1150042 0x27cc567831f02e6 0x228c010884f057e)))) (q (q (q (w 0xc30582090fea 0x2a3410d40218012 0x9e14e82c9066a 0xa6402981f1000d) (w 0x36f401387b310ae 0x24104838d1e2a 0xc3058015004a 0x572003c0090002)) (q (w 0xc7c0348521093a 0x1c15f89f305d6 0x4c007802100f2 0x400182090c16) (w 0xa6402a40078012 0x87c1fd8996801f 0x16ac1528b01048e 0x10c3c840158012))) (q (q (w 0xcd400a8a510b12 0x1ef43fa884f1b9a 0xc30680750412 0xae2009c0090026) (w 0x10c3dd40158046 0x1fbc19a8a510b12 0x1d40098d3d002a 0x4e00480070002)) (q (w 0xcd402882e30035 0x563fa884f0592 0x36f431f8023073d 0x9400482090096) (w 0x182c009801500f2 0x16ac001820900ea 0x2400080070c7a 0x9c40028656800f))))) (q (q (q (q (w 0x22fa002c03f056a 0x218c15f800515e6 0xb447484ad0186 0x352c02e80030c16) (w 0xb44048009002e 0x158c75e40058072 0x36f41648a51054a 0x229c40488630032)) (q (w 0xcd454b40138012 0xffc4278cd70592 0x1646d782a50c92 0x1d400980450d62) (w 0x42d98209000a 0x1b5a002c009000e 0x1c002838d001e 0x8aa009c0090002))) (q (q (w 0x34417184b3010e 0x182c00986b100b2 0x400281d50006 0xba001c009000e) (w 0xe004800300ea 0x16485819d1101 0x42003c0030099 0xcc3bf82db089a)) (q (w 0xc1c6800b0d0a 0x2400084ad1bb6 0x3412e88608017 0x376c4738d290016) (w 0x352c1dd84310002 0x1c00183c507ce 0x2400180050012 0x2e00183e6800b)))) (q (q (q (w 0x1c0018d3103d1 0x16002800b07fe 0xb6c0668ccf1925 0x125c4738459095a) (w 0xe341e28ddb1a96 0x1402980030002 0x1c2002c0090016 0x1ac44738037095a)) (q (w 0x22946a5802d0d5e 0xc00088071222 0x1404d80078012 0x3c47340058002) (w 0xe3440388a51a96 0x2400280030002 0x1eec77587a48017 0x25f41a58861063e))) (q (q (w 0x19cc0ee80290252 0xc089800b05e6 0x54a005c001000a 0x12b4029809d09a2) (w 0x352c4738299026e 0xc1c68807114a 0x240058001000a 0x1640e9400b9bb6)) (q (w 0xbcc0ee8d4b0d62 0x754003801d003e 0xc00080050016 0xc4b780058012) (w 0x1417880011f22 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  intro h20 h27 h28 h44 h54 h58 h59 h64 h66 h82 h90 h94 h96 h100 h113 h116 h122 h125 h128 h188
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u84 := (R u20 Z970 20)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2443103 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3954,(R u1 Z3 1),(R u1 Z3 1)⟩,Z917,Z2029,Z2801⟩,⟨⟨(R u71 Z328 71),Z4093,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),Z2255,Z3052⟩,⟨⟨(R u27 Z503 27),Z4157,(R u27 Z503 27),(R u27 Z503 27)⟩,(R Z1472 u157 157),Z2380,Z3413⟩,⟨(R Z702 u94 94),Z1765,(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3749⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u20 Z994 20) u28 28) u148 148),(R u57 Z2080 57),Z2830⟩,⟨⟨(R u71 Z363 71),(R Z4109 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u20 Z1189 20),(R u37 Z2291 37),Z3168⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R u27 Z1564 27),Z2412,Z3475⟩,⟨(R u71 Z739 71),(R u37 Z1873 37),(R Z2646 u113 113),Z3854⟩⟩,⟨⟨⟨Z156,Z4012,Z156,Z156⟩,Z1058,(R (R Z2142 u58 58) u170 170),(R (R (R Z2880 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z421 65),Z4125,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 (R u27 Z1250 27) 57),Z2340,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z626,(R u96 Z1637 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z776,(R u101 Z1901 101),(R u20 Z2663 20),Z3918⟩⟩,⟨⟨⟨Z293,Z4062,Z293,Z293⟩,(R (R Z1101 u54 54) u150 150),Z2188,(R u57 Z2925 57)⟩,⟨⟨Z467,Z4141,Z467,Z467⟩,(R u27 Z1353 27),Z2361,Z3322⟩,⟨Z664,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3665⟩,⟨(R u1 Z814 1),(R u101 Z1941 101),Z2781,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3958,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 (R u20 Z926 20) 27),Z2034,Z2805⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4097,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1161 71),Z2262,(R (R Z3102 u116 116) u122 122)⟩,⟨⟨Z526,Z4161,Z526,Z526⟩,(R (R Z1496 u94 94) u125 125),Z2386,Z3425⟩,⟨(R u7 Z707 7),Z1791,Z2601,Z3754⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,Z1025,(R u121 Z2100 121),Z2834⟩,⟨⟨(R u71 Z369 71),(R Z4113 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u20 Z1201 20),(R u101 Z2311 101),(R (R (R Z3183 u54 54) u58 58) u190 190)⟩,⟨Z595,Z1569,Z2420,Z3519⟩,⟨(R u71 Z746 71),(R u37 Z1880 37),(R u20 Z2651 20),Z3896⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4016,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1072 u69 69),Z2152,(R (R (R Z2885 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z428 65),Z4129,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2344,Z3256⟩,⟨Z632,(R (R u96 (R Z1654 u94 94) 96) u128 128),Z2463,Z3610⟩,⟨(R u96 Z790 96),(R u37 Z1907 37),(R u20 Z2667 20),Z3922⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4080 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1123 u82 82) u94 94),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z473,Z4145,Z473,Z473⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2367,Z3327⟩,⟨(R Z673 u142 142),Z1726,(R u57 Z2506 57),Z3689⟩,⟨(R Z833 u145 145),(R u37 (R u7 Z1973 7) 37),Z2788,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3966,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z964 u84 84) u91 91),Z2057,Z2810⟩,⟨⟨(R u7 Z339 7),Z4101,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),(R Z2271 u100 100),(R u57 Z3111 57)⟩,⟨⟨Z546,Z4165,Z546,Z546⟩,Z1509,Z2394,Z3443⟩,⟨(R u7 Z716 7),Z1822,(R (R Z2616 u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4004,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1044 u5 5),Z2117,Z2843⟩,⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u96 Z1217 96),(R Z2325 u125 125),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z599,(R u96 Z1581 96),Z2430,Z3525⟩,⟨Z754,(R u101 Z1889 101),Z2655,Z3902⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u84 84) u100 100),Z4054,(R (R (R Z191 u66 66) u84 84) u100 100),(R (R (R Z191 u66 66) u84 84) u100 100)⟩,Z1078,(R Z2164 u122 122),Z2901⟩,⟨⟨Z444,Z4133,Z444,Z444⟩,(R u121 Z1280 121),Z2348,(R (R Z3260 u125 125) u128 128)⟩,⟨Z644,(R (R u96 (R Z1658 u94 94) 96) u128 128),Z2472,Z3635⟩,⟨(R u96 Z798 96),(R u101 Z1933 101),(R u37 Z2716 37),Z3926⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4085,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1128 u82 82) u94 94),Z2218,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨⟨(R u90 Z482 90),Z4149,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u96 (R u90 Z1432 90) 96),Z2371,Z3359⟩,⟨Z680,Z1730,(R (R (R Z2562 u54 54) u58 58) u178 178),Z3696⟩,⟨(R u20 Z865 20),(R u101 (R u71 Z1999 71) 101),Z2793,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u20 Z976 20),(R u57 Z2067 57),Z2817⟩,⟨⟨(R u7 Z343 7),(R Z4105 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2276,(R u57 Z3118 57)⟩,⟨Z557,(R (R Z1522 u26 26) u32 32),Z2406,Z3469⟩,⟨(R u7 Z725 7),(R (R Z1840 u44 44) u164 164),(R (R Z2641 u113 113) u116 116),Z3822⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4008,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1051,Z2135,Z2856⟩,⟨⟨(R u1 Z402 1),Z4121,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u96 Z1228 96),Z2333,Z3226⟩,⟨(R Z620 u5 5),(R u96 Z1589 96),Z2437,Z3550⟩,⟨Z765,(R u101 Z1895 101),Z2659,Z3913⟩⟩,⟨⟨⟨Z264,Z4058,Z264,Z264⟩,Z1090,(R Z2169 u122 122),(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z455,Z4137,Z455,Z455⟩,(R (R u90 (R Z1338 u82 82) 90) u122 122),Z2354,Z3318⟩,⟨(R Z651 u69 69),(R u37 (R u1 Z1677 1) 37),(R Z2485 u128 128),Z3645⟩,⟨(R u96 Z803 96),(R u101 Z1937 101),(R u101 Z2736 101),Z3930⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4089,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1139 7),Z2222,(R u121 Z3036 121)⟩,⟨⟨Z494,Z4153,Z494,Z494⟩,Z1447,Z2375,Z3385⟩,⟨Z689,Z1737,(R (R (R Z2567 u54 54) u58 58) u178 178),Z3742⟩,⟨(R u20 Z877 20),Z2023,Z2797,Z3950⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u27 (R u20 Z919 20) 27),Z2030,Z2802⟩,⟨⟨(R u71 Z330 71),Z4094,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),Z2256,(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨(R u27 Z509 27),Z4158,(R u27 Z509 27),(R u27 Z509 27)⟩,(R Z1473 u157 157),Z2382,Z3415⟩,⟨(R Z703 u94 94),Z1773,(R (R (R Z2592 u82 82) u113 113) u122 122),Z3750⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3975,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u20 Z995 20) u28 28) u148 148),Z2086,Z2831⟩,⟨⟨(R u71 Z364 71),(R Z4110 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u20 Z1194 20),(R Z2299 u173 173),(R (R (R (R Z3179 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z573,(R u27 Z1565 27),Z2414,Z3488⟩,⟨(R u71 Z740 71),(R u37 Z1875 37),Z2648,Z3866⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4013,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1060,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z2881 u54 54) u64 64) u184 184)⟩,⟨⟨(R u65 Z422 65),Z4126,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u57 (R u27 Z1251 27) 57),Z2341,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z628,(R u96 Z1638 96),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨(R Z779 u32 32),(R u101 (R Z1904 u69 69) 101),Z2664,Z3919⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4063,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1102 u54 54) u150 150),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨(R u90 Z469 90),Z4142,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u27 Z1355 27),Z2362,Z3323⟩,⟨Z665,Z1712,(R u57 Z2497 57),Z3666⟩,⟨(R u1 Z817 1),Z1958,Z2783,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3959,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z932 27),Z2035,Z2806⟩,⟨⟨Z334,Z4098,Z334,Z334⟩,(R u71 Z1163 71),Z2265,(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R Z540 u91 91),Z4162,(R Z540 u91 91),(R Z540 u91 91)⟩,(R (R Z1497 u94 94) u125 125),Z2388,Z3427⟩,⟨(R u7 Z710 7),(R Z1813 u100 100),Z2606,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3979,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1028,(R u121 Z2102 121),Z2837⟩,⟨⟨(R u71 Z370 71),Z4114,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1206 u32 32),(R u101 Z2313 101),(R (R (R (R Z3184 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z596,(R u27 Z1571 27),Z2424,Z3521⟩,⟨(R u71 Z748 71),(R u37 Z1883 37),Z2652,Z3897⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4051,(R u20 Z161 20),(R u20 Z161 20)⟩,(R Z1073 u69 69),Z2156,Z2888⟩,⟨⟨(R u65 Z430 65),Z4130,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2345,Z3257⟩,⟨Z635,(R (R u96 (R Z1655 u94 94) 96) u128 128),Z2465,Z3613⟩,⟨Z791,(R u37 Z1910 37),Z2700,Z3923⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4082,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1124 u82 82) u94 94),Z2197,(R u121 Z2937 121)⟩,⟨⟨(R u90 Z476 90),Z4146,(R u90 Z476 90),(R u90 Z476 90)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2368,Z3328⟩,⟨(R Z676 u142 142),Z1727,Z2511,Z3690⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1974 7) 37),Z2790,Z3939⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3967,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R (R Z968 u84 84) u91 91),(R Z2059 u100 100),Z2811⟩,⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),(R Z2273 u100 100),(R u57 Z3112 57)⟩,⟨⟨Z547,Z4166,Z547,Z547⟩,Z1510,Z2398,Z3445⟩,⟨(R u7 Z720 7),Z1825,(R (R Z2618 u59 59) u179 179),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4005 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1046 u5 5),Z2122,Z2847⟩,⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u96 Z1222 96),Z2329,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨Z602,(R u96 Z1582 96),Z2432,Z3545⟩,⟨Z758,(R u101 Z1890 101),(R u20 Z2656 20),Z3907⟩⟩,⟨⟨⟨Z247,Z4055,Z247,Z247⟩,Z1081,(R Z2166 u122 122),(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z447,Z4134,Z447,Z447⟩,(R u90 Z1317 90),Z2349,(R (R Z3261 u125 125) u128 128)⟩,⟨(R Z646 u69 69),Z1659,Z2476,Z3639⟩,⟨(R u96 Z800 96),(R u101 Z1934 101),(R u37 Z2719 37),Z3927⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4086,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2219,(R u121 Z3026 121)⟩,⟨⟨(R u90 Z485 90),Z4150,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u96 (R u90 Z1433 90) 96),Z2372,Z3373⟩,⟨Z682,Z1732,(R (R (R Z2563 u54 54) u58 58) u178 178),Z3701⟩,⟨(R u20 Z868 20),(R u101 (R u71 Z2000 71) 101),Z2794,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z982 20),(R u57 Z2070 57),Z2821⟩,⟨⟨(R u7 Z344 7),(R Z4106 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1177,(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R Z1523 u26 26) u32 32),Z2408,Z3470⟩,⟨(R Z728 u143 143),(R (R Z1842 u44 44) u164 164),(R (R Z2642 u113 113) u116 116),Z3823⟩⟩,⟨⟨⟨Z141,Z4009,Z141,Z141⟩,Z1053,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2858⟩,⟨⟨(R Z410 u137 137),Z4122,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1231 u84 84),Z2335,Z3231⟩,⟨(R Z621 u5 5),Z1594,Z2439,Z3598⟩,⟨Z769,(R u101 Z1896 101),(R u20 Z2660 20),Z3914⟩⟩,⟨⟨⟨Z267,Z4059,Z267,Z267⟩,Z1093,Z2170,(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z458,Z4138,Z458,Z458⟩,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z2356,Z3319⟩,⟨Z652,(R u37 (R u1 Z1678 1) 37),(R Z2486 u128 128),Z3651⟩,⟨(R u96 Z804 96),(R u101 Z1938 101),(R u101 Z2742 101),Z3931⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),Z2250,(R u121 Z3037 121)⟩,⟨⟨(R u27 Z496 27),Z4154,(R u27 Z496 27),(R u27 Z496 27)⟩,Z1450,Z2376,Z3386⟩,⟨Z696,Z1755,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3743⟩,⟨(R u20 Z880 20),Z2025,Z2798,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3956,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 (R u20 Z922 20) 27),Z2031,Z2803⟩,⟨⟨(R u71 Z331 71),Z4095,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1151 u151 151),Z2259,(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨(R u27 Z512 27),Z4159,(R u27 Z512 27),(R u27 Z512 27)⟩,Z1490,Z2383,Z3417⟩,⟨(R Z704 u94 94),Z1787,Z2594,Z3752⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3976,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u20 Z996 20) u28 28) u148 148),(R u121 Z2093 121),Z2832⟩,⟨⟨(R u71 Z366 71),(R Z4111 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u20 Z1195 20),(R u101 Z2304 101),(R (R (R (R Z3180 u54 54) u58 58) u64 64) u190 190)⟩,⟨Z585,(R u27 Z1566 27),Z2415,Z3495⟩,⟨(R u71 Z742 71),(R u37 Z1876 37),Z2649,Z3868⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4014,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1064,Z2145,(R (R Z2882 u54 54) u184 184)⟩,⟨⟨(R u65 Z424 65),Z4127,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u57 Z1253 57),Z2342,(R (R Z3237 u59 59) u191 191)⟩,⟨Z629,(R u96 Z1649 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨(R Z782 u32 32),Z1905,(R u20 Z2665 20),Z3920⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4064,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1105,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨⟨Z470,Z4143,Z470,Z470⟩,(R u27 Z1358 27),Z2365,Z3324⟩,⟨Z668,Z1723,(R u57 Z2499 57),Z3668⟩,⟨(R u1 Z821 1),(R u37 (R u7 Z1962 7) 37),Z2784,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z935 27),Z2051,Z2807⟩,⟨⟨(R u7 Z336 7),Z4099,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u71 Z1165 71),Z2268,(R u57 Z3106 57)⟩,⟨⟨(R Z544 u91 91),Z4163,(R Z544 u91 91),(R Z544 u91 91)⟩,(R (R Z1498 u94 94) u125 125),Z2389,Z3430⟩,⟨(R u7 Z713 7),(R Z1814 u100 100),Z2613,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4001,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,(R u121 Z2106 121),Z2839⟩,⟨⟨Z386,Z4115,Z386,Z386⟩,(R u96 Z1210 96),(R u101 Z2317 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z597,(R u27 Z1572 27),Z2427,Z3522⟩,⟨(R u71 Z749 71),(R u37 Z1885 37),Z2653,Z3898⟩⟩,⟨⟨⟨Z163,Z4052,Z163,Z163⟩,(R Z1075 u69 69),Z2158,Z2889⟩,⟨⟨Z440,Z4131,Z440,Z440⟩,(R u121 (R u90 Z1271 90) 121),Z2346,(R (R Z3258 u125 125) u128 128)⟩,⟨Z637,(R (R u96 (R Z1656 u94 94) 96) u128 128),Z2468,Z3632⟩,⟨(R u96 Z794 96),(R (R Z1931 u54 54) u166 166),(R u37 Z2712 37),Z3924⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4083,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1126 u94 94),Z2201,(R u121 Z2938 121)⟩,⟨⟨(R u90 Z478 90),Z4147,(R u90 Z478 90),(R u90 Z478 90)⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2369,Z3351⟩,⟨(R Z677 u142 142),Z1728,Z2541,Z3691⟩,⟨(R u65 Z851 65),(R u101 (R u71 Z1988 71) 101),Z2791,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3968 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u20 Z971 20),(R Z2060 u100 100),Z2813⟩,⟨⟨(R u7 Z341 7),(R Z4103 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),(R Z2274 u100 100),(R u57 Z3116 57)⟩,⟨⟨Z548,Z4167,Z548,Z548⟩,Z1520,Z2401,Z3446⟩,⟨(R u7 Z722 7),Z1831,(R (R Z2619 u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4006,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1049 u5 5),Z2124,Z2850⟩,⟨⟨(R u1 Z396 1),Z4119,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u96 Z1223 96),Z2330,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨Z605,(R u96 Z1583 96),Z2434,Z3546⟩,⟨Z759,(R u101 Z1891 101),(R u20 Z2657 20),Z3908⟩⟩,⟨⟨⟨Z261,Z4056,Z261,Z261⟩,Z1082,(R Z2167 u122 122),(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z451,Z4135,Z451,Z451⟩,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z2351,(R Z3263 u125 125)⟩,⟨(R Z647 u69 69),(R u37 (R u1 Z1666 1) 37),(R Z2482 u128 128),Z3641⟩,⟨(R u96 Z801 96),(R u101 Z1935 101),(R (R Z2722 u54 54) u181 181),Z3928⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4087,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1135 7),Z2220,(R u121 Z3027 121)⟩,⟨⟨(R Z488 u66 66),Z4151,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u90 Z1436 90),Z2373,Z3382⟩,⟨Z685,Z1734,(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨Z871,Z2011,Z2795,(R Z3948 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3972,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R u20 Z991 20) u28 28) u148 148),(R u57 Z2074 57),Z2824⟩,⟨⟨(R Z360 u136 136),(R Z4107 u100 100),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1182,(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1526 u26 26) u32 32),Z2409,Z3472⟩,⟨(R u71 Z733 71),(R (R Z1843 u44 44) u164 164),(R (R Z2643 u113 113) u116 116),Z3824⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4010,(R u20 Z153 20),(R u20 Z153 20)⟩,Z1054,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2859⟩,⟨⟨(R u65 Z415 65),Z4123,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1235,Z2336,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z623 u5 5),Z1595,Z2450,Z3599⟩,⟨Z771,(R u101 Z1898 101),Z2661,(R Z3915 u100 100)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4060,(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R Z1098 u54 54) u150 150),Z2181,(R u57 Z2923 57)⟩,⟨⟨(R Z464 u26 26),Z4139,(R Z464 u26 26),(R Z464 u26 26)⟩,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z2358,Z3320⟩,⟨Z653,(R u101 (R u65 Z1692 65) 101),(R Z2487 u128 128),Z3661⟩,⟨Z806,(R u101 Z1939 101),(R (R Z2748 u113 113) u125 125),Z3932⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4091,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),Z2252,(R u121 Z3039 121)⟩,⟨⟨Z497,Z4155,Z497,Z497⟩,(R Z1469 u157 157),Z2377,Z3388⟩,⟨(R Z699 u94 94),(R (R Z1760 u66 66) u100 100),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3745⟩,⟨Z883,Z2026,Z2799,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z924 20),Z2033,Z2804⟩,⟨⟨(R u71 Z332 71),Z4096,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1158 71),Z2261,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨Z515,Z4160,Z515,Z515⟩,(R (R Z1495 u94 94) u125 125),Z2385,Z3424⟩,⟨Z705,Z1788,Z2600,Z3753⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3977,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1023,(R u121 Z2096 121),Z2833⟩,⟨⟨(R u71 Z368 71),(R Z4112 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1198,(R u101 Z2307 101),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z593,Z1568,Z2418,Z3517⟩,⟨(R u71 Z745 71),(R u37 Z1879 37),Z2650,Z3895⟩⟩,⟨⟨⟨Z159,Z4015,Z159,Z159⟩,Z1067,Z2150,(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u65 Z427 65),Z4128,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u57 Z1254 57),Z2343,Z3255⟩,⟨Z631,(R u96 (R Z1653 u94 94) 96),Z2462,Z3608⟩,⟨(R u96 Z787 96),(R u37 Z1906 37),(R u20 Z2666 20),Z3921⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4079 u100 100),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1106,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨⟨(R u90 Z472 90),Z4144,(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2366,Z3325⟩,⟨Z671,Z1724,(R u57 Z2503 57),Z3670⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1971 7) 37),Z2786,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3964,(R u65 Z32 65),(R u65 Z32 65)⟩,Z956,Z2053,Z2808⟩,⟨⟨(R u7 Z338 7),Z4100,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1167 71),(R Z2270 u100 100),(R u57 Z3110 57)⟩,⟨⟨(R Z545 u91 91),Z4164,(R Z545 u91 91),(R Z545 u91 91)⟩,Z1508,Z2392,Z3441⟩,⟨(R u7 Z714 7),Z1819,(R (R Z2615 u59 59) u179 179),Z3767⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4003,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1041,(R u121 Z2109 121),Z2841⟩,⟨⟨Z387,Z4116,Z387,Z387⟩,Z1212,(R u101 Z2320 101),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨Z598,(R Z1577 u32 32),Z2429,Z3524⟩,⟨(R u71 Z751 71),(R u37 (R Z1888 u5 5) 37),(R u20 Z2654 20),Z3901⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u84 84) u100 100),(R Z4053 u100 100),(R (R (R Z190 u66 66) u84 84) u100 100),(R (R (R Z190 u66 66) u84 84) u100 100)⟩,Z1076,Z2161,Z2895⟩,⟨⟨Z441,Z4132,Z441,Z441⟩,(R u121 Z1279 121),Z2347,(R (R Z3259 u125 125) u128 128)⟩,⟨Z641,(R (R u96 Z1657 96) u128 128),Z2470,Z3633⟩,⟨(R u96 Z796 96),(R u101 Z1932 101),(R u37 Z2714 37),Z3925⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4084,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1127 u82 82) u94 94),Z2217,(R u121 Z2944 121)⟩,⟨⟨Z479,Z4148,Z479,Z479⟩,(R (R (R u27 Z1367 27) u59 59) u155 155),Z2370,Z3352⟩,⟨Z679,Z1729,Z2551,Z3692⟩,⟨(R (R Z859 u82 82) u113 113),(R u101 (R u71 Z1997 71) 101),Z2792,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3969,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z973 20),Z2064,Z2815⟩,⟨⟨(R u7 Z342 7),(R Z4104 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),(R Z2275 u100 100),(R u57 Z3117 57)⟩,⟨Z551,(R (R Z1521 u26 26) u32 32),Z2404,Z3449⟩,⟨(R u7 Z723 7),(R (R Z1839 u44 44) u164 164),Z2638,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4007,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1050,Z2126,Z2855⟩,⟨⟨(R u1 Z398 1),Z4120,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1224,Z2332,Z3211⟩,⟨Z609,(R u96 Z1588 96),Z2435,Z3547⟩,⟨Z762,(R u101 Z1892 101),Z2658,Z3912⟩⟩,⟨⟨⟨Z263,Z4057,Z263,Z263⟩,Z1087,(R Z2168 u122 122),(R Z2909 u128 128)⟩,⟨⟨Z453,Z4136,Z453,Z453⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),Z2353,Z3317⟩,⟨(R Z649 u69 69),(R u37 (R u1 Z1672 1) 37),(R Z2484 u128 128),Z3644⟩,⟨Z802,(R u101 Z1936 101),(R u101 Z2729 101),Z3929⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4088,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1137 7),Z2221,(R u121 Z3028 121)⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,(R u96 Z1439 96),Z2374,Z3384⟩,⟨Z687,Z1735,(R (R (R Z2566 u54 54) u58 58) u178 178),Z3706⟩,⟨(R u20 Z876 20),Z2022,Z2796,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3973,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R (R u20 Z992 20) u28 28) u148 148),(R u57 Z2076 57),Z2829⟩,⟨⟨(R u71 Z362 71),(R Z4108 u100 100),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u20 Z1183 20),(R u37 Z2287 37),Z3158⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1553,Z2411,Z3473⟩,⟨(R u71 Z736 71),(R (R Z1844 u44 44) u164 164),(R (R Z2644 u113 113) u116 116),Z3825⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4011,(R u20 Z155 20),(R u20 Z155 20)⟩,Z1056,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2869⟩,⟨⟨(R u65 Z418 65),Z4124,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2339,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z625 u5 5),(R Z1605 u91 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z773,(R u101 Z1899 101),(R u20 Z2662 20),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z287,Z4061,Z287,Z287⟩,(R (R Z1099 u54 54) u150 150),Z2185,(R u57 Z2924 57)⟩,⟨⟨(R Z465 u26 26),Z4140,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u27 Z1352 27),Z2359,Z3321⟩,⟨Z663,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3663⟩,⟨Z811,(R u101 Z1940 101),Z2780,Z3933⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),Z2253,(R Z3050 u91 91)⟩,⟨⟨(R u27 Z499 27),Z4156,(R u27 Z499 27),(R u27 Z499 27)⟩,(R Z1470 u157 157),Z2379,Z3390⟩,⟨(R Z701 u94 94),(R (R Z1761 u66 66) u100 100),(R (R (R Z2590 u82 82) u113 113) u116 116),Z3746⟩,⟨(R Z889 u26 26),Z2028,Z2800,Z3953⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
