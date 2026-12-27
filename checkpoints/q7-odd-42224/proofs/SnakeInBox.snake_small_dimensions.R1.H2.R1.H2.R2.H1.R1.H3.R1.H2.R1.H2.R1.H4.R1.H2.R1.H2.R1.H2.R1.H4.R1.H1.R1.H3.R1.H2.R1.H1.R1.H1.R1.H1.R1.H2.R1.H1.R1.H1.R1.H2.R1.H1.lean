import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 12953575601) (lf 208915598884972) (lf 17314234372)) (node (lf 10604445847) (lf 5704933395) (lf 3522857) (lf 10604445847)) (node (lf 161631296618535) (lf 139103322218715) (lf 3506533) (lf 161631296618535)) (node (lf 12953493657) (lf 1941613) (lf 138549740404776) (lf 12953493657))) (node (node (lf 110511187435657) (lf 179226167279687) (lf 14093884494345342271550) (lf 110511187435657)) (node (lf 119859250970779) (lf 1761367) (lf 3408193) (lf 119859250970779)) (node (lf 129754989985932) (lf 53332690034775) (lf 3506545) (lf 129754989985932)) (node (lf 11585104751532957909034) (lf 69826572574767) (lf 1753174) (lf 11585104751532957909034))) (node (node (lf 3288604689) (lf 1786060) (lf 3514795) (lf 3288604689)) (node (lf 12819112095) (lf 136903762043033) (lf 3260747) (lf 12819112095)) (node (lf 35737416572945) (lf 1843297) (lf 3391869) (lf 35737416572945)) (node (lf 139101174472885) (lf 1085497268139327664) (lf 139650862661696) (lf 139101174472885))) (node (node (lf 29138736029701) (lf 8707854109071898083468) (lf 3277079) (lf 29138736029701)) (node (lf 15100813471) (lf 6376087579) (lf 3539287) (lf 15100813471)) (node (lf 106114751733905) (lf 23891640388) (lf 109961363914776) (lf 106114751733905)) (node (lf 106115691405487) (lf 25233924214) (lf 106115691405487) (lf 106115691405487)))) (node (node (node (lf 4630683653) (lf 5167980613) (lf 16980476124) (lf 4630683653)) (node (lf 1261021641035644936) (lf 51132995624981) (lf 3244337) (lf 1261021641035644936)) (node (lf 26940786647049) (lf 16980353243) (lf 3424615) (lf 26940786647049)) (node (lf 16711590041) (lf 8389533805) (lf 105565196386356) (lf 16711590041))) (node (node (lf 147339658502148) (lf 1646665) (lf 17114579134) (lf 147339658502148)) (node (lf 846764701211852940) (lf 122060287959238) (lf 3522881) (lf 846764701211852940)) (node (lf 4228259887) (lf 69825498701855) (lf 3424627) (lf 4228259887)) (node (lf 12752224443) (lf 13503584177088541573166) (lf 2064508) (lf 12752224443))) (node (node (lf 10805715081) (lf 7315529805) (lf 3244301) (lf 10805715081)) (node (lf 14966579351) (lf 136903762026697) (lf 3342673) (lf 14966579351)) (node (lf 11879702697) (lf 1585320401457348640) (lf 3506557) (lf 11879702697)) (node (lf 16980091061) (lf 1007699) (lf 131955623329876) (lf 16980091061))) (node (node (lf 10182981044251920580612) (lf 62127843385361) (lf 3522841) (lf 10182981044251920580612)) (node (lf 12953329817) (lf 122060556427418) (lf 3211615) (lf 12953329817)) (node (lf 3557187603) (lf 195720318058532) (lf 136349643374616) (lf 3557187603)) (node (lf 140200686117023) (lf 16712007896) (lf 140200686117023) (lf 140200686117023)))) (node (node (node (lf 40134925950981) (lf 5704884293) (lf 139104060407996) (lf 40134925950981)) (node (lf 10805780631) (lf 1531274456545771540) (lf 3473717) (lf 10805780631)) (node (lf 1333091880732491784) (lf 15101305037) (lf 3244399) (lf 1333091880732491784)) (node (lf 16711491737) (lf 16980517101) (lf 123157382692916) (lf 16711491737))) (node (node (lf 1302673) (lf 1477220814650114056) (lf 3227907) (lf 1302673)) (node (lf 2214846491) (lf 123709622509781) (lf 3342663) (lf 2214846491)) (node (lf 7449468967) (lf 12913153249393756520478) (lf 3424633) (lf 7449468967)) (node (lf 12953559227) (lf 62129856946257) (lf 138550948364346) (lf 12953559227))) (node (node (lf 1543675923) (lf 14027432133) (lf 3260687) (lf 1543675923)) (node (lf 35736342700049) (lf 123709622395033) (lf 3473749) (lf 35736342700049)) (node (lf 132503030849705) (lf 123709622460577) (lf 3408255) (lf 132503030849705)) (node (lf 35738356244527) (lf 8523817079) (lf 131956428636256) (lf 35738356244527))) (node (node (lf 14295670933) (lf 12396716473473078755344) (lf 3326241) (lf 14295670933)) (node (lf 15101075617) (lf 68725718605909) (lf 3342687) (lf 15101075617)) (node (lf 169328347856932) (lf 136905372803273) (lf 102265856147496) (lf 169328347856932)) (node (lf 1144019871287591070) (lf 8389615675) (lf 1144019871287591070) (lf 1144019871287591070)))) (node (node (node (lf 40134926082057) (lf 13691846853) (lf 14093884496544902529118) (lf 40134926082057)) (node (lf 1270064574955216914) (lf 990910679573102740) (lf 3522875) (lf 1270064574955216914)) (node (lf 12617908364) (lf 16980353237) (lf 3408241) (lf 12617908364)) (node (lf 136352328122520) (lf 7584211051) (lf 1523770) (lf 136352328122520))) (node (node (lf 1187857) (lf 8560262142083443769540) (lf 3350935) (lf 1187857)) (node (lf 6375596059) (lf 123709622509769) (lf 3490121) (lf 6375596059)) (node (lf 1450033) (lf 140202833862871) (lf 3539321) (lf 1450033)) (node (lf 1548475) (lf 1657386792527724592) (lf 123158187999296) (lf 1548475))) (node (node (lf 1220629) (lf 15906480325) (lf 3178773) (lf 1220629)) (node (lf 10625756950164884619280) (lf 1794139) (lf 3408215) (lf 10625756950164884619280)) (node (lf 16174686377) (lf 1013431976714698912) (lf 98966247473176) (lf 16174686377)) (node (lf 69823350956063) (lf 8523800663) (lf 69823350956063) (lf 69823350956063))) (node (node (lf 47830433718291) (lf 132505178546321) (lf 3375401) (lf 47830433718291)) (node (lf 3557105701) (lf 12839366271999406669900) (lf 3375461) (lf 3557105701)) (node (lf 169328347742228) (lf 136355079848104) (lf 117659019165736) (lf 169328347742228)) (node (lf 175926223028272) (lf 8255135803) (lf 175926223028272) (lf 175926223028272))))) (node (node (node (node (lf 2483101701) (lf 12953575585) (lf 208915598884956) (lf 2483101701)) (node (lf 1253401) (lf 6107619411) (lf 3195179) (lf 1253401)) (node (lf 1384489) (lf 15101305051) (lf 3539301) (lf 1384489)) (node (lf 16711688373) (lf 7584194667) (lf 139649252048936) (lf 16711688373))) (node (node (lf 110512261177481) (lf 14362935495) (lf 140203773386943) (lf 110512261177481)) (node (lf 10805797013) (lf 12618104422856248672326) (lf 3440961) (lf 10805797013)) (node (lf 1433647) (lf 69825498701915) (lf 3539313) (lf 1433647)) (node (lf 11585104751532957909018) (lf 8523735147) (lf 1835104) (lf 11585104751532957909018))) (node (node (lf 5436088337) (lf 1679437) (lf 3547567) (lf 5436088337)) (node (lf 12819095707) (lf 123709622493385) (lf 3293515) (lf 12819095707)) (node (lf 62126769446953) (lf 53332690051153) (lf 3416479) (lf 62126769446953)) (node (lf 1581245) (lf 1007735) (lf 117661166649416) (lf 1581245))) (node (node (lf 46730922074117) (lf 1712209) (lf 3408153) (lf 46730922074117)) (node (lf 123705863954585) (lf 14967087323) (lf 3178845) (lf 123705863954585)) (node (lf 132504104607889) (lf 23891640356) (lf 116558433779736) (lf 132504104607889)) (node (lf 106115691405471) (lf 25233924214) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 4630814725) (lf 5704851525) (lf 16980476092) (lf 4630814725)) (node (lf 1261025489527685128) (lf 46734814781461) (lf 3375413) (lf 1261025489527685128)) (node (lf 1333091880732508196) (lf 123709890928845) (lf 3457383) (lf 1333091880732508196)) (node (lf 12953395353) (lf 68727060930637) (lf 109963242962996) (lf 12953395353))) (node (node (lf 1187981) (lf 44535120453701) (lf 140203706269886) (lf 1187981)) (node (lf 990895282853200020) (lf 999917878962077846) (lf 3547567) (lf 990895282853200020)) (node (lf 7449485359) (lf 69825364451415) (lf 3252619) (lf 7449485359)) (node (lf 104466222637210) (lf 140203907735727) (lf 2080894) (lf 104466222637210))) (node (node (lf 11879456905) (lf 6241755205) (lf 3162383) (lf 11879456905)) (node (lf 1318945) (lf 119311307448473) (lf 3375445) (lf 1318945)) (node (lf 12953460911) (lf 1585320401457250336) (lf 3539325) (lf 12953460911)) (node (lf 16980091061) (lf 1007667) (lf 138552693194836) (lf 16980091061))) (node (node (lf 12147957909) (lf 62128917192721) (lf 3244315) (lf 12147957909)) (node (lf 15100813465) (lf 1810525) (lf 3244383) (lf 15100813465)) (node (lf 3959840787) (lf 196820501119046) (lf 138548666662936) (lf 3959840787)) (node (lf 140200551866543) (lf 8523849851) (lf 140200551866543) (lf 140200551866543)))) (node (node (node (lf 22541666230281) (lf 5704818693) (lf 139104060407996) (lf 22541666230281)) (node (lf 14563877013) (lf 1531270608053633044) (lf 3506485) (lf 14563877013)) (node (lf 11879653513) (lf 16980386013) (lf 3285391) (lf 11879653513)) (node (lf 105565197238424) (lf 16175177933) (lf 131953475846196) (lf 105565197238424))) (node (node (lf 1433745) (lf 1477224663142154248) (lf 3252619) (lf 1433745)) (node (lf 2214846487) (lf 119311441764553) (lf 3375433) (lf 2214846487)) (node (lf 7449600047) (lf 12913288357932669026334) (lf 3449251) (lf 7449600047)) (node (lf 12685107381) (lf 1657386792662171728) (lf 139650460008506) (lf 12685107381))) (node (node (lf 1812111379) (lf 14832771277) (lf 3293455) (lf 1812111379)) (node (lf 53328528744465) (lf 136904298930329) (lf 3490133) (lf 53328528744465)) (node (lf 132504104607919) (lf 1013431976714764496) (lf 3441023) (lf 132504104607919)) (node (lf 35738356244511) (lf 991351) (lf 138553498501216) (lf 35738356244511))) (node (node (lf 116560313385109) (lf 132506252353741) (lf 3211559) (lf 116560313385109)) (node (lf 123705863905425) (lf 68725987057749) (lf 3408225) (lf 123705863905425)) (node (lf 169328347856916) (lf 136905372803241) (lf 105564391079976) (lf 169328347856916)) (node (lf 1581121) (lf 8523833451) (lf 1581121) (lf 1581121)))) (node (node (node (lf 9740061028098951421956) (lf 14228750533) (lf 14093884496544902529086) (lf 9740061028098951421956)) (node (lf 12550660251) (lf 120960776315028) (lf 3326271) (lf 12550660251)) (node (lf 15839232176) (lf 16980353229) (lf 3441009) (lf 15839232176)) (node (lf 1116998272785121432) (lf 69826572574827) (lf 1572928) (lf 1116998272785121432))) (node (node (lf 2214731785) (lf 8560262142083443769480) (lf 3416479) (lf 2214731785)) (node (lf 4228112407) (lf 136904298930391) (lf 3539273) (lf 4228112407)) (node (lf 35737416622121) (lf 140202833862815) (lf 3187075) (lf 35737416622121)) (node (lf 16980091067) (lf 132507192074449) (lf 131954281152576) (lf 16980091067))) (node (node (lf 29138736029715) (lf 13758931085) (lf 3227925) (lf 29138736029715)) (node (lf 10625756967207516225552) (lf 6376104027) (lf 3424599) (lf 10625756967207516225552)) (node (lf 12953460881) (lf 1013431976446263456) (lf 1245208) (lf 12953460881)) (node (lf 69823216705583) (lf 974935) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 47830836387863) (lf 132506252353681) (lf 3408169) (lf 47830836387863)) (node (lf 2751766533) (lf 12839492374438441861196) (lf 3391845) (lf 2751766533)) (node (lf 12685058197) (lf 7449976939) (lf 123156577386536) (lf 12685058197)) (node (lf 175926223028256) (lf 2072701) (lf 175926223028256) (lf 175926223028256))))) (node (node (node (node (lf 4630585349) (lf 869299194305052832) (lf 1711436586065690716) (lf 4630585349)) (node (lf 10330320810210796666888) (lf 5839151123) (lf 3309867) (lf 10330320810210796666888)) (node (lf 26940786663461) (lf 139103053766869) (lf 3359079) (lf 26940786663461)) (node (lf 12148088985) (lf 68727060930667) (lf 1474612) (lf 12148088985))) (node (node (lf 110512261243017) (lf 1638599) (lf 17114710238) (lf 110512261243017)) (node (lf 14832328853) (lf 12618104422856248672278) (lf 3473729) (lf 14832328853)) (node (lf 3288719403) (lf 69825498701911) (lf 3359091) (lf 3288719403)) (node (lf 11585104751532957843482) (lf 69826438324271) (lf 1966192) (lf 11585104751532957843482))) (node (node (lf 5436219409) (lf 5436448837) (lf 3227913) (lf 5436219409)) (node (lf 14966579355) (lf 136904298930389) (lf 3342667) (lf 14966579355)) (node (lf 62126769446929) (lf 53332690051105) (lf 3441021) (lf 62126769446929)) (node (lf 16980123837) (lf 974931) (lf 131954818023496) (lf 16980123837))) (node (node (lf 46732801155093) (lf 62128917192777) (lf 3424537) (lf 46732801155093)) (node (lf 123708011454623) (lf 14832853147) (lf 3244381) (lf 123708011454623)) (node (lf 8855301943827497287824) (lf 23891312676) (lf 117657945423896) (lf 8855301943827497287824)) (node (lf 140200686117051) (lf 25233924214) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 1122313) (lf 46734143692805) (lf 16980345020) (lf 1122313)) (node (lf 1261025489527668744) (lf 51132995510293) (lf 3391797) (lf 1261025489527668744)) (node (lf 1333088032240467976) (lf 139103322218709) (lf 3506535) (lf 1333088032240467976)) (node (lf 16711688361) (lf 8389501005) (lf 116560312827956) (lf 16711688361))) (node (node (lf 1679501) (lf 40136939708425) (lf 3162371) (lf 1679501)) (node (lf 990895282853200012) (lf 118761685827734) (lf 3178821) (lf 990895282853200012)) (node (lf 7449468971) (lf 52232909938719) (lf 3375481) (lf 7449468971)) (node (lf 12617998490) (lf 16108085422) (lf 105565599039546) (lf 12617998490))) (node (node (lf 11879587985) (lf 7315497029) (lf 3211535) (lf 11879587985)) (node (lf 35736342749209) (lf 136903762026649) (lf 3391829) (lf 35736342749209)) (node (lf 16174686383) (lf 1585320401323032608) (lf 3359103) (lf 16174686383)) (node (lf 2072765) (lf 679987) (lf 123159664394326) (lf 2072765))) (node (node (lf 14295441557) (lf 12396644407632368042000) (lf 3326235) (lf 14295441557)) (node (lf 12953329809) (lf 53332555817045) (lf 3277151) (lf 12953329809)) (node (lf 1482805) (lf 196820501119014) (lf 98967321215016) (lf 1482805)) (node (lf 140200551866527) (lf 8389615723) (lf 140200551866527) (lf 140200551866527)))) (node (node (node (lf 40133852274697) (lf 11953868503918762827780) (lf 2089087) (lf 40133852274697)) (node (lf 14563942553) (lf 1531274456545656852) (lf 3522869) (lf 14563942553)) (node (lf 127555161366664) (lf 139103053717709) (lf 3309935) (lf 127555161366664)) (node (lf 136352328220840) (lf 16980484301) (lf 138550545711156) (lf 136352328220840))) (node (node (lf 1433759) (lf 1477224663142137864) (lf 3285391) (lf 1433759)) (node (lf 4228128799) (lf 136903762043093) (lf 3408201) (lf 4228128799)) (node (lf 12819243183) (lf 123710025195735) (lf 3473785) (lf 12819243183)) (node (lf 12685107381) (lf 1657386792662171696) (lf 109964048269376) (lf 12685107381))) (node (node (lf 3422724115) (lf 15906513101) (lf 3326223) (lf 3422724115)) (node (lf 53330676293657) (lf 136903761928345) (lf 3539285) (lf 53330676293657)) (node (lf 12953460905) (lf 8302034753247350751392) (lf 3539327) (lf 12953460905)) (node (lf 69823350956091) (lf 8121147479) (lf 138554572243056) (lf 69823350956091))) (node (node (lf 1237015) (lf 132506252353737) (lf 3227943) (lf 1237015)) (node (lf 123708011454609) (lf 68725987057741) (lf 3490145) (lf 123708011454609)) (node (lf 1387137825643986964) (lf 132506789159081) (lf 109962437656616) (lf 1387137825643986964)) (node (lf 35738356162593) (lf 8523833435) (lf 35738356162593) (lf 35738356162593)))) (node (node (node (lf 9740205143287027277828) (lf 1630279) (lf 14093884496544902398014) (lf 9740205143287027277828)) (node (lf 14698143899) (lf 118761551593620) (lf 3350935) (lf 14698143899)) (node (lf 129754989985932) (lf 9298167940976811344076) (lf 3457393) (lf 129754989985932)) (node (lf 1531963) (lf 8523751535) (lf 1638472) (lf 1531963))) (node (node (lf 3288473609) (lf 8560262142083443753096) (lf 3449251) (lf 3288473609)) (node (lf 6375596055) (lf 123709622509721) (lf 3195211) (lf 6375596055)) (node (lf 62125695688745) (lf 140202699612375) (lf 3219847) (lf 62125695688745)) (node (lf 16980091067) (lf 1085498367919390896) (lf 136352327729216) (lf 16980091067))) (node (node (lf 46730922074131) (lf 15906611405) (lf 3211543) (lf 46730922074131)) (node (lf 10805829785) (lf 6241869907) (lf 3473751) (lf 10805829785)) (node (lf 16174817457) (lf 1013430876934635680) (lf 102264782405656) (lf 16174817457)) (node (lf 69823216705567) (lf 2039929) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 1252017190694215698) (lf 5839167571) (lf 3424553) (lf 1252017190694215698)) (node (lf 3557072901) (lf 12839492372788973043788) (lf 3424613) (lf 3557072901)) (node (lf 12617949332) (lf 7315742763) (lf 131952670539816) (lf 12617949332)) (node (lf 1441187619047604256) (lf 68727732019293) (lf 1441187619047604256) (lf 1441187619047604256))))) (node (node (node (node (lf 2483200005) (lf 1613893) (lf 208915598770268) (lf 2483200005)) (node (lf 1261025489527685140) (lf 1744981) (lf 3178801) (lf 1261025489527685140)) (node (lf 22542605918217) (lf 14832853205) (lf 3408231) (lf 22542605918217)) (node (lf 16711590057) (lf 8389501035) (lf 102266661453876) (lf 16711590057))) (node (node (lf 92369178460297) (lf 1753287) (lf 17114710206) (lf 92369178460297)) (node (lf 14832279693) (lf 12618104419007622332438) (lf 3506497) (lf 14832279693)) (node (lf 3288719399) (lf 53332690001951) (lf 3391859) (lf 3288719399)) (node (lf 11585104749883086422042) (lf 8523735087) (lf 2031736) (lf 11585104749883086422042))) (node (node (lf 82209907429036952849055752) (lf 6241787981) (lf 3326217) (lf 82209907429036952849055752)) (node (lf 12819095703) (lf 123709622493337) (lf 3178833) (lf 12819095703)) (node (lf 11216124826914795094032) (lf 1585320401457348688) (lf 3473789) (lf 11216124826914795094032)) (node (lf 1548469) (lf 974899) (lf 138551887888456) (lf 1548469))) (node (node (lf 46732801122309) (lf 53331750363153) (lf 3490073) (lf 46732801122309)) (node (lf 10805780625) (lf 14967070875) (lf 3277149) (lf 10805780625)) (node (lf 3959857203) (lf 195720318058532) (lf 131951596797976) (lf 3959857203)) (node (lf 140200686117039) (lf 3080313) (lf 140200686117039) (lf 140200686117039)))) (node (node (node (lf 22541666164741) (lf 4899512325) (lf 139104060407996) (lf 22541666164741)) (node (lf 10268893333) (lf 1531274456545771588) (lf 3424565) (lf 10268893333)) (node (lf 1333091880732508168) (lf 15101305045) (lf 3539303) (lf 1333091880732508168)) (node (lf 16711688345) (lf 139104396091597) (lf 117659824472116) (lf 16711688345))) (node (node (lf 148437157003280) (lf 1477224663142154308) (lf 3195139) (lf 148437157003280)) (node (lf 990895282853150860) (lf 122060220711062) (lf 3227973) (lf 990895282853150860)) (node (lf 4228243495) (lf 69825364418591) (lf 3408249) (lf 4228243495)) (node (lf 12953559227) (lf 1974385) (lf 131953878499386) (lf 12953559227))) (node (node (lf 7674638256168252833928) (lf 7315628109) (lf 3244303) (lf 7674638256168252833928)) (node (lf 53330676293663) (lf 136904298930377) (lf 3424597) (lf 53330676293663)) (node (lf 106114751783081) (lf 123710025179345) (lf 3383707) (lf 106114751783081)) (node (lf 1564735) (lf 1666398940255895602) (lf 139652339056726) (lf 1564735))) (node (node (lf 117110136316053) (lf 12396716465226405969936) (lf 3178785) (lf 117110136316053)) (node (lf 15100813457) (lf 68725987057755) (lf 3318163) (lf 15100813457)) (node (lf 29140480991253) (lf 196820500791334) (lf 1376296) (lf 29140480991253)) (node (lf 864796144299262110) (lf 8389615707) (lf 864796144299262110) (lf 864796144299262110)))) (node (node (node (lf 40134926016521) (lf 117111747322053) (lf 69826975096895) (lf 40134926016521)) (node (lf 1269787) (lf 120960776315076) (lf 3359035) (lf 1269787)) (node (lf 163834346455083) (lf 14832804045) (lf 3375473) (lf 163834346455083)) (node (lf 136351522816152) (lf 1957999) (lf 139650057355316) (lf 136351522816152))) (node (node (lf 11678236816) (lf 119310502125765) (lf 3326211) (lf 11678236816)) (node (lf 6375612447) (lf 119311441764505) (lf 3457353) (lf 6375612447)) (node (lf 16040583343) (lf 140202833862875) (lf 3506553) (lf 16040583343)) (node (lf 139100906021045) (lf 1657386792661942320) (lf 117660629778496) (lf 139100906021045))) (node (node (lf 5570207763) (lf 14832738501) (lf 3457297) (lf 5570207763)) (node (lf 53330676293649) (lf 9150562459341049888920) (lf 3359063) (lf 53330676293649)) (node (lf 11879653521) (lf 1013431976714764448) (lf 92369177608216) (lf 11879653521)) (node (lf 69823350956079) (lf 1040503) (lf 138555109113976) (lf 69823350956079))) (node (node (lf 17044108140563) (lf 123709085524113) (lf 3309863) (lf 17044108140563)) (node (lf 29139809902597) (lf 68725718556749) (lf 3514795) (lf 29139809902597)) (node (lf 1387137825643986964) (lf 136904835670185) (lf 116559507521576) (lf 1387137825643986964)) (node (lf 1441187619047604256) (lf 8523833403) (lf 1441187619047604256) (lf 1441187619047604256)))) (node (node (node (lf 92919001391241) (lf 5839069255) (lf 14093884496544365527102) (lf 92919001391241)) (node (lf 14698373275) (lf 120960574849172) (lf 3375425) (lf 14698373275)) (node (lf 15839232140) (lf 1826911) (lf 3482023) (lf 15839232140)) (node (lf 11584834533905444192282) (lf 7584210991) (lf 1736788) (lf 11584834533905444192282))) (node (node (lf 5435957257) (lf 181426532859980) (lf 3482023) (lf 5435957257)) (node (lf 6375858207) (lf 136903762043081) (lf 3244363) (lf 6375858207)) (node (lf 62126769446959) (lf 140202699612319) (lf 3375485) (lf 62126769446959)) (node (lf 12953559221) (lf 1085498367650955440) (lf 138551351017536) (lf 12953559221))) (node (node (lf 46732801122323) (lf 14832738445) (lf 3227927) (lf 46732801122323)) (node (lf 12953329823) (lf 6241869851) (lf 3490135) (lf 12953329823)) (node (lf 16174686353) (lf 7315431461) (lf 105563317338136) (lf 16174686353)) (node (lf 11732696719070832476190) (lf 25233924214) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 1252047977422446610) (lf 6107603027) (lf 3457321) (lf 1252047977422446610)) (node (lf 3154452519) (lf 123709890978005) (lf 3457381) (lf 3154452519)) (node (lf 12953493673) (lf 7449960491) (lf 136350717116456) (lf 12953493673)) (node (lf 175926222913568) (lf 1711436586065690716) (lf 175926222913568) (lf 175926222913568))))))
set_option maxRecDepth 524288 in
private def p2287717 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9e61fd8287038603b40ad802b04f202a4172831d04ba0482289c3eb07120ffa027c59b05d6070c314804f0a26052c2a087278c6200da289c59b07f60a1c31481c305d6097c2a044518a2611422a0c5990a8219ca314c72d009f0fec14381c301d2056c010802b009e094c18e82e501520f4c13cc62907c5008e31c873905d61cdc393827907ba05b4011819684f318e417582790e6e1ce60ae83d307f60a1c17583e30a6214cc2a286730b32070c12f46298a5e150c26685310a6615141758059014e0a441e48629024109e60ae80ed04f11cde0f086830e521cd61e885aa8e6718c40a947278e4e008439680e90e630574397c1c304091c9e074815d038609e4396820484bf1c9c12f825d06391cb60f083d30e570bac394c3e30a6214cc2a286730b311aae355867284bf1c9c18e825f02391c9e17281aa8e4b0f542d0427984f218b2321c54f0c851c4615c87108e470eac2154721871217ba38fc35f02e11c7614583648e370bac382471984161c3a37fc3eb0dfd1c5e1e0871584ba0902388c3390e220d6a389c1e5036206ac102809b02a5058619c82a8829f05840a7471184ee1c422f7c5ef080d007e00f804e8e231a0c214470f8a6214bc29985430a8a1334386c40307920a3a2a0c5410e17150c29783e68e1309f4153470784ca0ee2382c3eb07a21c0e2f784028e030f341e286008dfb1bf4300817307861bfe24786ab08051bf61e385ef0d311bee141832105451be62a283fe8def0fac20e442d8a7610b400044af8a5612ba222c52b088911e630884788deb05cc319c63305211316262823e8de70dc4378c2cf07d1119e233808c8cff0acc33f446788ce13dc24981728ddf099c11946ed871211641f346eb89fe0d8a374c27d04160a4c26883608dcf0bcc14846e587920a42371c20b06c11b860ba866b879a0a4223fc66b08fd1b7e34d82908dbb100431d83b88db7087c1b746d982b6052c01b466f86c213fe33784fe88d30e2420044658a661192221c44308d11136226802e8c6f18dc04646d7843e0daa062c0c501411b56016811e887710ec250443f887e11fa369c02f098e14ec22544fb8a5a0f9221dc43b09f519d61ef85eb8bd60d8a23ec47d0221182e33a83e688fb182c23e44bf897e08fa006c00d02211b4606a80868d9f082c33246cd84160a52365c01901191b260e2840e8d8f019414946c587a60f922ffc5ff07cd13062738435847e10d426046c180320f9c36080888d870f9c04386c18a6e1afe27b84668d7b182c23244fb89f60d8a35dc0d50c9a10022f4c3e70bd205c235cc305053d1ade032817889af153c26b46b5871217c222cc5ed08010cd60008069085a14ec22c4163866a0aa20a9c16302a600da359c3d107c11ac629e842e8d5f0fac20046ad89a61002355c5330a891aa61bd83608d4f09f415246a5846200fc117442180ca05cc1e68292883f10841e1841e8d470fdc0d046a187961a7e1b2869d8c0a05c20a8c3ab02a20efa34dc545099f14cc26746998796100a25ec4bd047d1a5e038867e8d2b0e04204469388761334149417782ce05da348c1eb03da00da347c3390851078e036867e83c307840f1468d864a10720a4c149006d1a2e18c8689837a103227ec1eb035110f621e84fd06c91a1e1b883e88d0b072c206468383ce07a401b46818c660a4a33fc319053519f631981768cf70d9427f843f092205e233cc1c5081919de0e4817c88270e44209464987aa0f8a246c6490919197e32f85348ceb14c421e84a303fd192621d8648895312a40ff467387e2100a338c3c9080519be28f85468c4f189c0ba41e383c600da268c4ff0a3e1342336c135018200da335c43f092119a61e9862e8bd717ac27d414f829e00da333c54309f5199613e82928c4b0e4420544a98c4a12a2331c1c508151986175829a8cbf10fc27f83648c5f0d9431784fa8cbb179c25044838a7a120a32dc2750475196629984fc838307042064657887a133c14a4367887a13f41b3425784ae086232ac02f047e113429e84bc8ca70c3c14d465186321032327c31f0851193630c81fe89eb13dc27a464b869215042a184f28c9312840ff463b8c2e146228bc6470a2d153631d854c8a1314cc28446478a9e1532322c5330a61190e282836c8c831844296463f813e0ba226dc53309b518f61c0840a8c77153c24f463986220c0c12044958886125231bc48d0a86118a31ac381080118ce22084928a4b14941e74631813606aa258c07102f906d60da817c88ab12c421cc02f08721152317c43b0a5e0f82316c02b009d18ae0ae82048c530e042024627892a18961f284430a71188e0b3862181f205c230fc0d503f5134e2fa854488831104269461d82ce05ca30dc0d503f6100c30cc4a10c2f150c2a0461584f60d62309c4f90c23153c282460f87ca18360fd85310c1714cc2514609800200bc217853d089910ce0008431886610c2303c17106c6181624886038a3e13fa300c3e50bff14bc21d848d02e517f60b381708bf7110c25445f98a8613322fbc001047e10c429584be8beb10f424745f387e2100221bc001087210da2f8c4010bdf0f842f6c5410bd7150c29745e98a5e179e2a1848c8bcb0104243c02f028e112c29d84868bc706e408e45e181de038401b45df838603c410245dd8756109a2edc20b051d1766184831b0481) (q (ReplayFast.packedGroup 6 0x1c7426280fb086d1016202866c8c3709d4236c2cf06b902660d081a306fa026423684c4832f09fc17881970805170615d86b085130bcc14483fe820b0f5c1da810506d90b5e179861a8513195c2a241978a8a133c14740db85020a4a007c00f0b3102ce1f3852f0c2e19cc1e98288801f003c1ee8196801f003c2ad40b1816602f41a440a183a602c40fd400f801e167a03ac2dd08a5003e3a7807501b60e241f3852f0c2e003c1f880db08060e341c382f100c601742fb400f81b60e341c3800f07ce14bc2fc829104fe028425f400f81b60e341c383f105e60bc40df83e70a5e1e2c2fc8539088607cc00782d6816302c40d142d78f2616942d585a30b3a18ac0f387970f0101d61f3852f0c2e1d3c1f88075080502863c685f905221e2c140843280eb1d3c17b82f105e602841f8807505ae17041c384bf0f1a003a360c2f705e2195203ac74f05e602841c482d70b7616e40e3879b00e90b5e1f385390bf61e9c3b6876f05ee0bc41c3865481430f9c29786170be61d3a03ac3e70a6e12e41ee80a106b20d5c131827505ae16d400c86c1046601d410e82ae81430cdc19d8241005a02823d4c06507ce14e424a80f902f11e5609d81d703f11e4e10586c10d960a4c05987628f17199c10980fb06c91d663b6876f0f4e1874226805b00c210ba238c78b034111661c3840081b711641f3400f897e0f441f3853908861204296800f0026023402080da866309fc14740db8f2a1d64219400f895613a4262847107ce1e4c1e88539088614b4323865501b6076c361808d083a003c19880790bed1e9e0a087a581a207fa260c61708d10e6e1cd841a85f3130417c47a381a212323d0c60d0d651e7e0ea860e8f3b0514254479b80b205f23ccc0d1089d1e5e19d8337006e00ac0504795801e03ec08847938a72110c296864707a200d21bfc37f022d138e271841c8f2303540ff478f805a09823c6c05d00c610ca3c5c16b08651e261da83b902621b4e369826c8f0f07543c2c14303f11e0e139835885730ae4358478184ea0d623bfc39504811df60e784268ef713dc25f477982d203dc21987428eef059c0d1477582d60a04229477389da0bea3b8c10b0006043a176c2ed069104f609e812f0266042c1af83b489db0a44125829285f710d427382fa89c71d9c225845109c613b4198827d0cca0a4412582fa8edf03340e981fa8edb04ec0e881f8806b0fdc3b08035010d1dae1f18539092a18742c24769819a02f4043476784fe0b6c148475982d61d623b2c4950cd91d8e13e82810003000403f403587ee02f401a4761816a02dc20e475f809e036a3aec3f7065200d23adc3f703b60e8420d4759850214923abc4b706d51d1e03287468eab075420e473383aa1cca3a9c0fd06c91d4610582928e9f1cfc2d445218e7a15340fd43838a420eda0eec27f05da0a420b2c39b07060ed201ac1dd083900c601a803102c9145e28b83b48e9b19740b8450186ca140c2808495088205d41e686c68e8f18740ea87468e970e043a4c0f906c51236246861c8e8f19740fd4745839a104220fc49f0c8e107a3a1c1d703b2113a3a0c73b04611cfe0e6840c8e7b0fdc0ea868c8a4313d4290473b896a1ce633383648e6f0fdc346473387ee1ca2396c20706c91cae1fb81d503f21534394462981ae03dc314468d87b21a32394c3d7073a106a2a1c3710a3d14f610583648a770714209453380320442295c281052114a615d83e88a4f01940b9451f857e0fa2050c0a10159147609f83850ca9142e1f5852d0a7214bc32385fb0c2e1bdc0fd81f9080602dc16d8331008213c621c84f089ef05a421944ef84ba096414f44bd871215f224ec433071a12fa24dc49d093511c624e847088db12742364447893a111a11fc4ef047d00be277802e88eb14ac23a445f8a56117a22dc52b08b512ae29e84bc885f14f4217444b8a76112a240c4ab09010f3e29983ce88a7150c22944df89ee137a25cc4f70971011e28f80468987147c28e44b78a3e142a22bc51f096d0f3e29483ce88a7149c1e7423f898608fa023c457008d00be229802e8897112c017444f889e00ba358c33906ad1146228802e80030004358845c8a630f8c29885330a8a1c9e17984028e2305a4385c0f7086519b6032861c885f10bc000407380e607822a7c381023511661f8845884bf0bcc12f44998956126224bc54f092d0136026866c80e700ac03946df866e10a2144c1670c020a241f8816707c61494296407380e602ba0a6c15f029a00da355c61d0cd7122c292c54f0a4918a602f860888d706e40d4443181320004218846a8bbf191c29645db837204622a0c2e3085114163358172899b1b7c201448f8a9e14141b544058d56123a13cc0f90aad094e129825d0779097e1f285ed0809008e31c802283630cbc1958654829707940d887328047052c011859d078a0bac2ed870b0999052e0a5872a809f013c017422b868e08ac151414b8b36097c0ad814b038609e4393446f8056046212fc59b07f60a1c0e1825f04f309e40f0404f889614ec23740238b36013c2a080e900461c94388873480470bac39480230403052c0ad820103861c9a011c0230bbd16ce1ce836c8a270fac201402380460bac1f185310a66151433986290d0607842d785130b6518a60748277004218b2027c04f0a830bac2ad80650df9) (ReplayFast.packedGroup 6 0x10ae10b8317052d10163e6840a863b0f0c200431b889a00bc21785150ee2050c1d44017802e1bba171c5e70c2e1a640b942538372027c0d64251807a0232101c4ad02e9054e03282908297017429540a98bd60f9a011c14b040606a42cc80a90b0a059c0a580df02a62044011853b0b521ee412885a702360e0420085450c8a1acc2ee42518296037c0a9818d0ade03e40b884910c061d2c08d40a9905e16a40a580f10306169c0d485990b46204406583f1015216ac1d5842b063e192c179815d8962167a054c415015205f20a5c7310296057401181e1005602b42f1809f0d4d052e011814b0156166429d85a904a616143dc815d0e62025c0b381cf0346125c29f854f0801052e2cc80230a7616a412985850f72057402c861d0bce14bc171802b040a1a0c0a580230a7616a42cc87b904a6161402c861d05c600ac0ae82050d0616ac24581cf005a17d42a28647031a063c2b7855b0636168c30d859d04a211542cf42518c360b14128431b8d1a1c4c2d082f30b3e1fe415a87ac85c717d42a2815d0c6a0472129c17f0ade06040c185a70046205c007414b8b4e1cd41f040a98b56168c1fb80590e6a14c42cf80710ed5008e31c88350b3e008c2c2831b07f6168c05485ab0306169c0a5825303ca1012129c20510220eac21582e304a60c720a5c3fb029610163dc82e587a614c2054c31b0152008c0c1858481531c6c2d340a7805e1452011c835063620dc2cf81f30046169c17580a7031e156c0ae8205080a078401580a90bc60b9438a483d831e156a41dc4550b3920e640687f904491c4e33985130e261662202c4050b3120de18d88350b3e03a42ad82eb0a0917762ee85aa86370c6c2d447138e2616aa41ac31710670c1c12040a7814e057408c4831813e06aa417c1c106370c6c184c30904811fee228846100fd1ac61c682f5080d08f61f584590d5e100c1c682ef0ca903662f3861702f205c43fd8828809f013c06c400d81f210fc301874906ca0e0410383c1047a04e400646a7872609021d6c3e906e6064a1a3c305081100ce01983ac84570bcc1f584030a7e191c35884d704fa0f641928545099e0a3c2a484f504561a3409986a701760d241a38043048a112c263839d04dd1fae0a287ea804f0dc4013419787de065a23fc47f02e120b629284f88ea7083c3a9448f843e123a415c617080d20a622c86a0904f082410785f6904b0fac20c42e986060ba2386c5f90c2e1c32337c29d0536081c175866e84af095c14e482387ae075c1d3841a8437086c12c83c08a2f0fac28b482187121e4a40fc3670a8920761c484ff103917760f385dc903b0e241b1481b86521072321c3d7073a190c29f481981ae07d40d081250c111b2e06a86ca8a13087c1ec83250a11205e0e384b088b30fb422c46758bd212b61e38674885b10b42568214902b0e24409c6b30bdb17b4357467b85360a5c02c82070cf502fe094834d0692011405f844e871f04ac093836c828f03e40a3436981f20da218dc31b071e1042408c0ed01be00da01fc03d007e0ee2407c3390849027604e82e88ce30ad414d44ff89fe1aba2a6c6170bf20bcc33886e68a3b1bdc2a6861e871705141c5851c84a30c3c078829706ba094410c423b81060202025c3890c9901261c48360804f0b3c13a823b004e0124025861b06b60b8c38b480d856a0202405c3870bed20263338360900f0174031842e8ca701c432945178e520e741c48516900b0bbc203480187de1bec40084028cdf19bc20348038716101a350c4030802093c17784be8c5703e410586a10c55200630b84d886430c9c19086548e3b0c7c38e47ff83b21fda31bc63702f11ff60bc81710ff7018427b47f985921a1a3fbc44d089e10bc27b805b02e51fd633387f387121d223f8c2f30a0918ce09781f88a0b0194319854b0a8a125426785048c67019434c84030a4e0f2431947ef81f20da435086cc8d031a040bc47ed83ae076432a47e9843e0f6c1b74385870a1fa23f5c13f0a3a19543f4c3ed08011c460bc871102e5192e32584028fcf07ec35e808a8fcb0e2436e47e380a201f23f0c21f04651f6e1eb87da8daf0f641ce86d68fbf185c14d82eb08051e5e3cb83628fbb0e243574081855a020415447cf872a1042064c7cf0c3d020606480808fb70e741b547d9828a07fa3ebc27d05450e0e13583828fab083c27b438381ae05141c1834a8fa7072420547d1891e13e23e7c65d02e51f3612e840c8f97199c37147c981aa07f23e3c2eb08191f1626c84dd0cce115c25b83650462041c1b7450986d6143428484df0aa60a8c1e486b08f8703e41b24455841611523e0c36109a31344147445580ca11523dfc30d08191ef60a1853284af095c14d471d8e3a109223ec47d03fd1eee2fd861e846b006411a47b98b320fc42d443cf879e15123dbc0cf03f51ed626184a48f6703f40ba47b187d20dc411247af85760582280c5e70bf2108222ac0f90a0108861b6836b01fe115411047ad84320a5a3d5c283050a17da196c4bf065a113a03dc07b00f218223cdc3ff07da0fbc262464d8c9a101a3cbc6030a8e101a3c9c6af0c7718ec1da478d8712101a38ec39706d51b36301854708011ac61ec832508310ece200863b0765195e1c480f90802134c0b8462b85e6100c2a28659099e082c36686e3032e0a3c1c683870502))) (q (ReplayFast.packedGroup 6 0x209407b83a30caa035c0ff8499808a0d2a067c1670bf6125424c80cf03f5155639e85550bf612540a4879501ee18a42fe42ed86460bb223dc47b0291198e2178473020110fe003816703aa0fdc2968539092e17ec0d18149087e07e232ec3f70ea919661f587268caf19ac2fe45c58ba217143954651839a1892322c20b0f8918fe0fc81fb0282013a157c225055d18f601d804e8bbf1cf42ef86b281ef07643db40cf8bfa18740fc80f7019d18ee03381788c5318a430e453187d614c2302c0f904161a022cbc7390aa113fe3c3847b8cba17f2067c05f019d105e06a83c305e60b5c20b864a87b300141ec8596800b0f4c002446d84621a9400d443f80a6033a002c0050b4d05863758400800b00140b0883c853b0e24366413d8fe60e2427f40058b4e00140b0801d8322156a002c13d0c7200142ce82250ade0b0407c8605040e082c2cf82ad011e0a72002c56f0c7204f4160859b01f208a41f483710c0a16940a1847b000a03e400e413d82c2156a00ec14308f618141e381710bea128c24884c3087e05842368785007602d409e801c8c0b0f1c34f40cf819e2062010c021006d17b631d84008bb70ddc112431d87ae0c7211bc29b046e0a7a215c24b045d085e10b824085670acc215416187a605822e7c3e70fea14ba0b0c1610b4d1706418824083e30bcc0f84033806600da1e2c0bb01150ee609487f6863b0f6c2e74161863a05841e28065078e149c24984410b821b9c1dc8377075a0fa22e0c3c702c20f1403286f505d61d3a1dcc3c50772167222ac1cd01450c762b783c5078e058403285270926110418e86e708a90c760b0831d075a20ea22ac16100ca0f1c1e286f505d6020c0b681930cf216a20b0c1610b3d0eb616785a2863b15bc041816d03260fa40b083c70b3e149c22a80f909221674301837106c616941c08389075905860b0831d031a166a18ec63f063910ee30285a8863b15bc31c8083063a16943fc83b3844a020218ec3c7063a0e24087431d810605b41e3819301f205c4248860306390eb633185a8863b16a41b181c50c79058631f816103e6020c0b683ac82c314ac18e81610b8217b218ec5db05920b142f683af0a560f0c21d8575097a15ec18e80d504ca152c1d985fb072e1df40fd45db8bda0ebc1e3843b097a176a31fc2b50c710eb61d685a482c318341f48377044a168c0b0863987b61682306c2c50b45181618c84088bdb16a42f5c1cd0ca1176e18e854b092a05cc02c866e8b830f1c2e085f502e6016c03083c307121aec18e842f028a04fc29f854b089a125c2fd80a10a3117061e1854508d114ee22c86548a570f5c2d545238702043a28dc459093907c60f886e68a3300c42cc45178dfe05c223fc3030c7d11ee1e3847f022111d63bf840a88db0f1c3a681fe88770f0c1e38656886f0d24123834a8773082c36343b78c1a0f9a0d6c1ad03f90ed623a874287331adc1e6829300161fdc0a287a48637035c3ec425f8712097a184c21f054509b61c4831c834f045c0d3425584220d82101c0f90405088e0b38656840317e436741f18d360ffa0d6c7b5076d007600e8445089d05260ea81fa823f17b41f0411981f21d2430285fc821f03e434e8748820f06f4051c4050612103204dc2cf0576088a042c0bb010d01de27f8748806306e429d803104020462018c639037214ec2358119009a00c40a4811f013617aa018c56f006214ac2d24031820618e412185dd014a06e429d83af0876046408f813900620e0412e8255036a06a40d68059014601ac0f88691033200e42cd81cf00ee0d8c28186590bf6120428d81fd0216156c3e487bd019a1e2203bc0fb039e156c2cf810f020e03fc03b84c90a46128428c87c90772168c13685c10dd2168203bc437087201dc06681fd0d7a0212087c31b0502043c2fc86670dce1b8c2d1846d0b39043e0e784a108f614640fe87c9021e0ed41dc80cd00320e7c369431b839e145c21b8523094211ec28c81fd076a03341cc839f0635148e33386170dc61e6c2ce82f308da168a21dc5db037214ec291811d070210ec2cd4523837214ec2ee81a90b0a073c026859b0f0a12842f3861702e205e429186988c73094c120463580ca0bcc1ff854b0a8a125426786e08877178c21d43d987b2163a2f5c25d0159178e0e781a88bbb06e429d82530b521dfc08f452380b20bac05740a5837202940d44157873a20820a4c119026b055c0a440a58a7606e408c8135014a08042958522826b14ec0dc811902ae04d42ee85ea8bb703e42c245838afa03e42c94523839e169c2b7859b0b4a1b1429c85fb0f0910ee21d87848a2b16042be881d0b05029605282c90a29029629182c50149148e29182cd014914ae0dc81a9035a030c29d8253029a14aa291c1b90a4606a22e2c57b02861742291c1b90a76148c08f45b987d61a32291c3810bb617ac061814d026a00dc0ab82010272073c2f180590a4617142d145238a4616e22e2c1f90946129423284c30b8a1c1c2ce45c58afa159c36585c48a47148c2d245eb837206b22f1c5db009a14ec12981b9015e0c5c12045238b3a09941dc85230bf607e42cd45db8bb614ee129853a8bbb030c01b454f8efe104229dc02d048114ae353811c8a2b094c052842b048107c609a820103e102960dc82570a2a0a5c05281ac8a2b06e410c82590da9) (q (ReplayFast.packedGroup 6 0x61c2c2411384ea08e4115811304350aae15585a481b701ec21080db092217d430185450dc61d4c28d42ab855616a4171801c832b03340ca42e387120fac357853f0a96191c2fd849505c6106c0fc81fb0742051406685850d6e03f43fb42e383ae07642c286b70a4e03f427b87f706ce1f6200ec01d00cd09ae1ce838907d61abc0ab853f028a04fc30886470b6609ac20d42ab830e019e0338279821208f6189873e81230c4c3a2407d8b320c4c344406780ce16a203dc4d5099e12542a285270d6e1abc22c816901fa1272033c56f05da019c379810880cf01ec03380f90d6e17d420f84a30a8a075c0ec82e30f4e1164360406780f60bb4084807d05761ec42ce81090576019c07c820b0b2e08ec1758091063e0c8c37b4091855602441ab423b87d6100c21e854480cf0fac13c820b06ca140c24a8171079a019a03ec59d0b4203e410587ef0b2e0e341c3823b0dee0cbc10587ef070e0e3413e860500be065c25f845f043e01f420c423b841609f40eb821f0c8a0a9c11e82a280cf09e410586050fde065c033838d070e12fc1b284f7105901ee2b783b501060424176807b004f0b3c3d88026846307ec11880cb0606186a118c27506e207e40fd813901961c5c30d407b876a01ec08482bb044a08ea03dc59d0b42082c00c83eb043e19141188709096612ec25a86470bf61e2c41187a700f5106632282a6876b16141d2c1890ab502de05b804e86cf03343cc42ed85da15ba1a4c00b09ed0bb617685a485c701941f5840305c6152c25084950f4e149c3bc86b685db192428c42958f2a07ec05b863e8523141417b80650a020834137428d8ada15f41ce858107d6105425e85150f261abc07e8145027e14fc2a58647092a1ffc394426f8c2e0e141a4426b876a0402122c28d02f108f6197832b04fa12ac0d8845d0d4a1f8c34984b484570dd432d41dd84fa0c220d6c2f108050656068844c8213168c20a81f3050e00a42c2822b02120d9c0d685a6821307cc20a80a5021206542ee855c832b07cc20a80a5048a04242b581ad045615a40e4817d07c614dc27a852f0bf214e42fd852d0c8e01641fb875d08361f1c0ee8195052a0a440058281085e10cc2268211074906b6084823d04d608ac13781ad0aa909be08485a8847b07242d4422b821207542cc85a9036e178a084c109082a07cc1438418821309ac122823d07d6061c16b81d703b215bc06a82f30456144c2a585450bf6110c26787a70f22052c08487fb011509ae0f9841504d5091620a81f3050e0bb420a81f304d610540f9828704de10e40148585048a13cc30b8658848b0bcc1f58245080618643c8424581aa061c2b781d903ae05040a18244887310540f9845104d50bb622385a884df111c34042458872132417983eb05da0d34122865504de0e1c105881f07fd09161c682450df111461f582d688931dcc37244478832072405141ad830e03540d6856e8353073c0ea81a90b310d9e06a87a0848b09141248366883300a42c2434386ee147a064c3e30a72125435b4047888e1322014c59b0192167a009c3eb01aa1ff40bc84490e8601843d381410026127c25084a50d76191c30b85130d420bd41bd802908320d0c02341e38bea078a064c0c90b45107e1f5848b0bea191c2518545083607ec3ca87a70d5e144c066844d049e0dec17884aa819309ac06481cf01aa1d1c2358598874b0e9425f44138f4e1fda1a4c5e705c605cc178877a865306ec31241ad835a107a07bc4a709ea127c323843701ee0d22191c1d50a31032606a806503f6032424f84a109460f2c1e681690c8e179c2fc84650d1a107436386b70da20ca4005800084d702942ad40f781ee0bf4273843507e6107420d8329074a114207bc3f506461072052c0a50b55033e02b8524814b168c2cd80a50322033c209826b056e16a42d380f70b41104e05281910931033e2cf80cf03220292067c0cf0b5208f629885a6832b035c0fe80450699036e02f80da819f02940c880a5019e041e0c28584819f169c2cd83fb0d6610fc08340a58b46166c06780a50329078e2a2823c832b104c067806d03c606542d485a107d616e43ef8550814b029432f4413819e01b420988350ce1104e067819503c609ae2d385a900da19820f1c0cf032a078a067c59b019e15ba110c1cd082506b61ce8143064a0ca40fe81ad093e099413586110441107e0a1839d083e07f2067c4d10b3e177c06781890b09033e2d482f307d6100c2a580cf0a31177e0c48585006216640e680f909fe155631285a489a3166c3408499893201ac33b44998b4e1acc2c2843f0a3106562d1859b032a0adc16685a70b42177c05285988817102c206838105d613441b441958b46065416082d50312166c24c85770af208ac2c081cd0aaa15d224cc59f093216822aac20b04fa103420582eb07021f0224cc58504561554083c5a9020e16620e5c04109310656049819502fa072c340c5a70b3e14c42d4465f83aa1662190c6c50416197a00bc017064110b60bc817106ca0d8c0b48009085919e60b483348caf0fc432b445788ae14d2330c6610e09190632083de8caf059c32b466f8796181a335c06f04ad19260a1872a887f14e424a861d087e17f2067c1d5019d18a63968298885b093421640f787d60c9432487050a5a14e429b82f505de191c2fd84f51046) (ReplayFast.packedGroup 6 0x34014817b056601dc2bd856d00ce187c04c851880ef004c15982bf058201dc06c861f093e128424b86470cce185c28982eb052e081c28982ef05ea0fac22c84bf047e208c018848506ca166407d811681b3164407c88330cf501de00982b302f6019e0e781d50b821662014c2c103e600a400e800506fd009e00981b3004e01c415988330ce1009e1608417001b004c1608083001a009c0d98067057e06da006c06703661614002801d0aee004c15f8005003a004c160813d00ee17241c0827506e200341e084a5092204e43d380d903f1019e16080830026111c03341b3858206cc17041b78b0a0a3409e8583055906ce40b832e80cf019c2d2417b802608c41a1801302f606dc0f981fd07ae00a43fc81b3058206ec2cc81d507b2187c24f86470e6506ce0098231057e06cc0dbc01302f60b0420a81b70b3207541fb82370c3e127c32383a70a56106c1ce83b58ff216921d3c23100260e862a183b4846f07f40bd81b70b32004c118851f06e21712118c17b03fa0b042d185a1074211c20d9c1fd0b220fa40fe857b01f205ec00983710ba213fc238417b8b5205ec16081fd030e168c06a85850372166404c814882f707f40bd81b30ba608c42c041b383fa0b04228817b050e06cc11b861f0132113211bc1d5089908c616080d501f211ec22641b38af603e403b838d093206e41d3859882f716a400981fd046205ec2c885930a8606cc2c7417b83fa05ea0d9c2c1074211320bdc45f0582004c0fe8451010620340bd823705d6168c1f581b30806197c3dd854a88bf0b042d181b30b320e842d0445183fa117a20bc59f08a200721bfc58d0b22165420b801c846307f400982c106fe0ddc118851f0b5206e432f847c8463086c1bf41fd839a16a425d81fd0372166432f82c10026026411885a483fb0b040fe84ba86ff12ec1bf858101f213fc226c1b90b310dfe16081fd800a0fac0dc859903aa059c04c84690ede07e40fe853f027e113424b864709061a8c1bf841a88e306ec2cc4117822e11c2225c143089607e225dc1c70b09112e26084a0888f061c01343a183aa0e82009c455002510de14f84ef0431020615a808087af0f5c00e40298b1a001420a80290b190f662c985d10b06035423d43a181aa1482197c415063a0f62170c1f30106064a134c2f104fe1332009c0130b4d099e12d829e8477112c2638270817308ec2d0409982ce075400283eb093e128424b86470bce185c0d186f70c3a1abc33980b905c2016c04c40d98e861ff4385805b0e21004e2d4844700260b0404182251019004e00984bd088e0b04134859d08fa0fac0ec81d70b42168c06a83250c960bd417780d901fa099a134c59d074203f419185a104d20cba1d0c81d065f0b142b784490b49099e1338459070e152c2a486bb092a13d40e587f684cf12fc3f684f70866005402d846681b3087c1f5800501aa03641928509073213cc21b834b0746099c3f6426987d600141c481e30d5e14fc2a58647092a106c20e83a1065e1fda0f1c14504d21f92009c4bd088e0b04143859d03c6004c23ec5a10b4608ee00284ba83c716841a082870475004e00c80f90992035423e814103ae076407c800503c6004a264c23b0b9912f62d484bd043615ba25ec2c10206111c04181f3097a0ad40c9807104ad12f620a831d097a16842c285a3064a01c40da865f0a3912f616286530b0912ee192851c896b0b6c14182a2865709cc1c9878e847703e4104849900ee0e1c002821f04760be416d82a309c2136c2fd84950aa61e9c3fe87430ded08ee07c823b000a145c28981690a7e209c26b832b054512661e686070a2e0e1c16e82f8841308241c687ee88bf0f642cf85a90582114620b85a2888f0f5c1ec43b58b3e08f42d2409187220242160c5a70ab606441604177888e05da160c3a50b0a15bc07c855b076a001420a81f3014a0e9416082ad861e19ea047c08f05590ed61da800507b300742cf42c185820b4c1ec80a4810314a42ed808088930dcc1f4444780b218a221ec1d5087300c42ae43a5874a169a135c3d704d502661278098876b0ed42d34421871a0d8220fc807032909b60028584847b08f41eb8108847b08f4033c3af00ce00142c283af00ce0f442d3826d0833061c2b7426d875e019c2d481430062197c0fc84a10c2e09b214ec29d06c10fd620e80b783f607e402080b6874f001432b422b87d608aa1ccc2ef1001003e081800e83bb0f6c0ee42ed800a0f8204dc09b0f61096e12d821880bf017c171c16902e50aae03283e30a5e17e429c84950bf60e64300429587d614b4323841b0a7217ec0848341052a07e4095850a852b0fac1f1852d0a72191c2fd86f7083607e40fd832f025617920fec0d1028a07f2115c3f307ea0f2422441b1806216c2089c52d0a72191c2fd82950839036e018858680fb00c42d7407b85ee0e341ff40678b5216941ce8821028609aa00ec10900ce00741b98529032208ac03d86f30b3901ee105855b00ca140428384d9096a082c2d0821f0dd207741b586a5045e0e8c1d382490361007600e810900ce16741bb86f0803b042403d822b003a082c28085510b4a1ccc03e407b8b520aac115806706e60424294801d00ce0dcc0848287044e01ec167811280f7036c2ce850505e2019403d86ce81b7141417885c30416036a115c0670437)))) (q (q (ReplayFast.packedGroup 6 0x1692060c21b0b4d024602980910181030e2a585fb092a07fc0a287f68123074c1f880050c3a12342fa854508020e2c141809081631874058848d0bea0bd4177814880a7059c1f881fb093e128424b85e70c2e06840d1861d0ce610041be805305be018424e40c183a607440b3848d090e00f423340b18ce6134c30e409d856a0fa42ed880c813712fc1f786a0810300742cf406781fa10ca02ec33f0139007602e801d0b55018e0b38598803b00742ec873f003900ce06081ee803b16a4019806303e6020c00e81ad00970b3c1f483770325007602581ad044a007402e83410f5e16142ce85a50b42019414881a90a0a1284231876905e20bdc0fc83330fd605ec275404b835a089402e83410f5e18e402580cd0b0a16742d0806504fa087c033848b0926135c22081dd0cca13b43b38333041a13ac27484f709560fb4292406780ca19b42cc80d9063e1f5c10084d8809708943d786390682007402e85850b3a1684032804b03ee127c25084a309ae179c2fc850108ca07742938767022e1da42758332809701941a0805d0272012c24584930102135c35f876903b9012e33680670b320dcc06c804b0add0206032848b0926135c30886bf088207740468767002a0ccc1c784f080cf0fa410f866d0b32036418f834f0fae0efc26e83970ead018e0d6808100ce018a040c01d0b4e026c29c85fb03f603340404067803a169c04d85390a5e17ec2fc81fb01961614032850500ce0bac103878106560cdc120409b84da0f8a040c01d03f2169c2c285a5000a04fc155406380c6169c39285850b3a019404040638672018c06580f702360ce423f824080c700741db85a6806716a4019801d0b46035417982d703f60fb41f784a10bf2185c2a6870d0296101c031824d0bed00ce019813d018e007404d85a50f0a128430b80310f7211a204dc1f30106111c2ce804b01b2109406184288097087c1508639063e19143eb4033827a031c01985a1013616942d1814301aa0bcc025409b8a8600742d1859d01aa0bcc00c81fb0fce128425385f9021213d40a58461016201fa019c0c70136168409e80330b320fc400e844b0b49026e04d87af0b4104f620c80c680671a3c19c81ed03d600cc212411b8d1e0ce40f9880f01870eac0f785e1018603dc1748240818f031c2d440d9885207ac34885e10c2a0c0c0d940c7818e007414380830b4e0f541f185390a5e17ec30b81fb03f2032c06680d90b4a00c43dc840108060e04175800f023615ba063c5a90a3200741f882d70b4614641f8819d03e604f42d085a70672109409b81ef0bc2031c1f3852f0c2e100c17582b9055d06ce12080f786221e0a06cc0f701b21faa00ec05d0b56073c00e81cd036506de1ca8408836710342a08474803b16a402e801d0b5502461f8809083530a4426c81dc829315143f54085816a021200ec01d035a052400e81cf0b0a001403286fd07c60bac17b85390a5e12542fc86b700ce002c103826f0b4a0cac36f8240829300740e781a903a2074c2c2866d0bea15140b38065035a19cc06c82f702920e143f587a30ca905262d2813d04fa05220d6c5850fe2168a0d4c599039e11aa0bdc0650a96151424a84cf0a4e045c33241498d1e089c214831f0dbe16142d3813d0482149c139848b0926135c22081dd0d8e167410382cf06e208e200ec05d0b56073c00e817b0a3100760a481cf035a1c941f1851903a2074c0d485a5038e007208dc1c702b2046a00ec429084e1b7c19d801c835b073c34741a98a7214bc2fd861701b20e1407b86550fd61e920a4c14900ba16aa0a4c0310b32169c0e7814902f70fc42d180d505e6193c32541498852109c36f833b072e0fc40c3856f038e00742d28143071217b200ec3ab029a00dc120802b003904f634785a08227036422c81130ca9047606c85f682270bdc1c684068213185c06c8403080e1c341f6824d086903de17b880281b30fbc0d6405d8226004c1e883e30a7217ec02e81fb019a07e402080310a5a191c06c852f0bf204241a085b107ee106c095841f01ed044e00983d107c614e42fd811d00bb036401881d50b62004c38282f705e2075c0ec83d107c614bc30b805d0226034429d405d8062075400980d90b621c1417b82f107a20f8c297861700ba018c22c85f6823b07ec06681f9008214b4323852f0c2e0fac38286af08360bc417b812b06f6195208bc3490d6d044e009870505ee0f441f1852f0c2e14e42fd81ff0886023401e85f903ae07640848341045609a429d40f787a208ac27140d980260f4413c409981b2202c1b0409182ce1aaa014c59f064600a404c823d0122169206cc2f10661026600983d107c20d0404c85a881731acc009409987d6004c1e8823d02260a52040c20b07c214bc2fc80678e020a4a014c01307a210540f980a50212158a013c0f9048a1f0a00ec3930239004e2d3800d8582004c041800d003a009c04087f9101a08742d185a501aa1f6c28785fb01710076009832f076a02642d083250582035403383fb082a0c7400e839d070600a407b80b98292146204cc17b065e019c03bc7bf0b45019e160807700ce168c2d48585064602e203bc07700261bcc2d24077801a040c13585a880cf061c006c2c1010607cc0c98013004e0b2434b800c805305ec0d4402780260e84197400d8b520b0401380130366) (q (ReplayFast.packedGroup 6 0x185c2f98438805300a404480bb0ad6035c2ae81d5016e15640d180b90a5a14e432385fb063201c439b81fb0aca032c33f81628347035c2ae80b70ab202ec0e4856a816f004c05b86b281af02ec2b5868b005102ee00986b30a5e185c29c85fb0a5a191c1f58089034602ec38186af01ae06ec21e81fa8377068c0fa83450839035e17a81a303f207fc06b83450fda0dec4124089802602242b586b30a7217ec296864707d604c421e81a307e904c6296864707d6208a044c01300520a1c0d183df0a5a14bc30886470cce0a9c2b387330aba06ec04481f702621b5c2b042a780520e44154424987d60afa0d4c2db05f1022610680890f9e0e041208361040e0922056c3d306d5027e04f81a90159044e30b8112852f012c2ab427181960a5a119c2f307fd08562fc86670f160b120eec3db043e135c308871d03b906de0db824107220d1a0dbc315036d005629b84b90a72110c00a82330086022a023c271008e11b2098c56304ea159205ec34d05b60d2a017c3d3043e0dac09882150cc611dc142802f054e02f4184412f851e0a0413f85f6823f04bc08040bb87de0bbc381407581760fac359811f0a7214bc1c3838d092a185c0b8851300ae01d425f42cf80920f82164c31f05550b1e1f683ef097d0b16140829d88420262024c0490a5d0a5e18f8294849b14e429784950cce10b2099c36d071e18ca095c3a9026604ac0fc421586d60dbc0988100824b04b43314081810208540f040d1800a0f8c29c85fb0ede1254296849702ce17fc02d8061000e0fe40fd81f901a21fdc218812484930c1414b41a582fe15fa0cfc6430fb90496092819f07960692060c38907e20a7205bc16703aa0fdc0d1852d0a72125c32385fb087e107406080b6842b04c4331411b87ee07543bb40b382620ea2044c20d082101f604485c900fa17ac2ea407d85da14e429784950c2e02cc1f8807c816702cc04d80891052100c25782f5023600141f0852d0a5e015c39c411b8012085204dc0050e060bd41f085f10a5a14e42978387092a185c04d80570d4103ce1268249045d038e07980e3006d02ce08d807c811301f422a80b30ba900ce21284290d2204dc019408783ee0914141403b810e00ec044409b819e0e1c2f386670c2e05c41b287d501350b0e1cc85f6835300ac0d4405385e6019431a83cb0cfa1b92024c6670091002e10f820b0a5a14bc29b84d70c22199c25c81dd0e121fa41b586e30d4a08bc05e81310d520ec40294009801600240bc42a9841a10220fec23703fa0aa20d0c00500ce0d9c3ce844e800f059c2968539092e17ec24a81a103f207ec2fe861d025a04941b38007086505461ba81508217042c23c87e88583074c3db42bf8026068c2f842af83461bda07ac14d0779039607280f5006d06661ba82ae80af001403381690a4a015c0b9400d833215cc1ee800c857b085425784be8357081c0d5403b80761d7a15dc0650c4d0ae61188282856b166c03582b3803a156a158c22b05050abe12283c0855b10342028279048103061fb80c085570f6c18442a186b6168a14ac3550b450a4e1ac85a285230d5c2d1428d86a6168a141c35d0b4503ce07985a281eb03d42d140e181c2168a071c0e30b45039607285a284f70c0c2d142798602168a13bc2ff0b4509d615885a284e70af42d1426f85a2168a135c34f0b4509a61a885a284bb09ec2d1425984ee168a122c2750b4508f619d85a284730cdc2d142378672168a118c2730b4508ae18585a2844f0c442d14223861e168a075c0eb0b4503be07785a2843b0c4c2d1421b858e168a106c30d0b45080616985a283fb0aec2d140f181e2168a0fbc2c30b4507be00c823308ae0f920f1c5b10c461602042c085103507861f2848f0a59076e1f8822283af1c641f3411b800a02cc08d41b382660ea20d6c103009506ae02c86b8835307840d540238b36008c2d241a387a2004a0bdc25904ba0a5a0b1c267015d058603087b2804f0f8429c852f0bd2125433386170796009c20140b587c214e42fd80b503fd046e08d83e282970bcc3394149800a0f7c297861705e61e320a2c0590bfd02ee00284fa800705e400280d5010e02340fd84a9017600f400183b8827f0bcc2f74111803a00a205ac4810bf607e40858111016a04bc31e413d80ce1ff2096c05b05c5047602f811c81930014064411b8a5e185c29683f102ce00143398459014b100412782f905ba1492049c0050552058c19e80a4811f024c04740c585ce031208bc7e90c260d8a086c56f0b5204261c480f781f2033a06cc00507aa163a067c66f02c103363f484790219031e00287d10e91030e067833481630e2405840c183b60684096841a8163001433785f0814f0b2c14d409d87aa1b6a048c0b5078902061e986410fd1014e05383a8809711542b780c100621664031804b010216a42d285a30f720354058805300c207440e980c308d1020602580c10062018c2cc809d0b4e02043fc85a90b461ee42d0859d01aa02440298061039e087c06a80050852109c18f83970c960dac17a85070c2e114c22c87aa809703040f980310b3202740b685a70102020c162804b0892018c00285a90b4a1ee42d0859d0712181c0f18469043e03f429f854b0c2214942fd836b050a1dbc1cf8608813b169c0408083013902c606a81730bea128c3b785a90162) (ReplayFast.packedGroup 6 0x21c10c40bf84460a6a05ec06d04460a62049c05b012501e60fb826b00f102e602d8036813b10a42d54093884e16aa045c23d0b5501fe0f585aa80eb07b42d5406783d216aa030c1e70b5501760f285aa80b70eac2d5404b87a201d2005c3db001501161ed81e0807b02e4009403984f20702006c187001900ce15985a6800f04442cf400183e6020c0b68001002616ac049804a800708e42d54001800e04dc00e859f000200cc01e830700ba000c12985b0800700141f18539092a17ec221800300c2035425481fb0252073c096853709ea0b042fe81a10fee01f401c81cb006e0c7c391403d800a0f8c29c8495000217ec221800300c2035425481fb025204b429b84f5003a04ec16085fd00ce1fdc27280bf008a02f417e8243048100ce00081370362059c0ce801d0b3e001c09b8001000a07cc1f185ff0a5a14e4030805b0c2217ec24a84430ede1d642fe81e3085e034422e847303a204040ca87f7034212a401c803d00fa022c03f809d03ee09140a88032813b02742e340078b5604ec00386b2827700040d88137803a17ac2cf41318ad200442b34119811e16a205cc3d10cb9029627e85aa811f09b42cf82f307c614bc30b8539092a04fc38786990e3e1612020c1790cf205c200ac345035100060008005011d00261e784008003029400283e30a5e185c22c801d07961a642348401071a010417c82db001200141f18539092a05e403085fb0a5a191c09882af03b2104c00283e3026214e424a817900c204b429786670886007409e87f706ce046401e842d011600540004041800a0f8c29786170796100434c84590a72125409684430a5a191c07e816f027a127416d80410b5604c4157874306ce094408c40418a5e185c1e5846908b2105402040a5800a0f8c297861708b214e424a812d0cce14b400e8161014a0fbc24e80b8814b11640528702826708dc2d540e381c616fa095c0110b4d0206008807986f20f02017c4ad0575005610f83df0a5a18443f484d7010200bc03c801482330f442544117843a0882087c573003a15da085c0130b7903fe2bf80f780221692006c3dd030600342b982970b5503ce159857e81a70714156408d85d601b414c403f81a600fc04640cd879a0f243568172818f0f9c3e5852e81770f440b3807480af015c21640b986c2101c12582f8816712d417c82470855001e1fb81d5000d024617b8067058d023e1f1808f0a5d005e0ac8198802304ac2cd801107ba005a047c5e7025a179c30b813d0031011e0f9809100c5006641486b1058d005e00985aa802304cc00b856f0032004407c8047041614f428184950c4605c42cc83cd037a102a023c0bb0b39006605d859d002e004402385a90c5615ba00bc1910031004605d859d0b3e006416680bb044a00442d0808f04ad00462cf8019032215bc00c80110fd2143c24a81890b0a04ac2cd86230b320ca406685a8802300640c485850022005c0598381070e10ea059c0f9043e0d8c08780c709f20f341cb84d70592109200bc019032215ba008c019032206242c2801101f215ba008c019032215bc1d78415008e00640c48585000a064410f801101660a140b480ff021e05c4245849309ae12e415580f3002d02ce10f8433017214441b184f90c2202ca008c20f0e8200442b740b9843e10cc05c85110df6137425b80b381660daa05cc5f7104e1cec079401982560aa42ad8839056604ac2cd8047017202ec1ee81ad052e16a431c80d50b0a167400c820901ee03e41c3863700c2016c2d0821f058502e60db80b881c715ac00e85ca81771a1c16a87f9017304ac154404d82321662023c147008d00ce01b823d00660a82023c12b009a0acc02380938206064a026c201009a109c21483ab047208f4071803704ba02e2026c0470566161409582010b3a08940268093047210941d580e305220a8413b825d0d221664311848b0b3e07742d0404d809a08c4120404d8402011c15985850172038c026813703d60ef4031852281730a0c05bc2270481011e095859b07ba012c023857503221582023c12b0b360f740258047016e0644100857707d202ec213842901720eac11c80e30562090205dc0b90176109415083ab01c502ee11c8423048208ac0bd8283009a0ef205cc3bb0462109411c8240816f158c2ab860d0891011e095859b07ba012c1128047017606440fe8578808f0ebc095859b0566161405b83dd009603f4105821f0392077405c824f09661a94023822e819b087c07c80050fd2042c08b80cd0a1e14340a0813b071a0e1c008849509be05c41e684f7065a0a8a0a3c3ad0d0d04ce1598584816f02dc29e412b875e047e0f9859b0386008a056c59b0b3202460d78022808303e407e800507c214b430885390bf605a427b842f09121444239809103f2183c1c78041028d02460d9811f06d9002600283e10a5e185c22c852d0c22199c29c8443092a17ec054862f02f205c41c6800900aa13dc08e842f0a220cd4216812b03c204cc056836d032a08b4092860f011602443d387fa8567060c40b859f04fb0ad413e42a98b360a9e159859e851f205c2cf427d838e05f20e4c27d041607220ffc273052107d603e859283930a3c0ee84ca83770fcc1cd41a383921f4c20682790efd00a6014855e81af087439f40bb83fa159205cc6e3016f077427c40898a5e))) (q (q (ReplayFast.packedGroup 6 0x4a40ef401b80da161c0dc8060801f01242cf8119001e0e042d2815907ce14bc30b814b030a071c2ae81210056013a007c01b009100262cd8003002200242ad800f020d006e021859e801f0e24081816d000a05240478721059e02c42f883e1001e0bd417780fd07da0b1c29c8537056e0af422285fb0972099418d801b0fc21682004c009074a16141c480cf01fa0a1c018804d0b3100262cf83a50b0a00c4004859880eb0ff404d406f8056005a033c1cd063210441c0877f00ce12c42c440678a5e199c29c849506d206ac101401188aa0042030c0dd0199017e2cd801d803a167c000800c802300442b7404d800a059c1f885f30a7e152c24a80c302e500462d48011102e013202ac1c700de0a6c165829f012a05a410c404d809a09b41f080310a7212542c286230b3101362c28109009303dc2d34043827e0f0c17240118006004415985a90b3e169c00fc3e7006214bc30b814b0b3100462c28003002204642d3401181ee000c00881190bae04242bf40118b0a004408685a48007007c06980028083055401b401f8082007c00180e7006d0106001801f00ce01840e1814f08dd00860c685a6803f16a42b7801f023e000a00fc01f0006173c2c280210f721bb201bc0f10e5d009e35a8022804306fc02e80a501ca027200fc5a90066000c2d38585038603c400885a50ade05c41c4804c80170e2408485f30aee1d942a54003801602842cd80030002002c006c8170b09000e2ad80030b0a09b42d4800b0436003400780550b49003e16786b50e42081c1e582eb028a0a62001c185000500362cd80030206003c2ad80010b0a00342d3400f801e000a005c0d70b360a9c001859b0b52002c0c885a70b3e0084099827301d6007c14882eb03ad007e2d2801f0b3900862cf818504da009c2c2400b854e167c007800b0b51007e07580208017061400f800b0b09005e0dc80ec80171c941f085a5006e0e0400b85a10016167201bc3e10a72125402f852f0cce0d8c2f780910be1007e1c4872507c214bc30b85f3004e161c3e5858b037203ac03a80a5026a00dc0158259003d009e1c48048801f06442d34003800615cc0218557000215b440b810e8007010c05a83dd0006003c2cf80270336088c0e38071053604440fb826901c203bc21b80b901e900be0028040804f010c05a8003001e167c0508027005e167c40b859480b7035c2b5402f800a03e403e80010125009e02180b50006003c2cf8817004e07d41c483e70a5e185c2f980da804f042403e400f850e007406b80e300f2009c2ac81c7001e032c07080ef006e048c052855d07a60f8430784a90a5e074c0a08112804f03e40134003816a010c2af8003043a0734342840f00ee16241c0859f000a03e40174003808616fc080805b0b12071c03f859f044601c414d80030102044203fc287055101e613d80b680b716fc08080430abe02d40b6800501f203242cf8223000616d433a82ed070214e424a84810bfa14cc2d681390372016c07080ef02f1016e1ee805b04ea01e40a3829304c6087c0f7405b85060a4412e808b00fd000e1118087048a07dc07080ef051a00dc001805b0d4e03d2080c0b50b76173c2c481c702ba036613e8588801f00c400740b58086035c05a40d180e2071c14d811103ee020613480e1086e0202063c0010b0902d62cd80b50b0a0004063856a816b02d414740c78002042409840b58b360a1c00e80e30ad204c4159812a8143073403b40438086026606b85a88127050c05a408381ae16fa021c0930086167c10d80bd017e081c1368055059e07d202ac21b017a088c07580d0809302c407e83e10bde17c429c852f05ee0fb424a86170239010e2b7859b012603ac0218049004309bc122828305420404045814d01ea016c010862d006d01261ee83fb01d6012403581c7010603ec04c8381070e0e341af80550b321ee41f3870f032e14b429c82eb047e17dc24b85fb015612140b5876d012e069a04cc0c70b39020e190859c80ab013c1bc825d02be0f02024c0eb00920e1c1c6808301f20d7c07d858b07ce14b429785f90cce085404c812f0ea2015417583fd0a4a036409981fe8107009c190858a804f00140134049815203e4063858a8087024c2cd83fb01d616940a18389009209bc0a8806b038e010c057802b009e1ee436e85f104c61c940998294809f071c07640438712050c1fd808305d605842cc87b90be61b7429f854b0be2193424b85fb078e010c3b680a1009d058603581b482a31694095c1090b090126024859c81db029403a80368093082c02440cd815e029403a81608127024c060c0330b09024e095809280130fc40b3800507120304004828b0199024e2b781090b4901fe01b807f0125039e0a8814e81bb039c06e80370372029206fc0ed01be05e60528036818b031414a413b8446086c036813a82e3017404ec09d040a022c36c416f843a1b22088c071017e088c14f81f7022105a618b802d015d00ee01d87610d8502060a6808080eb01d40dc863082c300ac01b4151811602720a3c5b70002163a09bc1370b5104f600983d100830f8429786670a72125400080f900821d4c126413b822202f209bc5eb000d04b62c3857101f209341f040bf80e202fa088c25b015d040613d871480c3019c030803681ab16ec08b85be809301241f340d18572) (ReplayFast.packedGroup 6 0x15ba005c00700bd002600181370b7d001e00e80068003000417a82ef00060fac002838700ea015c25f4007800e16a400183eb07a2070c0f98026800f16a400380090086161400181c303e6008c1c480310b3217cc40e819f02ae152c07e8127092a0492004c5a90022070c00484b10b0900260e181f30212008a003c55b000e0014007859e800f156c003800b0b5200240e181f301f202a41c48022802300142cf400f8632070c074806d015e099c0368319014d002e41e85a6801306042c24007831615ba002c003050e001c2cd801d0b52000c14380070012166c00282b30b0a03e400082f3009e011c28b40098b4e007c000400580060fac1438001000a00241e8825e8003000c00080070b36002c0c780148017000c00080070b36070c04c8015056616140c6800b001e0bac2b780f9009e008a007c0f1038601cc00880368017000c0008007001e166c00a818d0566161404c859900c6002c31085f50a8a1f74024400b8566161407b800b0aad005600785a68023070c31886d8801f003c000859e801f000c00b8813002e000c1f583d1001e0f84297861700f614e424a8387002203e431d811c802300c400880030002001c2d68589002e0fac1e8800f07c214bc00c807900060f4400b83e100220004003801500d6071c1c485a50a5e199c07580ab0a7a16d413782450189006633385f901f60d7c3ba829c802f004400780030002001c06a85bf043a000c359852d0a6a184426186950065005601880110006000400380150b5a02ec06c40158022000c0008007001e00a42df87a903461622008c0150006070c0008010802b008404c4011800e008a007c00f00060004003859a801f000c0e18001000e008c01081c30006000400380230056062c02d800f0b52087407881c30b52103c04f877e801f000c359852f0cce17e429c84430a5a191c00783d10002001c2cc83f70eb616a40b780410702073c0dd841d00222024109858500ca054c01a87630075004616d825505f5003e001800f0002001c2b981850551003e0e380030002001c0118003102a006410e81bf0072153a000c0030022004c0088001050e000c1e8801b044600f41f0852d0a5e191c3338617005a086c05e8055040e003c0dc88130f86144c22c838d00a2013400a82ae801f00940088223005a01540fa806d01d6086c000800307a200f41f0852d0c8e125c0818287001e02ac0188229048a025c096811b002d00b6000801b000600f40088287005200bc016827503ee0112016c0bf0002006c01e8287005e009400881f5000600a41e883e10a6e12e429786170a7217ec29686470446204c3ca851308b21e9c1c0838d05f20b6416d82af03b208ec120802d046209841038217046a162a01ec2230022000401e821b017a0154103858901f219a201ec001002200f408183dd033500f60008103002200942dd822301a10096010801b8002004400181370b7e019c35940118022030400880490002042401240118022006c2c2403380060e7408280a8803706fc07881108023004401985cf0001004600080f900061acc29c852f092a199c00d81f70022088c01881770b61006e00080030d6614e424a80f1003600f42d4401b81f201640ba81670a310006000856e8027004c2cd40018002000c00d8137102a004a00dc01b004a020a01ec1cd041a058a012c0110b51006e00d80010043205400140018ade16940ac800100420dd401281148043000410d80f7000600fc08580210cd61614001804b001e06e4031400f81d604ea000c03f000207dc2cd80bf001d005e2c3804d04e200f2000c003007e008407b810b002e000c01482870b360004022c817028e000c1e883df0a5a14dc25c84d707d6162c10f8045074602cc38140518b0e07542c4404d87a216243cf8586807f03dc2d3803f02fe161201fc021006707cc00180bb015900862d281170b51005e13a83b28013002400f80048013000c00380090b4a19442df40058006005c01983eb004203fc07985770aae0e242c2823300ca001429f854b0a8e014c14481f10c8e110c26180fd042209fc1408085007e17dc30481bb02520592019c021005711542c040218006001c00dc0210b35005e00180070036166a008c1c500ed002600885a88007000c019802b0012005c0df805d02fa0f9c2978389009a01c42cf404d85e620aa019c033002d010e15981a4802f161401580170012047c018804d0b31005e028802b001201740ed85990086005a02ec11f001101462b780210011013e1c48796809b0fc400286b48087070c06f401780ba070c102815b002d00ae2d48009003b070c051401b8316063c2bf401982fe1602008c1c50045003e063855a801311542cd801d0b52166c00880030012003c2ad85a50092006c0218287030a161400283e10a5a14e429784950cce185c01583fd00ae0062015c043070206142c2800507c214bc30b802a8087156c1438107000a033c1f085ef0be203f429782f505de0fb415e88088037156c0c2801b0b0a01d41f383810a5e185c2d2802b8ce605642cc81b900de048200dc3e7011206141f3852f0c2e17cc333828710560bac00d8361040e023415b8459000a17c41e585ff0792033c07e82f507ce14bc30b88050be614e42fd852d09ae12fc262845b093601a402885a1054a0d14193860b03f6)) (q (ReplayFast.packedGroup 1 0x9242cd4001800e00042cd8005000604f4006859e8003001c004800307a2002c1f0852d0a7214bc24a86670c2e0004289400b8006001c0058029020e) (ReplayFast.packedGroup 0 0x3000e004c002859f0bd6000400380090006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287717 : (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) p2287717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h27 h28 h30 h44 h50 h52 h58 h64 h66 h73 h91 h92 h113 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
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
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u78 := (R (R (R Z3963 u14 14) u27 27) u91 91)
  have u86 := (R (R (R Z4000 u22 22) u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4045 u27 27) u91 91) u115 115)
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R u92 Z1637 92),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R (R (R Z540 u67 67) u73 73) u91 91),(R u57 Z2074 57),Z3515,(R (R (R Z540 u67 67) u73 73) u91 91)⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),Z2358,Z3782,(R (R (R Z938 u3 3) u17 17) u27 27)⟩,⟨(R u92 Z1432 92),Z2753,Z3997,(R u92 Z1432 92)⟩⟩,⟨⟨Z185,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z3236 u64 64),Z185⟩,⟨(R (R Z651 u69 69) u73 73),Z2170,Z3615,(R (R Z651 u69 69) u73 73)⟩,⟨(R u86 (R Z1128 u82 82) 86),Z2383,Z3831,(R u86 (R Z1128 u82 82) 86)⟩,⟨(R Z1469 u30 30),Z2815,(R (R Z4042 u27 27) u91 91),(R Z1469 u30 30)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3337,(R u7 Z342 7)⟩,⟨(R u71 Z739 71),Z2259,Z3666,(R u71 Z739 71)⟩,⟨Z1199,Z2435,Z3874,Z1199⟩,⟨Z1539,(R Z2911 u128 128),Z4078,Z1539⟩⟩,⟨⟨Z454,Z1957,Z3427,Z454⟩,⟨(R u78 Z788 78),(R u37 Z2291 37),Z3724,(R u78 Z788 78)⟩,⟨Z1225,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3948,Z1225⟩,⟨Z1581,(R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64),Z1581,Z1581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u50 Z1724 50),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u1 Z44 1)⟩,⟨(R (R Z570 u28 28) u44 44),Z2124,Z3547,(R (R Z570 u28 28) u44 44)⟩,⟨Z982,(R u78 Z2365 78),Z3787,Z982⟩,⟨(R u92 Z1436 92),(R u50 Z2764 50),Z4019,(R u92 Z1436 92)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z1818,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,⟨(R u78 Z699 78),(R (R Z2217 u105 105) u123 123),Z3619,(R u78 Z699 78)⟩,⟨(R u7 Z1137 7),Z2392,Z3837,(R u7 Z1137 7)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),(R Z2830 u39 39),(R (R Z4048 u27 27) u91 91),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1908 37),Z3375,(R u71 Z365 71)⟩,⟨(R u71 Z749 71),Z2263,Z3696,(R u71 Z749 71)⟩,⟨(R u86 Z1209 86),(R (R Z2458 u44 44) u64 64),Z3878,(R u86 Z1209 86)⟩,⟨(R u86 Z1544 86),(R u57 Z2924 57),Z4136,(R u86 Z1544 86)⟩⟩,⟨⟨(R Z462 u14 14),Z2030,Z3439,(R Z462 u14 14)⟩,⟨(R u78 Z796 78),(R (R Z2325 u105 105) u125 125),Z3752,(R u78 Z796 78)⟩,⟨(R u57 Z1245 57),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3957,(R u57 Z1245 57)⟩,⟨Z1589,(R (R (R Z3099 u122 122) u123 123) u128 128),Z1589,Z1589⟩⟩⟩,⟨⟨⟨Z157,(R u50 Z1729 50),(R (R Z3209 u122 122) u125 125),Z157⟩,⟨(R u92 Z578 92),(R (R Z2140 u44 44) u58 58),Z3568,(R u92 Z578 92)⟩,⟨(R (R Z996 u28 28) u52 52),(R u78 Z2370 78),Z3821,(R (R Z996 u28 28) u52 52)⟩,⟨(R u92 Z1440 92),(R u86 Z2794 86),Z4027,(R u92 Z1440 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1842 u44 44) u52 52),Z3321,(R u71 Z320 71)⟩,⟨(R u7 Z707 7),Z2250,Z3651,(R u7 Z707 7)⟩,⟨(R u7 Z1148 7),(R Z2404 u39 39),Z3860,(R u7 Z1148 7)⟩,⟨(R u78 Z1529 78),Z2862,Z4063,(R u78 Z1529 78)⟩⟩,⟨⟨(R u1 Z389 1),(R u101 Z1932 101),Z3386,(R u1 Z389 1)⟩,⟨Z775,Z2267,Z3712,Z775⟩,⟨Z1215,Z2479,Z3882,Z1215⟩,⟨Z1555,(R u57 Z3000 57),Z4149,Z1555⟩⟩,⟨⟨(R u78 Z485 78),(R Z2035 u39 39),Z3475,(R u78 Z485 78)⟩,⟨(R u78 Z800 78),Z2335,Z3757,(R u78 Z800 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2690,Z3983,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z1604 u91 91),(R u57 Z3112 57),(R Z1604 u91 91),(R Z1604 u91 91)⟩⟩⟩,⟨⟨⟨Z161,(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z3232 u64 64),Z161⟩,⟨(R (R Z621 u5 5) u14 14),(R Z2165 u105 105),Z3596,(R (R Z621 u5 5) u14 14)⟩,⟨(R u86 (R (R Z1123 u82 82) u85 85) 86),(R u78 Z2374 78),Z3827,(R u86 (R (R Z1123 u82 82) u85 85) 86)⟩,⟨(R u92 (R Z1445 u91 91) 92),(R u51 Z2807 51),(R (R Z4034 u27 27) u91 91),(R u92 (R Z1445 u91 91) 92)⟩⟩,⟨⟨Z334,Z1865,Z3328,Z334⟩,⟨(R u7 Z720 7),Z2254,Z3658,(R u7 Z720 7)⟩,⟨Z1182,Z2414,Z3864,Z1182⟩,⟨(R u86 (R u78 Z1534 78) 86),(R (R Z2885 u52 52) u64 64),Z4072,(R u86 (R u78 Z1534 78) 86)⟩⟩,⟨⟨Z440,(R u101 Z1937 101),Z3412,Z440⟩,⟨(R Z780 u14 14),Z2276,Z3718,(R Z780 u14 14)⟩,⟨(R u86 Z1221 86),(R Z2485 u128 128),Z3942,(R u86 Z1221 86)⟩,⟨Z1563,(R u57 Z3011 57),Z1563,Z1563⟩⟩,⟨⟨Z497,Z2056,Z3508,Z497⟩,⟨(R u50 Z879 50),(R Z2351 u14 14),Z3775,(R u50 Z879 50)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2697 u114 114) u115 115),Z3991,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u57 Z3124 57),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u92 Z1638 92),(R (R (R Z3181 u30 30) u58 58) u64 64),(R u1 Z38 1)⟩,⟨Z546,(R u57 Z2076 57),Z3519,Z546⟩,⟨Z970,(R u78 Z2359 78),Z3783,Z970⟩,⟨(R u92 Z1433 92),(R u50 Z2754 50),Z3998,(R u92 Z1433 92)⟩⟩,⟨⟨Z186,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3257,Z186⟩,⟨(R u78 Z679 78),(R Z2191 u44 44),Z3616,(R u78 Z679 78)⟩,⟨Z1129,Z2385,Z3832,Z1129⟩,⟨(R Z1470 u30 30),(R u51 Z2817 51),(R (R Z4043 u27 27) u91 91),(R Z1470 u30 30)⟩⟩,⟨⟨(R u7 Z343 7),Z1905,Z3339,(R u7 Z343 7)⟩,⟨(R u71 Z745 71),Z2260,Z3668,(R u71 Z745 71)⟩,⟨Z1200,Z2437,Z3875,Z1200⟩,⟨(R u86 (R u78 Z1540 78) 86),(R u57 Z2919 57),Z4106,(R u86 (R u78 Z1540 78) 86)⟩⟩,⟨⟨Z455,Z2011,Z3433,Z455⟩,⟨Z791,(R u101 Z2304 101),Z3742,Z791⟩,⟨Z1228,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3951,Z1228⟩,⟨Z1582,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u50 Z1726 50),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u1 Z45 1)⟩,⟨(R (R Z571 u28 28) u44 44),Z2126,Z3563,(R (R Z571 u28 28) u44 44)⟩,⟨(R (R Z992 u28 28) u52 52),Z2366,Z3789,(R (R Z992 u28 28) u52 52)⟩,⟨(R u92 Z1437 92),Z2767,Z4022,(R u92 Z1437 92)⟩⟩,⟨⟨(R u86 (R u78 Z287 78) 86),Z1819,(R (R Z3262 u123 123) u128 128),(R u86 (R u78 Z287 78) 86)⟩,⟨(R u78 Z701 78),(R Z2218 u105 105),Z3620,(R u78 Z701 78)⟩,⟨(R u7 Z1139 7),Z2394,Z3854,(R u7 Z1139 7)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2841,(R (R Z4049 u27 27) u91 91),(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 Z1910 37),Z3382,(R u71 Z366 71)⟩,⟨Z758,Z2264,Z3707,Z758⟩,⟨(R u86 Z1210 86),(R (R Z2460 u44 44) u64 64),Z3879,(R u86 Z1210 86)⟩,⟨(R u78 Z1545 78),(R u57 Z2925 57),Z4138,(R u78 Z1545 78)⟩⟩,⟨⟨(R u78 Z478 78),Z2031,Z3445,(R u78 Z478 78)⟩,⟨(R u78 Z797 78),Z2329,Z3753,(R u78 Z797 78)⟩,⟨(R u57 Z1254 57),(R (R u51 (R Z2615 u49 49) 51) u52 52),Z3958,(R u57 Z1254 57)⟩,⟨Z1594,(R u57 Z3106 57),Z1594,Z1594⟩⟩⟩,⟨⟨⟨Z158,(R u50 Z1732 50),(R (R Z3210 u122 122) u128 128),Z158⟩,⟨(R u92 Z588 92),(R (R Z2141 u44 44) u58 58),Z3569,(R u92 Z588 92)⟩,⟨(R u92 Z1013 92),(R u78 Z2371 78),Z3823,(R u92 Z1013 92)⟩,⟨(R u92 (R Z1441 u91 91) 92),(R u86 Z2795 86),Z4030,(R u92 (R Z1441 u91 91) 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1843 u44 44) u52 52),Z3322,(R u71 Z321 71)⟩,⟨(R u7 Z710 7),Z2251,Z3652,(R u7 Z710 7)⟩,⟨(R u7 Z1149 7),(R Z2406 u39 39),Z3861,(R u7 Z1149 7)⟩,⟨(R u86 Z1531 86),(R (R Z2880 u52 52) u64 64),Z4064,(R u86 Z1531 86)⟩⟩,⟨⟨(R u1 Z392 1),(R u101 Z1933 101),Z3388,(R u1 Z392 1)⟩,⟨Z776,Z2268,Z3713,Z776⟩,⟨Z1217,(R Z2482 u128 128),Z3883,Z1217⟩,⟨Z1556,(R u57 (R u51 Z3001 51) 57),Z4151,Z1556⟩⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z2051,Z3500,(R (R Z490 u66 66) u73 73)⟩,⟨Z802,Z2341,Z3759,Z802⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2691,Z3984,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z1606,(R u57 Z3116 57),Z1606,Z1606⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z3233 u64 64),(R Z162 u3 3)⟩,⟨(R u78 Z628 78),(R (R Z2166 u105 105) u122 122),Z3612,(R u78 Z628 78)⟩,⟨(R u86 (R (R Z1124 u82 82) u85 85) 86),(R u78 Z2375 78),Z3828,(R u86 (R (R Z1124 u82 82) u85 85) 86)⟩,⟨(R u92 Z1446 92),Z2808,(R (R Z4035 u27 27) u91 91),(R u92 Z1446 92)⟩⟩,⟨⟨(R u7 Z339 7),Z1869,Z3331,(R u7 Z339 7)⟩,⟨(R u7 Z722 7),Z2255,Z3660,(R u7 Z722 7)⟩,⟨Z1187,Z2418,Z3866,Z1187⟩,⟨(R u86 Z1535 86),Z2891,Z4075,(R u86 Z1535 86)⟩⟩,⟨⟨Z443,(R u101 Z1938 101),Z3415,Z443⟩,⟨(R Z782 u14 14),(R u37 Z2278 37),Z3719,(R Z782 u14 14)⟩,⟨(R u86 Z1222 86),(R Z2486 u128 128),(R (R Z3943 u27 27) u91 91),(R u86 Z1222 86)⟩,⟨Z1568,(R u57 (R u51 Z3013 51) 57),Z1568,Z1568⟩⟩,⟨⟨Z500,Z2057,Z3509,Z500⟩,⟨(R u50 Z880 50),(R Z2353 u14 14),Z3776,(R u50 Z880 50)⟩,⟨(R u92 Z1326 92),(R u37 Z2703 37),Z3992,(R u92 Z1326 92)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3158,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z1656 u128 128),(R (R Z3183 u30 30) u58 58),(R u1 Z39 1)⟩,⟨(R Z567 u28 28),(R u57 Z2080 57),Z3524,(R Z567 u28 28)⟩,⟨Z971,Z2361,Z3784,Z971⟩,⟨(R u92 Z1434 92),Z2755,(R (R Z4017 u27 27) u91 91),(R u92 Z1434 92)⟩⟩,⟨⟨Z187,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R Z3258 u123 123) u125 125) u128 128),Z187⟩,⟨(R u78 Z685 78),(R Z2193 u44 44),Z3617,(R u78 Z685 78)⟩,⟨(R u7 Z1132 7),Z2388,Z3833,(R u7 Z1132 7)⟩,⟨(R Z1471 u30 30),Z2821,(R (R Z4046 u27 27) u91 91),(R Z1471 u30 30)⟩⟩,⟨⟨(R u7 Z344 7),(R u37 Z1906 37),Z3353,(R u7 Z344 7)⟩,⟨(R u71 Z746 71),Z2261,Z3670,(R u71 Z746 71)⟩,⟨Z1202,Z2439,Z3876,Z1202⟩,⟨(R u86 Z1541 86),(R u57 Z2921 57),Z4110,(R u86 Z1541 86)⟩⟩,⟨⟨Z456,Z2028,Z3434,Z456⟩,⟨Z794,(R u101 Z2311 101),Z3745,Z794⟩,⟨Z1233,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3952,Z1233⟩,⟨Z1583,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58),Z1583,Z1583⟩⟩⟩,⟨⟨⟨Z141,Z1727,(R (R (R Z3207 u122 122) u125 125) u128 128),Z141⟩,⟨(R (R Z572 u28 28) u44 44),Z2135,Z3564,(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z994 u28 28) u52 52),Z2367,Z3791,(R (R Z994 u28 28) u52 52)⟩,⟨(R u92 Z1438 92),(R u50 Z2770 50),Z4025,(R u92 Z1438 92)⟩⟩,⟨⟨(R u86 (R u78 Z293 78) 86),Z1822,Z3317,(R u86 (R u78 Z293 78) 86)⟩,⟨(R u78 Z702 78),(R (R Z2220 u105 105) u123 123),Z3632,(R u78 Z702 78)⟩,⟨(R u7 Z1145 7),Z2395,Z3858,(R u7 Z1145 7)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z2855 u103 103) u115 115) u117 117),Z4050,(R (R (R Z1498 u85 85) u89 89) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R u37 Z1911 37),Z3384,(R u71 Z368 71)⟩,⟨Z764,Z2265,Z3708,Z764⟩,⟨(R u86 Z1212 86),(R (R Z2461 u44 44) u64 64),Z3880,(R u86 Z1212 86)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R u57 Z2928 57),Z4140,(R u86 (R u78 Z1546 78) 86)⟩⟩,⟨⟨(R u78 Z479 78),(R Z2033 u39 39),Z3449,(R u78 Z479 78)⟩,⟨(R u78 Z798 78),Z2330,Z3754,(R u78 Z798 78)⟩,⟨Z1288,(R (R u51 (R Z2616 u49 49) 51) u52 52),Z3981,Z1288⟩,⟨Z1595,(R u57 Z3110 57),Z1595,Z1595⟩⟩⟩,⟨⟨⟨Z159,(R Z1734 u33 33),Z3211,Z159⟩,⟨(R u92 Z591 92),(R (R Z2143 u44 44) u58 58),Z3570,(R u92 Z591 92)⟩,⟨(R (R Z1019 u82 82) u83 83),Z2372,Z3824,(R (R Z1019 u82 82) u83 83)⟩,⟨(R u92 (R Z1442 u91 91) 92),(R u86 Z2799 86),Z4032,(R u92 (R Z1442 u91 91) 92)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1844 u44 44) u52 52),Z3324,(R u71 Z330 71)⟩,⟨(R u7 Z713 7),Z2252,Z3653,(R u7 Z713 7)⟩,⟨(R u71 Z1163 71),Z2409,Z3862,(R u71 Z1163 71)⟩,⟨(R u78 Z1532 78),(R (R Z2881 u52 52) u64 64),Z4067,(R u78 Z1532 78)⟩⟩,⟨⟨(R u1 Z395 1),(R u101 Z1934 101),Z3390,(R u1 Z395 1)⟩,⟨Z777,Z2269,Z3715,Z777⟩,⟨(R u86 Z1219 86),Z2483,Z3886,(R u86 Z1219 86)⟩,⟨Z1557,(R u57 Z3002 57),Z4163,Z1557⟩⟩,⟨⟨Z493,Z2054,Z3501,Z493⟩,⟨Z804,Z2343,Z3762,Z804⟩,⟨(R (R Z1312 u28 28) u58 58),Z2692,Z3987,(R (R Z1312 u28 28) u58 58)⟩,⟨Z1614,(R u57 Z3117 57),Z1614,Z1614⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1765,(R Z3234 u64 64),(R Z163 u3 3)⟩,⟨(R u78 Z629 78),(R (R Z2167 u105 105) u122 122),Z3613,(R u78 Z629 78)⟩,⟨(R u86 (R Z1126 u85 85) 86),Z2376,Z3829,(R u86 (R Z1126 u85 85) 86)⟩,⟨Z1447,(R u51 Z2811 51),(R (R Z4038 u27 27) u91 91),Z1447⟩⟩,⟨⟨(R u7 Z340 7),Z1870,Z3333,(R u7 Z340 7)⟩,⟨(R u7 Z723 7),Z2256,Z3663,(R u7 Z723 7)⟩,⟨Z1189,Z2420,Z3868,Z1189⟩,⟨(R u78 Z1536 78),(R Z2909 u128 128),Z4076,(R u78 Z1536 78)⟩⟩,⟨⟨Z444,(R u101 Z1939 101),Z3424,Z444⟩,⟨(R u78 Z785 78),(R u37 Z2281 37),Z3721,(R u78 Z785 78)⟩,⟨(R u86 Z1223 86),(R Z2487 u128 128),Z3944,(R u86 Z1223 86)⟩,⟨Z1569,Z3052,Z1569,Z1569⟩⟩,⟨⟨(R (R Z514 u3 3) u27 27),(R u57 Z2067 57),Z3510,(R (R Z514 u3 3) u27 27)⟩,⟨(R u50 Z884 50),(R Z2354 u14 14),Z3778,(R u50 Z884 50)⟩,⟨(R (R (R Z1339 u82 82) u89 89) u122 122),(R u37 Z2710 37),Z3995,(R (R (R Z1339 u82 82) u89 89) u122 122)⟩,⟨(R (R Z1631 u28 28) u64 64),Z3166,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z1712,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u1 Z43 1)⟩,⟨(R (R Z569 u28 28) u44 44),Z2117,Z3545,(R (R Z569 u28 28) u44 44)⟩,⟨Z973,(R u78 Z2362 78),Z3786,Z973⟩,⟨(R u92 Z1435 92),(R u50 Z2758 50),Z4018,(R u92 Z1435 92)⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z188 u66 66) u67 67)⟩,⟨(R u78 Z696 78),(R Z2194 u44 44),Z3618,(R u78 Z696 78)⟩,⟨(R u7 Z1135 7),Z2389,Z3835,(R u7 Z1135 7)⟩,⟨(R Z1472 u30 30),(R u51 Z2824 51),(R (R Z4047 u27 27) u91 91),(R Z1472 u30 30)⟩⟩,⟨⟨Z360,(R u37 Z1907 37),Z3359,Z360⟩,⟨(R u71 Z748 71),Z2262,Z3689,(R u71 Z748 71)⟩,⟨(R Z1205 u22 22),(R (R Z2456 u44 44) u64 64),Z3877,(R Z1205 u22 22)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R u57 Z2922 57),Z4112,(R u86 (R u78 Z1543 78) 86)⟩⟩,⟨⟨Z460,Z2029,Z3437,Z460⟩,⟨(R u78 Z795 78),(R u101 Z2317 101),Z3746,(R u78 Z795 78)⟩,⟨(R u57 Z1242 57),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3956,(R u57 Z1242 57)⟩,⟨Z1588,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z1588,Z1588⟩⟩⟩,⟨⟨⟨Z155,(R u50 Z1728 50),(R (R Z3208 u125 125) u128 128),Z155⟩,⟨(R u92 Z575 92),(R (R Z2138 u44 44) u58 58),Z3566,(R u92 Z575 92)⟩,⟨(R (R Z995 u28 28) u52 52),(R u78 Z2368 78),Z3792,(R (R Z995 u28 28) u52 52)⟩,⟨(R u92 Z1439 92),Z2793,Z4026,(R u92 Z1439 92)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1839 u44 44) u52 52),Z3319,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u78 Z704 78),(R (R Z2222 u105 105) u123 123),Z3635,(R u78 Z704 78)⟩,⟨(R u7 Z1146 7),Z2401,Z3859,(R u7 Z1146 7)⟩,⟨(R u86 Z1528 86),Z2859,Z4061,(R u86 Z1528 86)⟩⟩,⟨⟨Z386,(R u37 Z1913 37),Z3385,Z386⟩,⟨Z768,Z2266,Z3710,Z768⟩,⟨Z1213,Z2466,Z3881,Z1213⟩,⟨Z1553,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4146,Z1553⟩⟩,⟨⟨Z482,(R Z2034 u39 39),Z3469,Z482⟩,⟨(R u78 Z799 78),Z2332,Z3756,(R u78 Z799 78)⟩,⟨Z1296,(R (R u51 (R Z2618 u49 49) 51) u52 52),(R (R Z3982 u27 27) u91 91),Z1296⟩,⟨(R Z1600 u91 91),(R u57 Z3111 57),(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩⟩,⟨⟨⟨Z160,Z1749,Z3230,Z160⟩,⟨Z599,(R (R Z2164 u105 105) u122 122),Z3589,Z599⟩,⟨(R (R (R Z1046 u5 5) u17 17) u22 22),(R u78 Z2373 78),Z3826,(R (R (R Z1046 u5 5) u17 17) u22 22)⟩,⟨(R u92 (R Z1444 u91 91) 92),Z2806,Z4033,(R u92 (R Z1444 u91 91) 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1846,Z3327,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u7 Z714 7),Z2253,Z3656,(R u7 Z714 7)⟩,⟨(R u71 Z1175 71),Z2411,Z3863,(R u71 Z1175 71)⟩,⟨Z1533,(R (R Z2884 u52 52) u64 64),Z4071,Z1533⟩⟩,⟨⟨(R u1 Z396 1),(R u101 Z1936 101),Z3395,(R u1 Z396 1)⟩,⟨Z778,Z2273,Z3716,Z778⟩,⟨(R u86 Z1220 86),(R Z2484 u128 128),Z3940,(R u86 Z1220 86)⟩,⟨Z1562,(R u57 (R u51 Z3010 51) 57),Z4165,Z1562⟩⟩,⟨⟨Z494,Z2055,Z3505,Z494⟩,⟨Z878,Z2346,Z3763,Z878⟩,⟨(R (R Z1313 u30 30) u58 58),Z2693,Z3990,(R (R Z1313 u30 30) u58 58)⟩,⟨(R (R Z1627 u28 28) u30 30),(R u57 Z3118 57),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩⟩,⟨⟨⟨Z184,(R u51 Z1773 51),(R Z3235 u64 64),Z184⟩,⟨(R u78 Z635 78),(R (R Z2168 u105 105) u122 122),Z3614,(R u78 Z635 78)⟩,⟨(R u86 (R (R Z1127 u82 82) u85 85) 86),Z2382,Z3830,(R u86 (R (R Z1127 u82 82) u85 85) 86)⟩,⟨(R Z1468 u30 30),(R u51 Z2813 51),(R (R Z4041 u27 27) u91 91),(R Z1468 u30 30)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3335,(R u7 Z341 7)⟩,⟨(R u7 Z725 7),Z2257,Z3665,(R u7 Z725 7)⟩,⟨Z1191,Z2424,Z3873,Z1191⟩,⟨(R u78 Z1538 78),(R Z2910 u128 128),Z4077,(R u78 Z1538 78)⟩⟩,⟨⟨Z450,(R u101 Z1940 101),Z3425,Z450⟩,⟨(R u78 Z787 78),(R u37 Z2285 37),Z3722,(R u78 Z787 78)⟩,⟨(R u86 Z1224 86),(R u50 Z2560 50),Z3945,(R u86 Z1224 86)⟩,⟨(R Z1579 u27 27),(R (R (R (R Z3073 u44 44) u52 52) u58 58) u64 64),(R Z1579 u27 27),(R Z1579 u27 27)⟩⟩,⟨⟨(R (R Z519 u3 3) u27 27),(R u57 Z2070 57),Z3512,(R (R Z519 u3 3) u27 27)⟩,⟨(R u51 Z924 51),Z2356,Z3780,(R u51 Z924 51)⟩,⟨(R u92 Z1431 92),(R u37 Z2716 37),Z3996,(R u92 Z1431 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z3179 u58 58) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287717 ok2287717)
