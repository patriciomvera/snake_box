import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1570056 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 12396716465226405969936) (lf 3522857) (lf 17314234372)) (node (lf 119857371906203) (lf 68725987057741) (lf 3457381) (lf 119857371906203)) (node (lf 7449468967) (lf 131957033337000) (lf 117661971955796) (lf 7449468967)) (node (lf 864796144299262110) (lf 8389615675) (lf 864796144299262110) (lf 864796144299262110))) (node (node (lf 112710479126669) (lf 46734814781461) (lf 3408193) (lf 112710479126669)) (node (lf 14966579351) (lf 139103322218653) (lf 3359091) (lf 14966579351)) (node (lf 132503030849709) (lf 139104396091565) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704851525) (lf 1720444884832075870) (lf 5704851525) (lf 5704851525))) (node (node (lf 1543675923) (lf 122060287959238) (lf 3260747) (lf 1543675923)) (node (lf 88521223381137) (lf 140202833862875) (lf 3408255) (lf 88521223381137)) (node (lf 20804157478) (lf 1974385) (lf 20804157478) (lf 20804157478)) (node (lf 44535120437257) (lf 3350935) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 5838659603) (lf 15101272217) (lf 3490135) (lf 5838659603)) (node (lf 1333091880732508196) (lf 1013431976714698912) (lf 138549740404776) (lf 1333091880732508196)) (node (lf 106115557187741) (lf 1085498367650955440) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315497029) (lf 3375385) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 4630683653) (lf 132505178546321) (lf 3178801) (lf 4630683653)) (node (lf 121506572230805) (lf 68725718491165) (lf 3408231) (lf 121506572230805)) (node (lf 62125695688745) (lf 7584194667) (lf 131956428636256) (lf 62125695688745)) (node (lf 21475368992) (lf 2072701) (lf 21475368992) (lf 21475368992))) (node (node (lf 1433745) (lf 1531274456545656852) (lf 3522881) (lf 1433745)) (node (lf 35736342732825) (lf 139103053652125) (lf 3449251) (lf 35736342732825)) (node (lf 97318390276241) (lf 1957999) (lf 97318390276241) (lf 97318390276241)) (node (lf 5704818693) (lf 140203773386943) (lf 5704818693) (lf 5704818693))) (node (node (lf 46730922074131) (lf 122060220711062) (lf 3342673) (lf 46730922074131)) (node (lf 123705863905425) (lf 140202699579551) (lf 3539327) (lf 123705863905425)) (node (lf 12953526441) (lf 1657386792662171728) (lf 12953526441) (lf 12953526441)) (node (lf 1477224663142137864) (lf 3514795) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 18143619768341) (lf 6107586587) (lf 3277151) (lf 18143619768341)) (node (lf 101716705222793) (lf 23891640356) (lf 1523770) (lf 101716705222793)) (node (lf 139100906021021) (lf 679987) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906513101) (lf 3490073) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 22541666230281) (lf 1080987069898653840) (lf 3473719) (lf 22541666230281)) (node (lf 2214846487) (lf 139103053766869) (lf 3539303) (lf 2214846487)) (node (lf 62126769446957) (lf 8389533805) (lf 62126769446957) (lf 62126769446957)) (node (lf 869299194305118384) (lf 208915598770268) (lf 869299194305118384) (lf 869299194305118384))) (node (node (lf 5435957257) (lf 118761551593620) (lf 3375433) (lf 5435957257)) (node (lf 53328528744465) (lf 69825498701911) (lf 3391869) (lf 53328528744465)) (node (lf 106114751733905) (lf 8523751535) (lf 106114751733905) (lf 106114751733905)) (node (lf 1630279) (lf 140203706269886) (lf 1630279) (lf 1630279))) (node (node (lf 117108525703317) (lf 15101272279) (lf 3424597) (lf 117108525703317)) (node (lf 3020201989) (lf 1585320401457348688) (lf 1277980) (lf 3020201989)) (node (lf 1414197357163462698) (lf 1657386792661942320) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 8560262142083443769480) (lf 3162383) (lf 8560262142083443769480) (lf 8560262142083443769480))) (node (node (lf 1261025489527668744) (lf 122060556427418) (lf 3408225) (lf 1261025489527668744)) (node (lf 58827831877675) (lf 7449665575) (lf 1753174) (lf 58827831877675)) (node (lf 139100905906333) (lf 1900728) (lf 139100905906333) (lf 139100905906333)) (node (lf 8707854109071898083468) (lf 3326235) (lf 8707854109071898083468) (lf 8707854109071898083468)))) (node (node (node (lf 110512261177481) (lf 6107619411) (lf 3391803) (lf 110512261177481)) (node (lf 12819112095) (lf 139103322218709) (lf 3441009) (lf 12819112095)) (node (lf 62126769446929) (lf 68727060930605) (lf 62126769446929) (lf 62126769446929)) (node (lf 869298094524989600) (lf 139104060407996) (lf 869298094524989600) (lf 869298094524989600))) (node (node (lf 11879456905) (lf 1540282755446358086) (lf 3490121) (lf 11879456905)) (node (lf 106113677910173) (lf 69825364418591) (lf 3506557) (lf 106113677910173)) (node (lf 8855301943827497287824) (lf 69826438324271) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1638599) (lf 3252619) (lf 1638599) (lf 1638599))) (node (node (lf 1677910035) (lf 14564368585) (lf 3359063) (lf 1677910035)) (node (lf 335911) (lf 1585320401323032608) (lf 116559507521576) (lf 335911)) (node (lf 104466222637210) (lf 132507192074449) (lf 104466222637210) (lf 104466222637210)) (node (lf 1794253) (lf 3326223) (lf 1794253) (lf 1794253))) (node (node (lf 7969822190145161576584) (lf 68725718605909) (lf 3539297) (lf 7969822190145161576584)) (node (lf 129754989961356) (lf 16175145161) (lf 2080894) (lf 129754989961356)) (node (lf 140200686117039) (lf 15571026104) (lf 140200686117039) (lf 140200686117039)) (node (lf 62128917192777) (lf 3309861) (lf 62128917192777) (lf 62128917192777))))) (node (node (node (node (lf 2483101701) (lf 132506252353741) (lf 3195179) (lf 2483101701)) (node (lf 119859250970779) (lf 68725987057693) (lf 3506533) (lf 119859250970779)) (node (lf 12819243183) (lf 7449976939) (lf 123159530176596) (lf 12819243183)) (node (lf 1581121) (lf 8523833451) (lf 1581121) (lf 1581121))) (node (node (lf 112711552966797) (lf 1531274456545771588) (lf 3440961) (lf 112711552966797)) (node (lf 1318945) (lf 139103053717709) (lf 3391859) (lf 1318945)) (node (lf 106114751783081) (lf 132507057627309) (lf 106114751783081) (lf 106114751783081)) (node (lf 46734143692805) (lf 210015244730478) (lf 46734143692805) (lf 46734143692805))) (node (node (lf 1812127763) (lf 999917878962077846) (lf 3342667) (lf 1812127763)) (node (lf 106113677893777) (lf 140202833862871) (lf 3441023) (lf 106113677893777)) (node (lf 20804157462) (lf 62129856946257) (lf 20804157462) (lf 20804157462)) (node (lf 1477224663142154308) (lf 3416479) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 10256777031044749778962) (lf 14564270233) (lf 3539287) (lf 10256777031044749778962)) (node (lf 1333088032240467976) (lf 1013431976446263456) (lf 1409068) (lf 1333088032240467976)) (node (lf 139101174472891) (lf 1085497268139327664) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315628109) (lf 3408153) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 1122313) (lf 132506252353681) (lf 3359031) (lf 1122313)) (node (lf 6936696433977169445004) (lf 105180088500219139439820828) (lf 3424615) (lf 6936696433977169445004)) (node (lf 62126769446959) (lf 68727060930667) (lf 138554572243056) (lf 62126769446959)) (node (lf 175926222913568) (lf 1711436586065690716) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1433759) (lf 120960776315076) (lf 3547567) (lf 1433759)) (node (lf 53328528777241) (lf 1826911) (lf 3187075) (lf 53328528777241)) (node (lf 106114751766673) (lf 7584211051) (lf 106114751766673) (lf 106114751766673)) (node (lf 117111747322053) (lf 17114710238) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 46731190542357) (lf 123709622509781) (lf 3227987) (lf 46731190542357)) (node (lf 123708011454609) (lf 1008928926708973726) (lf 1245208) (lf 123708011454609)) (node (lf 12953526425) (lf 1657386792662171696) (lf 12953526425) (lf 12953526425)) (node (lf 8560262142083443769540) (lf 3547567) (lf 8560262142083443769540) (lf 8560262142083443769540))) (node (node (lf 1261025489527685140) (lf 14967087323) (lf 3318163) (lf 1261025489527685140)) (node (lf 127555698294953) (lf 23891312676) (lf 1572928) (lf 127555698294953)) (node (lf 106115557073053) (lf 203417839091762) (lf 106115557073053) (lf 106115557073053)) (node (lf 14832738501) (lf 3522841) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 40133852274697) (lf 5839167571) (lf 3506487) (lf 40133852274697)) (node (lf 6375612447) (lf 121510733455517) (lf 3285391) (lf 6375612447)) (node (lf 35737416572945) (lf 7584194637) (lf 35737416572945) (lf 35737416572945)) (node (lf 869299194305118368) (lf 16980476124) (lf 869299194305118368) (lf 869299194305118368))) (node (node (lf 3288604689) (lf 120960574849172) (lf 3408201) (lf 3288604689)) (node (lf 53330676293657) (lf 53332690001951) (lf 3416479) (lf 53330676293657)) (node (lf 132504104607913) (lf 7584210991) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839069255) (lf 3187075) (lf 5839069255) (lf 5839069255))) (node (node (lf 14228324501) (lf 14564384969) (lf 3473749) (lf 14228324501)) (node (lf 1315075283132653572) (lf 12986944728738600452128) (lf 131951865233436) (lf 1315075283132653572)) (node (lf 1414197357163462682) (lf 1657386792527724592) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 8560262142083443753096) (lf 3211535) (lf 8560262142083443753096) (lf 8560262142083443753096))) (node (node (lf 101715094462613) (lf 1810525) (lf 3440993) (lf 101715094462613)) (node (lf 1342130966160048171) (lf 24025874502) (lf 1835104) (lf 1342130966160048171)) (node (lf 106115691405487) (lf 1769656) (lf 106115691405487) (lf 106115691405487)) (node (lf 1712209) (lf 3391773) (lf 1712209) (lf 1712209)))) (node (node (node (lf 110512261243017) (lf 5839151123) (lf 3522875) (lf 110512261243017)) (node (lf 14966595743) (lf 123709890928797) (lf 3457393) (lf 14966595743)) (node (lf 91882494582086001678942224) (lf 8389501005) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1613893) (lf 139104060407996) (lf 1613893) (lf 1613893))) (node (node (lf 14026940553) (lf 1540282755446358038) (lf 3162443) (lf 14026940553)) (node (lf 123705863954589) (lf 12913153249393756520478) (lf 3539325) (lf 123705863954589)) (node (lf 483379) (lf 8523735087) (lf 483379) (lf 483379)) (node (lf 1753287) (lf 3285391) (lf 1753287) (lf 1753287))) (node (node (lf 2080579607) (lf 14564368537) (lf 3408215) (lf 2080579607)) (node (lf 385063) (lf 123710025212113) (lf 117659019165736) (lf 385063)) (node (lf 104466222637210) (lf 132507192074417) (lf 104466222637210) (lf 104466222637210)) (node (lf 1786060) (lf 3195157) (lf 1786060) (lf 1786060))) (node (node (lf 10404368998033204142098) (lf 53332555767885) (lf 3375461) (lf 10404368998033204142098)) (node (lf 3288719399) (lf 16175145129) (lf 123158187999296) (lf 3288719399)) (node (lf 140200686117023) (lf 8523849851) (lf 140200686117023) (lf 140200686117023)) (node (lf 53331750363153) (lf 3375401) (lf 53331750363153) (lf 53331750363153))))) (node (node (node (node (lf 4630585349) (lf 132506252353737) (lf 3309867) (lf 4630585349)) (node (lf 1286173) (lf 68725718556749) (lf 3539301) (lf 1286173)) (node (lf 1450033) (lf 7315742763) (lf 131955623329876) (lf 1450033)) (node (lf 175926222913568) (lf 8523833435) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 148437157003280) (lf 1531274456545771540) (lf 3473729) (lf 148437157003280)) (node (lf 35736342749209) (lf 121510330736797) (lf 3539315) (lf 35736342749209)) (node (lf 132503030849705) (lf 139104127393965) (lf 132503030849705) (lf 132503030849705)) (node (lf 4899512325) (lf 210015244730462) (lf 4899512325) (lf 4899512325))) (node (node (lf 5570256915) (lf 122060287959190) (lf 3178833) (lf 5570256915)) (node (lf 123705863938193) (lf 140202833862815) (lf 3473791) (lf 123705863938193)) (node (lf 170427658059798) (lf 62129856716849) (lf 170427658059798) (lf 170427658059798)) (node (lf 1477220814650114056) (lf 3449251) (lf 1477220814650114056) (lf 1477220814650114056))) (node (node (lf 10604445847) (lf 8265118743802991411352) (lf 3277149) (lf 10604445847)) (node (lf 1333091880732508168) (lf 1013430876934635680) (lf 116559775957036) (lf 1333091880732508168)) (node (lf 103916399599773) (lf 1007699) (lf 103916399599773) (lf 103916399599773)) (node (lf 14027432133) (lf 3424537) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 22541666164741) (lf 1008921229187940496) (lf 3408183) (lf 22541666164741)) (node (lf 8117414157133615939724) (lf 139103322218715) (lf 3457383) (lf 8117414157133615939724)) (node (lf 35737416605737) (lf 8389501035) (lf 35737416605737) (lf 35737416605737)) (node (lf 175926222913568) (lf 208915598884972) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 11678236816) (lf 990910679573102740) (lf 3227975) (lf 11678236816)) (node (lf 53330676293661) (lf 53332690034775) (lf 3219847) (lf 53330676293661)) (node (lf 132504104607917) (lf 69826572574827) (lf 132504104607917) (lf 132504104607917)) (node (lf 13691846853) (lf 17114710206) (lf 13691846853) (lf 13691846853))) (node (node (lf 46730922074117) (lf 14564384981) (lf 3375445) (lf 46730922074117)) (node (lf 3020234789) (lf 1843297) (lf 109961363914776) (lf 3020234789)) (node (lf 12416524441) (lf 13577312605488510795824) (lf 12416524441) (lf 12416524441)) (node (lf 7969930299079227113608) (lf 3178761) (lf 7969930299079227113608) (lf 7969930299079227113608))) (node (node (lf 1261021641035644936) (lf 14832853147) (lf 3342687) (lf 1261021641035644936)) (node (lf 127555161366664) (lf 195720318058532) (lf 1638472) (lf 127555161366664)) (node (lf 139101174472877) (lf 15638143161) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906480325) (lf 3195163) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 40134926082057) (lf 6107603027) (lf 3522871) (lf 40134926082057)) (node (lf 2080595991) (lf 139103053766813) (lf 3375473) (lf 2080595991)) (node (lf 62126769446953) (lf 7584194605) (lf 62126769446953) (lf 62126769446953)) (node (lf 869299194305052832) (lf 16980476092) (lf 869299194305052832) (lf 869299194305052832))) (node (node (lf 5436219409) (lf 1761367) (lf 3424585) (lf 5436219409)) (node (lf 53330676293649) (lf 69825498701855) (lf 3441021) (lf 53330676293649)) (node (lf 132503030800529) (lf 69826572574767) (lf 132503030800529) (lf 132503030800529)) (node (lf 179226167279687) (lf 3195139) (lf 179226167279687) (lf 179226167279687))) (node (node (lf 1237015) (lf 14564384921) (lf 3490133) (lf 1237015)) (node (lf 3154452519) (lf 1585320401457348640) (lf 94569274638376) (lf 3154452519)) (node (lf 104466222637210) (lf 132507192107241) (lf 104466222637210) (lf 104466222637210)) (node (lf 876635) (lf 3244303) (lf 876635) (lf 876635))) (node (node (lf 101715631349911) (lf 53332555817045) (lf 3490145) (lf 101715631349911)) (node (lf 59926672416781) (lf 24025874470) (lf 1966192) (lf 59926672416781)) (node (lf 106115691405471) (lf 15571026104) (lf 106115691405471) (lf 106115691405471)) (node (lf 62127843418185) (lf 3522845) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 92369178460297) (lf 12470404365078758055954) (lf 3350935) (lf 92369178460297)) (node (lf 10671579287) (lf 139103322218701) (lf 3482023) (lf 10671579287)) (node (lf 97318524526761) (lf 8389500973) (lf 97318524526761) (lf 97318524526761)) (node (lf 46734412161093) (lf 2089087) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 11879587985) (lf 1540278906820018198) (lf 3195211) (lf 11879587985)) (node (lf 123705863954585) (lf 12913288357382577635358) (lf 3359103) (lf 123705863954585)) (node (lf 417811) (lf 140203907735727) (lf 417811) (lf 417811)) (node (lf 1646665) (lf 3293443) (lf 1646665) (lf 1646665))) (node (node (lf 47830836387863) (lf 15101272265) (lf 3424599) (lf 47830836387863)) (node (lf 1384489) (lf 1013431976714764496) (lf 123156577386536) (lf 1384489)) (node (lf 12617998490) (lf 1085498367919587504) (lf 12617998490) (lf 12617998490)) (node (lf 5436448837) (lf 3211543) (lf 5436448837) (lf 5436448837))) (node (node (lf 102815008792731) (lf 68725987057749) (lf 3391845) (lf 102815008792731)) (node (lf 7449485359) (lf 132506789159081) (lf 117661166649416) (lf 7449485359)) (node (lf 140200551866543) (lf 8389615723) (lf 140200551866543) (lf 140200551866543)) (node (lf 62127843385361) (lf 3408169) (lf 62127843385361) (lf 62127843385361))))) (node (node (node (node (lf 4630618117) (lf 123709085524113) (lf 3326251) (lf 4630618117)) (node (lf 10478164982626875768844) (lf 68725718556701) (lf 3359079) (lf 10478164982626875768844)) (node (lf 35737416622121) (lf 1941613) (lf 131955757547606) (lf 35737416622121)) (node (lf 21475369008) (lf 8523833403) (lf 21475369008) (lf 21475369008))) (node (node (lf 1302673) (lf 1531270608053633044) (lf 3506497) (lf 1302673)) (node (lf 53330676293663) (lf 139103053717661) (lf 3252619) (lf 53330676293663)) (node (lf 132504104607919) (lf 131957301805228) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704884293) (lf 210015244632158) (lf 5704884293) (lf 5704884293))) (node (node (lf 1220629) (lf 118761685827734) (lf 3211601) (lf 1220629)) (node (lf 123708011454621) (lf 140202699612375) (lf 3506559) (lf 123708011454621)) (node (lf 20804059158) (lf 62129722499121) (lf 20804059158) (lf 20804059158)) (node (lf 1477224663142154248) (lf 3482023) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 1253401) (lf 6376087579) (lf 3211615) (lf 1253401)) (node (lf 1333091880732491784) (lf 23891640388) (lf 131952938975276) (lf 1333091880732491784)) (node (lf 139100906021037) (lf 1007667) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832771277) (lf 3473689) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 40133852209157) (lf 1080978823225868432) (lf 3424567) (lf 40133852209157)) (node (lf 8117414157133615890572) (lf 123709890977949) (lf 3506535) (lf 8117414157133615890572)) (node (lf 62125695672361) (lf 68726792478765) (lf 62125695672361) (lf 62125695672361)) (node (lf 175926222913568) (lf 208915598884956) (lf 175926222913568) (lf 175926222913568))) (node (node (lf 1187857) (lf 120960776315028) (lf 3342663) (lf 1187857)) (node (lf 35736342700049) (lf 69825498701915) (lf 3375485) (lf 35736342700049)) (node (lf 132503030833297) (lf 62129856929839) (lf 132503030833297) (lf 132503030833297)) (node (lf 14228750533) (lf 17114579134) (lf 14228750533) (lf 14228750533))) (node (node (lf 10182728842672787832836) (lf 119311441764505) (lf 3391829) (lf 10182728842672787832836)) (node (lf 2751766533) (lf 53332690051153) (lf 131951596797976) (lf 2751766533)) (node (lf 105565532782744) (lf 13577312605488510795824) (lf 105565532782744) (lf 105565532782744)) (node (lf 8560262138234951729288) (lf 3326217) (lf 8560262138234951729288) (lf 8560262138234951729288))) (node (node (lf 1261025489527685128) (lf 14967070875) (lf 3375457) (lf 1261025489527685128)) (node (lf 1044936280432255112) (lf 195720318058532) (lf 1736788) (lf 1044936280432255112)) (node (lf 139101174472861) (lf 1900760) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906611405) (lf 3277083) (lf 15906611405) (lf 15906611405)))) (node (node (node (lf 9740205152083120300036) (lf 5704933395) (lf 3359035) (lf 9740205152083120300036)) (node (lf 6375596055) (lf 123709890928845) (lf 3408241) (lf 6375596055)) (node (lf 62125695639569) (lf 68727060930637) (lf 62125695639569) (lf 62125695639569)) (node (lf 869299194036617376) (lf 16980345020) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 10805715081) (lf 52232641372183) (lf 3457353) (lf 10805715081)) (node (lf 87046200935750735069642768) (lf 69825364451415) (lf 3473789) (lf 87046200935750735069642768)) (node (lf 132504104607889) (lf 8523735147) (lf 132504104607889) (lf 132504104607889)) (node (lf 14362935495) (lf 3227907) (lf 14362935495) (lf 14362935495))) (node (node (lf 17044108140563) (lf 15101272277) (lf 3539285) (lf 17044108140563)) (node (lf 3154452519) (lf 1585320401457250336) (lf 1376296) (lf 3154452519)) (node (lf 12752224443) (lf 132507192107217) (lf 12752224443) (lf 12752224443)) (node (lf 181426532859980) (lf 3260687) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 101715631349897) (lf 68725987057755) (lf 3514795) (lf 101715631349897)) (node (lf 103365905588364) (lf 24025546790) (lf 2064508) (lf 103365905588364)) (node (lf 140200686117051) (lf 15571026104) (lf 140200686117051) (lf 140200686117051)) (node (lf 62128917192781) (lf 3178785) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 95118293082253) (lf 1744981) (lf 3375425) (lf 95118293082253)) (node (lf 12819095707) (lf 123709890863261) (lf 3539313) (lf 12819095707)) (node (lf 106114751783085) (lf 139104396091597) (lf 106114751783085) (lf 106114751783085)) (node (lf 5167980613) (lf 69827243663455) (lf 5167980613) (lf 5167980613))) (node (node (lf 14027202705) (lf 1540282755446259734) (lf 3244363) (lf 14027202705)) (node (lf 123708011454623) (lf 123710025195735) (lf 3383707) (lf 123708011454623)) (node (lf 3959840787) (lf 16108085422) (lf 3959840787) (lf 3959840787)) (node (lf 44535120453641) (lf 3326211) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 5838675991) (lf 123709622395033) (lf 3473751) (lf 5838675991)) (node (lf 22542605918217) (lf 1013431976714764448) (lf 131952670539816) (lf 22542605918217)) (node (lf 106115557187757) (lf 1085498367919390896) (lf 106115557187757) (lf 106115557187757)) (node (lf 6241787981) (lf 3277079) (lf 6241787981) (lf 6241787981))) (node (node (lf 120409073885339) (lf 53332555767837) (lf 3424613) (lf 120409073885339)) (node (lf 7449468971) (lf 15638012073) (lf 131954818023496) (lf 7449468971)) (node (lf 140200551866527) (lf 8389615707) (lf 140200551866527) (lf 140200551866527)) (node (lf 62128917192721) (lf 3424553) (lf 62128917192721) (lf 62128917192721))))))
set_option maxRecDepth 524288 in
private def p1570056 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x159600880b100e112fe038806b002217d2071c00d01c512ce12884be895b10ec27344ab842e0892254c59f09a1129e128836e894b0c542ee44a384a60dba1f3c3d507cd12761f383d503891016000840501e5126e0a78372891b04340c341d3889a11bc11482d9033607cc0e94477819a0ba2235c10f062a10f606686048347068c114441d8276172a185c13b02e717940c340e7819a039a06ac13b01aa05020aac10b0616159a095c20b06c5047e0af811f025605cc0aa802c87e310741f843cf883a0f3a000c46b00010876253821c885b129c216442b895a10f21dac4ad07690f6e25683da804b12ac01244018856100221ac4a908690f4625983d0883312cc20c446188ee118221cc4770871112e24e849a886f127424643d5893a10da1b5c4a506d50f46251836a843b112c10e402587a200921dec3d5004900061de80008103022404044bf85860b7a233c21300be08ea1ebc3d70049075e15d81d70aca119a1dac3b5000112860d081c48837015412344178856106a04cc4bf082d00f601e8098825f0b041d74121825e04840164407897e12821e0c0f303ae0f04203463184d60eba2d9c5b3071d121e25f848705e5079e0f381ef06bd18be0bb81568c5b0ae415b85668c570c1c2f946298442088a1fbc02507a212ac1fb462786520d42249c37b071d0f5e24983d68a9f12fc2a741958b3600b408f819484430884175462584260892311c32906c118861b1861f83de076a0bac16102e907ae0f581e7039505660bb816102b2065403e81268c3b0b0c120461b871e18661b282228c2f084c11e461583f20d4a122c0550489184e02a82ab048918461bd83a488bb070c11c845908610f161e2845c8c1f0c7c1c9460d8a460fea1bcc2fb06f1182e21481888c130a0c1c744438886075a290c5ed0a420622303c2f90b1d18162e385df05d1180e0fd81c68c03084c0d082270b0e0b9a0e7c26305fe006c0e745ff84fa08922fec13b030a17ee29085ec8bf30be412e83768bef0d9411245f580b601641dc45f383420b9a2f8c2ab049116ce2d982248bdf09441b945ed80be050a0bac17502ab01f40aa458b83660bda240c2e70b1612021f5c31107190f9625483e487970f2c1f543d387a600922f5c1b305e517a60a585288bcf053429445e58846103c2e5447d804603e21e1c421078611f21ffc4a907fd174e02585d28bc7157416c45e183f20b6221fc43f03ad15e605481888a8315e42eb444f8a82113a2efc58307f917760d082ee8bb709fc2eb45d9834215fa2ebc1a1045117560a5825506e5174e05585d1802a01c2232c26106e5110623283bb83ae0eec22045cf81b20bda1f4c47707d11736035851d830a14741f245cb81b2050229bc16b032206640bd85368b930e041c6852d030d11f623e82e88b8f0364070454386ce150a2e2c0d901c5157e059855f071908ce148823288b312fc22c408184da020204dc09b007a00b215fc2bf0481170e20584ae824b04940164127826e049c016443b863e076a1d9c3b30876075a2e0c33105620e9a2dfc11903fe0d4a2dec37b071916ee198850e8b73084c11d45b7870e05422dac367074916ce25a8451895211422d8c367071d16be19883488b5b0c1c1cd45ab82920bfc1b8443d887a075a0bfc17d02fe00b22ccc2c3075d1626028859887830f04221417382e616222d4c2b10749047608e802c8b4f0a9c2d2c169072d11ce0a684728b470be41b745a185420e5a2cfc16f072d097e102825f05c916762a984ae8b3705e40bd802c8ad315a42434599854e08ba2cbc14b06e515ee190857a8b2b05b41cb43f389660fca2c9c30704e60e4a2c8c1ed03d60e4a2c7c25d06dd163629882ea8b17127425b458982ea00b22c3c481093a114a04cc103013200b21fac3cb07e9161624b8583896611f22c0c13b028111ce1318572878b0f14239457f8426089a2bec321072915ee0b6839487db12b41f6457985b215662ac844e8a6314c423e457784e608aa201c4ad080515d613183788ae70bfc1bc447f895211fa2b8c3c508fe0bb22a1c543030d15be2a9846e8adb07ac0d6456b849a0dca2b4c4bf0929159e01281d707a61596256843c8ac70a9c1cb4561853208ba2afc52d031d1576213847588ee11d22adc25b06e912c616a84b10ab312cc23845578aa612522a1c3a3097b150c25e448b8952122a20ac3cb0829155613f80ad05a9154e25f84bc8aa3122c25484c28a9f121c17a409d813a01922a6c0a9031d152e261840f8952103a2a4c4c30a8f12a422e4545860e0e522a1c4bf083d150625983e28a7f0a1c1c744a189420daa29ec13b028514ee012801707a212ac1e6453984e60e2a217c42f07b300941e083d88a6f030c01645358292147a1e3c411078e123417a4455816606221e4c3c908a914ce29681888a6312cc210452f816606241c7852d884214ae25984b08a53096c1b9452784160b82292c47b0a4712fc2434521883e102e25f840a8a3f0bec1b8451d8952108a1dcc001004a0ed425683d2876f00041dc83b68a3712742404429879610a228cc2910546076a28bc4b3089d060601380290301145600081d7076e129c21f451385320e4a204c20b026a0d821dfc00107820efa08dc02502360f4425584088177031405d802c8a230cf41d6450f81b20bd2199c0db06660bd2286c111030d) (ReplayFast.packedGroup 6 0x13b40fc8353093e10a40c384ea83db008c0b280f680471c2c01181da83571c2c04481ab03b506b631984f48113059411881ad045602240ae41ad82ca06b40f6847c8e1b05940ab41ab83560a9411546a18d420e52385c16500fe0572255c04909551616198858486bb0d840f4835c8dd709ac1d543f78a2e14ac37540b787ee02da384c0cd01ce0c542ef85dc8e0f036417b84910916105426187058b6a172a381c43903851c06130814d06f11bfe14883928163004c05846fd84fa0dec1c784af0aa616a20aac11902a91a9e15886a6803b0be400e44ad8cb212b237dc5ed06d710541b543e7880203820e3c6c7086502c60fd80b1038e0f9c037468d80be1a3237cc1f90385170e1c085c2874313b41d084f08ceb19d41d346f7890611d416b466f8cde088a1ccc2a907310e8619883a08deb012c2ed46f383f602d416c43c5878a08fa0f1c66903c506460cc819102f202e2345c1a103f219bc2eb4233835a08ca30dc1b300be1a2c179456d8a2e14ac30d42318ada08c2378c365047915a62b4834a8ddf0cec1d145d1815a09fc2e8464186f619022b8c57109691a6e0f681ae8a2305e428845d18d360b522a7c31106f60e2c198854f095d158605985d08497092c2b045c38276172c2e1838e8c130a1c31244b1850612c22acc37b0c110b462ac82d0874306cc15883a08cbb0d9432e82708ddb03640a246eb8bee0e2a334c37d0cd103ee07e80fb05e9030e154831f073502e606180b900590cfe1358631067e0eaa374c59d07451b9e20f84548dcb107c0c446e3849a08ba187c37d061e0e320c9c251085e04c61b7812385fe06e204dc131024605242cd819301360eba370c2fb06dd12f630884bd08a91b7e0dc86d68d8b0f44244414580be06cc362823d06d2051434282f68d8b1b1422f46dd8c6615462a885ba8c4302cc13e82d4806f03640a3401d84ba08140e8801d006e00e433d82e304d6188236dc3690479127624e806e8db30e942b782d48daf093403246d5861a145230bc05f0366185a369c0cf07691b4612b849a8d9f0c442f946cd86ce0e32320c63306620c44320463b85ce18ec0e146cb862212060d0827d09020e422c3c5870be510fe0a68370862f0c5c1c841e3871e0e340f18277087d1b2624486c78a2e088a2a1c173066204542a146c5886e0bda156c2b3055a159a361c2590b45055608581550ace0df41c64335866a0cb42b344b189620e3a337c66f03911a6e34d84708ae7094c2b946c18366071a2f5c3310bd51afe29985bc8d171a2c11f42d783f20b5a032c24700ca0902050c3250735019605080648d7b0cc417946a58826103c23084c30d491aee0dd825303711ae620f818c8d6f04640c746b5831a18041a74671866a042c33883a68ca709ec0ce86530ab3156411146a987061aa2359c21304711ac60e182f30a4610c2357c10b03191ab602a80788d570cc431983a70706167a354c3850acd08ee02f85ed06d208ea353c455083e11642a986a584760d942d4455d87560aac16b855d03191a8e18a834a8d4307bc1cb469f83f20d4c34ec4970b0617ca34dc51704490cfe0bc833e838b116c22f858307aa10dc17581c501be0bda1d0c2f3091e122c23084c304720d941d0454183f2012c055827f0a811a6610982250472145c22d4697852a076a34ac25706dd1a4e2c382228d230a340ed42ef85de066c115468f889e01aa0b9c11502e5146628c8396878f0f1c0a2468d815601aa33fc1b30cfd1a2e230848e8d130a641cb46878c02063a2b6c56d045d16462c881ac8ce710a422a461d814e0622300c44b0849119e1268240826b17b43398466824b04d4092457f86de0be40dc442f84a218721a1c1a1036618042bf844d08a6148c1ea82f30686070a0dac2ab01460b7a06bc2f505e6035c21781b48d0b10dc208468386ce0e8a340c13d076919fe06c82f70922123c20a84610b960da411c467d83420b9c31d81c88ceb155c1a444b788ee0c7428d84b707190e8615883a0844309f41c784b508fe11440d085d70be619d4111831b061a085c1108443019e0efa23bc31d08ed19ee102825d05c919e60a9804302a2054c182807b07e2110a33bc04b0152174233ac21504f219b41c7467388c2104a338c55706a105ae268816b09c519be1ea84528a9b04542a6452f84fa14ba2a5c13b0b96152c31b466d896a1144111455f821a157a335c583035306a406782ea8cd30c341c64667842a088a19cc3390745199629583ea888300540e2428b88820a2a04ac09502a5135608884d486570cac179442d885a06d417b46638166063a330c05b0a79197e02482268cbb0aac1d2465b822a061a101c20305c1196619281da8caf02b40c4413f827e085c1e843b781c2000c072432f876a0edc1e9832f087d077e13a82d483bb077c0ee82288cab0fa421381888ca707dc13d82d0820f041c0c34651822602bc0c6464f870e025c1d2464d8312192e20f85530c6d19260d082268c8f18e425e81888c8b0cc41d0434585ae0d141d34643865a0c241a541398056009c09c46418aae0d2a31fc00b00e118f620f8553074d18ee2c184328ba7174c025827f07c6145c2eb45858b0a0d2a31cc3870b5118de1c386328c6b09d413d84428bc70e1c0c384bd0c65062e2f1818a8c670cc41d1460585f2128a2f2c1a105d5167e15782b50acd)) (q (ReplayFast.packedGroup 6 0x13c00b838307660f32027c3a3009e0e92006c00d00e1030604f854a811b09ec0fb82d880f30cd41d3838502160b3c35a40618d5e06341d382b50689013e15a83348037006c27c4041863a1afa00dc4f300c2179c27784eb0036019c27b8009848a1bf413e8493097211d403184b508a20dec2578553074612ec214840b030e013c07e804107a60da434085ff0012088a00dc4ef09d601840a68103011a01840ab80f3037613440a6837902d204a427884e900360bfc0e784b103a201540f28211018201e2079c061011a055c07984d082af0954131812989a213c427681690ab2131c23081b309fd0236030814d011a040e056827f02060de427a812909e217042b78554825313d42b984ed0bc2068423784710aa6145c30c81ac820709fc12a826309e213b410984ad0aa90236030814d011a0de426884f501e606ec27883a10562170400d82ff039e131c0e8846103ca08442dc80c10d5903ce0a6837909ea0cc42b984ed03f2055c0d0831506120c4c27180f309d20e1c09d86370982131c2c1813f07a210e417582150392110c00183be81e70e24094408d84aa098c26884f104260ac427680c309ea07e432981a105a219c4139827507360c1c33a832d0886023437b82e6816b154c1b3839f0b6901060a080410285018e15a84ce809f02d40c6803505b10106020822506ca0bd41d183df02020f5a020c04100c60f741ef83db07ae013c08080090ba101f608a831100f9018603084f281af100404b40898b62172a030c4eb09ae035c03084f7048a1342030c0d703aa13dc030841f0aa6040c278406181ae071c0ea84f706f60214246808909d2041c0c3861d022604ec278855907a613241f68403082a105c29e815102a6018407940898112138a0eac1c700a21b8c152829303b503ce03d81d501e5035e26b8533038e0edc27882b10b12035c2f14533838e0edc2c485e30a66107a2f1c65709a114ce205849f0c2600da122c0ad0a65071e275824509ad070e0d081c703850e9e19a86a907450e161d383a5070a0cd22a8c60b08f10bd6109821700c509161db82450aa2178c17a84f48bc7154415884f106de0be430f45518cae035e24f841e813f0cc408a82b1056a063404f841f03f207fc29180d68a970454198863d03190bd617a86dd06ce172a122c4d109de152c2a882b109e20edc15584f704fa09142f1840c848b091401b45518a9617ac27b454b8aa213a42a5813b0b96102c20f848d0b52138c2be84f48a97152c27445518aa205a406184f505ea05a4061862885eb103c2618411086e036417a86328c5313d42e585bb06ce122c26181ac8c3f0aac1a845518aa213a409d8387074a132420a85ca8aa305a4061855109e9030e06185f18d2e0e5a2a8c3310aa20e9a2f5c27d0c2213042f1c52b0925155615885548baf00c416c40a781b2162a046c0a70119174630c83a2876f13cc1db84d6895b12b423843b784c6095427882b10cfe13b204bc523081603642e5849f006e143c09e80970676018c1ee83df076e0ed22d4c17109c5167e0d0858d821a03342c68186893f102c2a98704876f0f5c08983b685fb134424f84f684130bf4104459182ce138a104c20903a1161608a85e28ab313a431c84f08a6714cc2ac41df855e077a243c331090d0e861d084f48ac30d942b0439f87461bbc19b859e85eb0e7c17a456383421a4c175423989de0ac410981b3047213bc0e2c1a1038915862f883a48a4b061c0c48113016d13fe15886b289f706842c185170c52175a267c0a705a912c615886390a9216e224fc0ad093d12b60d086c6893f0dec2584095812a19e21d8c49f075d0b2616483b0893f0b24016447d858e0eaa1fcc16707290fde2ef85e487330c941cc4377867a00b21a8c1b904810a2e1a08395072e0d5437584ac84db0444331406d883601b2118c29101dd07be14c80ee811f05c42b1408b84e61b8a041c08b011e09b404141cd86360a2a077c591045500fe0b38396807700ec01f80ee836f0be41bb415d85621a920abc69d0691027e04f818c8273000c29d40d3862217ac29285f2800300041fc80d2823f06cc11c40f984260ac42e840f78cc6107c20584590475027e3008350811b02d41ec4081819a038203ec1870a5a16f2029c25d04a206da01ec1f9069100e62c282e8804705940118039023e03da01cc49f02ca008c38680f7007a00e404f80f900fa023201cc4d70072127c0b2802301f20c8c27a40398252008c23e81150072190427c403982ca1c2c011812908fa036404484ef093e03e40f481ef0d360c1c06e834101ee04e40ab815d007a05fc0478039008e014c04084f304fa08c42768263039a06c417b83f70911127e38581da88fb059407b811f09d50aee13e854e846313bc188811504621a7c27942318102187c04740818102014c13082e48357052c02941298e1604a432c84f6811b07bc04641298046059407c411d80be0aea04fc0f702520472044c08904b206aa044c09f04ae022204fc09f04b602220f6c4f5022a135a04fc16502ae0594011809f01f1040e1bd85a8813f0c1c0f6849f013e0484081802d0252047c082847d008e08c426784f2846308c427d44cf830e108c21283e50896133c30a84ec899f137c267856109fd08c611884f4893f05940ae447d83da00f4011870b02ca023c15281da8463) (q (ReplayFast.packedGroup 6 0x25c27a4099829a132a04bc4f700f30cc4188837b0dd216f202ac13b0087084c37d4005800a135a00bc13b070e15e420f840b0aa6101c29e80550ac10016000804304ba087c0028079009d001600b8001000a13a404ac58509e9001600283970d421a42002c16709ea07b400284e281270a7405040438086005c27680d903421634271832107f213a41c3813b0b02103420884190b0604fc21b81510be606a428780ff060a1012021c01709ea07b402184ec8123134403fc2a10b49010e0c385310002010c274807f019a023627183f902ce0c94348839680ff1774252830700f70fe42714017802e13da03cc57f040a097417c85f90396074403b81af03d619ea00bc01709ad00961bd861708c6116c2a384290a56130c0c381890b7a124c30883a30dde00cc181802480c30dac0a3404f84ba15fc00e40498dda13c200bc061009e000401e81870312005c08280a309da19ec17c820504e6070200bc03d06f600041668189020e005c034853f009201e4292401783420dec00b40798c2202442648415006d01a625780d70975005e0d981870312041c00b87070226018e04980b6808704ec1c38115030e107c2108425081602642a985830896190c06a853d02a2054c1d183a50c9e099c021806306260c541e040638bba0d4c06781fd03ea0cba030c37b00020b3403081070312194405283d908da018c03484af0b7a0e3c142856706060e8c26284370a1d01a6205849f023a00da031c279042a0e3c257840b006e01a42d9406186f6107c210840b0aa6127c295803707460e3c02f805b066e0a1413c81d680af13842a1850a809f135c2a184f48093041c0c480930a4900f620f84230816148c24f83ff006e173c11b8096802f084c00b403980620c5434e403182221a8a012c2850c59005e143866d0a7d003618d862c8013084c08f400784f20e3a002c0cd062a00e2000c00109e5000e20f840b0132025429e400183060e7400d84cb0166002427b807b001a001c01884f500021154088841f08461094213855307ca112c23a81df011a001413985ad004a01c4001801703fe0cc41a74017809e01e41c182b507660b5c1e68016804b060c1ce801b0996013402480b3001213dc0068007006213d40008455083e109c23a8005084a112c088803d03fe0d3c1968024807b060c1ce801b0996013402480b3001213dc0068007006213d422a841f084e11d4002808d03be154c0278383004b0efc31a4005811a077c085806080030e740c1801b001213dc265800d00f6001c01884f5000200942748387000a09d413d803d083e154c0ab403d870e02cc0c686af0232013c26484c5079610542258071000619842b383350a760c2401e4005816603e4002402580020e740c184e300f6006c265800909ee0034003803109ea015c26880b307320094139827504f60e6c18381db00fe115420f8421084610942a9851707ca112c32e8071044e000c0d085bf01e50096012845480030e740c1807b0036132c0068049009a0002030c0630169015e26b80b3009609fc09480f908e203c4002400d83060e7400d807b001213dc265806109a2003406685a8801b0e740c1800909ee006c265806109a2037405980c309ea07b4331841f0846109404f855307ca112c139827504f600341cd83070c8616fc31a8079077e012402b85cc80c30214025827f0bc6062c060402581660502002c0b3021603043578025079a063436c82af00c211bc23c84710aa60f2c28b83a300e2001411440618166042c06086af0bc2023403084c9079604e4038400986f614bc004407b873a060c03d81ce83ab094c1b941c186f60d841b18329060e07041d141d38a9216d2006c04d0019073e00d84f706f614bc26541c7804613420e0c59d071506760d08571071505060a080c1884e11d405980f90181062e0598565022614720a0c423084e0f9423a85d700e1042e08c81ff031500160028115066a067400b40f9856a018c36c847101e3145c2fb40c185b2077c20f84210846154c28b83e500e208a42fb81dd0382013c1008447088a10ac0128383067101ee08584f3018203e4003c4d7016601ec268800709ea1544094400784fe012c059834103121084211842707e6145c1f28475010e001c114407b816602140b485a909d201ec32684f480f713a41c380b30312107c213840b0132154c23a813b0cc214f42c08059074615640ef81530b6e0404302807b01e213b41f783f10c6a1bcc1eb412984fe012c05981df0aaa018c16c808d0bc213c40ff84ed04a60bfc05a83e10c7e074a07cc4f3021600c407c827309e60e6c18383c308a903e627a80f90ce611e207cc0b303be018c16c808d03fe1b9c05ac40b0aa602d41d380db028100c606184d1009603e4278860509da1bd422b84290bc5001e003803080c3063408c80608183042c27980b301ba030409481ed031e107c2a9815702d2134413f809e82af13a41c381ac825302cc09484d10096195433b84ed0c0a03e4278412982d216a4086848d083e108c2a983ff0ab21814276801501cd030608584f30182134413f8129013f027c2794129809603e42e984f10c0a13b2060c10b09e6030c27a80b30181027e27a80dd03da02cc331842708ea027c16a410b8036132a081c2ff094500c611482d900e200c40ee81c10402005c1e7844881e7) (ReplayFast.packedGroup 6 0x6c29084f0804311f41d584f1055604d200dc2c70139003600384d100fe0a841c985a10b52006c1a0811109d204ec0c18067001a006427881350bfa0aac05183af05c206040f4820e80370a841c984f5003a076c16083ab067a0d5c05d82e0800f001c27b400d8bde064c0a740078306019c003800d003309741b7837305fe053a003c019001a06e4217807309da13d427886170312061c22d80a50a56001a00cc019001b13cc010800c803306e421784d109da13c4376805309ae13a417d801902fa05fc05d801b07521022039c41f08b213b430b84f080d30be41b840578b961a142e74039821a00e202ac5510bc1014e1c08054809f044418c8187083e1084205852b00671b342f6401b8a4e0a3c00d4021816614bc0c483670bf50036000800c8037076c14f8202801b02cc13e852f03120d9c1bf841f0842109c205801b08ea050c234862100b60af2003c00d000e055200ec31f05520e4a00cc12f00ce16641d7803309e20aac0dd81db0042134402582870d3206cc276801d04ba0062010c59909e200cc042829f018a19ec276800908b6117c2c183d50c56166427881b3006604bc0ed84d100420a7c105804f03e2135c0cd8440809f0ebc1628033024a0bec0954041889e189201cc477019a0f9c2424033875e0eb4162837680630344176401b8a56001c1c783910ada0df40f083ba801b0a1418b400786fe001a001c0030daa0b9a001c2790ccd0006000800d0206000a00bc05f00610006000800d04b201cc00140018002006c280805f002e03fc018c2b10181005e00680170007003400d8067009e000c01986050dae06c401884dd0166137c35e84870916107c24a84c300721abc35581f7062616ba018c00d0066006c033804f00061b5c0d886050062150c2844033801a000c12c81830036019c0a781b7009e00cc27984f500360454331841f0aa61704278403380a61372001c00d000618140204003803600cc08c804f000603fc0008501056203dc08a810d022603e2027c0330006003400d8067009e1a24020c069023100ce00d818300ce0034019814f03a900ce27b84d700820dec00d84f109e600cc08582b109c613a401182fc8083006c006806701e2013c10f8057008201e426f4041859a006c020807d09d2141c09d80d70bd901061bd807d0a0e12dc06c805f09ce051c011840b011a134a018c4f5090e1b9a001c00d0006000427786c30082006c01884e909ea192c22a40318036164427a826d0c020cc4018406980020472029c06909b5010602984f2800713dc02984f3003602cc02084bd048a0abc079800309d1025620f8421081614ac2d885ec80e70bfc1b74053801a014c30384f480a703c400680530532097400d80670662025403984f10252028427484950062164204ac3410036135c04a84e902ce05a42c884d100621804057405389ee003412e801b00ce025c27a820505f217e40278053094e074427880e906c60d8418383290b7a028425741318cca1082079c4d102ca138a060c15d0bda074c11d400d8036019c07886df001901ce12680c0807b06cc01e400d803601cc07880f3001904a6094813b0bda13c2094c3870816103c20f84c3074a06d40c4411d8a86141208cc00109b1044e2be84e4821702cc32341078af2017c20f840b0a7903fe000850281f3000428240f384ae07ba04ec249013a09c206bc37b081a102c20784190a56107c26181530cd216f424985790c22099c0e6400382760dec35f81890636000a01ec05f0816116401e408d81521b92045c2ab08cd01de12b86e0801b003427b403d8db617b2006c0f10036019c006803d049a1b5c09884d6807b0034078803d003601ce27884f300d3017c353403d84ae01e426b86e109e9003600d837b01e2019c0dc86d7007a13f402f8037081a102c207852b083e130c1c686690ca2041c0068610807b012400d4033863a157a00dc4cb01e2179c1ce8183003600cc27b8183073a006c26b829901ae03642a184f500a600f4278806909d216042088437014e13b42fc82f904be081403b81d080d30234289810d060e10f201ec56b049601cc123403380661c0403c84f48067135c01e854309ea061c089810700a60b3429486c309da01a405381b309121c1c29582b7057200cc24986690512159a034c183073a035c2788069048e124c039808a81e3000427740d784c2006a06ac1310dad0306253812300c902de1b585ca816b0c6c17340af8152153426a818e8143102c2a986830bd9018e1b38142806706240c3803300c5027e0b8839880330064104405380a615fa049c68102850246054804b00d500e605786b6804b0c841fc401785fe163a002c0a900961a3c2ec40018002009404f8017000a181c27640058002001400b82fb094e13c402f861708c6116c20a85170a7a1764274804b0121005e00080050142094425382ff02460afc27a84ed066200e4271808d09d2005c26885a90126076a050c00109e2084c27a833101420d9c1c385ed09d2102c046841f0a19028627a81ad0df6131409d844b09d200c4046409f8002001404c85ef0142000400280b709e2027c05a40b788e6132a05ac4cd029a119204fc1b309ea068419884870d62107c23d8187068e17ca012c4f7013e000400280b505f6129c30384f1004a13b205ac001000a028638084ca813f)))) (q (q (ReplayFast.packedGroup 6 0xc5403d406185fe024404c837480830dbc27682ff001613ac26b81730cb60d9c098402b84d6076a008c5690a1d002e27685a30015003602f8213002e003427c84d1013a13a41c0813b00a9002e1b9814909ae13d40a584cb002213dc00584f9005211ac271402982da1a841cb833f03b5002e06c83310b76124429183cb082a100424a841d00c2002c274859100f21a8408f81db052a03b414884d109de02ac025834b021212fa008c4f506e6052426b846b09c60c440a584cb005213bc008858305ce066c01584e902be13d406c862f09f215dc2a7402b8a560e0429c822a805313d41b9814909ae11ac0a584cb09da00a40208010805304a401484f880230364206848907fa0ccc00880e3006d00a6271827304fa0a1c05f84d102d600a401580a10329010618885830a56145c255838b06fe0102094c0d90576046a01ec37b04fa033401e412589ae01f42e984e30a6e134204dc1490136064208fc307062a0e540b684e281eb06cc0d08129024901760d9811f047e086402e856681bb0eac1d6817b01f102fe05f80f501e2035406e40b5842e02d4001413581420662097c27f00961a2a08cc545023104ae0e2800905560eac19486b105e60b3c364411b81b20c441bd85bb0a9e148c2458273092a130c08d40df81be1282094c5930c7502f605f8196805b032405e802c81bb03740164125842606cc0e14115822a1a1a077c05301dd01f606684770bbe01f2071c05f00b610b41de4059812601641da404180820b9c0d481a70a29018606780e28023004403040ef815e03ba091c0af0725047606380a50481035e06b83aa82370cc43228349055607cc07940e181c218342c541198b5e155c31b40cb82420d7a05fc0bf019600b208bc0c70481044e052836e8223079c07f410b818e0eba007c1b303f210e423086c1047a08fc007821b05660ee2060c0c101da076a083c0af072d040e166826481ff0b3410640f9859a0b2a07bc2e309e503d616f84f281e70b7427940f185ca13ca064c0c909e5032e06584f2817b02f427940bf817e13ca076c28d09e503a610584f281bb081c27940d785b613ca06ac2c509e5034616084f2818f0b0c27940c5852e13ca060c29d09e502ee15084f2815f0a6427940a984c213ca052c25109e5028606384f2813b056428880b8812f0974279409584261b14053409181ba001a047c0cd094902362f784f2810f004c301408582920dca040c177075901fe0a4837880fb00542e2407982c60e5a03bc59b076101c6127822e80df052c2ad406b8bd213ba032c1b300ad018e17c857480c3045c072405581b20182027c015009b0fdc2e24047809a068a019c2fb087d0036006803280830df4186838a803302cc00c403d863a0672019c04b0d19002e0878080800f135c003800b00ee00cc274808f09a2019c00e810709e100ce0b38518800f135c03b800709d200cc01e84f6800f01dc005800509ee00cc278805f004613440548047059a001c020404789e60a0c04a8656807b00f427984f1027602cc290403d87021a5417d82ff09ea0c4401e84af071900ce033801c800f001c0c4401b834a003c24e400b8016135a00cc1f90c4e1572005c01b0016011c03b804f09c602a4088801904b2014c136842709da11d40fc85e10aba09cc1948033072500661b782ff0031014e12b84f280330444054803d0d71002e00c84d1009e01dc029836f04b202a4278805f007a0f8420f806f0016061408280ec80a70bec27a404f80ce01dc00ec24d01a9006e00c801d009e134427b828309c60c6400d826c809f13440548064803b13dc271805309ea02cc03b86e1049a13c402f831d0039011e00c84d0806310a432b401d8312107c210840b0a56018c1c6401989c600c403b85a709d20a9c09d818309ae006427980b3009e13c402f85ed0bfa104c08883e909ea01ac361801d008e08cc0ed404f849a040c077401980ce095c00c80ee80670c1c35a403189c6013c27b80b30312107c210840b0a5601dc01884f1063a00ca018c24d084214ac187858309ae1b8418e84f5072209cc1408277000e08ac2218059033600c41df403d89e200f4276404f800a060c033807100aa13dc27184f30146001403b829b096613c4027804080e300140c1806700e20154032c07709e6060c033869504ae0064091806509c604440c784210a56107c22c84f709da13c40d983eb00be1bc203bc00509dd01c6002818300ce014c02ac4d90da21372029c005008313bc279807709e90086025827f00810016000800509f1006e2968390800f107c210840b0a56050c1b383ea800b0014003805300360014003818300ce008427984ed04fe02a402a84f48037006c002800700a7012c279827f09e20106020868c803700140038605003613b426b85d309e5006e30280dd000a0d04003804b015213b4279827f0bb6113422b84530a4610a41e583f50a3606140488071010e17cc07d805b002603d408d400d87c6145c0258608800b019c0c18019000e06e421784f100be00142764007801a13cc05984d1000e006c0c484250896014c039c2a90d2d014e059818300ce0e5c1c985a50b520c1c27481110bfa13c401084ed03f20d3c194855c8043094c081849a8037001c26884f5003a003427980c302d213a434b813b09ea02cc033839303b600841aa836f0d76) (ReplayFast.packedGroup 6 0x135a00cc4f1000a001c27a814900be0064051819702ee050c09d84e88033017c058801b00320acc04983d280330f1416b400f89e2001c27a81b30872021c0a2805f01b6003a009c005000e13d4365802709ee120c01483c909c61bd408784d109ae05bc04d400d800a001c27a81f9003e135c009801909ee003408f84ef069a06842f983290c7611ec04082f1081616042744013800a001c27a81f900ce125424b849908b2148c2c18435004e13bc00e84f10d8206cc2c580130df20cac1798101033e0ab402e40278d9617cc08f84f6803f001c27a81f9002a007c24c84350d82072427881a1049a13ba00fc015000e13d400281f9003213dc08f800d0cfa13ba006c24d001900661888614801b047c1a6832901ba076414886ff0b2a0c9a002c00709d6001404884ef001a014c12c801909d90036275809100ce126a003c00d0012132c003807f005d001e0068373001a002426b814f001a002c0de8009004e001c265807d0dda138c27886df003d009e006800909961b8401c84d6801b003402084ed004e00cc28f84cb09ae00b40224027801a010427680630996018403184cb00860104276800d004e13ac01884f1014a0dc428f80690a220492034c12706b60b22018c21f00c6010c020802709d6003411a81030062135c0998511017900c60318041006213b2031c00d008213b412d8255015213bc278827d0342084c0d985630446147c226845309ae148c1ea80df05ed010e006804109da009c275817709d20e0409d80430996095403584f1012a018a021c04109da0034021806189de147c12680608087009c275817709d204ec1c0859b026e05e4006804109da010c27880a50a3e0492020c00d00d1009e006802709da0104031c51f09ad009e12c8063004d010603284f1008200c637684ca801b003401984ca801b00340338031029d01961268255004f13bc00284ca801b14d40a584d7099601140a584cb0072009c276825904a613bc00684f0804f052c26580390dda01f427884e3049a007e27785d309a205ac04e8511017201dc013801f0356020a003c4cb000e025c052803109da018627880578dda135a003c4cb00a2135c003807f09d5014600581bd099606e408e8048807313dc01c805109de014c3618123046210ea028c4f700720014275857b09c60334022804f0015011604b80a5009213b201cc4f7005a13b4005825904a613bc278800509d6008401c4033808200cc26b4041801200ac131825b04aa13b427784f1042606840d9812a805b13dc01884d7005a13bc00284eb0af6138c066803f8bca120c1e486f5007313440b780c2806314d4017c09109d500b627b802d03b60a8c307402d837a08c412680488033135c05984f503da045400c402589ee06f401284eb0056132c00280ef09dd00ae0548008804b13dc060802500a613bc05284f10152132c27b8343009612a2012c4f70012132c012802d0056021426b402d82da041a015c015015e138c18a810f019a039c1fe858305dd009627b84ef004a0e5c27b84ef0012132c0b684e3010a135c00a810f0e11009600484cb034213dc13980bb09a2012c08f85870451008e271816d01820e5a008c0110236135a008c001010a13aa004c011001606f4012802309f20dbc370837309ae052c275802b09ee002427483810276107405b8065081a13c420c852b06a2031c0a9822103c609a4022821c8013036427b803909c60eb41d7832906b20cf4287848f08c2002401781c680130aac085802d01a213c407881db00120314277402f80621242015c4f90dc2135c1b7800b075a0ca41aa850f072a0e4c2488631082a076c20e82a309d213bc2cf8590804b002c03381bd06de0dcc04c83008023019c00581bd002213dc01184f906de0dcc04c830100ce0dcc04c84d7029613ac00581bd005e0334271828b004a0c842d484e903020e4c268841d0056104420580ad086e107c0c2850f020a0ca4088835e805f002c1b9814b09d6019c04c84d7005e13c40de81b9007e17142e3810d09c60a2c01283210b5213a41c984d102761074139802b00ae103420984fb015a06fc23a84ef01160b4a01fc1bd03720fec205841b006d00be06c8065027613a401284e3021a033407040238002008a008c0110047165c2754011801606f400084f9002213d4370837306de06e426b80d9004600e4271802b005e03a40bf84e90276019408b84f0805f03cc06a83a901a2076c19180ca805700ac1ac80d6805700ac06a826b075204840f381da805706f40dc80f700ea0324121817f09e213a409d8064804700ac18e84e3005e09cc011402f80560c74271802f0047170c274802309a2195c20f8421081614ac044402f84fa0a0c27784d100a201c411684f10336029c0d9867f091e0b3c381402b800213e424084ef005609cc14184d100a201c411684f1033606cc33f82cf0c7500ae2e1839109d212bc25d84b502fe102c291842908fe00bc2e5850f0c3a061c174813d01fa1b4c1e9401186220dcc1a0800109f2019c005809909ae07b432d85c908421094274852b089605f41c8861506a609cc01681f301e1002e276800b09d6000427c806109ae168c0f68011061613a2008c4ed001613ac00084f90b4613d402084f700c2135c0f6807b00560ca4008402b875610f42718591007e1a84015407b860e)) (q (ReplayFast.packedGroup 5 0x7ec01b850f067617d200ec0090996003427a801105f6135c005800509f20004275803d019a00fc27b40198012132c005800d09ea004417d80568013003427a801105f6135c00284f900160004275802b0baa002412d823909e10046005800509f2003427a800109d60044265802b0baa01bc27884ef056206cc0d0821309fe117422f81c503e610dc26b82f30266188a008c00d09ea001427c800109d6002c008811309e21bb426b8149026603aa008c067001a13d400284f9000213ac00581bd002213c436f853509de135c2e9801509a2013406684e302d604b406184f704fa003c00d852303e6188c2874011801a13d400284f9000213ac00581bd05621bb430d84d706520524099836106ba00ec07f400d801a002c00284f9004a0044052805309e2034c277400d801a001427c800109d60064265814b001614a400f400d800a13e400084eb0032132c0a5800b03f213dc2ea84f1056214a427781a1042600341684019800a13e400581f9000213ac00e84d10042006427b816f0231008600e84d1000a13e400084eb09d2006427b807300f100660058019003f1b2c277401d803213bc2a0800a8033019c1a0800b037a001427c86df0741005e1f185830a2e001427c800109d6002c0d0866b0bca192406680b5004613da005c00b09da094c27880190996025c002801709f1001e0d085170b0619ac003401b802a068433781c90866145c2c1866b0169000e00a81a104e60a1414384d1014203c40f981c90866145c2c1866b016a197c0014013802a0684218800f039209cc14381f309a20284078400f8342113423d8047000f02d41114005800a132c004800709ea00142658019001e13ac032825b015213c40fc801301ea13ba00cc4ed04c6002a009c0050996004c277825b0011004e00384f50d9613da007c005099617a4277800709ea0024015826304aa13b427886cb03f203d427b400d84e609fc2544005800e13d40338005001a002c00984f1003207e41b9814909ae005400d86d709de06840e484330b06003a00dc00d001606f40dc400f802a023c0074019800a003403383730292014426b4013801a002c00283730292015a006c00d012e13b400384f5004a003405284f1012e13b402984ef000e13d430b845b0b061b3a006c00d09da094c12c80050b5613c4277800509ae004c194805f01b20084268801909d205dc0b0817502b60ebc13780f8803304ec1e3401389ae13c42778213000a02042748005000e13d402f813b00aa11ac1c084e3005213da007c4e30d9604bc27b84d102d6027c2f8400d801a041400984ef049a13c40d9800f0826123c07d8019014e) (q (ReplayFast.packedGroup 3 0x3427a801105f6135c00180cd0001000e00580090996003427a801105f6013c26b4001801a13d400484cb0016003c00882fb09ae033c0008003011a0122001c0090996012c005800d09ea004417d84d7002a06f40dc836d0dda13c4036800f001a13d400882fb002e135a000c00d09ea001427c800109d6138c096800f0016004417d84d70012132c00a84d102d6030c09a84f706da036400980030816148c00d8007006e143c02c83fd00b60cec072803507a5003e005800d09ea004417d84d70012132c00a800509f206f400084eb003213c436f84ef003a174c02684d102d6033c06184f704fa003c00d840b0a46) (ReplayFast.packedGroup 0 0xd09ea002c0de801105f6135c00484cb000213bc36f80488003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570056 : (runProg 5 (evenMask 217) (s1570056,get4 s1570056 0) p1570056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h26 h27 h28 h30 h31 h44 h50 h52 h58 h59 h60 h64 h66 h73 h90 h113 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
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
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z811 81)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u51 := (R (R (R Z4029 u26 26) u90 90) u115 115)
  have good : Claims4 f s1570056 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),(R Z2034 u39 39),Z3515,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33)⟩,⟨(R (R Z647 u69 69) u73 73),Z2343,Z3780,(R (R Z647 u69 69) u73 73)⟩,⟨(R u7 Z1148 7),(R (R Z2696 u114 114) u115 115),Z4132,(R u7 Z1148 7)⟩,⟨(R Z1600 u91 91),(R u57 Z3112 57),(R Z1600 u91 91),(R Z1600 u91 91)⟩⟩,⟨⟨Z288,Z2126,Z3615,Z288⟩,⟨(R u71 Z749 71),Z2371,Z3833,(R u71 Z749 71)⟩,⟨Z1212,Z2794,Z1212,Z1212⟩,⟨(R u50 Z1726 50),(R (R Z3232 u59 59) u64 64),(R u50 Z1726 50),(R u50 Z1726 50)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z2217 u105 105) u123 123),Z3666,(R u1 Z389 1)⟩,⟨Z795,Z2411,Z3882,Z795⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),Z2859,(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z1831,Z3328,Z1831,Z1831⟩⟩,⟨⟨(R u27 Z509 27),(R u124 Z2268 124),Z3722,(R u27 Z509 27)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z2485 u128 128),Z3997,(R (R Z992 u28 28) u52 52)⟩,⟨Z1529,(R Z2910 u128 128),Z1529,Z1529⟩,⟨(R u37 Z1911 37),Z3432,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2056,Z3545,(R u1 Z44 1)⟩,⟨Z685,Z2349,Z3786,Z685⟩,⟨Z1189,(R u50 Z2754 50),Z4149,Z1189⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z3158,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z2143 u44 44) u58 58),Z3619,(R u71 Z321 71)⟩,⟨Z770,Z2375,Z3861,Z770⟩,⟨Z1220,Z2806,Z1220,Z1220⟩,⟨(R u50 Z1732 50),Z3257,(R u50 Z1732 50),(R u50 Z1732 50)⟩⟩,⟨⟨Z444,(R (R Z2222 u105 105) u123 123),Z3696,Z444⟩,⟨Z802,Z2427,Z3886,Z802⟩,⟨(R u124 Z1438 124),(R (R Z2880 u52 52) u64 64),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3337,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z547,(R u37 Z2294 37),Z3754,Z547⟩,⟨Z1013,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),(R (R Z4018 u26 26) u90 90),Z1013⟩,⟨Z1536,(R u57 Z2928 57),Z1536,Z1536⟩,⟨(R u101 Z1934 101),Z3437,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨Z158,(R Z2061 u103 103),Z3577,Z158⟩,⟨(R u7 Z710 7),Z2361,Z3792,(R u7 Z710 7)⟩,⟨Z1197,(R u50 Z2764 50),Z1197,Z1197⟩,⟨(R Z1654 u128 128),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z1654 u128 128),(R Z1654 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z2167 u105 105) u122 122),Z3652,(R u7 Z341 7)⟩,⟨Z776,Z2388,Z3874,Z776⟩,⟨Z1225,(R u51 Z2811 51),Z1225,Z1225⟩,⟨Z1765,(R (R Z3262 u123 123) u128 128),Z1765,Z1765⟩⟩,⟨⟨Z479,(R u124 Z2255 124),Z3710,Z479⟩,⟨(R u50 Z883 50),(R (R Z2456 u44 44) u64 64),(R (R Z3962 u26 26) u90 90),(R u50 Z883 50)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z2884 u52 52) u64 64),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z1869,Z3382,Z1869,Z1869⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z2325 u105 105) u125 125),Z3759,(R (R Z572 u28 28) u44 44)⟩,⟨Z1032,(R u51 Z2613 51),(R (R Z4026 u26 26) u90 90),Z1032⟩,⟨Z1546,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),Z1546,Z1546⟩,⟨Z1957,Z3449,Z1957,Z1957⟩⟩⟩,⟨⟨⟨Z186,(R u57 Z2076 57),Z3591,Z186⟩,⟨(R u71 Z739 71),Z2367,Z3828,(R u71 Z739 71)⟩,⟨Z1202,Z2768,Z1202,Z1202⟩,⟨(R Z1658 u128 128),(R (R Z3208 u125 125) u128 128),(R Z1658 u128 128),(R Z1658 u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z2191 u44 44) u59 59),Z3658,(R u71 Z366 71)⟩,⟨Z787,Z2401,Z3878,Z787⟩,⟨Z1233,Z2821,Z1233,Z1233⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),Z3322,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R u27 Z496 27),(R u124 Z2263 124),Z3716,(R u27 Z496 27)⟩,⟨(R u51 (R u27 Z926 27) 51),(R (R Z2461 u44 44) u64 64),Z3990,(R u51 (R u27 Z926 27) 51)⟩,⟨(R (R Z1496 u89 89) u125 125),Z2891,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z1891 101),Z3390,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z597,Z2335,Z3764,Z597⟩,⟨(R (R Z1127 u82 82) u85 85),(R u124 Z2690 124),(R (R Z4033 u26 26) u90 90),(R (R Z1127 u82 82) u85 85)⟩,⟨Z1588,(R (R u124 (R Z3104 u122 122) 124) u128 128),Z1588,Z1588⟩,⟨Z2028,Z3495,Z2028,Z2028⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z2051,Z3519,(R u1 Z38 1)⟩,⟨(R (R Z651 u69 69) u73 73),Z2345,Z3782,(R (R Z651 u69 69) u73 73)⟩,⟨(R u71 Z1163 71),(R u37 Z2703 37),Z4133,(R u71 Z1163 71)⟩,⟨Z1606,(R u57 Z3116 57),Z1606,Z1606⟩⟩,⟨⟨Z293,(R (R Z2138 u44 44) u58 58),Z3616,Z293⟩,⟨Z758,Z2372,Z3835,Z758⟩,⟨Z1213,Z2795,Z1213,Z1213⟩,⟨Z1727,(R (R (R Z3233 u31 31) u59 59) u64 64),Z1727,Z1727⟩⟩,⟨⟨(R u1 Z398 1),(R Z2218 u105 105),Z3670,(R u1 Z398 1)⟩,⟨Z798,Z2414,Z3883,Z798⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z2862,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3331,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨(R Z515 u3 3),(R u124 Z2269 124),Z3724,(R Z515 u3 3)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z2486 u128 128),(R (R Z3999 u26 26) u90 90),(R (R Z994 u28 28) u52 52)⟩,⟨Z1530,(R Z2911 u128 128),Z1530,Z1530⟩,⟨(R u37 Z1913 37),Z3433,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨Z141,Z2057,Z3572,Z141⟩,⟨Z699,Z2351,Z3787,Z699⟩,⟨Z1191,Z2755,Z4163,Z1191⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z3179 u58 58) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z2164 u105 105) u122 122),Z3620,(R u71 Z330 71)⟩,⟨Z771,Z2382,Z3866,Z771⟩,⟨Z1222,(R u51 Z2807 51),Z1222,Z1222⟩,⟨Z1749,(R (R (R Z3258 u123 123) u125 125) u128 128),Z1749,Z1749⟩⟩,⟨⟨Z453,Z2250,Z3701,Z453⟩,⟨Z804,(R Z2430 u103 103),(R (R Z3942 u26 26) u90 90),Z804⟩,⟨(R u124 Z1439 124),(R (R Z2881 u52 52) u64 64),(R u124 Z1439 124),(R u124 Z1439 124)⟩,⟨Z1865,Z3339,Z1865,Z1865⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R u101 Z2304 101),Z3756,(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1018 u82 82) u83 83),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),(R (R Z4019 u26 26) u90 90),(R (R Z1018 u82 82) u83 83)⟩,⟨Z1540,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z1540,Z1540⟩,⟨(R u101 Z1936 101),Z3439,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨Z159,(R u57 Z2067 57),Z3578,Z159⟩,⟨(R u7 Z714 7),Z2362,Z3823,(R u7 Z714 7)⟩,⟨Z1199,(R u50 Z2765 50),Z1199,Z1199⟩,⟨(R Z1655 u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z1655 u128 128),(R Z1655 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z2168 u105 105) u122 122),Z3653,(R u7 Z342 7)⟩,⟨Z777,Z2389,Z3875,Z777⟩,⟨Z1226,(R u51 Z2813 51),Z1226,Z1226⟩,⟨(R u51 Z1773 51),Z3318,(R u51 Z1773 51),(R u51 Z1773 51)⟩⟩,⟨⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R u124 Z2257 124),Z3712,(R (R (R Z490 u66 66) u73 73) u90 90)⟩,⟨(R (R Z885 u17 17) u26 26),(R Z2457 u44 44),Z3976,(R (R Z885 u17 17) u26 26)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z2885 u52 52) u64 64),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z1870,Z3384,Z1870,Z1870⟩⟩,⟨⟨Z575,Z2329,Z3760,Z575⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),(R (R Z4027 u26 26) u90 90),(R (R Z1046 u5 5) u17 17)⟩,⟨Z1581,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),Z1581,Z1581⟩,⟨Z2011,Z3452,Z2011,Z2011⟩⟩⟩,⟨⟨⟨Z187,(R u57 Z2080 57),Z3596,Z187⟩,⟨(R u71 Z740 71),Z2368,Z3829,(R u71 Z740 71)⟩,⟨Z1205,(R u50 Z2770 50),Z1205,Z1205⟩,⟨Z1712,(R (R Z3209 u122 122) u125 125),Z1712,Z1712⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z2193 u44 44) u59 59),Z3661,(R u71 Z367 71)⟩,⟨Z788,(R Z2404 u39 39),Z3879,Z788⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u51 Z2824 51),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),Z3324,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115)⟩⟩,⟨⟨(R u27 Z499 27),(R u124 Z2265 124),Z3718,(R u27 Z499 27)⟩,⟨(R u51 (R u27 Z935 27) 51),Z2463,Z3991,(R u51 (R u27 Z935 27) 51)⟩,⟨(R (R Z1497 u85 85) u125 125),Z2892,(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3413,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117)⟩⟩,⟨⟨(R Z621 u5 5),Z2340,Z3775,(R Z621 u5 5)⟩,⟨(R u7 Z1135 7),(R u124 Z2691 124),Z4072,(R u7 Z1135 7)⟩,⟨Z1589,(R u57 Z3106 57),Z1589,Z1589⟩,⟨Z2029,Z3508,Z2029,Z2029⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z2054,Z3524,(R u1 Z39 1)⟩,⟨Z652,Z2346,Z3783,Z652⟩,⟨Z1182,(R u37 Z2710 37),Z4136,Z1182⟩,⟨(R (R (R Z1627 u28 28) u30 30) u31 31),(R u57 Z3117 57),(R (R (R Z1627 u28 28) u30 30) u31 31),(R (R (R Z1627 u28 28) u30 30) u31 31)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z2140 u44 44) u58 58),Z3617,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z764,Z2373,Z3841,Z764⟩,⟨Z1215,Z2799,Z1215,Z1215⟩,⟨(R u50 Z1728 50),(R (R (R Z3234 u31 31) u59 59) u64 64),(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z2219 u105 105) u123 123),Z3689,(R u1 Z405 1)⟩,⟨Z799,Z2418,Z3884,Z799⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2869,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R (R Z1842 u44 44) u52 52),Z3333,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u91 91),Z2271,Z3746,(R (R (R Z540 u67 67) u73 73) u91 91)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z2487 u128 128),Z4008,(R (R Z995 u28 28) u52 52)⟩,⟨Z1534,(R u57 Z2924 57),Z1534,Z1534⟩,⟨(R u101 Z1932 101),Z3434,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨Z155,(R Z2059 u103 103),Z3574,Z155⟩,⟨Z702,Z2358,Z3789,Z702⟩,⟨Z1193,(R u50 Z2758 50),Z1193,Z1193⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z2165 u105 105),Z3645,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z774,Z2383,Z3868,Z774⟩,⟨Z1223,Z2808,Z1223,Z1223⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩⟩,⟨⟨Z455,(R u124 Z2252 124),Z3707,Z455⟩,⟨(R u50 Z877 50),Z2435,Z3948,(R u50 Z877 50)⟩,⟨(R u124 Z1440 124),(R Z2882 u52 52),(R u124 Z1440 124),(R u124 Z1440 124)⟩,⟨Z1866,Z3351,Z1866,Z1866⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R u101 Z2311 101),Z3757,(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1019 u82 82) u83 83),(R (R u50 (R Z2566 u49 49) 50) u58 58),(R (R Z4022 u26 26) u90 90),(R (R Z1019 u82 82) u83 83)⟩,⟨Z1541,(R u124 Z3098 124),Z1541,Z1541⟩,⟨(R u101 Z1937 101),Z3443,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨Z161,(R u57 Z2070 57),Z3579,Z161⟩,⟨(R u7 Z716 7),Z2365,Z3826,(R u7 Z716 7)⟩,⟨Z1200,(R u50 Z2766 50),Z1200,Z1200⟩,⟨(R Z1656 u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128),(R Z1656 u128 128),(R Z1656 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z2170,Z3654,(R u7 Z344 7)⟩,⟨Z778,Z2392,Z3876,Z778⟩,⟨Z1227,Z2815,Z1227,Z1227⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3319,(R (R (R Z1787 u3 3) u33 33) u39 39),(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨Z493,(R u124 Z2259 124),Z3713,Z493⟩,⟨(R u27 Z922 27),(R (R Z2458 u44 44) u64 64),Z3980,(R u27 Z922 27)⟩,⟨(R (R Z1494 u85 85) u89 89),Z2886,(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u37 Z1885 37),Z3385,(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨Z578,Z2330,Z3762,Z578⟩,⟨Z1092,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),(R (R Z4030 u26 26) u90 90),Z1092⟩,⟨Z1582,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z1582,Z1582⟩,⟨Z2023,Z3458,Z2023,Z2023⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z2086 u33 33),Z3613,(R (R Z188 u66 66) u67 67)⟩,⟨(R u71 Z742 71),Z2369,Z3830,(R u71 Z742 71)⟩,⟨Z1209,(R u50 Z2771 50),Z1209,Z1209⟩,⟨Z1723,Z3211,Z1723,Z1723⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z2194 u44 44) u59 59),Z3663,(R u71 Z368 71)⟩,⟨Z791,(R Z2408 u39 39),Z3880,Z791⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2841,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z1818,Z3325,Z1818,Z1818⟩⟩,⟨⟨Z500,(R u124 Z2266 124),Z3719,Z500⟩,⟨Z970,(R Z2482 u128 128),Z3992,Z970⟩,⟨(R (R (R Z1498 u85 85) u89 89) u125 125),(R Z2907 u128 128),(R (R (R Z1498 u85 85) u89 89) u125 125),(R (R (R Z1498 u85 85) u89 89) u125 125)⟩,⟨(R u37 Z1906 37),Z3424,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z628,Z2341,Z3776,Z628⟩,⟨(R u7 Z1139 7),Z2692,Z4106,(R u7 Z1139 7)⟩,⟨Z1594,(R u57 Z3110 57),Z1594,Z1594⟩,⟨Z2030,Z3509,Z2030,Z2030⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2055,Z3525,(R u1 Z42 1)⟩,⟨(R Z678 u30 30),Z2348,Z3784,(R Z678 u30 30)⟩,⟨Z1187,Z2753,Z4143,Z1187⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R u57 Z3118 57),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z2141 u44 44) u58 58),Z3618,(R u71 Z320 71)⟩,⟨Z768,Z2374,Z3854,Z768⟩,⟨Z1217,(R (R Z2802 u114 114) u117 117),Z1217,Z1217⟩,⟨(R u50 Z1729 50),(R (R (R Z3236 u31 31) u59 59) u64 64),(R u50 Z1729 50),(R u50 Z1729 50)⟩⟩,⟨⟨Z440,(R (R Z2220 u105 105) u123 123),Z3690,Z440⟩,⟨Z800,Z2420,Z3885,Z800⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z2875,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3335,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨Z546,(R u37 Z2291 37),Z3752,Z546⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4013,(R (R Z996 u28 28) u52 52)⟩,⟨Z1535,(R u57 Z2925 57),Z1535,Z1535⟩,⟨(R u101 Z1933 101),Z3436,(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨Z156,(R Z2060 u103 103),Z3575,Z156⟩,⟨Z704,Z2359,Z3791,Z704⟩,⟨Z1195,Z2762,Z1195,Z1195⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3181 u30 30) u58 58) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩,⟨⟨Z334,(R (R Z2166 u105 105) u122 122),Z3651,Z334⟩,⟨Z775,Z2385,Z3873,Z775⟩,⟨Z1224,Z2810,Z1224,Z1224⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩⟩,⟨⟨(R Z461 u26 26),Z2253,Z3708,(R Z461 u26 26)⟩,⟨(R u50 Z880 50),Z2437,Z3956,(R u50 Z880 50)⟩,⟨(R (R Z1441 u90 90) u91 91),(R Z2883 u64 64),(R (R Z1441 u90 90) u91 91),(R (R Z1441 u90 90) u91 91)⟩,⟨Z1868,Z3359,Z1868,Z1868⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R u101 Z2317 101),Z3758,(R (R Z571 u28 28) u44 44)⟩,⟨(R Z1021 u83 83),(R (R (R u50 Z2567 50) u52 52) u58 58),(R (R Z4025 u26 26) u90 90),(R Z1021 u83 83)⟩,⟨Z1542,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z1542,Z1542⟩,⟨(R u101 Z1939 101),Z3446,(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u57 Z2074 57),Z3589,(R Z164 u3 3)⟩,⟨(R u7 Z723 7),Z2366,Z3827,(R u7 Z723 7)⟩,⟨Z1201,Z2767,Z1201,Z1201⟩,⟨(R Z1657 u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z2188,Z3656,(R u71 Z365 71)⟩,⟨Z780,Z2394,Z3877,Z780⟩,⟨Z1228,(R u51 Z2817 51),Z1228,Z1228⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z3321,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩⟩,⟨⟨Z494,(R u124 Z2261 124),Z3715,Z494⟩,⟨(R u51 Z924 51),(R (R Z2460 u44 44) u64 64),(R (R Z3981 u26 26) u90 90),(R u51 Z924 51)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u125 125),Z2888,(R (R (R Z1495 u85 85) u89 89) u125 125),(R (R (R Z1495 u85 85) u89 89) u125 125)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3386,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨Z589,Z2332,Z3763,Z589⟩,⟨(R (R Z1123 u82 82) u85 85),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),(R (R Z4032 u26 26) u90 90),(R (R Z1123 u82 82) u85 85)⟩,⟨Z1583,(R (R u124 (R Z3103 u123 123) 124) u128 128),Z1583,Z1583⟩,⟨Z2025,Z3469,Z2025,Z2025⟩⟩⟩,⟨⟨⟨Z287,Z2117,Z3614,Z287⟩,⟨(R u71 Z745 71),Z2370,Z3832,(R u71 Z745 71)⟩,⟨Z1210,Z2793,Z1210,Z1210⟩,⟨(R u50 Z1724 50),Z3225,(R u50 Z1724 50),(R u50 Z1724 50)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2195 u44 44) u59 59),Z3665,(R u71 Z370 71)⟩,⟨Z794,Z2409,Z3881,Z794⟩,⟨(R u57 Z1254 57),(R (R (R Z2855 u103 103) u115 115) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z1825,Z3327,Z1825,Z1825⟩⟩,⟨⟨(R u27 Z503 27),Z2267,Z3721,(R u27 Z503 27)⟩,⟨Z973,(R Z2484 u128 128),Z3995,Z973⟩,⟨Z1528,(R Z2909 u128 128),Z1528,Z1528⟩,⟨(R u37 Z1907 37),Z3427,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z635,Z2342,Z3778,Z635⟩,⟨(R u7 Z1145 7),(R u124 Z2693 124),Z4110,(R u7 Z1145 7)⟩,⟨Z1595,(R u57 Z3111 57),Z1595,Z1595⟩,⟨Z2031,Z3510,Z2031,Z2031⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1570056 ok1570056)
