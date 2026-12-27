import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2479892 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568200896536) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 97926681115943859833552900) (lf 7449976939)) (node (node (lf 385031) (lf 105565196386356) (lf 385031) (lf 385031)) (lf 10994736881380318609451) (lf 13758931085) (lf 1859795)) (node (node (lf 84022336846697872777953286) (lf 17047249022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691405331) (lf 123709622493385) (lf 3350935)) (node (lf 53330676293663) (lf 532533) (lf 6913024035) (lf 3178833))) (node (node (node (lf 4630814725) (lf 92369446043676) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 7896134315035445444742) (lf 15906726117)) (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (lf 1062944631225090188) (lf 12396644407632502292496) (lf 7986798679)) (node (node (lf 1677901832) (lf 15435874383) (lf 1677901832) (lf 1677901832)) (lf 1499191) (lf 16846119067) (lf 3195163)) (node (lf 123708011454623) (lf 34638576148511) (lf 486445941139456036) (lf 3309933))) (node (node (node (lf 1368199) (lf 139648446742556) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 114912455598217) (lf 9372022478413690945710)) (node (node (lf 369322658980085779) (lf 14362001466) (lf 369322658980085779) (lf 369322658980085779)) (lf 16040452267) (lf 14698586323) (lf 8255266875)) (node (node (lf 119857371898002) (lf 126459138850916) (lf 119857371898002) (lf 119857371898002)) (lf 9076653869361651826838) (lf 121510733455517) (lf 3195179)) (node (lf 3615787041520735256611) (lf 1144019871287591070) (lf 4353927054535982596166) (lf 11543085063))) (node (node (node (lf 110512261111941) (lf 98967589650476) (lf 110512261111941) (lf 110512261111941)) (lf 128104447402149) (lf 1794253) (lf 811091)) (node (node (lf 12147990661) (lf 13422362691) (lf 12147990661) (lf 12147990661)) (lf 106114751766697) (lf 531476438915366982) (lf 17114587327)) (node (lf 4228112407) (lf 4228341811) (lf 9371954918371161129118) (lf 3326271)) (node (lf 55528357437477) (lf 680003) (lf 57731273269289) (lf 1105999)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 117111478853765) (lf 7449960491)) (node (node (lf 1187975) (lf 12080242740) (lf 1187975) (lf 1187975)) (lf 128654538793122) (lf 647239) (lf 16443547861)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 12148170915) (lf 1008925627905638600) (lf 3178765)) (node (lf 53328528777233) (lf 434205) (lf 15369789603) (lf 3342673))) (node (node (node (lf 1155205) (lf 10469457948) (lf 1155205) (lf 1155205)) (lf 88858040197222780681601030) (lf 44535120453701) (lf 15906676909)) (node (node (lf 2951695242168969035784) (lf 117659958689846) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 4228259887) (lf 14027399313) (lf 17114783959)) (node (node (lf 12416393367) (lf 117661971955796) (lf 12416393367) (lf 12416393367)) (lf 279253416822489110) (lf 6510321755) (lf 3178785)) (node (lf 123705863938193) (lf 69823216672815) (lf 134705812644005) (lf 3285391))) (node (node (node (lf 40133852209157) (lf 11274764328) (lf 40133852209157) (lf 40133852209157)) (lf 22542605918217) (lf 8560226109437932765320) (lf 1941737)) (node (node (lf 10537345171) (lf 17046683706) (lf 10537345171) (lf 10537345171)) (lf 8781505959783715651750) (lf 14698569875) (lf 1007725)) (node (lf 414348759850500108) (lf 101717107974297) (lf 1826911) (lf 3211569)) (node (lf 15235063971) (lf 4362592289) (lf 9076870068535266394310) (lf 12214255623))) (node (node (node (lf 110512261243017) (lf 11543273516) (lf 110512261243017) (lf 110512261243017)) (lf 128105521225897) (lf 1925315) (lf 2023669)) (node (node (lf 954848893111255172) (lf 1695939) (lf 954848893111255172) (lf 954848893111255172)) (lf 12953460909) (lf 9076798002144061571270) (lf 17114603713)) (node (lf 10805829783) (lf 4501284809600976371738) (lf 53332690051105) (lf 3227973)) (node (lf 55528894341157) (lf 1728707) (lf 7047028777) (lf 14362001415)))) (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 7822338331541218279556) (lf 1941613)) (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 3288702989) (lf 1695943) (lf 2023543)) (node (node (lf 100615985488019) (lf 14227767375) (lf 100615985488019) (lf 100615985488019)) (lf 1482805) (lf 1794139) (lf 3244303)) (node (lf 53330676293657) (lf 35738356244535) (lf 1876069) (lf 3162463))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 100616656707747) (lf 468418346611163204) (lf 69826438324327)) (node (node (lf 14026940553) (lf 139650191573046) (lf 14026940553) (lf 14026940553)) (lf 4228243495) (lf 5839167571) (lf 16577650871)) (node (node (lf 10805780617) (lf 139652204838996) (lf 10805780617) (lf 10805780617)) (lf 531458844581478422) (lf 6510321749) (lf 3227941)) (node (lf 123708011454617) (lf 96114251522628260181950494) (lf 9003056068993060733092) (lf 3187075))) (node (node (node (lf 40134926016521) (lf 109962437656616) (lf 40134926016521) (lf 40134926016521)) (lf 26940786647049) (lf 745549) (lf 1071986469257216176)) (node (node (lf 14295474323) (lf 12885549120) (lf 14295474323) (lf 14295474323)) (lf 35737416572945) (lf 6174711890) (lf 2089087)) (node (lf 14832345229) (lf 106115288703145) (lf 53332690001951) (lf 3195197)) (node (lf 8338730055520019054755) (lf 12953575601) (lf 9076870068535266164902) (lf 12885426183))) (node (node (node (lf 9887797121271134789636) (lf 116559775957036) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8560118005452542083208) (lf 5436448837) (lf 2007219)) (node (node (lf 17044108140563) (lf 14362894422) (lf 17044108140563) (lf 17044108140563)) (lf 11879653521) (lf 9076798002144061472918) (lf 3187075)) (node (lf 12819095703) (lf 532539) (lf 53332622835744) (lf 3260743)) (node (lf 88255274414894044026257412) (lf 55530505183301) (lf 15638257865) (lf 15301640199)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 30239321546787) (lf 98530627489893313900199942) (lf 7315693645)) (node (node (lf 2214731789) (lf 12214288438) (lf 2214731789) (lf 2214731789)) (lf 130303739125925) (lf 53331750395977) (lf 974903)) (node (node (lf 7895918115861830975622) (lf 15033172047) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416622757) (lf 4501428942933745877018) (lf 3211543)) (node (lf 88521357631641) (lf 69823350956087) (lf 55531981545509) (lf 3318163))) (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 114912455614661) (lf 13503584176538449985582)) (node (node (lf 1204243) (lf 13422362682) (lf 1204243) (lf 1204243)) (lf 11879702695) (lf 5839151123) (lf 1007675)) (node (node (lf 10404368998033204142098) (lf 139652339056726) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 7010591510958326464662) (lf 6241820749) (lf 3211559)) (node (lf 2617548835) (lf 140200686117039) (lf 61029942616135) (lf 10469212167))) (node (node (node (lf 79791760605864921497911300) (lf 123156577386536) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 468400752277372936) (lf 876611) (lf 974899)) (node (node (lf 14295474329) (lf 123158187999296) (lf 14295474329) (lf 14295474329)) (lf 11879702701) (lf 9003002018649834406084) (lf 572024230805094462)) (node (lf 4228128799) (lf 864792845495992472) (lf 105785658223678075989245982) (lf 3326269)) (node (lf 55528088969251) (lf 869299194036617376) (lf 57731273498697) (lf 1597575))) (node (node (node (lf 918820095555379332) (lf 126455380754476) (lf 918820095555379332) (lf 918820095555379332)) (lf 32438747504683) (lf 7315497029) (lf 2023603)) (node (node (lf 47830836387863) (lf 15302418532) (lf 47830836387863) (lf 47830836387863)) (lf 3557187619) (lf 119311441764505) (lf 3260675)) (node (lf 1318945) (lf 483373) (lf 6913040483) (lf 3244363)) (node (lf 99517413499043) (lf 55531042086981) (lf 15638241449) (lf 17046683655))))) (node (node (node (node (node (lf 286725) (lf 98966247473176) (lf 286725) (lf 286725)) (lf 125905692598437) (lf 117111747322053) (lf 7315742819)) (node (node (lf 647199) (lf 12080144436) (lf 647199) (lf 647199)) (lf 96218878664867) (lf 15906480269) (lf 1859763)) (node (node (lf 84023517438318590189256710) (lf 13893173320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 3959840803) (lf 123709622493337) (lf 3178761)) (node (lf 18143888220177) (lf 532525) (lf 106993846205060452603936802) (lf 3211601))) (node (node (node (lf 1122437) (lf 94568469331996) (lf 1122437) (lf 1122437)) (lf 30239724199971) (lf 8486430125394151096454) (lf 15906726061)) (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 1062946280693858444) (lf 14027432137) (lf 7986798647)) (node (node (lf 17593863946248) (lf 15436734566) (lf 17593863946248) (lf 17593863946248)) (lf 34638307680279) (lf 9224371956933029675162) (lf 3244315)) (node (lf 88521223381137) (lf 69823216705591) (lf 468429893160960036) (lf 3162479))) (node (node (node (lf 1630343) (lf 94569274638376) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 119311039013001) (lf 1958125)) (node (node (lf 1237139) (lf 15033172026) (lf 1237139) (lf 1237139)) (lf 12819226791) (lf 14295916691) (lf 17114816747)) (node (node (lf 1286173) (lf 139653278580836) (lf 1286173) (lf 1286173)) (lf 9076653868811560468630) (lf 123709890928845) (lf 3309867)) (node (lf 11208532131) (lf 1144019320927797406) (lf 4353927054535982596134) (lf 11543830572))) (node (node (node (lf 92919001391241) (lf 100067101294636) (lf 92919001391241) (lf 92919001391241)) (lf 97318121824393) (lf 1794255) (lf 811059)) (node (node (lf 14295474309) (lf 13423370312) (lf 14295474309) (lf 14295474309)) (lf 97318390276241) (lf 531476438915366934) (lf 9408965512754617893054)) (node (lf 6375596055) (lf 4228341803) (lf 9371954918370892693662) (lf 3350935)) (node (lf 29139809902597) (lf 811075) (lf 7047258185) (lf 1695879)))) (node (node (node (node (lf 1204357) (lf 10201096216) (lf 1204357) (lf 1204357)) (lf 99517413499013) (lf 125907571875973) (lf 4501501009324950700074)) (node (node (lf 1302673) (lf 13893009460) (lf 1302673) (lf 1302673)) (lf 1417261) (lf 778319) (lf 16443547829)) (node (node (lf 100615985504407) (lf 125357748158536) (lf 100615985504407) (lf 100615985504407)) (lf 12148170899) (lf 1008925627905638552) (lf 3195149)) (node (lf 53330676293661) (lf 368669) (lf 15772475619) (lf 3227987))) (node (node (node (lf 13221601413) (lf 105563585773596) (lf 13221601413) (lf 13221601413)) (lf 88859811084653856798556166) (lf 40136939708425) (lf 15906480301)) (node (node (lf 9731940489) (lf 123157516910646) (lf 9731940489) (lf 9731940489)) (lf 7449485359) (lf 15101206673) (lf 17114783927)) (node (node (lf 14563877015) (lf 123159530176596) (lf 14563877015) (lf 14563877015)) (lf 531458844581576742) (lf 53332555816989) (lf 3293473)) (node (lf 123708011454621) (lf 69823216672799) (lf 9003074085041039229124) (lf 3309935))) (node (node (node (lf 40134925950981) (lf 105564391079976) (lf 40134925950981) (lf 40134925950981)) (lf 57727112241189) (lf 8560262138234951729288) (lf 1941713)) (node (node (lf 12147957907) (lf 12885450816) (lf 12147957907) (lf 12147957907)) (lf 26941189365801) (lf 1744981) (lf 1007709)) (node (lf 88521223397517) (lf 106115288719529) (lf 53332690034775) (lf 3309873)) (node (lf 11476983971) (lf 35738356162593) (lf 9076870068535266394278) (lf 12214919222))) (node (node (node (lf 6198790635083801870468) (lf 13087637548) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 6789194545579406164104) (lf 1925339) (lf 2056437)) (node (node (lf 954862087250788484) (lf 14227767363) (lf 954862087250788484) (lf 954862087250788484)) (lf 11879686289) (lf 8191327264458147414166) (lf 1843393)) (node (lf 12819112095) (lf 4362559541) (lf 53332689952801) (lf 3342661)) (node (lf 55528894275589) (lf 1859779) (lf 15638257893) (lf 14362402902)))) (node (node (node (node (lf 1335431) (lf 13892780056) (lf 1335431) (lf 1335431)) (lf 6641602578041397330052) (lf 8412670172895966150788) (lf 7315742821)) (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 7315267629) (lf 1827023) (lf 1040503)) (node (node (lf 118209782145171) (lf 14228774996) (lf 118209782145171) (lf 118209782145171)) (lf 3557187621) (lf 6376104027) (lf 3260687)) (node (lf 53330676293649) (lf 69823350956091) (lf 57731139264549) (lf 3211615))) (node (node (node (lf 1105927) (lf 10469629980) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 468414498119122952) (lf 69826438324271)) (node (node (lf 11879587985) (lf 12885426234) (lf 11879587985) (lf 11879587985)) (lf 7449468967) (lf 6107603027) (lf 1040507)) (node (node (lf 14564139161) (lf 123159664394326) (lf 14564139161) (lf 14564139161)) (lf 105015642841255) (lf 53332555767837) (lf 3260709)) (node (lf 123708011454609) (lf 106115691372719) (lf 9003074083391570215076) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 13892911144) (lf 40134926082057) (lf 40134926082057)) (lf 216195324652584968) (lf 876621) (lf 1007735)) (node (node (lf 14295670931) (lf 13893107776) (lf 14295670931) (lf 14295670931)) (lf 11215908654132681342992) (lf 5704925252) (lf 69827243663423)) (node (lf 990879889489084556) (lf 106115288703129) (lf 69825498701855) (lf 3244349)) (node (lf 1351717) (lf 12953575585) (lf 9076870067985174806694) (lf 12886007872))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (lf 8560118009301034123400) (lf 6241787981) (lf 2056439)) (node (node (lf 30238247673875) (lf 15033172035) (lf 30238247673875) (lf 30238247673875)) (lf 12953460881) (lf 9076798001593970114710) (lf 3195139)) (node (lf 14966579351) (lf 3959857181) (lf 53332488618016) (lf 3342663)) (node (lf 95119098552483) (lf 55531042054213) (lf 15638257833) (lf 15301927012)))) (node (node (node (node (lf 873787397950718084) (lf 125354526933016) (lf 873787397950718084) (lf 873787397950718084)) (lf 56627600613411) (lf 98531217785703672605851654) (lf 7315693613)) (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 792728653582860428) (lf 53331750395921) (lf 8523800679)) (node (node (lf 1253401) (lf 15034081376) (lf 1253401) (lf 1253401)) (lf 16443187381) (lf 16846135515) (lf 3227927)) (node (lf 106113677910173) (lf 69823350956079) (lf 59930430971941) (lf 3195235))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 110514274869385) (lf 16040943847)) (node (node (lf 1812127763) (lf 647226) (lf 1812127763) (lf 1812127763)) (lf 12819243183) (lf 6107586579) (lf 8523833451)) (node (node (lf 10404369013426501156891) (lf 125359358771296) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 9076653869361651925158) (lf 6241820701) (lf 3227943)) (node (lf 3422855203) (lf 140200686117023) (lf 61029942616103) (lf 10470088732))) (node (node (node (lf 92918464454789) (lf 125355600674856) (lf 92918464454789) (lf 92918464454789)) (lf 468400752277356552) (lf 12175328519692063703106) (lf 1007715)) (node (node (lf 12147957893) (lf 125357211287616) (lf 12147957893) (lf 12147957893)) (lf 106114751783081) (lf 1761367) (lf 572024230804963390)) (node (lf 6375612447) (lf 833265998702641304) (lf 123710025195735) (lf 3162431)) (node (lf 55528894275619) (lf 1597507) (lf 57731273498665) (lf 13422362631))) (node (node (node (lf 139271) (lf 139649520484396) (lf 139271) (lf 139271)) (lf 32438747488291) (lf 3984911095072614285324) (lf 2056419)) (node (node (lf 47832447000599) (lf 15435874371) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 123709622509769) (lf 3285391)) (node (lf 53328528793629) (lf 483357) (lf 7181475939) (lf 3260747)) (node (lf 125905692565667) (lf 55531042021381) (lf 128108474212521) (lf 17046757502))))) (node (node (node (node (node (lf 286739) (lf 100065759117336) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 125907840344261) (lf 7449960547)) (node (node (lf 647215) (lf 13087703092) (lf 647215) (lf 647215)) (lf 129204227498147) (lf 1695823) (lf 1728691)) (node (node (lf 84023517546408279781031942) (lf 116561655005256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 3959840787) (lf 119311307448473) (lf 3211529)) (node (lf 35736342732825) (lf 532509) (lf 15504023779) (lf 3244369))) (node (node (node (lf 11074084997) (lf 98966515908636) (lf 11074084997) (lf 11074084997)) (lf 56628540137507) (lf 8486466157489704943750) (lf 130307900350637)) (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 1433647) (lf 15101206729) (lf 7986667575)) (node (node (lf 2147688456) (lf 17046683727) (lf 2147688456) (lf 2147688456)) (lf 30239992635415) (lf 1810525) (lf 3277083)) (node (lf 106113677893785) (lf 69823216705583) (lf 486444291670442020) (lf 3211631))) (node (node (node (lf 1122313) (lf 98967321215016) (lf 1122313) (lf 1122313)) (lf 8486322024707295297670) (lf 8560262142083443769540) (lf 16040960209)) (node (node (lf 1269907) (lf 15301640250) (lf 1269907) (lf 1269907)) (lf 16040452263) (lf 14698602707) (lf 17114816731)) (node (node (lf 2214830107) (lf 139653412798566) (lf 2214830107) (lf 2214830107)) (lf 106115288719541) (lf 123709890863261) (lf 3326251)) (node (lf 11476967587) (lf 1581121) (lf 4353900032388126785574) (lf 12080021511))) (node (node (node (lf 110511187435657) (lf 11543199788) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402121) (lf 1925327) (lf 679987)) (node (node (lf 14295670941) (lf 1695811) (lf 14295670941) (lf 14295670941)) (lf 11879686313) (lf 531472590289027094) (lf 2089185)) (node (lf 6375858207) (lf 4228341787) (lf 1843297) (lf 3178821)) (node (lf 55528894308389) (lf 1614019) (lf 7047258153) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 13087473688) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 125908377247941) (lf 16040943787)) (node (node (lf 1433745) (lf 116560312827956) (lf 1433745) (lf 1433745)) (lf 59926672416811) (lf 909391) (lf 16443416757)) (node (node (lf 118208171548823) (lf 126457259802696) (lf 118208171548823) (lf 118208171548823)) (lf 12282388643) (lf 1008925627905540248) (lf 3162383)) (node (lf 35736342700049) (lf 11658630516849915559964) (lf 15504007331) (lf 3277139))) (node (node (node (lf 1351813) (lf 10469531676) (lf 1351813) (lf 1351813)) (lf 88859811120685952352403462) (lf 44535120453641) (lf 130307497500845)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (lf 4228243499) (lf 8265082710607389065360) (lf 16577781975)) (node (node (lf 88520954929289) (lf 125358553464916) (lf 88520954929289) (lf 88520954929289)) (lf 531458844581576726) (lf 6241869909) (lf 3326241)) (node (lf 106113677861009) (lf 96111964126363120197550110) (lf 9003074085041039229092) (lf 3342703))) (node (node (node (lf 22541666230281) (lf 11274838056) (lf 22541666230281) (lf 22541666230281)) (lf 57727649128487) (lf 8560262142083443769480) (lf 1908945)) (node (node (lf 14295441555) (lf 13087801408) (lf 14295441555) (lf 14295441555)) (lf 35737416622121) (lf 51132995625029) (lf 893021)) (node (lf 10537361549) (lf 106115288719513) (lf 69825498701915) (lf 3326257)) (node (lf 15235080355) (lf 35738289045536) (lf 8781695141208057757862) (lf 475143))) (node (node (node (lf 7379382255801213173892) (lf 109962706092076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123428) (lf 1053962173398220994) (lf 2007267)) (node (node (lf 954862087519223940) (lf 14228676692) (lf 954862087519223940) (lf 954862087519223940)) (lf 106114751733905) (lf 9076798002144061571222) (lf 17047486656)) (node (lf 14966595743) (lf 4362559533) (lf 53332622934096) (lf 3211591)) (node (lf 88253503491431971867082756) (lf 1613893) (lf 128108608659657) (lf 15033171975)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 1368103) (lf 1630279) (lf 59930565189677)) (node (node (lf 927837191354318982) (lf 126455917625396) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315234853) (lf 1958095) (lf 974951)) (node (node (lf 118209782210711) (lf 14362001487) (lf 118209782210711) (lf 118209782210711)) (lf 3557179428) (lf 6376087635) (lf 3293455)) (node (lf 87045020344130017658339344) (lf 35738356211759) (lf 59930162520133) (lf 3244383))) (node (node (node (lf 73735) (lf 13892812828) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 468418346611163144) (lf 69826438291503)) (node (node (lf 14027071633) (lf 548922) (lf 14027071633) (lf 14027071633)) (lf 7449600047) (lf 5704933395) (lf 1007723)) (node (node (lf 7969822190145161576584) (lf 125358687682646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 6510321741) (lf 3309861)) (node (lf 8264866511433774596240) (lf 106115691372703) (lf 9003074085041038983332) (lf 10200743943))) (node (node (node (lf 79790579942186610048679940) (lf 116559507521576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 468400752277372964) (lf 745551) (lf 974947)) (node (node (lf 10537345157) (lf 116561118134336) (lf 10537345157) (lf 10537345157)) (lf 97318524526761) (lf 6174711876) (lf 69826438225983)) (node (lf 1302559) (lf 101716973658265) (lf 69825364418591) (lf 3277117)) (node (lf 24741763391523) (lf 12953526433) (lf 1908841) (lf 1597447))) (node (node (node (lf 95118293049477) (lf 123156845821996) (lf 95118293049477) (lf 95118293049477)) (lf 8560118009301034107016) (lf 7315529805) (lf 2023651)) (node (node (lf 47830433718291) (lf 15033983072) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 123709622509781) (lf 3227907)) (node (lf 14966841503) (lf 483381) (lf 8302034753247350751392) (lf 3162443)) (node (lf 99517145063587) (lf 46734143692805) (lf 128108608430249) (lf 15435874311)))) (node (node (node (node (lf 2483101701) (lf 126454038577176) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 98531217821735768159698950) (lf 7315497005)) (node (node (lf 2214731785) (lf 12214362166) (lf 2214731785) (lf 2214731785)) (lf 1062946280693907620) (lf 53331750363153) (lf 8523800663)) (node (node (lf 18143619768329) (lf 15301640271) (lf 18143619768329) (lf 18143619768329)) (lf 16443154597) (lf 14967070931) (lf 3277079)) (node (lf 123705863954589) (lf 69823350956063) (lf 59930162274341) (lf 3178861))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 128107668906183) (lf 17114718439)) (node (node (lf 3422740499) (lf 1695802) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 102157552558725185994768402) (lf 8523833435)) (node (node (lf 10404369013426501148690) (lf 126458870415456) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 9076653869361651925142) (lf 123709890978005) (lf 3309863)) (node (lf 2886000675) (lf 1144019871287656622) (lf 61029808365639) (lf 11274616839))) (node (node (node (lf 92919001325701) (lf 126455112319016) (lf 92919001325701) (lf 92919001325701)) (lf 97318121824421) (lf 1695949) (lf 1007699)) (node (node (lf 14295441541) (lf 126456722931776) (lf 14295441541) (lf 14295441541)) (lf 11879702697) (lf 47834326425623) (lf 572024230268092478)) (node (lf 2080595991) (lf 864792845495894168) (lf 140202833862871) (lf 3211583)) (node (lf 29140078370853) (lf 565315) (lf 7047274569) (lf 13422878792))) (node (node (node (lf 385041) (lf 100067638165556) (lf 385041) (lf 385041)) (lf 10994520702001000833058) (lf 14027432133) (lf 2056403)) (node (node (lf 47832446984211) (lf 15436636262) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 123709622509721) (lf 3293443)) (node (lf 35736342749209) (lf 4362510381) (lf 6778806307) (lf 3293515)) (node (lf 125906229436579) (lf 97926090784102505085681668) (lf 15638012073) (lf 85772107743256))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201022488) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 125908377215173) (lf 8255299691)) (node (node (lf 9961593105864873607174) (lf 109963242962996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 95669055742114) (lf 663631) (lf 9224480056518695862450)) (node (node (lf 100615582834835) (lf 117661166649416) (lf 100615582834835) (lf 100615582834835)) (lf 12282405043) (lf 123709622395033) (lf 3326217)) (node (lf 53328528777241) (lf 434221) (lf 15772459235) (lf 3293521))) (node (node (node (lf 13221568645) (lf 100066027552796) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1646665) (lf 15906676941)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 3288719399) (lf 123709085524113) (lf 17114783975)) (node (node (lf 10268893321) (lf 17047347326) (lf 10268893321) (lf 10268893321)) (lf 34638307581975) (lf 53332555817045) (lf 3326235)) (node (lf 106113677893777) (lf 69823216705567) (lf 486445941139210276) (lf 3244399))) (node (node (node (lf 22541666164741) (lf 100066832859176) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 7969930299079227113608) (lf 1958121)) (node (node (lf 1728659) (lf 15435874362) (lf 1728659) (lf 1728659)) (lf 16040583343) (lf 14430134419) (lf 139654822969562)) (node (lf 6241394717) (lf 101717107974313) (lf 121510330736797) (lf 3178801)) (node (lf 12013838499) (lf 4362592305) (lf 4353927054535982366758) (lf 12080701492))) (node (node (node (lf 110512261177481) (lf 105564659515436) (lf 110512261177481) (lf 110512261177481)) (lf 97318121808009) (lf 1794243) (lf 549504032302579762)) (node (node (lf 14295670917) (lf 1597519) (lf 14295670917) (lf 14295670917)) (lf 106114751766673) (lf 531476438915268630) (lf 2089153)) (node (lf 3468267126628559306774) (lf 3959840811) (lf 53332690051153) (lf 3195205)) (node (lf 55528088969221) (lf 1630403) (lf 57731139051561) (lf 14228185172)))) (node (node (node (node (lf 1597573) (lf 109961363914776) (lf 1597573) (lf 1597573)) (lf 125905692565637) (lf 125908377182341) (lf 9224444023324234498218)) (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (lf 3288703013) (lf 1712335) (lf 134705476960436)) (node (node (lf 118209782161559) (lf 139651399532616) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 1008925627771322520) (lf 3211535)) (node (lf 53328528744465) (lf 1564735) (lf 8634112179769926238370) (lf 3342675))) (node (node (node (lf 1613957) (lf 13087506460) (lf 1613957) (lf 1613957)) (lf 96218610196643) (lf 44535120437257) (lf 1957999)) (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 7449468971) (lf 1728595) (lf 16577781943)) (node (node (lf 119307817394327) (lf 126458065109076) (lf 119307817394327) (lf 119307817394327)) (lf 531454995955236886) (lf 53332555767885) (lf 3178789)) (node (lf 123705863905425) (lf 96114251527134608856825886) (lf 8707908163813707907236) (lf 3252619))) (node (node (node (lf 40133852274697) (lf 13087604776) (lf 40133852274697) (lf 40133852274697)) (lf 57727112241161) (lf 647245) (lf 1908913)) (node (node (lf 12147990675) (lf 109964048269376) (lf 12147990675) (lf 12147990675)) (lf 26941055115281) (lf 50583239802948) (lf 8188166236)) (node (lf 10805813389) (lf 101717107875993) (lf 69825498701911) (lf 3178813)) (node (lf 15235113123) (lf 12953575609) (lf 9076843046387410583718) (lf 1105978))) (node (node (node (lf 9887797121270329483268) (lf 13892943916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560081976655523119240) (lf 1679437) (lf 2007251)) (node (node (lf 1237015) (lf 14362001475) (lf 1237015) (lf 1237015)) (lf 12953460905) (lf 9076770979996205891734) (lf 3162371)) (node (lf 12819095707) (lf 4362559517) (lf 53332622934048) (lf 3227975)) (node (lf 88255274378863047984037892) (lf 46734412161093) (lf 128108608659625) (lf 15033491552)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 25841275035683) (lf 56630687899719) (lf 7315742765)) (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 3984712917445207425036) (lf 1712209) (lf 974935)) (node (node (lf 6715326495144419672198) (lf 14362992726) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416622771) (lf 6376087579) (lf 3326223)) (node (lf 87046201075363972919820304) (lf 35738356211743) (lf 59930162520101) (lf 3277151))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 468418346611146760) (lf 13503516619794991923246)) (node (node (lf 7674638256168252833928) (lf 1597498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4058562945784431853606) (lf 6107619411) (lf 1007707)) (node (node (lf 10404224882845128286226) (lf 126458199326806) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135802505322663) (lf 6510321693) (lf 3326245)) (node (lf 1335331) (lf 140200686117047) (lf 1892455) (lf 10201653272))) (node (node (node (lf 79791760533807327459983364) (lf 117659019165736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 468396903785332744) (lf 876623) (lf 974931)) (node (node (lf 12147990681) (lf 117660629778496) (lf 12147990681) (lf 12147990681)) (lf 106114751783085) (lf 14564368581) (lf 572024230805094494)) (node (lf 2214846487) (lf 106115288604825) (lf 105784551419033653416149022) (lf 3309885)) (node (lf 29139809902627) (lf 12953460897) (lf 7047274597) (lf 1105987))) (node (node (node (lf 112711552966797) (lf 125355869110316) (lf 112711552966797) (lf 112711552966797)) (lf 1400875) (lf 6241755205) (lf 2023635)) (node (node (lf 30238650343447) (lf 15301640259) (lf 30238650343447) (lf 30238650343447)) (lf 3959857203) (lf 119311441764553) (lf 3252619)) (node (lf 8191210140627843104918) (lf 3959791645) (lf 1859683) (lf 3195211)) (node (lf 125905424130211) (lf 55530236715013) (lf 15638241481) (lf 15436144742)))) (node (node (node (node (lf 4630585349) (lf 139648178307096) (lf 4630585349) (lf 4630585349)) (lf 56628003282983) (lf 127008023060679) (lf 13429720636300764741676)) (node (node (lf 3288473609) (lf 13087719478) (lf 3288473609) (lf 3288473609)) (lf 1062946280693907596) (lf 12396576851988690042896) (lf 8523800631)) (node (node (lf 2147688470) (lf 15302516836) (lf 2147688470) (lf 2147688470)) (lf 1098979476296319140) (lf 16846151899) (lf 3326231)) (node (lf 106113677910169) (lf 34638576148527) (lf 486445941139456068) (lf 3260781))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 119310502125705) (lf 16040911023)) (node (node (lf 5570224147) (lf 14227767354) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 14430150867) (lf 8523833403)) (node (node (lf 120407194837147) (lf 139653010145376) (lf 120407194837147) (lf 120407194837147)) (lf 9076626847213796245654) (lf 123709890977949) (lf 3326247)) (node (lf 3422904355) (lf 1144019871287656606) (lf 61029808136231) (lf 11275395112))) (node (node (node (lf 110511187370117) (lf 139649252048936) (lf 110511187370117) (lf 110511187370117)) (lf 92919941079177) (lf 1679555) (lf 1007667)) (node (node (lf 14295670937) (lf 139650862661696) (lf 14295670937) (lf 14295670937)) (lf 12953460911) (lf 52232641372183) (lf 572022031244836926)) (node (lf 6375596059) (lf 864792845361676440) (lf 122610245099679) (lf 3277119)) (node (lf 24741763391493) (lf 581699) (lf 7047274537) (lf 1695751))) (node (node (node (lf 647185) (lf 12080070708) (lf 647185) (lf 647185)) (lf 10994736874783114616866) (lf 15906480325) (lf 2056371)) (node (node (lf 47832447049751) (lf 17046683715) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 119311441666201) (lf 3326211)) (node (lf 53328528793625) (lf 4362510365) (lf 7181492323) (lf 3342667)) (node (lf 99517413531813) (lf 97926681079912863791333380) (lf 1049465172316979368) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcb24a3c40709b1 0xe5c4a4c4e30cca 0x13921cbc0ff0aa2 0xcaa4a5c6a501f6) (w 0x253611085c30cc6 0x9ca234c4690035 0x2524a7c5f30472 0x11b24a8c1a9033a)) (q (w 0xc7a4a9c6c30d8a 0x1c0437f495583fe 0x1ebc3bc46ff800e 0x255e003845b0dea) (w 0x1c37ac6f70de9 0x1bcc3d9870e8def 0x16824acc007010e 0xdc445c495b83c2))) (q (q (w 0xa7c0e2828892bb 0x1a8c4a6495f8546 0x18a410685ac929b 0x258e1f684d292c3) (w 0x2524b2c2210655 0x9120d0c1a10366 0x1cc05b41b38396 0x25a61c3886c92cf)) (q (w 0x22e24b5c5370add 0x1c0438b496d86ea 0x14943674701810e 0x170c331832e8e2f) (w 0x1ec4381496f8d46 0x25c604380590e1a 0x25ce258853b09a1 0x221a4bac5df1219)))) (q (q (q (w 0x12fc27449778702 0x151429f846c92f3 0x151611085c28a7f 0x15ba4bdc4bf09d9) (w 0x62c2b7497d8a9e 0x12fc277497f8a66 0xcfc0b881189303 0x1ecc3bb49838676)) (q (w 0x2616043845b0e1e 0x16c24c3c3a30db5 0x81c13849898d06 0x212a4c5c5fb06aa) (w 0x224a4c6c35306aa 0x1f3c00d498f8bee 0x244c04a4991916e 0x175c2d149938fce))) (q (q (w 0x23b400d49958af2 0xd541ab888091db 0x26660ff8876932f 0x13523a0c7b30e81) (w 0x17ec137499b8a66 0x37c46a499d8406 0xb941778866933f 0x7fc1a8826a9343)) (q (w 0x1ecc39049a385c2 0x269625884d28e43 0x1134225847d0825 0x269e184831e88fb) (w 0x2524d4c1f5063d 0x8d413949ab85b6 0xecc19c49ad85b6 0x5ae0b58094935f))))) (q (q (q (q (w 0xc3419c42bb8576 0x19e41a049b18462 0x26be4d783b31367 0x120c03c49b5846a) (w 0xcaa4dbc29b053a 0x26ee34c89b985ea 0x26f61f283e70895 0xbd418a49bf8036)) (q (w 0x8c4186833e9383 0x1a2420385b09387 0xb840ff8274938b 0x272631f8650938f) (w 0x272e20f86ad09dd 0x9d23b8c7a90ee1 0x16aa4e6c1ff05ca 0x7dc13849cf8b0a))) (q (q (w 0xb94101827493a3 0x275611a809493a7 0x275e13981c304e9 0x27661dc83bb0129) (w 0xdf61be836b10c9 0x237a4edc54f0db5 0xe1c43349dd8746 0x2786355833c93bf)) (q (w 0x16b24f1c77708b5 0x107c27949e58b12 0x27a620385aa93cf 0x9ca4e3c351138d) (w 0xe8c19649eb8586 0x197c36d49ed8d3e 0x194c36e49ef8cb2 0x28421846538dbe)))) (q (q (q (w 0x12c427146dd8866 0x1804302859e8dbf 0x9240dc822893e3 0x272c34085ce8493) (w 0x17d421049f3883e 0x1ecc37949f5884a 0x27e62bc85a093ef 0x27ee087841f09dd)) (q (w 0x1bc6378877508b5 0x27f617982df0129 0x27fe02f84090895 0x280631085870b55) (w 0x172216ec2dd0129 0x252501c63b0b16 0x103c2d84a0582ea 0x16c2503c6890412))) (q (q (w 0x28262c284070bda 0x9c2505c40d09b1 0x1ea43af4a0d8412 0x21c1d8875f8e26) (w 0xdc01c832e8763 0x25963518964941f 0x1ab420f85ed0b9d 0x43c19f4a118b0a)) (q (w 0x11fc01384109427 0x82413885ad0b62 0x102c2d84027940e 0x285e0298120942b) (w 0x286615e81cb0511 0xcaa50dc2210b89 0xa8a1cfc21d073e 0x8542e24a1d80ee)))))) (q (q (q (q (q (w 0x116c37d877a943f 0x1dee0ef825a8df7 0x9aa510c2310675 0x17bc2d64a23825a) (w 0x289e0e98314944b 0x492514c6951289 0xfb426a4a2b80a6 0x28be0c38a2a945b)) (q (w 0x1352518c10f0679 0x19842694a3387e6 0x14cc5194a358b46 0x28e60c8811e946f) (w 0x13ba51dc569023d 0x12c42674a3d821e 0x1de63bc845a947f 0xcfa520c6991161))) (q (q (w 0x10542e44a438226 0x291e2f585ac948b 0x29261038351063d 0xcea525c4b109a1) (w 0x15e42e04a4d8472 0x1c3e3878086949f 0x21ea528c0e51081 0x3ec08f4a538546)) (q (w 0x295e0c3857294ab 0xb5e17382d70129 0xcb2173c4170b89 0x260a52cc0fb0d4a) (w 0x86c2e249838462 0xc5433284d094b7 0xfb430885b294bb 0x270252fc4d50d9e)))) (q (q (q (w 0x3cc4ac4a6183ca 0x1a2c5244a6381ee 0x299632e84d09493 0x14c42684a5f94be) (w 0x29a6034844a94cf 0x29ae25883f309a5 0x294a536c0ef023d 0x174a529c6110c36)) (q (w 0xdc44644a6f8d02 0x13b421f84f294e3 0x29ce334866f087f 0xcfc19e82c302d5) (w 0x29d61c088de82d7 0xcba53bc49d0869 0xdd44644a7985ea 0x1dfe3bf845a94f7))) (q (q (w 0x13bc27884c50ac1 0x26d61a589b494fb 0x29fe353863d0b91 0x9ca540c0f30241) (w 0x3ec0904a8380d2 0x1da63d78768950b 0x1bbe3d886ef000d 0x1382543c6b30db5)) (q (w 0x9ca544c4b70a96 0x2a361788a8b80ce 0x2a3e077854909d9 0x254a548c3751165) (w 0x1f3c04a4953916e 0x28360308a0c9527 0x139254ac5f70b55 0x19b42d74a978962))))) (q (q (q (q (w 0x197426745b58b6a 0x2a6e1ba88489533 0x4d254ec063016d 0xbb44d54a9f821e) (w 0x25d64ba88509357 0x25d42f485dd10b9 0xed41d9809492eb 0x28a63498a289543)) (q (w 0x2a8e1c7862f0db1 0x16d2552c2350675 0x42c4ea4aa78bf2 0x16ba4eac33d0676) (w 0x13b22d7c2030b0a 0x19743674aa98212 0x1354555c4d10b3a 0xe2441c4aad9382))) (q (q (w 0x22dc29f8828955f 0x104e1f284128a7f 0xe24558c3751051 0x259e25489669567) (w 0x230c464854f1181 0x2ade17a8964956b 0xdd444c8849118e 0x2aee1ba88649573)) (q (w 0x2af61ba8a4b1181 0x259a520c6931481 0x174255fc2e9034e 0x1acc36c82150c5e) (w 0x226446482f50656 0x17c420f86ad06ea 0x2af65208abd1572 0x197415186110d9d)))) (q (q (q (w 0x54452e84d103a6 0x1ea43894ac18a4a 0x1d7e3af80868e27 0x284443c4ac3875e) (w 0x13c2562c2150442 0x13c2563c6ad083e 0xf0a275c4eb0cee 0x16d2278c08d0116)) (q (w 0x1ca2564c6290406 0x654394c70d0f62 0x8640e04acb810e 0x161435685d2959b) (w 0x2b460778a16959f 0x2b4e3f5854909d5 0xeac38c8103065d 0x231c55c87b30442))) (q (q (w 0x16d400385eb0de6 0x78c0eb84b507da 0x297426884d503a6 0x226417a87cd116a) (w 0x21a56ac3751092 0xdd444c47298e52 0x12d4259895695af 0x297426881e303ae)) (q (w 0xba45608ab295b3 0x2b061c38abb1522 0x29ea56dc6290b69 0xdd43e74add8dce) (w 0x2a4e45e8a9295bf 0xcf2570c3891055 0x13a2571c6b1022a 0x143c21186d70a92))))))) (q (q (q (q (q (q (w 0x1ddc3d987a495cb 0xef23bbc45b0c6e 0x1b6a1dec3bf0126 0x1bd439143bf8a92) (w 0x259a37ac139000e 0x1974533496780ca 0xb6404a4ae78d9e 0x14c457342d985d6)) (q (w 0x1ec43ce861e85d7 0xcf23bac45b0eea 0x1acc3674ae78226 0x2bae33185a095d3) (w 0xaea576c58903a1 0x14c452e40b38166 0x2bbe3258a9c8577 0x7941ba86291189))) (q (q (w 0x230a578c2bb1536 0x2bc43748af386ea 0x504235895f15de 0x1cc1e181530192) (w 0xf0a577c08d0116 0x54c14f816f057e 0x9b42fc88c48787 0xaec26a81d30b3a)) (q (w 0xcac10a8af18a62 0x226446482f515d2 0x29041c7853106ea 0x1bac5794af586ae) (w 0x2bd657789d915ea 0x12b446285eb0ca1 0x226455c8abd155a 0x1b643178ae90c22)))) (q (q (q (w 0x14c41ba88c90d66 0x18441e180771482 0x14c41ba88c915d2 0x12b6579838f1582) (w 0x2a4457a8aef13b2 0xfcc2d34aad9582 0x231445c81e50bca 0x1bac55645a79092)) (q (w 0x14c43674aad9522 0xdd457488c89573 0x2bbe5798abd8a62 0x231257ac6e70c22) (w 0x299c0f284b115aa 0x14c41ba88490576 0x2bde142829c95ab 0x46c1ba8ad51191))) (q (q (w 0x29041ec835715ea 0x1b9c5798a91155a 0x88412b4aad9522 0x2a443758aac95ab) (w 0x2a741ba85a6955b 0x1844325862912ce 0x3240a0846b12be 0xecc5608153076a)) (q (w 0xd341ec8aa100e6 0x10ca2d3ca91155a 0xdd445e464b87e6 0x2ae22d3c5a712cf) (w 0x184455c4aad8d66 0xdd457888c295eb 0xbd4195821515de 0x16c1354af18d32))))) (q (q (q (q (w 0x230c15d80eb03a6 0x1cc0a98375018a 0x132c1888af113b2 0x1a6417a832b042a) (w 0xa2414d4af1871e 0x3ac0e9846b001a 0x31446182bb0282 0xee4039815306ea)) (q (w 0x132c18889d90776 0x12b41e78af0818b 0x2bbc30883c300e6 0x2b0454885a7018a) (w 0x167455388c4818b 0x18440e983ed0283 0x14c455e82bb09aa 0x18440a043b99186))) (q (q (w 0x74c32e83ed1572 0x14c415d8a6709aa 0xf641ad83751186 0x2a441888ad7018a) (w 0x1bcc00340c58b4e 0xd6e11b82c88283 0x259c06286eb1521 0xedc1ba83b8818b)) (q (w 0x2b921dcc34b07b2 0x1ac430085f70bd6 0x23144608ad90b6a 0x12c430883ed08f2) (w 0x13540e981e5095e 0xaec5338abd0d66 0x230c46488490a62 0x22dc45a87cd1176)))) (q (q (q (w 0xdd456e86d10996 0x1a4c56e43b98772 0x3142d38a910772 0xee63af83ac818b) (w 0x259c54886eb0189 0x1c4fb8718818b 0x21a1e7c1030787 0x107c53444ad8e26)) (q (w 0x12c407d84e28b4f 0x1ab420f85c88de7 0x231c2ee88b88e27 0x22de2bc85c28ebf) (w 0x108a062c0c51565 0x1254320442387ce 0x10861f384208c83 0x158a212c3e70849))) (q (q (w 0xfac2c745638926 0x158624985608b1f 0x902122c0410489 0x10412142418082) (w 0x6ce15e81b28487 0x46208bc03f022d 0xf40364119807e 0x1ae01e806a80db)) (q (w 0x2822208c3e50821 0x1a2c4b049f78d12 0x40e01b810292c3 0x1282082c0370209) (w 0xec20c44a1890e 0x106e01d841a8833 0x15220ec03b0839 0xd402b4055806a)))))) (q (q (q (q (q (w 0x16601a805880af 0x10021fec3dd07f9 0x122c2ab440187ba 0x156624585588aaf) (w 0xffa31bc48d0c6d 0x121c24f43ff87ba 0x18e62468638893f 0x12f22c1c3e30b05)) (q (w 0xe411544bd87c2 0x40601b81008457 0x8b2114c0390451 0x1a44c5422d8072) (w 0x26b61a589ac9317 0x27b24e9c5f913a5 0xf9c4fa49ed85fa 0x27e62eb89f893eb))) (q (q (w 0x27fa124c0350491 0x22f429f49ff8a0a 0x16be2f785ae8a7f 0x27ca504c5fd1519) (w 0xd44b849f38d5a 0x11f64de847c92e3 0xe5a3bbc48d0eed 0x3c01343978d4a)) (q (w 0x26f601b8a62804f 0x1a4eac34f13a9 0x1bf400346f98df2 0x1bf63888086800f) (w 0x21a386c70d010d 0x1df422d40878e2a 0x1c463c684bc88b7 0x12f238ac78f0979)))) (q (q (q (w 0x1e6c2c144bd8f16 0x1df63d887908b07 0x1e8a3adc7b10eb5 0x1ec4386478b8f62) (w 0x1c2e3d9870a8e1b 0x1d9a3a8c7b30ea1 0x1ecc0a047678f66 0x1e363d989e28283)) (q (w 0x1dba2c1c7b30b05 0x1ebc38d476f8f5e 0x1cc63d787308e37 0x12f239dc7af0e75) (w 0x1ea439944bd8f5e 0x1e3e3d4879e8e67 0x1e1a37cc7a90df1 0x1e6439547878f32))) (q (q (w 0x1e3cc80068e57 0x116a043c799010d 0x1d8c383445b8f32 0x1c7e3b1871e8e0f) (w 0x1cb2393c7630e4d 0x1d8c39b472d8ec6 0x1cfe3b1873e8e6f 0x1d323a2c7630e89)) (q (w 0x1d8c3ac474d8ec6 0x1d863b187608eb3 0x6a1f5c3eb0035 0x117c00d43e587ca) (w 0xfa61f4801a88bf 0x6a1edc3db0035 0x119c00d43e787ce 0x1d8e3ea801a88cf))))) (q (q (q (q (w 0x6a3c8c8e70035 0x238c00d479991d2 0x1e7e435801a8f37 0x6a3d1c84f0035) (w 0x23e400d47a99202 0x1ec6417801a8f5f 0x6a3d9c8fd0035 0x221400d47d591e2)) (q (w 0x213e466801a905f 0x6a435c89f0035 0x23d400d480d901a 0x5e00b846c8037) (w 0x11b2007c00f08d9 0x1f6423640198032 0x10661ef841888db 0x107220dc3df0835))) (q (q (w 0x122420c441d87be 0x106e244841a8833 0x1e6220ec4890839 0x124421147998fc6) (w 0x108624884208847 0x6ca212c4910849 0x1f5c1ed41b38082 0xf9e02183e687b7)) (q (w 0x1e423b1c0330ec5 0x1f8c23647918fc2 0x1f6624889f488db 0x1e7a3cdc7dd0f35) (w 0x1efc3d1479f8f86 0x1ea63fd87a88f47 0x1ec23d7c7f30f5d 0x1fdc3d947b18f76)))) (q (q (q (w 0x1eee3f587d48f67 0x20ba3e1c7e711d9 0x1f4c42747d58f8e 0x20be3e5886a8fc7) (w 0x6a3dbc7b71019 0x1a94379401b8fde 0x203600b87c28de7 0x17362e686750ba1)) (q (w 0x20f2427c2f50659 0x16ca435c82103ca 0x15f433348858d12 0x1bec38886ff113f) (w 0x1c462a6854f0efe 0x2da466c57b0ccd 0xbec37b48e380b6 0x1a244a342f985f2))) (q (q (w 0x19425480b691cf 0x13b4356842291d3 0xd5c1ec48ed89d6 0x1e444ac48f185c2) (w 0x179442c48f587b6 0x1a7c19548f99276 0x16b423f841091fb 0x75412b447f8b62)) (q (w 0xfd426a49018432 0x251e10c89bc87eb 0x251a391c7230271 0x644064947843a) (w 0x6400b87b0901b 0x6400b899093c7 0x27b44a3832a93eb 0x298e1d1869f05fa)))))))) (q (q (q (q (q (q (q (w 0x13aa534c68109d1 0x7e418f4a8d882a 0x1eac31b4aa78612 0xabc3048abd810e) (w 0xabe35f86d906d2 0x6400b800f0fc5 0x5c00787d495af 0x12d42684ad98032)) (q (w 0x12d407980c095bb 0x2bbe023825695cb 0x49408f804d1379 0x29be53784f295e3) (w 0x2be6026818f0249 0x2bee2a685531309 0x28d24fac00f13e9 0x2bfe2f38afd87e6))) (q (q (w 0x8842ed85790b89 0x1dbc20d4b018d46 0x1a744ed4b038dfa 0x127424c8afa93b7) (w 0x2c1e1f985a2960b 0x1342584c6bf13b5 0x5c4174b0b8a66 0x2c364528019001e)) (q (w 0xcfc0b880c30231 0x3bc09041198676 0x2b664458ad8961f 0x2c4635f839313b5) (w 0x2c4e24f86f10f01 0x2c561cd839d0df9 0x2c5e20a862f0b91 0x2c6601b80350241)))) (q (q (q (w 0x2c2a4f1c00f13c5 0x234c56b4b1b8962 0x854077834295af 0x2c7e58d8936963b) (w 0x2a52406c00f1019 0xe9c36d4a95880a 0x12cc29384d0874f 0x2c8e00680ea9643)) (q (w 0x172a592c38f0db1 0x16642694b278c5e 0x79c0a084b50cce 0x154c1d3459983b2) (w 0xf8c3334b298d7e 0x122c36b4b2b87c2 0x2ec37a4b2d891a 0x1ca63948196965f))) (q (q (w 0x2cc60ac815b0db5 0x1344269847707fd 0x1c3c3b28141096a 0x58c1d34b338e1a) (w 0x145c59743a78d7e 0x12d41e18104965f 0x153428c43c38962 0x134259ac4b30a4e)) (q (w 0x47a59bc4b30a26 0xf3259cc17d02c6 0x47a59dc2d1031a 0x2cf635f8b31074e) (w 0x48259fc7930aad 0xffc0008047020a 0x1c3425687650e3a 0xf742694b419632))))) (q (q (q (q (w 0x2cdc2ab4b4387c2 0xe8c52c86db168b 0x51c2684b478d7e 0xe8c4b282ae828f) (w 0x8b25a4c6bf165a 0x2d2e39c8793168e 0x2d36268847709a5 0x8412d4b4f8f1a)) (q (w 0x11e426a4b51808e 0x121c245857096a7 0xc0c44f83fe96ab 0x1dfc37886ff0eca) (w 0xfa41f58686913f 0x11cc23884d496af 0x2d6e24f857296b3 0x2d7601b80350245))) (q (q (w 0xabc5afc5810b89 0xabe35f8b2d0606 0x22725b0c5270add 0x95a44ecb2b05fa) (w 0x83449d4b6380a6 0x3843db4b6590ea 0x7412c4b67819e 0x287400c4b6984aa)) (q (w 0x6242b94b6b83f2 0x1340c6812496db 0x2dc60b0811e96df 0x3844c84b7382fe) (w 0xc7a5bbc0cf16eb 0x16825bcc307068a 0xea43874b7b83b2 0x1a5c36f4b7d8756)))) (q (q (q (w 0x1340c1812496ff 0x2e06167825a8307 0x229a406c9131019 0xe3c1d183d9068a) (w 0x2e1618286f69707 0xcb2078c0f1023d 0x2c7412c4b878742 0x7645c285989713)) (q (w 0x2e160c3811e8b33 0x9625c5c6931679 0x96a5c6c25b0372 0x16ca5c7c04703ce) (w 0x2e240914b918b12 0xcac4a3832c9713 0x75410c82549727 0x1dee023877a972b))) (q (q (w 0x2d1a5cbcb950dee 0x1e5c0928139030e 0x1c3c25680470e42 0x27b40798b49137a) (w 0x86435f86db166e 0xbf41d1832b043a 0x2e6e4d281049733 0x1a1a4f3c6ad13cd)) (q (w 0x258c2d94b9d898a 0x2c645a1898492c7 0x16142f685ac973f 0x1b3451685b29743) (w 0x15f45bd4ba38c22 0x135402383fe96f7 0x1f225d2ca2b024a 0xbf45a34ba7941e)))))) (q (q (q (q (q (w 0xf841ee84ce9753 0x2eb6185882e9757 0x2ebe243848b0ad9 0x2ec63cf80cf1045) (w 0x2ece108820d03fa 0x2ed61a28307063e 0x6a5dbc0530869 0x2ee641d80cf01c2)) (q (w 0xb5a4f0c3b713c1 0xc1c5ddc3d915c6 0xe3c1d188a7068a 0x10ca5dec7e71226) (w 0x28742084bbf80a6 0x26125e0c64f0bee 0x16825e1c7f911fe 0x2e6a2ccc57b0b32))) (q (q (w 0x166459983ff000a 0x4943b3871b008e 0x1c3c37e8a2b023e 0x18cc36c45998e52) (w 0x16625e2c3a51737 0x2e2c3498bc51732 0x1ce4318822c8b33 0xc141b381410c16)) (q (w 0x167c266866705fa 0x233a1b3c57b171e 0x16b426685f7086e 0x3843f1858912c6) (w 0x236c314868b019e 0x96412d81d306ce 0x49405180a5171a 0x232c4688599009a)))) (q (q (q (w 0x1a4c5e2882b0fa2 0x269407a889e899b 0x1b6c02385570962 0xe94515811f024a) (w 0x2e2c3498b9f032e 0x1e343c9877f0e5a 0x199c2bc8b4a832f 0x2e3c37b8305096a)) (q (w 0x19945a381048aaf 0x45a884d3134a 0x96412d855703e2 0x49409080a3171a) (w 0x1e4c0cb807d009a 0x1e343bc871f0e6e 0x1a4c5c584cd0efe 0x14e446c86e511be))) (q (q (w 0x1ae436785310a5a 0x1f4446588d10622 0x7c61bc886706f6 0x3845d185890fc5) (w 0x1336345820d019e 0x15cc2b6817f0ab1 0x1e343c18793093e 0x2c845258af91466)) (q (w 0x227e25984ce8e6f 0x159437686d10e6d 0x4924b1c8cb11a2 0x1345c68b478146) (w 0xfec3bf81970dfe 0x134426a84b3096a 0x258c46c86e511be 0x133446d86130c32))))) (q (q (q (q (w 0x219c41581f10d9a 0x234435c837906f6 0x7c61b887d11196 0xda45a587210271) (w 0xbf41d180f30442 0x2ed414e88ab04ee 0x74c49d86290d16 0x2e3412c825b06ce)) (q (w 0x13409281210146 0x1a4c5c58599178a 0x21d437382e9127e 0x2c6422c8457078a) (w 0x2ea445543678dd6 0x155c49d868b176a 0x4940518b8d04b2 0x2e2c0cb807d009a))) (q (q (w 0x1b9c3c9893f0d26 0xf1448c878d0ef2 0x65e3758b431632 0x14c4296853906ce) (w 0x1ae4367837906f6 0x17ac2a2894486cf 0x2ed41068adb1162 0x11664a1887b0d16)) (q (w 0x2d0438d8105142d 0x2f145cc84cd8dfa 0xfb437384591652 0x292c57c8657096a) (w 0x2eac58c84d109aa 0x2ed222cc45308ae 0x16245d145578d16 0x2d945dc868b0b33)))) (q (q (q (w 0x184c22c86eb1276 0xde435c86010c06 0x11661b386cd06f6 0x4e41d2827b06d1) (w 0xfec59486ff130a 0x1c9c3d0861f0e6e 0x2ebc57c877f08b6 0x12cc25a8479032e)) (q (w 0x134426a86650cae 0x2a1a0cbcbab1632 0x1ae42a68b3506ca 0x20416982588e6f) (w 0x1bfc01a803900f6 0xb4a3a6c77f0e9a 0xe8c1b449638e96 0x1b3422c81969683))) (q (q (w 0xd9c35c837906f6 0xd9e1d186d8832f 0x23520cbc19703e1 0x2fc33341f186e2) (w 0x5041fe8305142e 0x2dec2bd859f171e 0x3cc09c8b4888b3 0x2ed445382fd13da)) (q (w 0xb4c22c892d0d16 0x1c3c3a587250eca 0x2be404384ad0e1a 0xf1448888eb0fca) (w 0x11663498bc51652 0xd145a4caa107b1 0x298c48288a7157e 0x4945b4804500a6))))))) (q (q (q (q (q (q (w 0x1b642b482b30556 0x2be438083a50db6 0x1f9c48988eb0fca 0x1dfc1748b291222) (w 0x14a4438883708b2 0x1b3c1bc837b0a6a 0x1a4c48888eb0d72 0x153c5de892888b3)) (q (w 0x2d2255fc6d70db2 0x229c151834500e6 0x2da412a8a6303a6 0x244c47582b30556) (w 0x25923f3c9110fce 0x2ed44538b4985fa 0x2bec30c892d0d16 0x1f9c04387ab0c6e))) (q (q (w 0x184448888eb0fca 0xba45c18601106e 0x2e0c36d8af910e2 0xdec43882e9157e) (w 0x116459486b906f2 0x1b9c49589310d26 0x65e0cb81f10dd6 0x7c61b883751101)) (q (w 0x133222cc1050245 0x199c25a84d515f2 0x1b642a783a306c2 0x180c3098bc50dae) (w 0x1f1435c84530c02 0x2ca429883751112 0x85c15744538d26 0x106409c86ff074a)))) (q (q (q (w 0x28cc25a83fb173e 0x134426a8a4b15f2 0x1dfc39386931652 0x2d4c3ba878d0eda) (w 0x1a4c367873708a6 0x1b9c44888970a62 0x1f1444188890dd6 0xde41ba837b03e2)) (q (w 0xdd444642af8d72 0x65e0cb82af099b 0x2d02157c3711011 0x2ed440247e785fa) (w 0x1b6440d83a30d16 0x2afe35c86010c26 0xfec37f81b716cd 0x11e425a87750efe))) (q (q (w 0x1ed440584d509a2 0x1cdc3fe8abf1022 0x1a4c367837906f6 0x1b9c40c881f0a62) (w 0x28d255fc6b90dd6 0xc7a5a5c3fb03ce 0x2e2e3458b83841a 0x200a157cabf055d)) (q (w 0x20541578abf86ea 0x55c1e14197832e 0xfcc50b8a2b09a6 0xc2c1848b74855f) (w 0x8f42e54b75863e 0x17c45ccc6af0b1a 0x18c45d4c8c7173f 0x1d043874bb58c5e))))) (q (q (q (q (w 0x1b641568b3904fa 0x2ddc5da860b0dae 0x9f645d87cd0af6 0x2ea2078c17d01e1) (w 0xe6c36c862f0c6a 0x1bfc5bb80f10e1e 0x22e413e877f0f1a 0x1f345b78b4b055e)) (q (w 0xc8434988bb116a 0x2f042d940f196f6 0x3845bb858912c2 0x5f6314868b041a) (w 0x1bfc38786330efd 0x2ce45c983010282 0x1b6c36c83991696 0x3c444c83991676))) (q (q (w 0x230c37288c90d26 0x1b3c298852d0a72 0x22cc45d88b50f9a 0x1342078c80716f6) (w 0x2314078865d0d96 0xe0c414886502fa 0x65c45f88b3070a 0x8342cc8b7681e3)) (q (w 0x21941c288290d16 0x2dda0bec8b30706 0x12d43bf86ff036e 0x1f342688b4b0966) (w 0x184c30c88bb116a 0x1b34414817d118a 0x65c45988bf070a 0x2ab446440f181e2)))) (q (q (q (w 0x5f637586e71186 0x9f62e182211131 0xe343aa8b210df5 0x15ca157c8bb116a) (w 0x61c0c18b211626 0x184c30c82af145e 0x1b3445d88b50c36 0x18041a2827c855f)) (q (w 0x16143ba831f118e 0x2e8c59085770d06 0x22ec45a8865041a 0x135213ec8c50d16) (w 0x2c843bc876907fe 0xa5412d804700a6 0x22d413e86170526 0xabc5a986cd1176))) (q (q (w 0x1b9c46188c90d26 0xf1418886cd0dd6 0xc9c12c427d82fa 0x22fc13e80f0855f) (w 0x312078c197100e 0xe1c432827d85d2 0x3c443f83811166 0x3c60cb87cf117e)) (q (w 0x65e3bc857d0ded 0x15f410b827b0381 0x134210bc30303b2 0x19842e2427b8966) (w 0xbf407b8b868607 0xe7e17e839e8b33 0x9525c3c57b0b3d 0x199a5d4c2b30556)))))) (q (q (q (q (q (w 0xc161828bb5896a 0x33c5d18589105d 0x209c345820d01c2 0x1f0a5d1c8ad10c6) (w 0x4825dec0e1019e 0xc641514bc1808e 0x1d043d286368633 0x55c0b1856e978b)) (q (w 0x2f262bd895a978f 0x1a2c314820d1741 0x236c46788dd10ce 0x127a5e5c37106f2) (w 0x14c42b984cf08e2 0x16144b04bcd8322 0x20fc06787b2979f 0x2f4e20f8a7e97a3))) (q (q (w 0x177c2f485e51795 0xd141ec4bcb81e2 0x1b641c783a31746 0x2e8e1bd86930d72) (w 0x18045eacb530ee9 0x1a4c57487371746 0x1b9c48e88f71286 0x247629882e90516)) (q (w 0x33c5d1c37b107d 0x16142c4802b0f66 0x25843148adb0546 0x2476174891d041a) (w 0x2d9434586291741 0x247447c8909127a 0x23e637585d50516 0x21ca48ec37910ed)))) (q (q (q (w 0xe8c52c832b158a 0x155c349886305fa 0xde41bd886d10f6 0x177c37388f9123a) (w 0x200247cc5e50bd2 0x20742c2896106f2 0x17545e588f91036 0x23e607885df0bca)) (q (w 0x16144b0837910e1 0x175447c892d125e 0x23e607885df0bca 0x1a5c44b8bd3111d) (w 0x1cdc5ea491d8d26 0xde4373889708a6 0x2ae444488830a62 0x224c2c2891d0d72))) (q (q (w 0xdd4443889506ea 0xdd4375889088a7 0x17942ea81f108a6 0x133455f85df0bd2) (w 0x1a1a229c0f111f2 0x254c1f384c90616 0x188410881fd13ea 0xfb42d585b10c4e)) (q (w 0x29fc20f88c1147e 0x1a2c2c288bd0d4e 0x1cde0fe8b768993 0xe2c30888290b5a) (w 0x1a2c26488c915d2 0x13262c2896110ca 0xe0c47cc6eb1165 0x219426485311186))))) (q (q (q (q (w 0x13262c288b912c2 0x74c1f68adb10c9 0x14c415d838709aa 0x230c1c088f8923b) (w 0x231c264887f123a 0x177c22988bf118a 0x3c42ea85e50bd2 0x114e1d18b0881e3)) (q (w 0x199a264c4b114cd 0x131c4e548f98c0a 0x3843cd491d8226 0x38441749539062) (w 0x3845e84a7f904e 0x26245c14ac5907e 0x16244b04989841a 0x2e0e33084ce96cb))) (q (q (w 0x9025e5c20d15b5 0x186c4ad4bd1858a 0x2c841f7898492b7 0x2c5c36b4bd389aa) (w 0x1b5a58bc69d09c2 0x2dda5eac69d0a9e 0x21944148b7503f2 0xe041c1838510fe)) (q (w 0xe6434f86da97af 0x2f6e110825897b3 0x259250dc6a31435 0x286e2f08a1b0cc6) (w 0x2f7617f83010281 0x3d607c80f512b1 0x2f7e186830f07c9 0x2f861838349067d)))) (q (q (q (w 0x1b6230ac6151791 0x11c0924bc98cbe 0x47c547856e97c7 0x2f963b78778951f) (w 0xbc416e4be78832 0x2fa60f5831485bb 0x2fae0a0876d0831 0x21fa5ebc37117ad)) (q (w 0x2fbe1c08bed86e2 0x1be40b0871d0205 0x226237cc32f0656 0x15244764bf18d72) (w 0x16142e748ed81de 0x8140fa899097e7 0x286e20b8a1a97eb 0x2fde18483471305))) (q (q (w 0x2fe606980e71321 0x1daa5fdc1910799 0xc42084bfd8dfe 0x199432b8b9297ff) (w 0x300620a84e68caf 0x3ec52c866509c5 0x301635e86d69807 0x2612603c0ef09d5)) (q (w 0x2f40804c098d7a 0x302e25884e0817b 0x16aa604c6bb1811 0x5d45714bff97fe) (w 0x13ac2778a7d0d0a 0x5cc061811694fb 0x1b3a08bc4ef09d2 0x1c6c0804c0d8cb6))))))))) (q (q (q (q (q (q (q (q (w 0x303e2578a668203 0x2642608c18712d5 0x9c2609c0d101c6 0x20a260ac023005a) (w 0x305e29b8c139826 0x167a60cc39d1309 0x5e41ec4c1b981a 0x14a43bc4c1d871e)) (q (w 0x30862388984983f 0x255a157c2af0245 0x1392611c61303b2 0x14c42b74c258cca) (w 0x2642614c191184f 0x2562615c3090616 0x139a4acc21d0432 0x17344634c2d882e))) (q (q (w 0x18bc19782150b7e 0x139c5ea8665082a 0x1562617c69f09c6 0x30ba618c6fb0f2e) (w 0xc0c2704c2f81f6 0x28404e85709867 0x27a634489e8986b 0x2dd261bc179023d)) (q (w 0x21fc4148351040e 0x219261cc3870716 0x30ee1c18bef12c2 0xac34484810821) (w 0x80c2d785ad0546 0x21fa61ec5850c52 0x30fe1c38c390d16 0x22cc1778c3d10ca)))) (q (q (q (w 0x231442485851876 0x22e43af85e30bd2 0x6ac461475f8baa 0xd4c26a853101e2) (w 0x16c45ba88bf07da 0x2124345858513ee 0x28445e88712987b 0x1cdc61e4c418b0a)) (q (w 0x21fc414868b1872 0x1cde43283870716 0x15cc04a84971391 0x14c40bc819b034e) (w 0x21fc45f8ab3018a 0x18a44b088c313d2 0x161439b82e90dd6 0x1cde1e288bd0f9e))) (q (q (w 0x9bc4e9834b0365 0x194456d829d0882 0x110617786290406 0x183416086e70c81) (w 0x18a41018441053a 0x21241778c3f10ca 0x175439b88c70bbe 0x19bc4aa44418ebe)) (q (w 0x2acc279887f0d0a 0x2b404a819b02d2 0x1cde45e87cf07aa 0x31445f84f712f1) (w 0x1cdc1ec835110fe 0x2ad44af86ad083e 0x15241c786eb0c86 0x232435986d70db2))))) (q (q (q (q (w 0x18bc31d863f0c7a 0x1cde17783c50f9e 0x2556389858d182d 0xd2c4038c2f1131) (w 0x276c1c783d911e2 0x8dc14c826c91e3 0x66c0d3809506b6 0x276c1c788f107aa)) (q (w 0x20a44aa88c1156a 0x2ba435988bf0a6e 0x1b9c30888c902fa 0x230c45e87cf0ca2) (w 0x15c214cc2ef0dd6 0x1acc2a788f102f2 0x271c062887e86b7 0x13dc2218169117e))) (q (q (w 0x2542af84e909e6 0x1a042c5823713ea 0x1ab420f87130b9a 0x1b9c464835b1182) (w 0xa6424b84a30952 0x1f3c39b86eb1186 0xa6617783c5117a 0x1a340698bf516e9)) (q (w 0xd6c0be88be86b7 0xe2c43f882906a2 0xa64432861b070e 0x175c2f288c71092) (w 0x1d7c2ea8441118a 0x8cc2eb88c682fb 0x9b43458b77118a 0xe1441485d517ae)))) (q (q (q (w 0xe0c4328bef03fe 0x2fbc5b28b768533 0xe0c43283851052 0x230c27d89f286b7) (w 0x3bc07d81911182 0x9bc0228121024a 0x231c0ff8b770466 0x201c1ad88c50bae)) (q (w 0xa641a383551132 0x2fbc3af85d505ca 0xe0c43283851052 0x30ea14cc17d1166) (w 0x179446388c50b0a 0x22cc14c88490bbe 0x2520bec5d502fa 0x284446042998336))) (q (q (w 0x11061728a1c86b7 0x22e411c85e91091 0x110e2ea87130b96 0x212420f82390b99) (w 0x23142f185e51172 0x232431e84430b0a 0x1a4c46388c11132 0x1a4434a86970d32)) (q (w 0x172a0bec5d502fa 0x9b2221c63b0b16 0x1c4a251c2ef06a2 0xa6227dc63b0b16) (w 0x17ac5e74299834e 0x1cde0ed86f68b17 0x15bc05381650df9 0x4d23afc2a90ae6)))))) (q (q (q (q (q (w 0xff23e7c34f0216 0x2602377c6ef0eca 0x23c608786b109f2 0x2a8404a810b0681) (w 0xd061ab82ed05b6 0x15ba0cbc57b032d 0x167a295c52b0a9a 0xc524aac4d30cc2)) (q (w 0x1b3a17dc1e505f6 0x188c57b49c994ca 0x1a2c0fe89a6943b 0x1b143548b9c934f) (w 0xafc16181d096eb 0x23241bd8840973b 0x297e2988a5e979f 0x1ab42fa841f0ba1))) (q (q (w 0x170432d86d68ba3 0x2fd620b869d0a9e 0x278a19cc9b30671 0xf9c2e74835906a) (w 0x26ce2c2820903ee 0x9c24f1c30f1485 0xf9a057c26d015e 0x8c09a4a43861a)) (q (w 0xc3411e833e982f 0x30e60248124985f 0x9d261dc06704e9 0x44419e4c3d80d2) (w 0xc3c55080950223 0x31162a986da9887 0x311e34f8b7d0e1e 0x127a09ec5170279)))) (q (q (q (w 0x33c41e45178f02 0x3843f14c498f5e 0x26a618489a89897 0x1b62626c20904e9) (w 0xe6e34d839b0c6a 0x313e1ba837910c1 0xcf2181c30309c9 0xc345104c518186)) (q (w 0x80610082749443 0x9ca4c1c30d1305 0x15ca629c26d004a 0xcfa62ac1870a6e) (w 0x312262bc03f0082 0x1b5a624c83d01c2 0x5c419d4c598d66 0x19742704171867e))) (q (q (w 0x255a62dc54f13b6 0xb9a1f8c3f107ee 0x31762ec82e78af2 0x13ca62fc49d0ae1) (w 0x260a630c4c70226 0x16141224983802a 0xbc13a85b10572 0x30560068023182a)) (q (w 0x16e176805b04e9 0x2be057806d04e1 0x2b8e5508ae30129 0x318e046806d1359) (w 0x9b2210c0430841 0x8d416d8c63004a 0x17bc5f94025935a 0x38c06887d497e7))))) (q (q (q (q (w 0x28362fd8a0c98c7 0x2f9e2a7854d17cd 0x10f6279843d09d9 0x2fca176c2ed1875) (w 0x16b2632c2390d5e 0x1682633c6750cd2 0x1ea2634c5790bb2 0x31ae4938019002e)) (q (w 0x31b61fb81eb0b45 0x243a5a4c3911691 0x3ec5c24c6f882e 0x1ae058806a970b) (w 0x31c6334867508fd 0x17662bc85d9160d 0x31aa583c1cb0485 0x2bda635c927001e))) (q (q (w 0x10c2114af783f6 0x109602184248847 0x27d23ecc0430fb1 0x35c5b349f5917a) (w 0x2ef60728bbc96cf 0x318227dc5f109f5 0x1ac44f14c618d62 0x2a563138a9493c7)) (q (w 0x291a59ac6bd1669 0x1ac451e4a478b0a 0x2bde3128af6947b 0x2622572c30115c9) (w 0x17b462049898d16 0x110631584409883 0x9261fc379187d 0x4c4c140258696)))) (q (q (q (w 0x26ce2f789b29307 0x9a4fdc4ff13f5 0x315c0b54027941a 0x28364928bc282d7) (w 0x2fda1e1c0370785 0xf743774bc3802a 0x2fde0088c428ddf 0x2bea5f3c48b17cd)) (q (w 0x1d8c47a4afb8916 0x3d601b80f491eb 0x195a601c6a51805 0xe44ac465787c2) (w 0x2526352894892b3 0x2c12621c69d18b5 0xf741f84b058916 0x1d7e5aa875e87e3))) (q (q (w 0x2cca5e9cbab17a5 0x122c3884b339686 0x10402185cc8e23 0x1b0c36289f498b7) (w 0x27ee35889fa98e7 0x2f0a1e1c3e10785 0xf7c5f34bc38026 0x31d60278a7697cf)) (q (w 0x2c9a388cb2b0e21 0x8841974b27842a 0xcf263bc2f50d46 0x75c37b4c79869a) (w 0x119c3634c7b83c6 0xf0263ecb5708d2 0x5c419d81d1057e 0x250c1cc88ac98ff))))))) (q (q (q (q (q (q (w 0x12b438e81049903 0x2aa62638aa8820b 0x22641ba8a7f10f9 0x2e006800b0286) (w 0x38c43e8ac1114d 0x2b02641c3c501c2 0x344453887d078a 0xa8c0e2882f019e)) (q (w 0x320c1748151053e 0x1c5e3088716838b 0x320e06781f9105d 0x7160e28bf10e2d) (w 0x226238bc6210b59 0x7145f8c86306f2 0x321630d8ae8838b 0x1eaa643c37910c5))) (q (q (w 0x1340914c89810e 0xad436b4c8b831e 0xc245d64c8d8db6 0x323e1c3887c975b) (w 0x3c2648c53109a9 0x324e42380e501ae 0x255264ac37510f9 0xe3c5434c9787e6)) (q (w 0x2ae264dc5491933 0x28142914c9d8c36 0x19b4335866f173a 0x324a502c3d9063e) (w 0x2c345028b9d86a2 0x2eb4641882f143a 0xa403b8073019e 0xba43e588a502a6)))) (q (q (q (w 0xa6a0e2cbf1038a 0x2540a68c83057e 0x1b9c1ec84f102de 0x22940e2800b173a) (w 0x32545f882e90f96 0x53418c416f9132 0x320c0a7829a838b 0x21f41bc800b10c6)) (q (w 0x66c4fe889906ea 0x2e0b787cb114a 0x33c53f8283190d 0x50c1ba887d0016) (w 0x5bc45287cb0532 0xa0c14d400b9132 0xafe25784d082df 0x8b60a087390459))) (q (q (w 0xc5218cc3d501e1 0x17ec20843d595d6 0x1ce61d188fc89e3 0x6247ec05114ed) (w 0xbd452c4a058c5a 0x22441c088d894ef 0x18963128a0494ff 0xa82502c6b313b5)) (q (w 0x1682150c1fb0c4a 0xa7c14d861103a6 0x22541c088dc961b 0x2fc623b8776973b) (w 0x320e33186550655 0x321e42a85e51259 0xca619886590651 0xcc644985e51089))))) (q (q (q (q (w 0x246a649c3711179 0xbf439c4c958dd6 0x327e37389268e73 0x69448d85371069) (w 0x118c232845d0362 0x29be3568a6e9943 0x328e18080f3065d 0xc7a652c0e70f31)) (q (w 0x81c2514ca7868e 0xe0c4374ca98bf2 0x32b61ba89f49957 0x246c07285311225) (w 0xdc441a88d30dd6 0x22f435c86cf06f6 0x1844231846508ba 0x27d245ec9671116))) (q (q (w 0x118c232845d0d72 0x234c1b889f4995f 0x32b6656888a9963 0x269c01680cf0f31) (w 0x222c41a834516f2 0x119422e83870716 0x88439c479988c6 0x32d61bc89f49967)) (q (w 0x276c60ecc1d0add 0x303c2794cb78a9e 0x23c408789131973 0x246c24884930d62) (w 0x32dc65083d89977 0x245c35989db071e 0x193c37389271976 0x193e375891b069a)))) (q (q (q (w 0x13dc0778a171205 0x124c25f897909e6 0x1e62650c6b10922 0x272430d891f0d16) (w 0x248a3ccc9130a62 0x1db42f8841914b6 0x1d343c689030cc2 0x12145908a3314ce)) (q (w 0x14c456e85d511ca 0x32bc55c86190c26 0x247c4938b4b0d26 0x1e644378b8b0dce) (w 0x259c4458345060e 0x246c26d8ca11226 0x234c32788130dd6 0x1324489474d8baa))) (q (q (w 0x1174608883501ca 0x249c2a7846308ca 0x2dcc1dc47998dce 0x1f7c2428af906ea) (w 0x222c6578a05191a 0x1b9c493854f0f32 0x246c3a689170d2e 0xc8432788130dd6)) (q (w 0x29bc491448591a6 0x259410a80ef122e 0xe8c39c89ed1612 0xbf42488493092a) (w 0x20d2248c8a5193e 0x13742e2449381ae 0x117424889f48c9f 0x1214469846308ca)))))) (q (q (q (q (q (w 0x28ca242c8d3192a 0x26a465244918a62 0x32b41a8868d01a6 0x119422e84911226) (w 0x246c42988d308c6 0x17f448f89030dd6 0x234c24288530bf2 0x1d361108328890b)) (q (w 0x174a242cc930909 0x1ac4518479994d2 0x11741c284928fbf 0xba4469846308ca) (w 0xba446983811116 0x22f424784950ca2 0xe2c2494813890a 0x119422e83871116))) (q (q (w 0x124e409886f08c6 0xe2c41a80e501e1 0xf5c42983871116 0x21bc65588d305de) (w 0xf5e231846508ba 0x119422e82e91961 0x121432883d708c6 0x124c24a848f117a)) (q (w 0x117607784e687af 0x702231c1cb0481 0x31ec3bc44658afa 0x123e0f283d4890b) (w 0x1382249c2b104a9 0x1b41354495882e 0x1c39a81ec9027 0x1cd600f8970800f)))) (q (q (q (w 0x11ce2b784730ae1 0x2ba28fc51f0d0d 0x2be2c289b3004e 0x2ba41ac02f09b1) (w 0xe0441540af8bde 0xe044ef48538712 0x161431489e890df 0x22961eb89509117)) (q (w 0x68204ac3d70129 0xf5c4fe41a187ae 0x5ae1eb816a917b 0x275216cc3d705b1) (w 0xf5c4ec48d387ae 0x2ce1eb80b291cb 0x62481c3d71541 0xf5c16b401987ae))) (q (q (w 0x5e1eb801685af 0x2eea007c3d7001d 0xf5c5b5491387ae 0xb761eb82dc922f) (w 0x29f214cc3d70531 0xf5c571491b87ae 0x248e1eb8bf6923f 0xa821a0c3d70681)) (q (w 0xf5c31242a187ae 0xf5e1eb89aa8c4b 0x249e2b985130ab1 0xce24a8c63d0b95) (w 0x48a4b3c215071e 0x10419c49ab82c2 0x108c27449b3807e 0x7c60f888b293ab))))) (q (q (q (q (w 0x48a4ecc3110702 0x18b42da49df81de 0x1624343462d881a 0x27d63498a7a8d0f) (w 0xf924fec3751181 0x11b4518c0170032 0x15b2206c40f081a 0x1b9c4ec446d893e)) (q (w 0xdd446349f593ea 0x29a6007821294b7 0x29be2f485e51215 0x22fa53ec3751189) (w 0xc3c5214aa186ea 0x2b8e11a80949487 0x2dae11c8a4317e5 0x8e42e78c531485))) (q (q (w 0x2c4134b738d06 0x2eee1c088d48017 0x2fce1bf836b1051 0x1bfa5fbc38111ad) (w 0x1f642e54c5383b6 0x3243f147d98ba6 0x2cc016826a9927 0x9a059c05d182e)) (q (w 0x19404a40278bde 0x274611889d08bdf 0x253a64ac23d0b9d 0x5c3db4c9f85ba) (w 0x6b40cf80949943 0x329611c8340833f 0x32ae1a782390671 0x3282058c0b10ca1)))) (q (q (q (w 0x16c2650c00f0032 0xdd44034cad805e 0x8e40138b6a995f 0xf9a013c6710d06) (w 0x2dae478867181ba 0x31fa64ac58d1929 0x8e4183858d03ea 0x3543e14c7f868e)) (q (w 0x1ddc36b4cb18192 0xe043ea4cbb991a 0x32fe0c0856e997b 0xdf443f836d10c1) (w 0x30be3578c2e86fb 0x4cc06480d5197a 0x33062658509021e 0x13ca57fc1e515fd))) (q (q (w 0x3646584cc38ac2 0xe0406c888c998b 0xe144124cc19982 0x3304664c853198f) (w 0x2d3435d87789983 0x12c41e489db1642 0x106c2388be49997 0x28fc2b686bb0d7a)) (q (w 0x2f962a789db1886 0xdc01d8a970fd1 0xf7c62188ee999b 0x2c0e2448b02999f) (w 0x199a668c54f1815 0x276c302839d017a 0x1e3205ec6bb17aa 0x332c2b784730a4e)))))))) (q (q (q (q (q (q (q (w 0x1dcc3b7871f017a 0x33445bf841b0eda 0x223c446854f0962 0xe044418889112e) (w 0x330421384ff0a0a 0x2f62db83210236 0x2f4660c3811121 0x62462f40bd83e2)) (q (w 0xcec34187d89997 0x276c36b838f0c5e 0x334e2a782390d5e 0x334a66ac0d50fa9) (w 0x334e46b88b30d7e 0x2f266bc6b30db1 0x13244984cd981ae 0x2a1c1b88ab499b7))) (q (q (w 0x33760778b7e956b 0x208266fc3711185 0xe1441d4ce1870a 0x33961c2884099c7) (w 0x36c673c3850f61 0xd24674cc2f0196 0x2dfa05eccd9017a 0x20dc41c8ceb8a9e)) (q (w 0x4ac05e4ced870a 0x32c06d87e2817b 0x33c61bd88b299df 0x2f466c8cf39056) (w 0xfac16387d8817b 0x1f665f98824858f 0x2c4a2f7c03d0bdd 0xf34239857105a2)))) (q (q (q (w 0x64c5a68c0897e7 0x105c3bb41818302 0xf342398bf3059a 0x18d40c08b4d8912) (w 0x276c32986bb0d7a 0x12241ef84b10a9e 0xdc01d84e68303 0x33d620b883099b3)) (q (w 0x33ac4394cf7907e 0x2f542de866699f3 0x23bc2a784e099f7 0x15ba67ec3df07c2) (w 0x32e267fca870792 0x108c2988cff0a92 0x43c27c84ff111a 0x40458a4cb98d62))) (q (q (w 0x138447e84e70972 0x22342828887082e 0x153c502839d0992 0x21142ef8cb9111e) (w 0x1f144448897112a 0x2f4190811b0702 0x29456541019982 0x32342b7856d1662)) (q (w 0x40608081f0873b 0xa8a583c2bd160d 0x33fa58ac62905b2 0x5d41e04cb98a62) (w 0x70c18f866f09e6 0xcf421182c30486 0xc1c08784ff17c2 0x35c41c42438692))))) (q (q (q (q (w 0x2f41218cc1870a 0xe1441c4cff8202 0x340e3588cc09a03 0x309a67fc10119fe) (w 0x33fc2a78a050792 0x2f4358824299ff 0x35c41b42438202 0x33fc682c0df070a)) (q (w 0x18c45824cff8202 0xe1406b883a9a0f 0x33fe67f81011a13 0x51e2b781470739) (w 0x90c46b854f0962 0x234408d86b30a62 0x267c67f88d90fa2 0x24e21ceccff0202))) (q (q (w 0x24fc1218cff8992 0x37c4984243873a 0x4061ce81010486 0x1ac419f82311979) (w 0x90c1868cbc8487 0x13ca121c0c901aa 0xe76257865d077e 0x2b8e4d98ae30671)) (q (w 0x2a1c1c9838110fd 0x2d5c06a8cc89a17 0x1a14337867d18ae 0x342c2a484f318c2) (w 0x1424358810f1386 0x4041a780bd0846 0x35465e467d8996 0x32f464c89b0997b)))) (q (q (q (w 0x32f60648101069e 0x223a685c3850fb1 0x337465e4d0d8702 0x13fc6858d0d0a9e) (w 0x270c658467d8cfa 0x32c61a786b109f2 0x13e4446837f106d 0x332c2398c18997b)) (q (w 0x18c431a8c431512 0x105c2ee818b17ea 0x22244438825111e 0x32f20c5c7c51106) (w 0x214c0c54bf59962 0x62c1c088948317 0x153c686418b81b2 0x2fd4284818b1833))) (q (q (w 0x62e33e8101017a 0x14145ddcbbb1119 0x221c616888e97eb 0x43c60c8381112a) (w 0x2f45fa818b01de 0x354649418b8cfa 0xd3c35889c30cfb 0x3066585882a97eb)) (q (w 0x1ac4080839d17ea 0x2fd605e84ff0846 0x20ac2998ccb17a5 0x1f8c36b863101aa) (w 0xc3c35f8b29074a 0x2fd41c7833d1166 0x1ac427f89c3119e 0x1f444688101069e)))))) (q (q (q (q (q (w 0x19f25e9c0bd11ba 0xd3c543838f1362 0x23524d8c18b0202 0x235a5e9c4f917a6) (w 0x259c2e24bf59636 0x138432e86610db6 0x233c2ee841712cf 0x235c5fa88d50a0a)) (q (w 0xd3c4d8882b17a6 0x62c05e88dd0202 0x2f4e5bf88d69363 0x23542828c2d119d) (w 0x3bc08788d717a6 0x62c05e88dd1362 0xfa406a8c189363 0x108c2798c61095e))) (q (q (w 0x13e427f89c311aa 0x153c46b86b1021e 0x62c3e989b10a92 0x62e080834f017a) (w 0x13cc63080db07d1 0xcf42118c990a92 0x1ac427f89c318ae 0xc1c080834f017a)) (q (w 0x2f4e06f85089363 0x2b8a5faccb91a09 0x30b60cc8a87071e 0x26c45fa854f1981) (w 0x8143dd49b18316 0x8143e14bf583ea 0x2c4445f4c9383ea 0x26c609589b09963)))) (q (q (q (w 0x20ac299839d09a1 0x2354211838f01ae 0x1ac427c84ff067a 0x2f41838101069e) (w 0x12c406b8c18873b 0x235c5e9850511aa 0x4ac4d8818b073a 0x6a1ceca7f0317)) (q (w 0x270c06589b181b6 0x2f4e5e9834f0d62 0x32f60fa82050035 0x6c11885fd04e1) (w 0x1a406580db197a 0x62c080834f17a6 0x32e2095c12b073a 0x90c420418b8a9e))) (q (q (w 0x43c1a7889706fe 0x9c606d87a88487 0x21044bf854918c2 0x24c4211824301ae) (w 0x43c27c84ff1386 0x90e49f834f0d62 0x9ac16a82e30129 0x90c67f42d583e6)) (q (w 0x237c49f80bd0202 0x36449840bd8256 0x4041bf88408203 0x2f609588df017a) (w 0x40644b80d719c9 0x2f609588df017a 0x16c4312855f14e5 0x290c51e412b8b6a))))) (q (q (q (q (w 0x15345b042438d0a 0xdfe1c988c085c7 0x13b21ceca9515ad 0x223c2a486b1181e) (w 0x1afc1c98b110db6 0xd2405e838110fe 0x29ce1a481f10252 0x331a588c0a70ae1)) (q (w 0xe044468b6181b2 0x2b825e9ca730692 0x2f4c44088d501b2 0x2ad2539c34914e6) (w 0x24a21bfc18b06fe 0x299a1bfc37f1962 0x33842ef85c50cc2 0x224c21d812a956b))) (q (q (w 0x6642bc8135131e 0x177c1e088610b8a 0x8540e681c306da 0xcfc43f88450586) (w 0xf9c1218381067a 0x1ac466480d50192 0x16dc2118415021e 0x2f8410a8ab48257)) (q (w 0x246c20a812b01ae 0x4ae05e810f0d62 0x4ac0ccc371117d 0x1112095ca7306fe) (w 0x33220e6c4070bee 0x4ae09580d901be 0xf040ba82bf09d9 0x20ac46a82c30a66)))) (q (q (q (w 0x35c06f8be1067a 0x1ac408781f1060e 0xb0e0958a73017a 0x23521b6c0d910a5) (w 0x35c06f882b1636 0xb0c46b81f106ff 0xdec41d412b8256 0xdac44880d70587)) (q (w 0x4ac539c8d91186 0x246c61783e68257 0x20fa55ac6af021e 0x3bc6744b1b870a) (w 0x37c58d8ab519da 0xd2406580d701b6 0x2ad609580bd17de 0x7c25e9cc3504b1))) (q (q (w 0x36c1f34c0f956a 0x246c61780cb1963 0x32e61a486af021e 0x12c43598531028d) (w 0x1f44468811b028f 0x32e446b899f0a9e 0x2f455a88dd181e 0x342453f812b8256)) (q (w 0x246a095c12b11b2 0x12a4226491b821e 0x117622e8966933f 0x23c04883c11365) (w 0x270c06a83e692cf 0x2ad61a7810f1236 0x41c09a80b502d5 0x112c20589bf17be))))))) (q (q (q (q (q (q (w 0xd3c2fd89d1089a 0x153c22e40b580d2 0x303e2eb844d882e 0x1132663c9d7137d) (w 0x177422e444d8bba 0x112a664c83119ee 0x337603484070bf6 0x17f416e89ff198d)) (q (w 0x32455a4cc780d2 0x270c05983e6956b 0x43c48d89e31956 0x2ce11c86af069e) (w 0x11762ee841708b9 0x1a409a81a31859 0xd3c2a7845d119e 0x19c606686708347))) (q (q (w 0x51a55ac6b11569 0x331c46a41478a9e 0x41c08588cf028e 0x235c2a781a308ba) (w 0x2f408d8ab5084a 0x1f44468812b069e 0x220457088dd0fa6 0x51c0598cd2828f)) (q (w 0xd3c05e8bef0fa6 0x242a059ca7f0256 0x324a0a3c935089a 0x85413581d30bb2) (w 0x2f8410a82e68347 0x317416e81a285cf 0xd3c06582e70216 0x20c44bf89048347)))) (q (q (q (w 0x33042a780d70346 0x17e42ea834f028e 0x24bc535890c8347 0x68c4a0893705cf) (w 0x5ac3e741a38bf2 0xd3c16e82f10216 0x1ebc607879a85e3 0x8141038bf50f66)) (q (w 0x68c178827513ae 0x68e1a780cb060e 0xd3c103868b063d 0x68c05945d9860e) (w 0xd3c211891b12ce 0x26c20d1c0bd0256 0x105c54b80ef1386 0x24f449589091266))) (q (q (w 0x2cc065891b0346 0x108c05e812b069e 0x17e406d847e8347 0xd3c22e49b1840e) (w 0x35c6644a7f8a9e 0x2ad62a7890512fe 0x250253fc34f14fe 0x340c4d88a7f05ce)) (q (w 0x20c2173c6690cea 0xc7a53fc0d712fe 0x68c33482e7197a 0xd3c05980cb060e) (w 0x270c65841a38256 0xb9e1a7810f1236 0xbc423e820504e9 0x2d4183834f0bfa))))) (q (q (q (q (w 0x259c1738425016b 0x4ac1a780b30196 0xf92178c1a3017a 0x262c4e8840b0082) (w 0x32c225847d069e 0x1ac421280db0bfa 0x4ac05981a305e2 0x28dc41c41a3817a)) (q (w 0x5c464f42f181ae 0x68c357823912ce 0xc1c095834f01be 0x49c4e141a38166) (w 0x259e02e834f0f76 0x29fa0a3c1471281 0x262e2a7834f08ba 0xe3c4c58b09118d))) (q (q (w 0x24124c5c30711a6 0xd3c4c5892f08ba 0x18c01e89670a9e 0x105c325496780d2) (w 0x2424499893b0bae 0x259c325c93d1256 0x246c02280b30bb2 0xd3c0d180690846)) (q (w 0x2cc06580bd0256 0x19d403489b08bb3 0xbc448346758cd2 0x117455a42f19252) (w 0x26a43d949098a9e 0xd3c0a382f11212 0x17402286750c96 0x32c358866900d2)))) (q (q (q (w 0x4ac0d180b30bb2 0x25463f82c6828f 0x234c5f08171020e 0x51c3578cb90472) (w 0xf402e806301be 0x4ac1a780bd0346 0x233a0a3c0b3060e 0x235c2a7845d016a)) (q (w 0x23643e982e7084a 0x2cc065814711ba 0x2d605e812b069e 0x2d4358837f11ad) (w 0x2d60a388d90166 0x113446b86b11235 0x2d403488cf0846 0x4ac1a780bd11ba))) (q (q (w 0x334a05ac14711b2 0x2cc05e80b51972 0x51c46c812b069e 0x29d4059c0b301be) (w 0x2ce05988df0202 0x232205ac36b1191 0xb445b440bd86f6 0x1c6438e8bdd095a)) (q (w 0x18d41ef85530206 0xc044f78037091a 0x1d344a68c830b8a 0x2262095c22112ca) (w 0x1e8a0a3c3990726 0x4aa0d1c21103fa 0x2284428839912ea 0x177c1cc812a858f)))))) (q (q (q (q (q (w 0x13fc454885705cf 0x229a163c11b058e 0x310c4f789650302 0x170a0c0c54f19b2) (w 0x2192178c6670da6 0x21b21b5c3710706 0x168a1bfc87707e6 0x123455e439387f6)) (q (w 0x194c35d8ba7089b 0x1e322eccbd913de 0x1af45f2876d0a5e 0x276c244841b0d76) (w 0x122626d8ccf19a2 0x14be31782150b99 0x219c325c3791165 0xcac10e86368ceb))) (q (q (w 0x276c4f786530d76 0x28c58846d38a9e 0x17240e18bd08e33 0xe0443e49098b9e) (w 0x24ce10784109237 0x136c08d812b1739 0x25d4059891b0a12 0xb1e163893692cf)) (q (w 0x24ba4c5c1810911 0x13fc163898b0302 0x6060598967084e 0x291c2378933139d) (w 0x180444987750bd6 0x1b6451986110a9a 0x1acc2988ab9150e 0x22241be88870516)))) (q (q (q (w 0xb1e0c083811106 0xfbc2f58a450861 0x18bc30087750932 0x2ae454386d90a9a) (w 0xdf4443828b0d66 0xe042c888831112 0x1ab4163866d0d1e 0x25da163c1810a12)) (q (w 0xb1e5dd82c70bd2 0x109c2db84891a19 0x64c2ec43ef89fe 0x26e41cb8bf3043a) (w 0x153c5ec86bb0d7a 0x223447589111252 0x109c27f83ef114e 0x2cc0c085b7058e))) (q (q (w 0x105447e8aca8303 0x18bc5828acf0ae6 0x2a1c36c8bc70c02 0x236c35985311572) (w 0x142446785e915fe 0x1f4446588d10286 0x2adc46e884f11aa 0xb1e4dc821d042a)) (q (w 0x106c3b787a70da5 0x109c27f88d719a2 0x220446a8ab7058e 0x2cc08d81811136) (w 0x86c12a418181ae 0xe0406b887c858f 0x2cc0c0839907df 0x12261d188b28863))))) (q (q (q (q (w 0x2202369c0b31136 0x1b4c0c0493381ae 0x35c42241818862 0x6060c0884b0702) (w 0x23641c080d71121 0x64c5a641818302 0x1af4195821d0bb2 0x310c4f786530d76)) (q (w 0x6021cbc39713b6 0xe4194418181b2 0x162c41e4431806e 0x4ac5198b1b0bb3) (w 0x208c27f88310bd2 0x14c40c583831a02 0x209c41288370732 0x2cc42983850236))) (q (q (w 0x4ae0c08ce10302 0x62e26884b518f5 0x4ae0c0812b19e5 0x4ac46c818119c5) (w 0x153c50d83968257 0x20b441c88310732 0x14141c288271042 0x2cc0c0812b09f2)) (q (w 0xe2406f8880872f 0x6041cb86d39056 0x338c46c412b8256 0x209a095c1810256) (w 0x1e620c0c0b307de 0x27bc36c85490c5e 0xca419682150cbe 0x8443d943978d5a)))) (q (q (q (w 0x3bc1cb479983fa 0xe4a1cbc41f158e 0xc4225439383ce 0x10542e2496788fa) (w 0x262e07784eb12ef 0x17624d8c0d717dd 0x20fc1cb88311466 0x340417385491046)) (q (w 0x14c45028a870706 0x26c441088370fb2 0x4ac08d81810732 0x2f241954181870a) (w 0x24ca155c2a70556 0x604173c82b13b2 0x1f6611088b68bb3 0x5ec267821d1841))) (q (w 0x1aec35e832b0312 0x27bc2b7856d0cba 0x262a0bdc5330db6 0x8842ef874d1906) (w 0x313 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1338767792904755849467804898082820),(5,106115086336028),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(18,70125077104573321095487640),(19,74357461333487230077264041),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(45,70124818809616195195641989),(53,941344691298836612),(54,900803498022609028),(67,14942214005766452543494),(74,95668115996806),(87,40878710350326970631920519491712385170),(88,8781713156152967176329),(89,9371954901326381654134),(90,139646432976949),(94,17046683677),(98,53199119357142800555049013),(120,954855490717941801),(122,1764762774112797123438590556241924),(128,1143998426447880244),(129,10256777031044749778962),(130,1744480360882367976155257424183302),(136,74355948497810652570837139),(139,74356907868128918665347224),(140,74356833941526190629372056),(149,628941247809623310370184618102),(158,10404391531424638001170),(160,14499438098204019703812),(163,100064081485887),(181,74355727132375418508853392),(183,6494042138999314997388),(184,9076626847213796245663),(189,1416257949502677458310504206352993545382764550),(190,860218),(192,42207532650866908234008706442108608577),(193,22541934731281),(196,549710667369599465110792233001),(197,982952199622686833986763005958),(203,2048768509300306193827614299308036),(204,14227767361),(207,869290396399902854),(208,1013416030708703366),(209,8449424029661579591720),(217,126456052408487),(226,71333449467818695030186139),(230,8449581680390435315910),(248,12886376512),(256,70124486732196270763475077),(267,454896001111892003),(276,10846928735012546469922),(277,10847144907794660253730),(278,2068969203979851894350259825983492),(288,819750800968704162),(289,7969961814379738636420),(290,1035927981531652258),(292,10846928735012479344649),(312,9371761230047716982910),(317,6174761045),(318,58337054090504974547550261),(332,869290396399935622),(336,8449590665596907053196),(341,4686004453566807679023),(343,257510570782376071020819980296),(349,53332018634788),(351,14160724053),(353,123155772080187),(355,3837386664484236722211),(362,455614226734465457947457683590),(363,869292046472691846),(364,97318390186118),(366,97318121750662),(369,572010485097603104),(371,105563384447004),(373,7248552021),(374,70125113998062017867710609),(376,2576158204948905274243567503949862),(380,14647012061241271173124),(381,55528894308371),(385,35667149065317487313469462),(386,4501537032622934810643),(396,7822288783697033494569),(404,34088551759894),(408,1026919682362122292),(412,855785096552431766),(416,609124836751509062139663032454),(429,8523427196880540057658),(435,4686022498755333808183),(437,1409089),(438,117110874513461),(446,12081004609),(447,8412616112100734443564),(457,3837377684775725506565),(459,4685786329110905841208892808740919),(461,572024229798092847),(462,604185469781339749092511187008),(463,531457195314110505),(467,572022027821768727),(472,2555776747748960717202868393869318),(476,1582186424452580546205703156662278),(478,139650863194294),(479,1004372544080232510),(481,25692736069540179337207812),(487,1744450644276205706123557501714436),(490,486445941139087396),(491,869292046204256390),(493,89070240825411),(498,887298196832829572),(499,109412279795844),(500,950348591616016516),(501,1022406185653944452),(503,819741454112399414),(504,2150185509078721673959301611405318),(506,50583239729157),(510,11953868503918762827780),(511,11953940561512800755716),(512,11953940565911115702276),(518,1053968221517553861),(520,954875284611965060),(521,1026937276964839556),(524,179226167279687),(525,179227241021511),(526,179227241136199),(528,14362935495),(529,15436677319),(530,15436792007),(536,4161200135),(542,74357535088955371766227094),(543,74357129229057803381031049),(544,923333042709495965),(545,1108014716520554662),(550,33551602663442038795665414),(553,572010484828954679),(556,688320655740185639014228967432),(557,14942340130748496445506),(558,455617247499271786557034127433),(559,923326993851793540),(561,819750801170038951),(562,3726467505962992566307),(563,986377388634980484),(564,1058434982672908420),(566,101553347939368097936900112),(569,53332622811168),(574,574473094970082794893887996036),(575,604184865318429938479321612420),(578,17614096554156082120614530692296097798),(580,864760951738982455),(583,486445941139087401),(584,55531847458889),(585,3837206520499544596516),(586,4353895523839958990921),(591,1513254010118275088),(592,1513262256791060496),(593,8560158544446459527332),(598,14794640053176776130566),(606,14647120165776485146642),(612,6510272597),(614,116560312827963),(629,999917878962077846),(632,70428378556213192811683972),(637,129208120172745),(651,1747441190741540880),(655,74357940935343790536409266),(661,572010485097168925),(663,1044962120431427623),(671,1053966022694354972),(674,35667370430758769427669033),(683,8449478081104518152220),(684,12913288357382577635358),(688,1144037465621479582),(689,1144037465621446814),(705,14499618279578013556770),(709,127008962420909),(711,1053968771944571042),(716,531457195313979417),(723,574474001664461016664517189785),(727,8707903660212067082409),(730,1062977070777794724),(742,1071984270166769830),(744,8781690628810659405990),(748,42207532650866908234008706442108608540),(759,905319193217540233),(778,481942341511651369),(786,1067479020399337635),(790,8560320691627646886052),(795,1648378493627318318),(796,1648386740300103726),(800,1144045712696983726),(805,12885426221),(807,292185285143130405016711774231),(809,69826371108926),(811,205521622862499596563317391364),(824,117111344349337),(826,12886310976),(830,864780199434330176),(835,75566940623002805772632227),(873,959372284216418368),(878,468414498119122961),(879,531476438915391510),(887,207996898847158477818741964804),(888,14352044320389790793794),(889,423386199433338905),(890,1825580282690812405835944039596036),(891,14647012050793696116740),(892,160627567726412864958653021312499385942020),(893,14794766178158820032578),(894,14610172612439680614406),(895,15089733908562725355524),(896,15089787958356128956422),(899,3350793),(901,3219725),(902,14351918195407746891782),(903,14462598659850004201478),(904,11602029752402043787644045980056605914803732529156),(905,8781695141208057897161),(906,15052948535398095282194),(907,9003069581441411858596),(908,53332622581777),(909,3252503),(911,3350807),(912,3219739),(913,14610226646838981910546),(915,3350811),(916,1947304459941199242945950717706246),(917,3318049),(918,3350817),(920,3252517),(921,3285285),(922,193140409339130255956431208457),(923,982954919004746136508650536964),(924,69822948237350),(925,3252519),(927,3350823),(928,3219755),(930,3350827),(934,463904850170945558),(936,3219773),(940,3350845),(941,3187007),(943,119687235224564391571881990),(944,3350847),(945,89070240825351),(947,3219781),(948,3252549),(951,3252551),(952,3285319),(954,269902968788186869195566759980),(955,33551602663466231138893870),(956,14610298737421724516418),(957,3837138964855463813125),(958,3187039),(959,15053020595190753755202),(963,3318097),(965,3187055),(966,14499618272979467206722),(967,3285357),(968,89070240825423),(972,8486533697737938059366),(973,900808995714924616),(975,774708206148550700),(977,756693807639068712),(980,1144003375592931454),(983,1026909785281298532),(984,729668911339962396),(985,1035916984536039526),(987,729666712316706840),(989,963859390498111574),(993,954852191243370580),(999,65288746528717261757423752),(1002,810737003167514676),(1004,35667370430758769628995625),(1007,7932955736791659724953),(1009,864780198695960640),(1011,4686022466316049661978),(1030,1053962173800874068),(1033,4056937535863762914958918949142660),(1047,819744202422255670),(1050,9003002018649834406021),(1063,531458844581601302),(1065,12886179893),(1077,8412471988114417819676),(1079,12886310965),(1090,8707894651364685938852),(1093,8560329707623531749549),(1102,819722210310119483),(1103,50583642480708),(1106,1013405584475791494),(1118,106114751643782),(1126,4501537037571811065906),(1129,609123930057148854766536884358),(1137,62870636635070970534658181),(1138,1148524020670529670),(1139,8449599696438547857609),(1140,7416383839136856023180),(1142,65289927305007552445276183),(1144,968391031162069145),(1146,3286111874179291240596150509764612),(1148,4501537039771236974642),(1150,3837359656632314044433),(1152,3837170490052855488520),(1153,869299743725060230),(1156,609136625549358428175966994597),(1161,4361195967071038955705380956799110),(1163,584378428746742609997659922589),(1165,100067638255670),(1166,8523368657784315240595),(1167,532372554352735999789439778950),(1169,74356059178275094559613072),(1171,866596112242180292797012377630),(1187,1582191373794258791633498526580740),(1188,423386197889835030),(1189,391858252256043033),(1190,4058752127206357917737),(1191,8523224525002375504008),(1192,9408947490659057287334),(1193,7379512870086615040028),(1194,486445941139349572),(1195,2150158270771006118228631549427716),(1196,1582191373794258791636246970105860),(1197,468429893160771625),(1198,13422362689),(1199,8707917141872414662796),(1200,1044961022799421613),(1201,14905257468874591666192),(1202,463904850171019305),(1203,574473094970082794893888233608),(1204,109962706092085),(1205,53332622442525),(1206,13422362677),(1207,4058752127205888016406),(1208,193140408490553001469529890820),(1209,5839167517),(1210,126457260343401),(1211,7342335623273948921894),(1212,9076798002144061595846),(1213,9076798002144061595798),(1214,572010485164728352),(1215,436900846606229533),(1216,9076770979996407218326),(1217,74356833941526190025367704),(1218,2150158270771006118235229424582662),(1219,4686022498754260066359),(1220,8560320682280388829357),(1222,833265447134036008),(1223,1049449226176331828),(1224,89070240825402),(1225,954858789118541908),(1226,56631627382820),(1227,833258850064269364),(1228,8412530542063915925548),(1229,53332018757661),(1230,69218419556783805007446152),(1231,8560262138234951311496),(1232,97318120980524),(1233,7121258459103539544200),(1234,5839167556),(1235,125906430894243),(1236,1098979476296245411),(1237,283744370790965256),(1238,8560158545546373832840),(1239,7121271975400382447766),(1241,104465954168967),(1242,869295345141883030),(1243,53199119402195294268555396),(1245,34088551882790),(1246,1582191373794443236556237485244420),(1247,574469467638996418572978274436),(1248,3691421732),(1249,9076626847213192241302),(1250,8560320698775009566884),(1251,8560158544446727987336),(1252,7248511061),(1253,8523368657784919367830),(1254,8560118012050081652872),(1255,9003074085041173471428),(1257,1031425481348817032),(1258,74357424408491479600349384),(1259,8560118009301034098824),(1260,1572917),(1261,572024229395619902),(1262,9371810715761507786807),(1263,83015275585544),(1264,9408708773487305965718),(1265,968375087236694163),(1266,9003074085041038721187),(1267,8523395679382683590806),(1268,8707908163813708046537),(1269,70124745022643749386526856),(1270,69822948237334),(1271,69825297104947),(1272,499958389490360388),(1273,70126220906306276448059542),(1274,974901),(1275,1040457422299799716),(1276,59380540940324),(1277,8523364151435908800665),(1278,14362001461),(1279,8560248627436069265541),(1280,1099007517265797316),(1281,1108014716520554694),(1282,69825498636350),(1283,8560320698775009304709),(1284,905324691513983121),(1285,73752924596188818204934349),(1286,628911625031406149845175746576),(1287,64874877435911),(1288,1040457422434017446),(1289,74356870835014338048475289),(1290,73753035317191153861034117),(1291,40134926082070),(1292,15704875175),(1294,1058442681066487971),(1295,6161744002556537618502),(1296,9076653869361651851427),(1297,455615133428830169469295992983),(1298,73753182900152593737392292),(1299,11073396786),(1300,17047535735),(1301,40134926139417),(1302,13221199957),(1303,436889298781052953),(1304,8634058123378244501636),(1305,55531511914569),(1306,468429892288544804),(1307,454916894383218717),(1308,53330676228118),(1309,436901396898586646),(1310,7969961829224420925593),(1311,50583374045252),(1312,17047142519),(1313,109413689352324),(1315,1099008066954502308),(1316,1031430429688086697),(1317,6174728277),(1318,74357461157846844609806505),(1319,4353927054535982620742),(1320,1144031415488200732),(1321,76773283538110211515326565),(1322,47832447057945),(1323,436899746758762521),(1324,391847256133091353),(1325,15435874357),(1326,50583239565348),(1327,9003042556540749619285),(1328,55529028624425),(1329,2576059158259343650326785458044932),(1330,8255144021),(1331,6510256210),(1332,579421832369809290518511001762),(1333,55531176370249),(1334,10133700633),(1335,125357748199465),(1336,17046683713),(1337,123158188466272),(1338,139650862661685),(1339,391847256133115929),(1340,531454996156563478),(1341,17046683701),(1342,15301640245),(1344,30238247641096),(1345,70125113957525223174881433),(1346,47832447000584),(1347,69826907979838),(1348,531478088451285062),(1349,70125113957525223174881425),(1350,999917878961684551),(1351,609131789255712046175146475545),(1352,12885426229),(1353,95668115996730),(1354,1099004218328064201),(1355,531472590490353686),(1356,67626139820100),(1357,11274723368),(1358,62870636635070971071570060),(1359,65289927187904618030112904),(1360,14227767349),(1361,1076465322825826422),(1362,74355948497810652570968233),(1363,1098979476296278179),(1364,9076798002144061104275),(1365,454914145604116517),(1366,69826236915797),(1367,117658213859381),(1368,10469416988),(1369,1278005),(1371,463904850171043881),(1372,67077457846357),(1373,11543158828),(1375,98966247530520),(1376,121501739647029),(1377,2555776748051376657561661292544006),(1378,1035927430969999388),(1380,1044961020786090153),(1381,1582186419313723367543556622385158),(1382,29620711947609596695445539),(1384,83018027180057),(1385,7969885235041178214486),(1386,3837386668332527419400),(1387,1053962173263904832),(1388,1053962173263806516),(1389,1044961020786090148),(1390,6174711827),(1391,1105973),(1393,57430765657765662059315344),(1394,382836206641291283),(1395,74356870862036485904154771),(1396,8523710556),(1397,486445941139071012),(1398,8449410519962276364451),(1399,3837107435809445978117),(1400,1582191373794443268086383283216388),(1401,15033172021),(1402,130300315967573),(1403,1058471818326024355),(1404,53329065615377),(1405,2576128492272046993798200480104454),(1406,468429892288585764),(1408,463926291654434857),(1409,30830265051100522454581254),(1410,2576128492272047016320048250077190),(1411,126455314186407),(1412,572010484828979259),(1413,53332018872349),(1414,53199119402182096639008866),(1415,10133643272),(1417,262470492148165809933201719312),(1418,8449387998665067561094),(1419,4990047236500343923828957760905298),(1420,204807),(1422,9076653868811559428119),(1423,8486466100308254302237),(1424,6510305365),(1425,954862087989035154),(1426,860257356004376686),(1427,9076843046387409870887),(1428,572022030372134943),(1429,67078128689202),(1430,69827176611919),(1431,1926992330709070757955680631570436),(1432,572024230804463647),(1433,16617074145268167293809603641629261828),(1434,572010485097603098),(1435,6376087637),(1436,52231164649497),(1437,292768063391211537),(1438,572022027821768729),(1439,14462679751585358856222),(1440,38387896044061079367925786),(1441,696387),(1442,12913153249393488076830),(1443,26939712741384),(1444,463906499706937385),(1445,468429892288323589),(1447,118780872892251644050915394),(1448,3837233542096906035205),(1449,59929558425677),(1450,6510207008),(1451,619044377583409274917980520580),(1452,5704917069),(1453,101553347930352102320373776),(1454,2147688455),(1455,4353900032386247475235),(1456,959365686944604212),(1457,3837251552646923583513),(1458,1044961019779457187),(1459,99516675235864),(1460,468400752277372933),(1461,7933059319031923941522),(1462,436899746758762513),(1463,35736879570961),(1464,34636764012569),(1465,609136625549169268745078964393),(1466,9408938480160462266546),(1467,99516675235898),(1468,1098984424232886436),(1469,486445941138989091),(1470,118479416146543790589607942),(1471,51682885672982),(1472,3837125451857222836232),(1473,54432000286788),(1474,436896996301971481),(1475,486447590608248900),(1476,40877614981350712323733611348555407368),(1477,1031425481885761709),(1478,468400752277348360),(1479,3837377657284981891077),(1480,9003074083389556687011),(1481,19607695129203419520865495694713159684),(1482,3837170491702391414819),(1483,65965048824849939653355528919397318662),(1484,1071984270166646947),(1485,4686022498755132506159),(1487,1071983718397567139),(1488,9003074084491283210404),(1489,126454307012667),(1490,802215371997000541179077722137),(1491,100063477383175),(1492,499956736397221924),(1493,6174711875),(1494,819754649997312054),(1495,6510313551),(1496,6678496062888065990684),(1497,1031423831543480348),(1498,4501537032622934736915),(1499,3837283095438648746009),(1500,1008905833205727260),(1502,99516675235924),(1503,3837251568591855493145),(1504,22541666271237),(1505,74356833937021490886369432),(1506,1346637318593495086),(1507,53332488216599),(1508,572022031244574771),(1509,1044961020786155693),(1510,831925025987217026776547139600),(1511,17046929534),(1513,31435650401695414199042065),(1514,572024230268117079),(1515,16376070209),(1516,572024229194113079),(1517,3837386668332997222408),(1518,14499438109751106387972),(1519,887309743919513732),(1520,9076622342513851834518),(1521,22542136057861),(1523,38387305919409498479984711),(1524,55528894382085),(1525,212947450041573385342862540804),(1526,12080128052),(1527,1474625),(1528,274854729019128883985483579438),(1530,7896021708000048857174),(1531,117660629778485),(1532,117110136389690),(1533,436884902143983641),(1534,11990680904179520684036),(1535,4949492321115697447297210518143141),(1536,896281203341713430),(1537,423386197889835033),(1538,572022031244836955),(1539,999917878962077719),(1540,2576170576490284032236265043787782),(1541,531476438915391558),(1542,7248568412),(1544,53332622417945),(1545,117108860469276),(1546,604184865318240770800217260165),(1547,7969822190145161576581),(1548,7084252339178356490304),(1549,486445941139406916),(1550,58337459990911849834709055),(1551,119687567288492211101597762),(1553,148379895306585960579731324446134734209028),(1554,531472589483565078),(1555,53332622876704),(1556,436900846606229529),(1557,99517815881786),(1559,1040432681274597526),(1560,2555846082063747991168796903096350),(1561,35667149065321336745279526),(1562,53332622319625),(1563,10804731926),(1564,40134322102277),(1565,70125113957525223174865041),(1566,70125113957525223174865049),(1567,125907034775597),(1568,69823915659915026832359586),(1570,4686022498754461417503),(1571,7951019038277249810684646955024390),(1572,1026920231715242012),(1573,7084364964908001017920),(1574,70126146975193350909526149),(1575,12081004603),(1576,9076653869361651925139),(1577,1012665479947595263106229518340),(1578,53331682893849),(1579,1107986675685277831),(1580,69826908110942),(1581,130857454854279),(1582,4353895527688249614374),(1583,436900845800652817),(1584,999917328065290387),(1585,959365687549337652),(1586,1040457421293019305),(1587,1112518865903722660),(1588,486445391383437348),(1589,1144042962843959422),(1590,3837377684774920298501),(1591,9371846778646071795783),(1592,74659729681894429093560452),(1593,140204578537530),(1594,3837359656632313913361),(1595,463901001746030614),(1596,74356059205296692592320662),(1597,119988322805682997972582406),(1598,628947897897692317117173514372),(1599,628947897418140033142729547939),(1600,9371972910221762240575),(1601,54429986775078),(1602,69825767112749),(1603,1026937274548166740),(1604,13540261456164526620678),(1605,436871705521209361),(1606,572024230804963375),(1607,100067638165549),(1608,6510256196),(1609,7822234731705210650708),(1610,9076843046385531412643),(1611,486445941139349577),(1612,105011884245086),(1613,122608365330550),(1614,549494686386659373),(1616,1053962173263577112),(1617,531454995149824019),(1618,609136321915757308587025834118),(1619,9002835366219819065508),(1620,1031430429688012966),(1622,9003056068993060470917),(1623,10200981528),(1625,572013781484757033),(1626,128657491853357),(1627,477900472245684997228256264279),(1629,2576168112700570624422408457125954),(1631,436900847075991583),(1633,5152341173534742342002605238239382),(1634,89070979194964),(1637,436900845800628241),(1638,117655663714311),(1640,4686004472810408943686),(1642,6641557535997004234804),(1643,69826908110910),(1644,64877494984711),(1645,1144030862041161815),(1646,69218973125754597615673497),(1647,15033172033),(1650,139648446742593),(1651,729668911339962433),(1653,572010484829167638),(1655,864790645130338368),(1656,12885426205),(1658,7379400247656378327068),(1660,64683877601354501627150358),(1661,2576168112700459921436119235354674),(1662,963840147165290563),(1667,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479892,get4 s2479892 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479892 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1614345820d14bd 0x22dc51988da916f 0xe241c5888110ce 0x62446e8397119e) (w 0x5ec2a4854f11ae 0x226c3e888cb11a2 0x5ee46a85330166 0x171c4b78415180d)) (q (w 0x5ea0c4c2210bbe 0x226c42585d90912 0x4ae09580b30302 0x5ee25884b50205) (w 0x60609580df17dd 0x1c021cbc3711091 0x18dc3bb87ad0936 0x17663598b2a8937))) (q (q (w 0x1b6a45bc0d90255 0x12dc28c48ed91da 0x4ac45b86d28a33 0x105c619412b8302) (w 0x4ac53941818bc2 0x1b4e1018c668257 0x22de246848b0ca5 0x1b6438e82b30959)) (q (w 0x22dc268865d02f6 0x24ce4d48cee916f 0x64c1e680a70ae5 0x262e2a98cbe8327) (w 0x262c19588b70659 0x293a0c9c3990326 0x28dc46d48b78bae 0x22044cb89330d16)))) (q (q (q (w 0x2734433498b8712 0x233c03485fd0716 0xe244cb88811316 0xfbc1c288269317) (w 0x19940c943ef9136 0x46c2188a670a62 0xb9a0c9c3ef0732 0x4ac05981931316)) (q (w 0xe0406b888c8167 0x2cc46a8385106e 0x64e06c88248167 0x37c059838116c1) (w 0x1bfc38a42e78166 0x262e2f189f087df 0xb9c059836d1101 0x24ce1aa893286db))) (q (q (w 0x2cc173836d0d1a 0x2562059ca730256 0x32c138412b80a2 0xb9e1aa89a904e3) (w 0x4021b6c0d71081 0x2ce05988df14ea 0x40635e854d0db5 0x2cca4cbc6310455)) (q (w 0x794026805303ae 0x11413749b1803a 0x30d409149b9842a 0x164383878893a3) (w 0x2845ac842f093e 0x16626a8573024a 0x170a383c62f0ca1 0x1e242364a1b8562))))) (q (q (q (q (w 0x1212236c70115f6 0x162242cb2115ba 0x2e4a3c4c125003e 0x3841ed4a3797ba) (w 0x257a522c82d019e 0xdc44034a4f8582 0x29fe515849e94e7 0x1b3a55ac6190d9d)) (q (w 0x17a412d4abd8c26 0x2840924ac780a6 0x2b861078b14959f 0x1bb2082c0370209) (w 0x104257fc6d1078a 0x7f44f244118056 0x1ce459386d893cb 0x82c0fc87a29623))) (q (q (w 0x8143cf4b159086 0x2c5658a81ff03ea 0x68a526c6af1499 0x12c424a41a3840e) (w 0xf7c1f185c09637 0x287e20a8a1e964f 0x3352595c0d7107d 0x8c41364b4d8192)) (q (w 0xb7461d809496b3 0x8d41364b618bfa 0x2e762fe82dd16c2 0x1dda5ddc05304b1) (w 0x75437b4bd18566 0x1ac45094be583be 0x2ad629c8ab49427 0x20a258ecb1d0245)))) (q (q (q (w 0x2fce1b88bef01ae 0x252603cbdd0659 0x2eb2607c03f022a 0xaf42314bad860e) (w 0x30863578c9488c7 0x2d324f2c68b13c9 0x27d44274b4d81ae 0x222e2f5888a909f)) (q (w 0x3172013c679004d 0xec5814c2d8d42 0x2c6e3508b1a9607 0x169a53cc9f514f1) (w 0x19e45b945a789fe 0x30ce3578ca496e7 0x334216ac01305a9 0x176c3ec4c3b8d3a))) (q (q (w 0x1f660048ae08bb7 0x3052078c24701e1 0x1abc63f4ae18412 0x65e1f18196982b) (w 0x244a5f9c38517e5 0x91c18c49139366 0x60635081808633 0x26c224dc48d0935)) (q (w 0x2ebc23649b1806a 0x169e2fa85a688db 0x6222edc6a30bb5 0x27bc19641898d46) (w 0xcb20aec15f02ba 0x57e0ab8b310cbe 0x22e2621c9a90f61 0xd6e46388c506b6)))))) (q (q (q (q (q (w 0x296223fccad08fd 0x1cd25e4c69f1792 0x4844aa8c97031a 0x1afc44e418d823e) (w 0x18642cf4735916a 0xec01c85c4913b 0x31fe5f98a7298bb 0x1eda64ac3711051)) (q (w 0x4aa64fc0e701a6 0xc41f2412b8096 0x291c2d58c21194b 0x1c5a655c5850bd6) (w 0x14bc19445878b0e 0x10ca297c0fb1792 0x12dc27147178b3a 0x20d406883e49793))) (q (q (w 0x39c3d8483589b2 0x30966128a58995b 0x23b635f88ed13d9 0xf32588c69f1621) (w 0x3ec6124cb1830a 0x4e43938714984b 0x32f631385aa9973 0x128638687810941)) (q (w 0x32fe30e86170efd 0x145e23985170ae1 0x26f2601c54f1805 0xcac1968227044a) (w 0xc1c1a487de9983 0x1e3459f8cba998f 0xe044494b3f965a 0x273603489cc9993)))) (q (q (q (w 0x333e00880090f6d 0x227a668c1ff0881 0x107c447489f8a5a 0x17f44e64cd3912a) (w 0x1c1c36b49cd86aa 0x2ffe5ff85ac8e0f 0x28aa208c4810821 0x3c445c8cd582f2)) (q (w 0x20a45bb8b650bee 0xdac265811b06e2 0x2ddc4144ce1870a 0x338e1b58b6506e2) (w 0xe1467185f9072d 0x2dea1cbcbef19c2 0x2d0c52580f50d9a 0x308c2cf40f58bca))) (q (q (w 0x168e44f81970b46 0x18cc19480fb167d 0x2cfe36c86350566 0x2fba5a1c3471739) (w 0x5ba5cec37116ee 0x53c611c8a505b2 0x46c42480f1033a 0x33860fc80130996)) (q (w 0x9ac13685fd00d9 0x33a600683470462 0x63433286cd09a1 0x2ce43598b2d065a) (w 0xb220c6c693150e 0x5dc04a8283045e 0x18bc59f818d01de 0x2a1c36c85491672))))) (q (q (q (q (w 0x33a40a38899077a 0xf1408d815300e6 0x5f457f85650da2 0xdc44628ab5116a) (w 0x91c00986b3072e 0xb9450e80190a22 0x2fbc1b581f90882 0x5bc45241478d26)) (q (w 0x14fc0a3814f02a7 0x7e467082e5143a 0x2fbc57f8b9d0026 0x308a0a3c37106d6) (w 0x7e4078819d0296 0x46c4248b9d0026 0xdac5f78aff0996 0x2da0c6c14706e2))) (q (q (w 0x22e425580b780ce 0x18441418c971526 0x4fc0a682a30536 0x11041728a1d0032) (w 0x52c0a9413f83fe 0xb945ce8013027e 0x5f40a3818d03fe 0xe5c57f8371118a)) (q (w 0xe1464a836b17de 0x51e3598b2c827f 0x26120a9c28108c9 0x2d5a0c6c8ef0fd2) (w 0x8be0708c490d16 0xb2607080cf0f51 0x2da1cbc6971815 0xc9c51c40b785ba)))) (q (q (q (w 0x231c46285790b86 0x191c317863d19c6 0x15241c786a90dc6 0x11422388b885bb) (w 0x48c1f68429082a 0x12c407d8a3f1296 0x132c08d850b1182 0xe140be82dd092e)) (q (w 0x64429885731852 0x1b9444c88c30d32 0x28409142dd86e2 0xac41a183b101de) (w 0x1a542bc85c3042a 0x18f467188c7118a 0x59437186470c5e 0x5f42b98c290a92))) (q (q (w 0x230c0c88531070a 0x4fc3e688bb0dca 0x1aac1838321071e 0x29c216ec37105ba) (w 0xb7616e84ab827e 0x2f5c4148cd106b9 0xf14639838506d6 0xb7408d83710cd6)) (q (w 0x9540ec88c48a7f 0x1e141588a950dee 0x59424f83b11172 0x309c2b9804d00a6) (w 0x21245c48be315ba 0xf1c0be8bd7068e 0x230c23781910a62 0x1f3445d88b518e6))))))) (q (q (q (q (q (q (w 0x19fc33d838f027e 0xc8416e86730cd6 0x12ac1b886e50a7e 0x63648a818c827f) (w 0x2dc209fc13f17dd 0x7fc65342dd82b2 0x11be58a831e8763 0x33021d8c3070761)) (q (w 0x112229fc04f0092 0x1a94612464780ce 0xbd417b88988cff 0x229629f81248fd3) (w 0x10f6279843d0845 0x23be4a0868b1129 0x168248ac50f13a9 0x1e2426a494b981a))) (q (q (w 0x27560c887898a62 0x29c609f8b3b1725 0x91c37289d51185 0x2f3446149d586e2) (w 0x2ad42d183f30dca 0x195c3c1865f0602 0x23145a58a3714e2 0x21245eb8b3b0d16)) (q (w 0x5f434c89d506ba 0x22643e688b51176 0x4fc1e2811b06e2 0x17dc67149d597de) (w 0x47c45c80f5118a 0x2cec45d8bef1456 0x4fc1e682cd17c6 0x11409040f586e2)))) (q (q (q (w 0x270c0b880ef05aa 0xc1c1a38b770462 0x3d459c810482e3 0x64459d88bb1472) (w 0xb342988add1852 0x230c1b8813f17f6 0xdc40b888490dca 0x1aac190836b0286)) (q (w 0x1c5a07acbef13aa 0xe1464a4105883a 0x279207ac0f5027f 0x3845d8417184d2) (w 0x3d607a84aa859b 0x31a20f5c1eb0e6d 0x9b20f4c61b03d2 0x103465e43cd83ee))) (q (q (w 0x12ae1878ae6881b 0x18e238bc0d31629 0x26aa246c48d1912 0xd1419d473782b2) (w 0x17742e249ab860e 0x2ca4eac697082e 0x2b2a0d7c1af033e 0x71c19d4a378792)) (q (w 0xde446241c78386 0x19d61b586749473 0x27dc0fe821107cd 0x1a3438b8b7894e3) (w 0xfcc2f18a348e2f 0xb5611882d495cf 0x2c0a596c5e712b5 0x2ce627184e101fe))))) (q (q (q (q (w 0x254259dc2b11585 0x2cfe2f989518d4e 0x139a5b8c0e50ff9 0x2ef441b4b778a9e) (w 0x2af635a8abc9713 0x2e7606789a70fc5 0x4825d8c5e11775 0x8740b28b03009a)) (q (w 0x1bcc1978a590442 0x2eee07d84b109ca 0xe725cec0e11739 0xe7633d86c30d8a) (w 0x1b0e027818f0245 0xd9a362c6b90ccd 0xe8c47643678d7e 0x2acc1bd8824979b))) (q (q (w 0x1f4c1c087c697af 0x10242018a3097f7 0xcac0b081028807 0x12c21a4103865e) (w 0x261438784990282 0xedc663440991fa 0x131c08484ee886b 0x17cc5b98a4c8213)) (q (w 0x16e104805a91fb 0x27d417b86bf0ccd 0xac240841285ef 0x4cc09484ee8057) (w 0x23c44e186708253 0x4ce1a786b1021e 0x1022209c5851449 0x320c19782b501fa)))) (q (q (q (w 0x154433185810afe 0x6044ea8a890b8e 0x17a434b8221082e 0x276407288808303) (w 0x2ad41f985a28813 0x297c2c48c4a8903 0x1546345820d019e 0x1342b980a704b5)) (q (w 0x5fc6134671831e 0x2896298846d15f6 0x2ea436c82a90925 0x168c2ce8671144a) (w 0x2d2c55a8abd0902 0x2b742a888db0bca 0x1a4c35980b31012 0x1f4446888cb11be))) (q (q (w 0x14c42b289d91102 0x30c2059c40911aa 0x124e2b68b211496 0x1c343c3817f16b5) (w 0x124a2a8c7470e96 0x2c4a249c57302fe 0x167433884931642 0x14c42f28add0b46)) (q (w 0x33c4f28c4a8927 0x124c46d8a258bee 0x1f4446888cb1012 0x2204308840911aa) (w 0x233c05986d113b2 0x167418285a29463 0x28c22cbc6b90b2e 0x28c64ec888101ae)))))) (q (q (q (q (q (w 0x319c4f28317045d 0x8342fb839d019e 0x1f4c46d868b173a 0x2d2c46a422f8286) (w 0x28c218bc5e50812 0x8bc30983170c32 0x2cc30889d91102 0x6dc1e140b3919e)) (q (w 0x48453387e3178e 0x14c1fa80e10642 0x14c4123880906ba 0x23545ce80cf01ae) (w 0x8be4ec88810812 0x2d2c3648add0901 0x2cc2f4822f11b6 0x14c43e888d11196))) (q (q (w 0x2b1a059c40911aa 0x2024117c293052a 0x220406b80b310ce 0x2894467431793b2) (w 0x219c30d88db062e 0x276444086110166 0x102417588d48167 0x12742b640b38166)) (q (w 0x1884313800e862f 0x18245e2827e873b 0x1ce410c83690db2 0xe8c34f82fd0d66) (w 0xc7c1848ac48787 0x1b2606d87b28813 0x2896595838511b9 0x24bc1c280e5107d)))) (q (q (q (w 0x2374512881d01ea 0x28961bd88c691bb 0x28c646380d71745 0x21e41bbc377118d) (w 0x1a341a28aa71513 0x1ecc46e80e5107e 0x1eca595c0e701a6 0x2ea43bb47b381ce)) (q (w 0x1b6c36c8b37173b 0x28d435f83f90c2a 0xedc2f289451452 0x217443c8941071e) (w 0x2a9c4d381d3038e 0x3a40a184091352 0xd1447d8015001a 0x2cac49786b111ba))) (q (q (w 0xdec5624b379462 0x21e259bc8c7166e 0xc7459b4ba386f2 0x302e55e8956978b) (w 0xdec41f81a701e1 0x1fdc4818a311656 0x2452611c8dd118e 0x8c413580670dd6)) (q (w 0x28c43588345158a 0x2f14481866f1656 0xed4611885d07ae 0xefc59b87f711ba) (w 0x1ae4514838f144a 0x23741db8945118e 0x24565128ac4877f 0x12ac595814301d1))))) (q (q (q (q (w 0x28c448a800d068a 0x361df88dd0d62 0x20fc0d389131745 0x8ec60788c7001a) (w 0xefc19e89ab122a 0xc1c35888dd068a 0x21e41bc88c6801b 0x244e37588dc877f)) (q (w 0x20fc07284c9125d 0x36006893706f6 0x231c00689131279 0x244e1fd86f6801b) (w 0x295a48ac6eb1279 0x269c3644a298a66 0xba464e88788d93 0x295e35c88c69463))) (q (q (w 0xf6449789151462 0x2cae1748a889463 0x20fc20480cf0f31 0x102618888ef1282) (w 0x1e661ec8a311656 0x20fa3d9c0d30f65 0x2a9c072887906ee 0x1e641bbc68d0f66)) (q (w 0x1b9c64289448f33 0x20fc0d8893d0a66 0x1e641bb892f034a 0x251430d8aac8363) (w 0x1ece1bb892f0dce 0x7045bd828d1729 0x2bc44a3857d05fe 0x28d41fd8183023e)))) (q (q (q (w 0xa9441f81e10bca 0x1ecc49e81a10356 0x23ec3fb81b1103a 0x5e400688af1242) (w 0x21741bb892f0f32 0x14cc555899a8363 0x2bc415281a1127a 0x248447d87f703b2)) (q (w 0x344578b4b02f2 0x1544169428d8bca 0x14cc58586570552 0x28d412a83f9122a) (w 0x47c5158947051a 0x248447d87f50306 0x6c43cc8179078a 0x3445785e51696))) (q (q (w 0x6c61bb892f10ba 0x165c249867114c5 0x1ae42408ab9156a 0x14c455e88c715ba) (w 0x6c441f81ab127a 0x1fd434c85e51696 0x34457892111f6 0x21741bb892f0f32)) (q (w 0x694512883e8363 0x6c63cc81b1103a 0x4c44db81b31345 0x6b40d281ff01b6) (w 0x67c41f82db1512 0x1e6400687f7034a 0x1bac0da41318362 0xa36049808d035b)))))))) (q (q (q (q (q (q (q (w 0xb6e0d881ff077d 0x6ac49e861b05d5 0xddc4978799051a 0x5bc56241ab8262) (w 0x21e40d68143029e 0x23404982db0356 0x1620d5c1310f32 0x24f429984d507f6)) (q (w 0x6ac14c81a1107e 0x24bc3cc81790fee 0x20740d8824706ee 0x4c60d882ef0262) (w 0x1bc42ac83a91735 0xffc3b2877d0e1a 0x28407b801f08e2 0x29942b78a29085e))) (q (q (w 0x49408f899b1642 0x136c0d0c5330d32 0x1fd4375893d163e 0x34457892111f6) (w 0xddc497879902f2 0x1b220d5c1310812 0x25040d5881d0196 0x12742b941318262)) (q (w 0x6b656e89568357 0x23ec3fa82191815 0xe3c332832b1242 0x2af45e841b18d32) (w 0x10f4139428d8db2 0x23941eb80670dc2 0xa344a283bb0d52 0x3bc10a81b110ba)))) (q (q (q (w 0xfec196832b121a 0x199425983f907e6 0x134426a8937095e 0xe3c47d87f71496) (w 0x4c434c8add14ae 0x2452098c00d115e 0x24ba098c1310a62 0x1022098c13106ee)) (q (w 0x2522098c131144a 0x3dc08f82dd02b6 0x6c63088ae882b7 0x7844a5428d8a4a) (w 0x63c38041e18c36 0x126c3bb85350ae6 0x18dc3d6854d0aa6 0xdde35f898685b7))) (q (q (w 0xeee35b85290d9d 0x2ae43338cb906d1 0xb6c30086050c12 0xddc36c80f30a9a) (w 0xdec1d189ed1612 0x231c17e8599073e 0x24f437389450d66 0x207442e86990dd6)) (q (w 0x1fd4098835306a2 0x34457892111f6 0x4c62fb89e8801b 0xcb2006c00d11b9) (w 0x8c41e643bf871e 0x102602e8c4c879b 0x1de2217c4ff153d 0xd5c13a448183d6))))) (q (q (q (q (w 0x141466e449380d2 0x67c09789b48aa3 0x3bc1c78c78825f 0x15662a784e3140a) (w 0x43c21789b5033d 0x296c44a457d80d2 0x64144400d801a 0x165e1c487b08513)) (q (w 0x24404780891525 0x264c0728ce68caf 0x333c1a287e301ea 0x445d68be118ae) (w 0x1040098009007e 0x1f2c048808f0112 0x1b261ba87c68d6f 0x1ec235bc6570d6e))) (q (q (w 0x2400886e186f6 0x1b223bec6570026 0x1e663e58657068a 0x1fac4ed86eb0fdd) (w 0x1e6419c838f0d62 0x1fec35f803f0082 0x1f2c35b86570d56 0x1eb607287b08f33)) (q (w 0x333c07a836f1326 0x22456f87c70692 0x4c00880090fc6 0x23c3cc83c11366) (w 0x24432b86b70d56 0x33142cb436f8f96 0x132c00980090022 0x165e1bb8a928783)))) (q (q (q (w 0x6945fd46578ff6 0x37c1e087c68d57 0x292c27587ea8783 0x1ec44bf85330a92) (w 0x10c01f87e3169a 0x241e087c30036 0x1ade18880130022 0xfc5258ad30add)) (q (w 0x1ec429987998086 0xd4c09a8179034a 0x6c01e803f0d6e 0x4400483c10f86) (w 0x1aac07645338026 0x4400483c10a66 0x2cc46468aca8d57 0x15b43fd80a515fe))) (q (q (w 0x13ac09485490d52 0x134453287eb095e 0x1f8401987991496 0x46c00d86990086) (w 0x4d41b780130f86 0xfc35580ed0286 0xf042998011007a 0xf043e185310012)) (q (w 0x4c00480110036 0x1bcc07d8a3a81db 0x740dc88f48253 0xac45de87c71382) (w 0x252433284b9065e 0x1ec404e856909c6 0x56c0948121023e 0x2400880fb170a)))))) (q (q (q (q (q (w 0x4a61b786990026 0x2441b786990b2d 0x195a1e0c08f0112 0x23c04489810d52) (w 0x13ac2a4836f0122 0x1f0a299c043007e 0x4400d85330a62 0x1faa2cbc0130012)) (q (w 0x4400d85970252 0x4c0768ccf0012 0x2642094c36f0d32 0x17ac3f945978dc2) (w 0x2c0c62d84291316 0x18bc2df87f70936 0x63c32e84b717aa 0xeac4be856d09c6))) (q (q (w 0x1f5c019854f16ee 0x3ec17a832f0562 0x10a61b7869914ee 0x1f0a32bc18f0ae5) (w 0x260427786ab857e 0x4c004803f0022 0x14cc3f546b78086 0x4400d87fb0852)) (q (w 0x4c0768ccf0012 0x10a6094836f0d32 0x302299c6a90d6d 0x2b0c47a83650972) (w 0x6e404e801d0322 0xcbc090811f0562 0x1fac07d815b14ee 0x270421486d10a66)))) (q (q (q (w 0xcc3e380eb05ea 0x24008801b0fc2 0x1a6400980ed199e 0x1ec2060c12906de) (w 0x2e1452580eb977a 0xdbc00980090022 0x2604355811686cb 0x4c004803f0022)) (q (w 0x10a61b783210086 0x10a435483c10ff5 0xd943f584eb0a92 0x6c021803f0182) (w 0x3b466780090022 0xcba060c1290026 0x17d43df40ed8b7e 0x1fdc5818c5b1916))) (q (q (w 0xcbc5ea85bf0c5e 0xea41d586650cba 0x153c6018b7709c6 0x4a6213836f01f6) (w 0xd964fc80210b3d 0x2cea1e0c18f13a1 0xbd453b832f06ea 0x63c0c88bbd0f8e)) (q (w 0x2e140ad811f0f62 0x143428584cb0252 0x1f8401984db01f6 0x30400480110036) (w 0xdbc34c8013199e 0x6e40f581ee8253 0x297409089b1003a 0x2ba459a8cbf071a))))) (q (q (q (q (w 0x6443eb8ac3026e 0x1c9437e8701030e 0x1c3439784ad0eaa 0x1f840c780330562) (w 0x4de2988add02fe 0x268c3df8bc112b1 0xdd41bc87c70f3e 0x442988add026e)) (q (w 0xf43eb80130012 0x6443e9836f0082 0x1f0c0c787e102fe 0x4a43f580c109ee) (w 0x24008801b199e 0x61c07541378026 0x2400880130036 0xdd456140eb8996))) (q (q (w 0x56e3f080330da2 0x56c3fd89ed1525 0x4dc28780eb0f8e 0x224196832f0562) (w 0x1a640608091011e 0x6440bf818f06de 0x44009801b199e 0xe8c54940eb8012)) (q (w 0x23c044815b0ff6 0x1ea209bc36f0122 0x4dc1d4815b8dce 0x4c3e980090022) (w 0x78c4a3413786de 0x7be1b787d70fc2 0x2fa466085f30fed 0x1f5c3f085f90fe6)))) (q (q (q (w 0xbbc137442986de 0x26ec0f787bf0852 0x63c020803d026e 0x6c0c887d302fe) (w 0x27040e980090022 0x1a640098ccf01d6 0x28443fb413786de 0x17f413941ef8fe6)) (q (w 0x10401e835105de 0x2d2c50887f28853 0x95c11089470fee 0xdbc02087d70fc2) (w 0x17942ef81ee8a17 0x15fc5a741ef8082 0x1dcc20c85c50cc2 0x96415487010e1e))) (q (q (w 0x1f8401989650442 0x962019c36f0fae 0x25645c989bd0552 0x28443f98b4b03b2) (w 0x7bc28580330fee 0x1f0c59084290f7e 0x1f5c3f0842709ee 0x1fac34c80c10082)) (q (w 0x1f4c0bf818f0252 0x24008801b0322 0x3ac08e836f01e6 0x4dc3e38013199e) (w 0xcc072850e8067 0x61c3d881370f8e 0x30400480110036 0x32019c013199e))))))) (q (q (q (q (q (q (w 0x9cc1c785f30a7e 0x1efc1a882ef07b2 0x1f5c3f08a2b024a 0x1f740198041007a) (w 0x4a43f580c109ee 0x4c1b78699199e 0x10407281b48083 0x2b52020c08f0112)) (q (w 0x30443d640eb80a6 0x1ab409bc4f30a92 0x4400d8043007e 0x6d625f80130012) (w 0x1aa43fd83991149 0x4dc1b787d70fc2 0x10c01f81b5001a 0x4c00480110036))) (q (q (w 0xdbc34c8ccf097e 0x30427b87dd0066 0x243f181290fd6 0x10602080130022) (w 0x1f1a0dac3751525 0x176a020c04115be 0x1efc3f989650daa 0x7be1b785fd0bee)) (q (w 0x340f78a2d0891 0xfc26884af13ce 0x15242988043007a 0xafc279403d892e) (w 0x152401e87a90d52 0xfc2988c270ae6 0xcc09487eb0086 0x1043e180c10a1e)))) (q (q (q (w 0x4c00480110036 0xcc3328a668067 0x4c00480110036 0x1b6431a88f4807b) (w 0x4941918049009e 0x4c0048011023e 0xdbc18082ff0cbe 0x1040c387ac8083)) (q (w 0x13cc3ee86ad001a 0xf44c984bf09ee 0x10c01f85490aa6 0x30400480110036) (w 0x1fac34c8013199e 0xcc17a87c70252 0x23c044809106de 0x134c27b8992807b))) (q (q (w 0x484024801f0fba 0x23d4048808f0112 0x1b6c1d583230782 0x4400d803d191a) (w 0x4c66780c10012 0x197c09487eb0d32 0xcc18082ff0cca 0x12fc09b403d86de)) (q (w 0x1fac3d486a9007e 0x299c4c980430252 0x6c6678665007a 0x1f1c00980090022) (w 0x2441b7803305ea 0x95a019c08f0112 0x2d3201ec255013e 0x2243d881b50026))))) (q (q (q (q (w 0x240198091011e 0x2642019c0130022 0x24008803306f6 0x1ec2019c6eb0026) (w 0x1f8c07a838516ce 0x4c00880090066 0xcc5de877c8067 0x444c886c90026)) (q (w 0x9ea004c0130012 0x17ac00640118a5a 0xce4a7800c8027 0x190201fc5b70845) (w 0x16dc21240418b6e 0x2262c2800c8087 0x32047c5b70b1d 0x172400640918c7a))) (q (q (w 0x3062e7800c813f 0x32094c5cb0019 0x174c00641378b9a 0x7be2db8244836b) (w 0x320d9c5b70365 0x17b400642458be2 0xafe357800c84f7 0x321b7c5b70bfd)) (q (w 0x17cc00644238bea 0x10a6356800c884b 0x32285c6a70019 0x163400642398472) (w 0x14fe31d800c8a67 0x322c2c63f0019 0x8f4006441f883e 0x8ce119800c847b)))) (q (q (q (w 0x3211bc2370019 0x272c006423f847e 0x163e508800c8b1b 0x322e4c9f30019) (w 0x16bc00645cb93ee 0x17362db89748b5f 0x322e7cb990019 0x2e8400645d3973e)) (q (w 0x17b648e800c8bd7 0x322f8cb170019 0x110c00645f3948e 0x13ee27d800c8887) (w 0x322facc410019 0x162c00645ff8e26 0x17462e8800c8b17 0x3231dc9fb0019))) (q (q (w 0x2bc006463d93ce 0x18fe445800c815f 0x32320c5b7160d 0x308400645a78b4e) (w 0x1a9e4e7800c8cbf 0x32355cb730019 0x30cc0064027804e 0x1abe60a800c8d5b)) (q (w 0x3235bcc2f0019 0x319400646c99212 0x1c4e526800c8dc3 0x32397ccab0019) (w 0x280c006452f8a5e 0x1e66588800c8efb 0x3221ec5b70879 0x2cfc00645b792a2)))))) (q (q (q (q (q (w 0x1ece538800c8f5b 0x323dfc8fd0019 0x12a4323400d8826 0x13f466144138bfa) (w 0x191e3588a3d021e 0x1f5407a8bbd19cd 0x13dc27447c78702 0x154c598856e8f97)) (q (w 0x1f5e005889a8fa7 0x6b65a580110359 0x305a3eec41916bd 0x90e121810f069a) (w 0x252120c2b90481 0x2445e40958012 0xb6600482d88573 0x23923f0c00911a5))) (q (q (w 0x2448147eb8012 0x31600480c48fdf 0xfa222fc00908bd 0x2423443e98012) (w 0x1fce00489be88d3 0xfaa233c00908cd 0x241f243eb8012 0xb5e00482d687cb)) (q (w 0x2f7a3fac00916ad 0x2414c47f78012 0x1fee004891e8533 0x31f21a0c0090681) (w 0x241eb481d8012 0x67e004819e87af 0x1cba356c0090d59 0x245b0472f8012)))) (q (q (q (w 0x21760048b42907f 0x23b205bc009016d 0x2441a48798012 0x222e0048ca4906b) (w 0x100a44ac0091799 0x240d744038012 0x4be004812e835f 0x9f22bec0090af9)) (q (w 0x143426c40098012 0xf0458184af084e 0xea41d584e709c6 0x153c2b28c0301f6) (w 0x95c147825884fb 0x173c551833a851f 0x3ec4f644af847a 0x173e085833889b3))) (q (q (w 0xd5c452c3d107ae 0x1efc03187ee915f 0xcfc0228b0e917b 0x8e415f86ab0066) (w 0x231e0cf81348d57 0x1632469c0630269 0x107c08448dd89ee 0xc661a9831891cb)) (q (w 0x6a3d9c0d30f65 0x16da00dc3090616 0x2a0a476c0130112 0x16241f548ef86ae) (w 0x28243f787be91eb 0x1efe11c834b05de 0x1b1247dc3791185 0x18bc0da48fd85fa))))) (q (q (q (q (w 0x14cc11987ac836b 0x8cc21284a28f5b 0x17dc4e2490383ea 0x96402686fc9213) (w 0x23ec43a490d972e 0x23ee1ba889090eb 0x224248ac5fd1879 0x5ba48ec0d715e6)) (q (w 0x24fa0b7c299029e 0x8c43f588ab0e72 0xa6c0e88073042a 0x2a9c33680e10036) (w 0x50c5dc816f07b2 0x2364170835103fe 0x255200dc87519be 0x1bd41fd84d50d9a))) (q (q (w 0x22ac17e80f306d2 0x440ab80ef1386 0x1142ea81250242 0x9dc0e589a304da) (w 0x5bc1ec838f0036 0x2a9c4d386691276 0x3945dc892b036e 0xdd444881ff06a2)) (q (w 0x50c17088f30fda 0x206443a8cdf11b2 0x6e46186b9123a 0x55e214841f022d) (w 0x20ec0b7c37b1185 0x22f4019401b8036 0x8d451189b48067 0x1b9c46c41cb833e)))) (q (q (q (w 0x24ac40c87eb81ea 0x6c07888588fdb 0x2c341418bb8917b 0x20ec14c814f10ea) (w 0x21d414585571276 0xba42ab893b0af2 0x22f42ef88750516 0x32cc45588d902de)) (q (w 0x24ac40c80f51186 0x6c42c87ed127e 0x26ba3f6c8c311f6 0x298c455823f068a) (w 0x47c448804d01de 0x24644798375024a 0x24fc5f1801b10b2 0x22f40bc82990fd6))) (q (q (w 0x236441d801b10b2 0x5bc495881901ea 0x20ea00dc8c30fda 0x6e00d816f123a) (w 0x22120b7c4150181 0xe8c3cc44d789ae 0x224407282c28f33 0x6e461801b06ea)) (q (w 0x3112161c4810ee9 0x14d42b9448185ba 0x14d460f47eb8932 0x2eba3afcb550ebe) (w 0x23ba3f6c9110a62 0xdd445d481985de 0x21662f48bb69077 0x3243ac1471249))))))))) (q (q (q (q (q (q (q (q (w 0x302442c6890406 0x6a448c429083e 0x1ba400d45018a02 0x140e281801a8dd3) (w 0x6a375c6eb0035 0x1b9400d41a98352 0x150e2a1801a8dcb 0x6a2aec55d0035)) (q (w 0x129c00d44a5894a 0x141e283801a894f 0x6a27ec4fd0035 0x14f400d44f589ea) (w 0x156e2ad801a8a7b 0x6a0cec19d0035 0x15942b1401b8aea 0x15862b285608ac7))) (q (q (w 0x143a286c5650a19 0x1594284450f8aca 0x15962b286ec8a13 0x6ba2bac5f91591) (w 0xd342be408d811a 0xdde34f8376835f 0x23921b3c69f06cd 0x17f440c457d89fe)) (q (w 0x22e04580b68ddb 0x125205bc69d16ed 0xd5c01946a18d42 0x72e1ab81ca8067) (w 0x10320aec69f02b9 0x1784075440d88c2 0x57e0ac815e81d7 0x220acc159146d)))) (q (q (q (w 0x1a9459c4009878a 0x117634d845c8d4b 0x1aaa40cc69f10f1 0x61c0d046ab884a) (w 0x21e623181368343 0x1f2a455c55d0319 0x37c03548bb883e 0x112c22282070422)) (q (w 0x14043d984070b96 0x1a4c0a3406b84f6 0x1a5c4558924828f 0x214041807f0d26) (w 0x1ece22b8455089e 0x107c27d84030889 0x100e25285010ab6 0x24922adc83b1111))) (q (q (w 0x20ca0a3c1470dca 0x121c2b6853701ca 0x51e2ad81470916 0x1b9443a44878fda) (w 0x36c3c8448b890e 0xd240878aa90d6e 0x234407a881109fa 0x24940c688a30dd2)) (q (w 0x1a5434b86990f66 0x121c24586910d26 0x20c03f883b1112 0x115c22a844f010a) (w 0x31fa03fc1471222 0x81c4cc408381ea 0x200407a8866810b 0x63607a8a72828f))))) (q (q (q (q (w 0x265c3c6444f81ae 0x2d143ca87930e76 0x29641b383770566 0x2ba429c85990e72) (w 0x1fc34982fd0746 0x175c5b288da88ab 0x17e45b244578baa 0xc140108006890f)) (q (w 0x15e434a89f912aa 0xc443d6800788ae 0x91c0db88cb0fa2 0x121c46d88b30d72) (w 0x1f44188800688af 0x1152003c1b71196 0x1c357889b1572 0x121c46d845711be))) (q (q (w 0x28742208ad70a22 0x7e40db88cb1342 0x1e45986b9048e 0x269c3128171122d) (w 0x27941348af682e3 0x5c64d3862502e2 0x33c07080070fc5 0x35c2278809028e)) (q (w 0x2e4423084f0800f 0x5c60fc817113ca 0x12c426985950d89 0x236c134c2fd0d2e) (w 0xc6c1a3889b02e2 0x3843f188b30996 0x35c2278147019e 0x226a0b8c0070c22)))) (q (q (q (w 0x19a446d8bc304d2 0x235c0b889a9134e 0x33c07087e31166 0x5c6003844f01ae) (w 0xa0c291855f0129 0xa740a6807302a2 0x268450e89170546 0x7e44d4866b0cde)) (q (w 0x184406780e10fc6 0x5dc07789ec829b 0x2dd42af88df077a 0x1cc14181cf012a) (w 0x714151829d029e 0x7e44d08a1d122e 0x226c18d88b30612 0x33c07087e3068e))) (q (q (w 0x1c3088171029a 0x1e22780d7028e 0x3c20a6c51d0a3d 0x546265884b01ae) (w 0xa6a0b8c0b31095 0x6a404a828305b2 0x5440a78171033a 0x33c07087e303f2)) (q (w 0x35c0a3844f000e 0x2af455a81ac800f 0x1fc2f2853114ca 0x198c19285c482a3) (w 0x67600c8a6882e3 0x31e20d4c2151355 0x278c21041ad8fde 0x191a0e2c6e10472)))))) (q (q (q (q (q (w 0xf3a0e7c7df076a 0x1ce44f684530432 0xb6603f897084d3 0x298a18dc07f1379) (w 0x1fc57843bd80fe 0x110603f86fc879f 0x1c3222ac07f0ef1 0x1fc043445780fe)) (q (w 0x122e03f870e810f 0x1c02256c07f0959 0x1fc3bf44f180fe 0x156e03f878c8a3f) (w 0x1bc22afc07f0df5 0x1fc22d459580fe 0x166603f877488b7 0x2df2312c07f1309))) (q (q (w 0x1fc599469180fe 0x1abe03f8b928d2f 0x2b0a362c07f0e51 0x1fc4ac46e980fe) (w 0x1bee03f8c468de3 0x2b2a1f8c07f07e1 0x1fc1dc46fd80fe 0x65e03f81968773)) (q (w 0x26c2380c07f1811 0x1fc242470d80fe 0x4ae03f812a890b 0x255a250c07f0941) (w 0x1fc2d1470f80fe 0x1ca603f8b128b47 0x6020acc07f02b1 0x1fc0d0418180fe)))) (q (q (q (w 0xb6e03f82da8343 0xb0a3bac07f1219 0x274362407f80fe 0x1d9e3b383fc8587) (w 0x1de61fe876908a9 0x1dfe21484bf1175 0x1e5a3c6c3791091 0x91420147718ee2)) (q (w 0x12fc214841f0f96 0x130429e88e68807 0x1e4611f89aa8a7b 0x1eb603287ef0fbd) (w 0x18fc54a8a010339 0x101c29e85cb00d6 0x23020cec0890d12 0x162c43847b386e2))) (q (q (w 0x321c1c08383111a 0x1f2e46a82470bbe 0x18da3efc6010b31 0x66446a47a78f4e) (w 0x20461c388708fdb 0x32c06d89a70f85 0xb3c18d483386a6 0x2ec448081df0596)) (q (w 0x20ee110805301d6 0x8842ef80fb12dd 0x2226527829e90eb 0x8e421282e504d9) (w 0x22fa451c1ff068e 0x153c22e48ab86f2 0x22f657c86249177 0x230e1a289a71779))))) (q (q (q (q (w 0xb9a468c68b05cd 0x14ec26a42e78d1a 0xb9c49880d71082 0x24c4468894307e6) (w 0xe2c43d42e785ce 0xb9c487836d139a 0x43c046816a85cf 0x27c4246408d885e)) (q (w 0x170436e81630566 0xfcc58d8a97185a 0xb221b6c4170af2 0x1baa36ec3511352) (w 0x236626a88d18a62 0xb9c40f80f511be 0x23be36e8bce91cb 0x128c16481b30465))) (q (q (w 0x26840ff829d0bfa 0x237c308861b10f6 0x237c46889c891e7 0x23cc173881f01ea) (w 0x243c07a80bd1082 0xb9c40f88e507e6 0x23461bc887a817b 0x23ba0d0cb850341)) (q (w 0x237c05e89430d16 0x2f6173881f01ea 0x24c4472c0e519c9 0x23ce46f80bd11df) (w 0x34c4d480e70f51 0x2f449883510d1a 0x2a943fd40bd91e6 0x2342479c6b10fde)))) (q (q (q (w 0x1baa468c8c903fe 0x2ac52988fb9572 0x8c447983d104d6 0x234416489831442) (w 0x1a2c4a188c90d72 0x39436e89310cd2 0xd1c17388df179e 0x23ba055c0bd060e)) (q (w 0x2ac173881f01ea 0x2f6034890e8157 0x2bba173c0890251 0xfe438746dd83ce) (w 0x1b3c32d859f0726 0x2b32468cabd16f6 0x1bdc0cb81d905fe 0xfec5c1839291df))) (q (q (w 0xa04156832a921b 0x1d0c47781bf0432 0x186422d84550e1e 0x5020dfcabd11a2) (w 0x301c19580f30432 0x269c164428197ba 0xc6c3b787dc8593 0x1d0e07d80f70882)) (q (w 0x32b23eec1e31381 0xb0c09048d181a6 0xb445ed42c3823e 0x1a3455388d091df) (w 0x24462a7871891a3 0x4dc11b819f07b1 0x18bc1ab82ef084a 0x153c4888bd2922f))))))) (q (q (q (q (q (q (w 0x95c5f282d29233 0x15c43a3842d04b2 0x246437e84570882 0xc9c48b88210bd2) (w 0x125427084e301fa 0x136c210811b078a 0x32343dc882d084e 0xe3c5ea86930a9e)) (q (w 0xb4a24ac9db0756 0xe3248bc259051e 0x1bdc0e081d518f6 0x198430489170096) (w 0x1c045ea84950c6e 0x11cc3aa87470f56 0x12b422b80870882 0xc9c3fe89190dfa))) (q (q (w 0x153c07d80fd0646 0x20b40c085e908a6 0x20ac1d483ab0f72 0x79c41e404b8732) (w 0x706169801304b6 0x70400986151079 0x1bc43a387ab0c6e 0x4ac3dc8457010e)) (q (w 0x256c1c641c1905a 0x1d4c3b5840103ca 0x11dc01086f70dfe 0x244418b843704b6) (w 0x18bc09b81c1093a 0x2f5410a82190256 0x197433084b9065e 0x12c2718b7f0cca)))) (q (q (q (w 0x1a641cc83ab0752 0x6042f484530a9e 0x109c21087b9105a 0x2fc421b404b89b6) (w 0x4ac24d856d0383 0x3fc07e832b0566 0x194c4f786bd0d76 0x60402589db1292)) (q (w 0x1a643dc882d0bd2 0x1dbc3d3404b8a9e 0x197435d84e10836 0x96e2a789db0ca6) (w 0x15c2052c0a50ad9 0x70204cc0990136 0x4dc2ea825b186a 0x15b410a862f082a))) (q (q (w 0x197427085bf0936 0x3fc4f7832b0566 0x33f432986bb1292 0x276c35e843109b6) (w 0x8aa04dc54f0d32 0x10dc09580550006 0x1c04381873d08ee 0x26c22b80870d4a)) (q (w 0x4dc24d85d50ada 0x85415984150b7e 0x1aec317832b09c2 0x3fc07e865d0d7a) (w 0x25244ed865313de 0x136c34c843119fa 0x224a02acc030a9e 0x200c42288870aa2))))) (q (q (q (q (w 0x16f45ea409b911a 0x193c17840ff8cb6 0x198407f84e08257 0x4ac19741c18a9e) (w 0x199419184e28257 0x77c480814084b7 0x16b2128c25105a6 0x300409b42f18112)) (q (w 0x15ba18bc215064e 0x141447340a5814a 0x36413e88028647 0x18445748537104a) (w 0x1a64044827b13d2 0x9f6203868909b6 0x177c0e0825b0255 0x1542a786990442))) (q (q (w 0x139c0768bd48803 0x100404d80fb04b6 0x153c26d86990086 0x27a204dc6b300aa) (w 0x22413d827d051a 0x164421384cb0136 0xe5c0528b028137 0x14c412d8c3b19f6)) (q (w 0xeac2a786990962 0x3b635980550752 0x2ba4052861908d9 0x364401427d957a) (w 0xc5c19780fb051b 0x18bc12d8631048a 0xc9c2df84e6886f 0x96c0e085d70256)))) (q (q (q (w 0x114e34c854f00aa 0x220c1d484370eed 0x14a429a882508a6 0x1a645ea827d0a6e) (w 0x1541d483ab0a9e 0x223404d88930d66 0x220c3e2842701da 0x126428c86248137)) (q (w 0x2ba42b681450c02 0x153c29b896b1996 0x2f2431241458d66 0x180437e849901f6) (w 0x2ba42b780a50ada 0xeac1cc854f0d32 0x224a21bc0550752 0x10940098845165a))) (q (q (w 0x18c41978317071a 0x18943a880fb0c0a 0xe8c1cc86910dfa 0x1f1444183a90756) (w 0xa3218bc62f04b6 0x20942a78317031e 0x14c444685350a52 0xeac1d48145086e)) (q (w 0x1a643598bd500aa 0x220c3e2809b110e 0x36452a8802851b 0x14c44468825051a) (w 0xeac1d48145086e 0x221c3598bd500aa 0x26e44187c50136 0xa362a7869918b1)))))) (q (q (q (q (q (w 0xc5e41080e510a9 0x2082229c2ef07b1 0x14c445f404b8096 0x10de02a83a3086e) (w 0x336426d8cfd051a 0x20a4072854f0d32 0x3162146c0550746 0x336426d8cfd028a)) (q (w 0xeac34c828d0a9e 0x4aa0a2c0550752 0x2c0c0e085b90b7e 0x153c12d83a90756) (w 0x127c23a8ae88257 0x115c3c0856d028a 0x26c66c83a9014a 0x1541d5854f0d32))) (q (q (w 0x4ac273428d8a6e 0x11de2a780fb0782 0x6e411581df0281 0x1824300838d052e) (w 0x1dcc3a8855b0e7e 0x12e42df841b0eda 0xa5e66c84e3065e 0x106c24ac76f08a9)) (q (w 0x137433380ff0c0a 0x244429a8529052e 0xe6409580a50132 0x26c0a283a90746) (w 0x136c67e86b3051a 0x153c62c805504b6 0x2dc440a40998d32 0x2ce059882a81ff)))) (q (q (q (w 0x4ae06b80df106d 0x3fc07d8099016d 0x26e146809b0256 0x153c04d8099072d) (w 0x1a4402481408133 0x12e41e084770242 0x29e204dc54f09c6 0x201c07d809b0372)) (q (w 0x176402a83a31382 0x316419082f5174e 0x26e04c86990a9e 0xbd45d385d9086d) (w 0x1a642a78c590642 0x22fa095c0990712 0x1541d1812b01da 0x4ae1ab845281db))) (q (q (w 0x51605286fd0add 0x6e604d80d901d9 0x21ac41884010c7d 0x6e4411804b1042) (w 0x26c07683870256 0x1541c780990712 0x2644ec80991382 0x1541cc84888097)) (q (w 0x6e40d288288373 0x1541d1809b0096 0x23e2025c0990712 0x12c37540558d76) (w 0x96e09f882a8373 0x10a417341b98372 0x8542ea862f0b76 0x14cc1198890851b))))) (q (q (q (q (w 0xa5e26183e88467 0xf62019c6ad0065 0x18c3f7834f0396 0xb9c131834085cf) (w 0xccc1ec42e78cf2 0xb9c177826b0396 0x22ec3d442e7869e 0xd0606687bb0f36)) (q (w 0xe5e1a782ef1229 0x191c235808f0299 0x1a3c40e80c718c2 0xd02047c03f0a12) (w 0x165a1a0c03f11e2 0x23c06583c181ae 0x193454e80290682 0x9d411883370bf2))) (q (q (w 0x1fbc1da806304d6 0xd3c177812b0dce 0xe5c019812f05ce 0x4be4b98cf4811f) (w 0x3182047c08f0dd5 0x1fbc1ec43978a92 0x9ac21bc0630803 0x72e1a788af0396)) (q (w 0x9d4014864d11c5 0x49c1eb80950f76 0xd3c083810b021e 0x72c11a819f0462) (w 0x18c131840084d7 0xd3c1358263826a 0x23c0e58235033e 0xd3c047826284d7)))) (q (q (q (w 0x98e0e58235033e 0x129c3cd80d5025d 0x292c2a485250036 0x1a5418186df19d6) (w 0x241200dc10701de 0x8c410a801b122a 0x67c04a803304d6 0x42c1eb82750baa)) (q (w 0x8d41318127069e 0x1e6a00dc08f0396 0x136c02183e50826 0x4bc06e801a825f) (w 0x41c13582310066 0x8d4131810b012a 0x105c181401b8396 0xf5c13a85d50036))) (q (q (w 0x98c077810b024e 0x72c10a834f04d6 0xc0a00dc0330d2a 0x49e20b85dd0d2a) (w 0x24c4638836d1285 0x1ea43f787e1019a 0x4d460b806304ca 0x49c01b80ef13c2)) (q (w 0xb9c1a784270bba 0x8d40cf8231042a 0xcc34a808f0396 0x2f409a412f8036) (w 0xf6205ec34f13c2 0x2f4085833507ae 0x67c173834f025e 0x6c04781cb046a)))))))) (q (q (q (q (q (q (q (w 0x43c46988f2817b 0x1b9c49c410b869e 0x67c085801b017a 0xb9c04781cb046a) (w 0x23e2fc88928037 0x97c03187ef0671 0x231a05ec01b069e 0x7cc4b4410b936a)) (q (w 0x6c01680cd0f36 0x6c0fa812f910e 0x1e6c102812e8397 0x6c48280cd0396) (w 0x72e1c38872825f 0x22ea102c02d0035 0x97e3758033069e 0x2fd444781f30395))) (q (q (w 0x4bc00d825f0f76 0x334019803f11e2 0x7a444b41cb840a 0x7d4373887b1286) (w 0xcc00d81f303ee 0x33410281cb02b6 0x22ec375415b825e 0x278c4f089291262)) (q (w 0xcc1a7830f020e 0x1f0c0f988108397 0xb400d8c93111a 0x984097815b0396) (w 0xd3c085412f8036 0x4be2fe812e8217 0x1f3c3f983d713ad 0x67c1a7850513fe)))) (q (q (q (w 0x4cc02180cd135a 0x854093415b8066 0x275c139879b0f76 0x42c3e780ef07ae) (w 0x4cc4d6819f069e 0x49e0ad80cd0066 0xcc1a786e70681 0x49e0ad81270a06)) (q (w 0x275a099c3b50b9d 0x6c1a781c3114a 0x6c016812682b7 0xd3c1ec412782b6) (w 0x22fa0f4c25d0397 0x2234064883706e6 0x49c10287c30196 0x7a2093c12f02b6))) (q (q (w 0x4be00d8235033e 0x20720adcbd710fd 0x2d340ad80cb063a 0xedc00d802d0462) (w 0x14220adc3370666 0xfa40e786eb0826 0x32444583e708ce 0xedc199815b1566)) (q (w 0x4d4016812f0fde 0x49c265801b069e 0x4be11a819f0462 0xcd411a819f0395) (w 0x4be00d825d025e 0x132c37685090dd5 0x241a09ac12f024e 0x31ba0adc93515fa))))) (q (q (q (q (w 0x1b9c0ad8a9719d6 0x1754019869503a6 0xd3c09983d704e6 0x4d408580ef025e) (w 0x6c0fb81270dd6 0x4cc1eb82730bfa 0x1eea0adc12f069e 0x1bac0ad802d0992)) (q (w 0x6c09a810b020e 0x119c2b04107824e 0x13cc01684fd076e 0x42c19c89c30d0a) (w 0x1ac450989e3007e 0x4cc08381af021e 0x6c019834f025e 0x2f409684368067))) (q (q (w 0x6c0198267069e 0xce02e82008037 0x17600d8bf311ad 0x214a05ecbf7111d) (w 0x43c4e1801b0cfa 0x22045f9834f0d62 0x2fcc6778bf30036 0x1ac408789c30036)) (q (w 0x209202ec05d069e 0x3343ea410798c6 0x177c2db410b81ba 0x7f43cf41278baa) (w 0x2452096c0db041a 0xf5c545412f85ca 0x4ce1a583b50fde 0x13bc275851d0ac1)))) (q (q (q (w 0x56e27a8980826b 0x12a404541af8226 0x12f2045c7ef07a6 0x208a0e5c0bf01f6) (w 0x153c2f841cf86f6 0x36c3cf41e98962 0x2184166882283e7 0x80604b87ee83ef)) (q (w 0x16344bc81730ac1 0x1f4c37e4173883e 0x1af41718c8d014a 0x32c23742058a9a) (w 0x97e535887684bb 0x97a130c31f0d16 0xd2413080cb025a 0x32c0f9412d860e))) (q (q (w 0x21cc50981c303e7 0x4b61838349025a 0x1c12fc3851045 0x732130c86110ce) (w 0x1294280806b0086 0x98e072886080d7 0x219c12f826110e2 0x8ce211823284bf)) (q (w 0x8f429982451121 0x97e437825e847b 0x17042e282b30451 0x2192130c4190453) (w 0xc343434265989e 0x9ae1888c4e84cf 0x5ce25f84f702e5 0x4ce11c84230265)))))) (q (q (q (q (q (w 0x208c13ac37b10c9 0x218443880e5059b 0x175c04242e79576 0x1fbc1a2813305da) (w 0xa6407843038baa 0x1e7c510823b1086 0x9d441180d701c2 0xc1c5bc86690676)) (q (w 0x9d617384cb04be 0xb9c077810f19f1 0xc760bc81248533 0x9920b4c1690129) (w 0x19a4628427584ea 0x9d4132830f16f2 0x33c0e7427584be 0x73e432826b10c2))) (q (q (w 0x174a199c6eb04bd 0x18bc1bf879f0c6a 0x1b6426a80e115f6 0x184c30c88230db6) (w 0x1a2c43b8ab906f6 0x9ac298886116f2 0xe3c17388690f82 0x1afc34987ef012e)) (q (w 0x9d41db887b10ca 0x73e0e7833304be 0x210a13ac5ef085d 0xb9c265833581e2) (w 0x132c0998334866f 0xcda19ac25f05ce 0x112219bc25f07a6 0x28242bc802b143e)))) (q (q (q (w 0xc0c04580670bfa 0x218419b8085040e 0x9d419a84a904d6 0xecc0e782e70996) (w 0x219434987ef076a 0x97c1e983b710f6 0xac58488728057 0xedc43d8865071e)) (q (w 0x1e7a015c33304be 0x1ac425581c7005a 0x21ea033c02b039e 0x2dfc2a780858dce) (w 0x21cc19982e704be 0xb9a045c0ef00ce 0xccc0e781d30576 0x71c58581f6838f))) (q (q (w 0x73c04583390386 0x21cc258802b0666 0x84a015c2e700ce 0x22ec4394067805a) (w 0xac43682bf0d62 0x7dc51788008117 0x210c0338311025a 0xac43681cf05ce)) (q (w 0x143c01f813480cf 0x21cc033801b0472 0xe3c1da81c313b6 0xb9c265833d067e) (w 0x1afc368802b039e 0x22e12f808b10ca 0x2b9c43b820900cd 0x22c187830d0f3e))))) (q (q (q (q (w 0x21b40e781d305ce 0x44c67c40678056 0x91c1ba8861162a 0x19c07781cf05ce) (w 0xa6450b88008117 0x21b4432808b1086 0xae03380ef0056 0x212033c5e916c5)) (q (w 0xae199825f0056 0xac12f834504c9 0x1b340c58a5c8057 0x22e29c8b52810b) (w 0x17e400985451085 0x27040e985b50baa 0x184401588630d32 0x184c43b86010c06))) (q (q (w 0x46c3738146825b 0x1bac0a3413590f6 0x1a44357418b8236 0x54457c82ff038f) (w 0x62c2f28b4b0d32 0x4d4045855b0b32 0x1f04434802b10c6 0x1bec111873882a3)) (q (w 0x1c3c0c3818f071a 0x167425a80591382 0x3244533853107f6 0x1d5c2ad80f50f82) (w 0x218c09a86b308b6 0x21a42cc81510056 0x46c0a386eb0116 0x218c1b3886482a3)))) (q (q (q (w 0x4d630081350056 0x4d609a801102a1 0xbfc180891309a5 0x1b9443d41518cca) (w 0x210c04885d08317 0x218c10a8219044a 0x21b437b81030056 0x199425a88730e36)) (q (w 0x11542cc83f307f6 0x22c6488a671496 0x1a6443487c10022 0x21ec09a802b10c6) (w 0x23620c5c18b0a62 0x164463f886706fe 0x44434808b0b32 0x12d408141cf826a))) (q (q (w 0x1bb40768a67042a 0x1c6c40081cf0dd6 0x219c3e0845502a2 0x21a4045859918fe) (w 0xac43186990022 0x5460c584cb026a 0x1f4c25a8269037d 0x21a43e0853114ce)) (q (w 0x17945a580110d66 0x1bac01588630d32 0x31fc43381511086 0x62c008808b0b32) (w 0x2ed20a8c13510d2 0x1a2c430418b8602 0x1bac43341bf8b56 0x218c34c86d90732))))))) (q (q (q (w 0x54430086b50056 0x1a642ef8544839f 0x1b940e7887a83ef 0xfb409681be839f) (w 0x22400981cf1922 0xac431884303ee 0x21dc30086030c22 0x7ca096c1510c26)) (q (w 0x114a0dfc5f913ca 0xe2441181a5164a 0x219c1ab86e710f6 0x4b40df88610702) (w 0x184401588630d32 0x180435a81351002 0xae0a8861310ee 0x4b64338bf3028d))) (q (w 0x4b209ac53b15d1 0xae01582eb0dd6 0x12d4096c89d0b45 0x24437141478cc2) (w 0x6fe39d844082a3 0x199c2d08c530e29 0x1acc5748535032e 0x39f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,864790644794236972),(4,869289846576422965),(5,106115086336028),(6,9003074083387744747622),(7,128657491853445),(8,745557),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,106115154387097),(18,70125077104573321095487640),(19,8449437548707738624102),(21,11543420972),(25,70124486732196270763614341),(30,468396903785332753),(31,13423403111),(32,1144045712696524903),(33,14362927207),(37,69825498636343),(42,4686004480508332490802),(43,9740205143287027277828),(44,29319845709392280750858244),(45,70126147015730145602445445),(46,100616656592982),(51,328785315336847385),(53,8449572673190710648928),(54,900803498022609028),(63,18112881600839644942529369742768226310),(65,696385),(66,119989909369802270039154694),(67,1823983139865886726),(68,15369789542),(69,7315562573),(70,42207978871308549479995394234097139830),(71,1049437680566042676),(72,17114718310),(74,11678236816),(76,572010484828921908),(77,684616968858951735),(79,9076870068534930620518),(82,53332622934033),(85,139650124816510),(87,40878710345366445172223426327276044390),(88,8781713156152967176329),(89,864744459064385564),(90,139646432976949),(91,572010484829044758),(94,117660630548566),(96,9076843043636752203878),(98,6494033124647932264501),(117,3800358072196287201305),(118,954832946501181495),(120,116558971207721),(122,5704785945),(127,815235101075144728),(128,572022030372397118),(129,688330328327437770552456183826),(130,6612335433154843671788973482876936),(131,959365687548477468),(132,9076770979995400216723),(133,959365687549304884),(136,74355948497810652570837139),(139,74356907868128918665347224),(140,74356833941526190629372056),(147,1148542160934346793),(148,9076870068534930358374),(149,869299193029853337),(150,17282012711235815049118109347317071876),(151,7416419875081774465177),(152,1062975421309165769),(153,7416460417374965014630),(154,69826236817437),(155,1071984267951915110),(158,10404391531424638001170),(159,1278017),(160,14499438098204019703812),(162,1967626492089252924174547663650822),(163,2109620688360445503514210801336324),(166,9076897086833958805682),(168,9408965512753543888998),(169,49515893028487522547644576202355933219),(171,65289927305008105422782566),(172,19042278908019373257129990),(173,9076766475296261193824),(174,571991241227755547),(175,572022027553349663),(180,95668317380752),(181,74355727132375418508853392),(183,9076843043634604195911),(184,35667149065308140458106903),(185,628947896938628286511726772321),(189,10256772556582583205911),(190,860218),(192,255044967753976259272541282310),(193,22541934731281),(196,67103352950386161659338793),(197,4501537032622934777875),(198,10201243713),(201,959365686944497692),(203,30529029805961730265759748),(204,14227767361),(206,574473397201542202148795498592),(207,106114550341785),(208,247617327444445470081857822726),(209,1031423831544315944),(212,9076667383459068944423),(213,436899746289025041),(214,74356059173768744743911568),(215,74356870965626973914816608),(216,15905841244),(217,100067035111527),(218,9076816006643677257830),(220,702631366697082908),(223,1328587180855132166),(224,4686004476109749231703),(226,69218382699329952165290086),(227,533583855219952354190711391382008640880644),(229,119989208389033215431745559),(230,8449581680390435315910),(231,778596042709088352100859725031289679865467573152742686724),(240,468429892758118441),(244,4990047234985534171455083749498965),(245,119989614136321549866778630),(247,819750800901554279),(248,12886376512),(251,495452590436704297),(256,106115691372561),(258,21103887997606946652363135228766781446),(267,454896001111892003),(276,5963320608758734235036160794886178),(277,10847144907794660253730),(278,2068969203979851894350259825983492),(279,490932494578032665),(281,968384432145981542),(283,96218610196582),(284,100616656707686),(286,968384433085505638),(287,100617059360870),(288,819752450236145826),(289,65289927228437015951573145),(290,15638012006),(292,10846928735012479344649),(296,35901523821778911651381551338553311685889191182342),(301,12886179868),(302,73751264213560904129019944),(304,443777057987330707907093976387748037460002),(305,959361289166422060),(307,75566940623002805772673187),(312,1144013822027309182),(317,128108474212454),(318,21103543196644289073710677893065195526),(320,7971279148033941493983188487290884),(324,1053962173263757483),(326,1031442519617773607),(327,468399103009931272),(331,117112149655684),(336,8449590665596907053196),(341,4686004453566807679023),(343,257510570782376071020819980296),(348,12953460894),(349,53332018634788),(351,16577388646),(353,237703832053142425012367704070),(355,3837386664484236722211),(356,9371977414926337810558),(358,11544002604),(362,55617339989819574940057736),(363,106114751766686),(364,21762362033678585266511876),(365,21103746043025664333762015100636700678),(366,4228112409),(369,572010485097603104),(373,7248552021),(374,70125113998062017867710609),(376,9003074085041038721126),(379,572011034249224245),(380,14647012061241271173124),(381,55528894308371),(386,4501537032622934810643),(395,815243897168265244),(396,954869236291248169),(397,163424709612943488351884935172),(398,10804731912),(401,8449599694789079015577),(404,34088551759894),(408,1026919682362122292),(429,6124778454614916268090),(434,3984965150914137309189),(435,69826370822199),(437,1409089),(439,1049464070926041191),(443,69825297080375),(446,12081004609),(457,3837377684775725506565),(459,968382783817932895),(461,572024229798092847),(462,130307497607301),(463,531457195314110505),(467,572022027821768727),(472,1098978926540464297),(476,158475367750253137817556353030),(477,7248552027),(478,314456719431473752424658894852),(479,860252403705200662),(480,815240603264761988),(481,314467599763850286837285593114),(486,70126146975197199670255779),(487,163424709612975018497682907140),(490,486445941139087396),(493,89070240825411),(498,108312768168068),(499,109412279795844),(500,116009349562500),(501,124805442584708),(503,1825629815405912092242252031639556),(504,262473817026188621641226010630),(506,50583239729157),(510,11953868503918762827780),(511,11953940561512800755716),(512,7121271975400449507472),(513,968391031362732128),(516,70126146975193350909665413),(518,73753109117679898526916813),(520,116561655931021),(524,179226167279687),(525,179227241021511),(526,179227241136199),(527,118210990497894),(528,14362935495),(529,128106594902118),(530,15637749862),(532,16577650790),(535,64987179224166896868991112),(536,4161200135),(538,9408807857626910466201),(542,74357535088955371765809255),(543,74357129229057803381031049),(544,1783450743219552262),(545,1108014716520022118),(550,33551602663442038795665414),(551,99516339101761),(554,1783483732595408962),(555,1751925545827958790),(556,688320655740185639014228967432),(557,1824016129241743426),(558,55617339782617703566205001),(559,112710814679172),(561,100067035119783),(562,3726467505962992566307),(563,120407396073604),(564,129203489095812),(566,172881056634402425068398018199786461724678),(569,53332622811168),(574,574473094970082794893887996036),(575,73753035317191154599526564),(576,4686022498754461163545),(578,17614238565688349234385713802558873606),(579,1031423832081375395),(581,1765436344710070278),(582,38085258972452033805811718),(583,486445941139087401),(584,55531847458889),(585,70125113998057619821199513),(586,1472735358306844738),(591,1513254010118275088),(592,29017208385589903601303558),(593,8560158544446459527332),(594,14027399264),(597,9076766462650938220691),(598,1805968741356404742),(599,40878466845031459660372780120577851494),(612,6510272597),(614,116560312827963),(619,8707894651364954513572),(620,572004985391734809),(632,1841997538375368710),(634,119311441764448),(637,129207046316134),(638,119311441272928),(640,119311307448416),(643,119310501748832),(645,17114783846),(646,977398780306587745),(647,977397680794959969),(651,14315110302044345597968),(655,1837526928123854914),(661,572010485097168925),(663,574464024742419781414476505113),(665,15235047526),(670,8449595192838920413280),(671,16040943718),(673,121510330736736),(683,8449478081104518152220),(684,40877675828579525086881629119967846482),(685,1769972933713297474),(686,140202699579488),(687,1806001730732261442),(689,1144036915261194337),(690,17047224417),(698,125907236135081),(702,9076766468696171503718),(705,14499618279578013556770),(706,16040452198),(707,1099007517265797284),(709,125906229502054),(711,1031442525658071142),(714,1751958535203815490),(716,32947139744651717296799788),(723,7933005282983690838118),(727,8707894634869326946406),(730,1062977070777794724),(731,1148545463496261734),(740,70125667499472766603804774),(741,1031441426146426982),(742,109962437927015),(748,69826907758642),(749,495452590638030889),(757,9003074083389892231270),(758,7969961824275611672678),(761,1099008066819752038),(762,69218936178212807294337126),(767,8781695138458540515430),(786,262470491963644309505084358662),(790,8560320691627646886052),(795,1648378493627318318),(796,1648386740300103726),(797,7933045818130055766118),(798,8191322758109136601190),(799,1031441426146500710),(800,94019519832167),(805,12885426221),(809,69826371108926),(811,436899746758729745),(815,1044943977483362406),(824,31435650392684366317953041),(826,1573036),(831,391851654649405465),(840,14462819345579271913478),(843,2028451431934207563698445481984004),(848,463922444504809545),(851,9003074085041038983270),(853,6789226074625289273369),(855,2393487760056462351299445629517828),(859,828762947690086502),(865,436889297707253777),(866,237703832053155936910962720774),(868,609136625364764877852272533606),(873,9113754549483296104617),(878,3837377653436489867269),(880,1031433178601300070),(882,2089056),(884,311980235037580650697946431494),(885,1581152),(886,905329639316308121),(887,207996898847158477818741964804),(888,163424709428498568361369796612),(889,423386199433338905),(890,1825580282690812405835944039596036),(891,14647012050793696116740),(892,160627567726412864958653021312499385942020),(894,158470228893074475671022075910),(895,15089733908562725355524),(899,584377823914875376269286883422),(901,3219725),(902,210465826642909663278395498505),(903,262470491963644302907209203716),(904,11602029752402043787644045980056605914803732529156),(905,7010591510958326489190),(906,15052948535398095282194),(907,7859182270745812500520),(908,53332622581777),(909,3252503),(911,3350807),(912,3219739),(913,14610226646838981910546),(915,3350811),(916,32039854998554296940249104),(917,3318049),(918,3350817),(919,73753182891128349166551142),(920,3252517),(921,3285285),(922,100064081920067),(923,34636696854536),(924,69822948237350),(927,3350823),(928,3219755),(929,10779734354274032176319467837779868041422905065476),(930,3350827),(934,463904850170945558),(936,3219773),(940,3350845),(941,3187007),(943,980480551227206587906200436742),(944,3350847),(945,89070240825351),(947,14499519186090680950788),(948,3252549),(951,3252551),(952,2875719),(954,1159728594007875671700569129997916985918373894),(955,33551602663466231138893870),(956,262470492258837264976979705860),(957,3837138964855463813125),(958,1108014716520284262),(959,999917329072070758),(963,3318097),(964,436895895783735321),(965,3187055),(966,11274657832),(967,3285357),(968,74356059205296692793827430),(972,609136625364445089288950341687),(973,900808995714924616),(977,756693807639068712),(980,1144003375592931454),(982,532374972536421128723236069513),(983,1026909785281298532),(984,729668911339962396),(985,14362001473),(987,729666712316706840),(991,905329640255856742),(993,954852191243370580),(995,729663412841750553),(997,954868681165930537),(1001,4686022498754461663263),(1002,810737003167514676),(1003,100059853537308),(1004,1031419433027993733),(1006,30240126869509),(1007,33551713334923474141462572),(1009,864780198695960640),(1011,4686022466316049661978),(1012,12214247475),(1013,53331481927712),(1014,14228652116),(1015,106115691372688),(1017,70125667436400930001584260),(1018,75566940622974765004636292),(1019,108314177724548),(1021,64986884076261718724296848),(1030,1053962173800874068),(1033,4056937535863762914958918949142660),(1036,534855084482621865781197496375),(1047,819744202422255670),(1049,8449563654994997223508),(1050,73752592536779443454361757),(1053,2109625636493197938334576721207319),(1055,7416419875631530279070),(1063,34088551882774),(1068,360328107062009881),(1070,7416415375880193605790),(1082,4058747614810167648281),(1084,71939646448133430381445222),(1090,8707894644215175782502),(1092,8818606645399898136716),(1093,108312969625746),(1096,8560307181928007909478),(1098,534855084482621865784955592759),(1103,6107603012),(1105,824258249222332518),(1109,14227767341),(1115,531485236082286662),(1117,55617339782617703767531593),(1118,17614238560733868625125099722772783110),(1121,8449478081104519077972),(1126,4501537037571811065906),(1128,7859141737249118584860),(1134,7933059333877948137574),(1138,1144031415488200769),(1140,7416383839136856023180),(1142,140203101831270),(1143,31435871632023757810442248),(1144,968391031162069145),(1145,64986884076261718724255888),(1146,125909316288644),(1148,4501537039771236974642),(1149,106111060246613),(1150,531478637602889783),(1152,3837170490052855488520),(1153,869294245227552870),(1156,1031448573777617060),(1158,3837377681477190623237),(1160,572010484828872721),(1163,752698978318211617057430175752),(1165,100067638255670),(1169,74356059178275094559613072),(1171,866596112242180292797012377630),(1177,9002875898615861289024),(1190,4058752127206357917737),(1193,7379512870086615040028),(1198,13422362689),(1199,8707917141872414662796),(1200,1044961022799421613),(1201,14905257468874591666192),(1202,463904850171019305),(1203,574473094970082794893888233608),(1205,53332622442525),(1206,13422362677),(1207,4058752127205888016406),(1209,5839167517),(1211,7342335623273948921894),(1213,9076798002144061595798),(1214,572010485164728352),(1216,9076770979996407218326),(1220,8560320682280388829357),(1222,833265447134036008),(1223,1049449226176331828),(1224,89070240825402),(1226,56631627382820),(1230,69218419556783805007446152),(1231,8560262138234951311496),(1232,97318120980524),(1234,5839167556),(1235,125906430894243),(1236,1098979476296245411),(1237,9076667383459068944550),(1244,8560081976655387877385),(1245,34088551882790),(1248,3691421732),(1250,8560320698775009566884),(1251,8560158544446727987336),(1252,7248511061),(1254,905323042515001497),(1257,1031425481348817032),(1258,463924643527991334),(1259,8560118009301034098824),(1260,1572917),(1261,572024229395619902),(1262,9371810715761507786807),(1263,83015275585544),(1266,1062977070777671843),(1269,70124745022643749386526856),(1270,69822948237334),(1272,499958389490360388),(1274,974901),(1276,59380540940324),(1278,14362001461),(1280,1099007517265797316),(1282,69825498636350),(1283,8560320698775009304709),(1285,73752924596188818204934349),(1286,628911625031406149845175746576),(1287,64874877435911),(1290,73753035317191153861034117),(1291,40134926082070),(1292,15704875175),(1293,35667370430758769427734575),(1294,1058442681066487971),(1299,11073396786),(1301,40134926139417),(1303,436889298781052953),(1305,55531511914569),(1306,468429892288544804),(1308,15301640237),(1309,436901396898586646),(1311,50583374045252),(1312,17047142519),(1313,109413689352324),(1314,99516674498588),(1316,1031430429688086697),(1317,6174728277),(1320,1144031415488200732),(1326,50583239565348),(1327,9003042556540749619285),(1328,55529028624425),(1331,6510256210),(1334,10133700633),(1335,125357748199465),(1337,10201079832),(1338,139650862661685),(1340,30240126844950),(1341,17046683701),(1342,15301640245),(1343,101552757562464905438896144),(1344,30238247641096),(1346,47832447000584),(1347,69826907979838),(1350,999917878961684551),(1351,609131789255712046175146475545),(1352,12885426229),(1354,1099004218328064201),(1355,531472590490353686),(1356,67626139820100),(1357,11274723368),(1360,14227767349),(1363,1098979476296278179),(1366,69826236915797),(1367,117658213859381),(1368,10469416988),(1369,1278005),(1370,67076987985997),(1371,463904850171043881),(1372,67077457846357),(1373,11543158828),(1374,7181475932),(1375,98966247530520),(1376,121501739647029),(1379,328789163828871193),(1383,44532368613393),(1384,83018027180057),(1388,1053962173263806516),(1389,1044961020786090148),(1390,6174711827),(1392,73753035317168062841823365),(1393,57430765657765662059315344),(1394,382836206641291283),(1396,8523710556),(1397,486445941139071012),(1398,8449410519962276364451),(1402,130300315967573),(1403,1058471818326024355),(1404,53329065615377),(1405,2576128492272046993798200480104454),(1408,463926291654434857),(1410,2576128492272047016320048250077190),(1413,53332018872349),(1418,815242252061605928),(1420,204807),(1422,609123930057148783290159931400),(1424,6510305365),(1425,954862087989035154),(1427,531485236149411907),(1428,572022030372134943),(1431,1926992330709070757955680631570436),(1432,572024230804463647),(1438,572022027821768729),(1440,38387896044061079367925786),(1443,26939712741384),(1444,463906499706937385),(1445,468429892288323589),(1448,3837233542096906035205),(1452,70124486763723117422739619),(1453,101553347930352102320373776),(1454,2147688455),(1458,1044961019779457187),(1460,468400752277372933),(1461,7933059319031923941522),(1462,436899746758762513),(1463,35736879570961),(1464,959366236633006104),(1468,1098984424232886436),(1469,486445941138989091),(1472,3837125451857222836232),(1475,486447590608248900),(1476,954862637677183004),(1477,1031425481885761709),(1478,468400752277348360),(1479,3837377657284981891077),(1480,9003074083389556687011),(1483,65965048824849939653355528919397318662),(1486,2251609940729498768813571132694564),(1490,802215371997000541179077722137),(1491,100063477383175),(1492,499956736397221924),(1493,6174711875),(1494,99517815881782),(1496,3800358068347996520473),(1497,1031423831543480348),(1501,292180146544197145004463169561),(1503,3837251568591855493145),(1505,74356833937021490886369432),(1507,53332488216599),(1509,1044961020786155693),(1511,17046929534),(1514,572024230268117079),(1516,572024229194113079),(1518,14499438109751106387972),(1521,22542136057861),(1523,38387305919409498479984711),(1524,55528894382085),(1525,212947450041573385342862540804),(1526,12080128052),(1527,1474625),(1529,1253441),(1532,117110136389690),(1534,11990680904179520684036),(1535,604186074354943536047022768328),(1538,572022031244836955),(1542,7248568412),(1543,968374536876777616),(1544,53332622417945),(1545,117108860469276),(1548,7084252339178356490304),(1549,486445941139406916),(1550,58337459990911849834709055),(1557,99517815881786),(1562,53332622319625),(1563,10804731926),(1564,40134322102277),(1565,572010484829167686),(1567,125907034775597),(1569,604170356437450395884398346268),(1572,1026920231715242012),(1578,53331682893849),(1580,69826908110942),(1582,531481937547378695),(1583,436900845800652817),(1584,999917328065290387),(1587,1112518865903722660),(1589,1144042962843959422),(1590,3837377684774920298501),(1594,3837359656632313913361),(1595,463901001746030614),(1596,74356059205296692592320662),(1599,532504),(1600,9371972910221762240575),(1601,54429986775078),(1603,1026937274548166740),(1605,436871705521209361),(1606,572024230804963375),(1607,100067638165549),(1608,6510256196),(1612,105011884245086),(1613,122608365330550),(1614,549494686386659373),(1615,959366237305110552),(1616,1053962173263577112),(1617,531454995149824019),(1620,1031430429688012966),(1623,10200981528),(1624,292768063861006361),(1625,572013781484757033),(1626,128657491853357),(1627,477900472245684997228256264279),(1629,2576168112700570624422408457125954),(1636,125356405981249),(1638,117655663714311),(1641,7416487432919978786868),(1642,88515585318937),(1643,69826908110910),(1644,64877494984711),(1645,1144030862041161815),(1650,139648446742593),(1653,572010484829167638),(1655,864790645130338368),(1656,12885426205),(1662,963840147165290563),(1667,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479892 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2af436786190a3d 0x18943188c5883e7 0x1b340e742098ad2 0x12421941cf8a52) (w 0x107417f86f707e2 0x18d43b78ca30656 0x153436c84550566 0x1a640258afb0752)) (q (w 0xac43840498bc6 0xff400f81248057 0x5742a98166803f 0x7ac0a9425f81ee) (w 0x122c22087410282 0xbd453c89bb02c2 0x7ae30388f882a7 0x71a132c5010a79))) (q (q (w 0x10a40b941c78282 0x9a607d8c7682e7 0x1d0a135cbe3079d 0xad40ec832f007a) (w 0x1db4140814117ba 0x176c5808ca30832 0x9d62f286990442 0x97a0abc4bf02ad)) (q (w 0x98a12fc17f0756 0xae01582cd1576 0x99a131c6bf0f31 0x26444742818d62) (w 0x3b4453429990fa 0x26c40b40ed9252 0xb3627a88948137 0x133a173c2b51435)))) (q (q (q (w 0x144c2b843038a4e 0xcce2a68c04861f 0x156a187c30f0ae5 0x3e4312433583d6) (w 0x105c35084e7096e 0xb3625f82cc81f3 0xcde28f81b70dfd 0x237a19cc6710e51)) (q (w 0xcfe44d88d70096 0xd060528c8d08d9 0xd3e23e802f0895 0x200a174c2e90055) (w 0x51c267436d81ea 0x51e2f383f31696 0x2be0e28239015d 0x9f20e2cadb0055))) (q (q (w 0x14c40f9854d191a 0x294245427d8d26 0x1d841d64373991a 0x178c443437f8a3e) (w 0xe0c44043b79126 0x9e013871287af 0xaa0f7c9d703dd 0x14cc1f543f18406)) (q (w 0x250c2c7890e8827 0x24409b44379272 0x23b44858935083e 0xaa225c5e90baa) (w 0xa3436c445392c2 0xf9a146c6b30732 0x3e00c800f002e 0xaa127c24f0241))))) (q (q (q (q (w 0x14040ce41fb83f6 0x1a9c44582f0833b 0x11be34589e50196 0x1754359879906b5) (w 0x2242f2844b086e 0x11de11085e9042a 0xac2f2837906b5 0x17a410a808912c2)) (q (w 0xd6a23ec5d50442 0x17a4225843706ce 0x24d420f81370c5e 0x88423e8a6f0bca) (w 0x24d21adc2150baa 0x11f62f28a6f083e 0x179412589c11125 0x1b64193824e8913))) (q (q (w 0x122404481290c5e 0x10dc34c85d50d66 0x8842f485e50896 0x223a127c35b042a) (w 0xd6c12784291382 0x1eca125c2210496 0x10a423b424f851a 0x24494428d8442)) (q (w 0x694557435b8c7e 0x241c1c3802b06b6 0x1844237435b8bd2 0x37c49486eb1572) (w 0x235c40b835b111e 0x1acc12585d5051a 0x8542f2844b086e 0x1a6412782210bd2)))) (q (q (q (w 0x17a42f2844b086e 0x252127c2150442 0x1ebc086805f133e 0x4242e485330b0a) (w 0x13fc2148891026e 0x29bc40d893508fa 0x93c02fc5e50baa 0x42611082150496)) (q (w 0x243c31783671171 0x136c2f48421026e 0x8542ea85b70212 0x225a086c2210112) (w 0xde4464424b94f6 0x18dc2c187a4849f 0xc9436c866700aa 0x1563598699064e))) (q (q (w 0xaa146c3871119 0x2242db863f049e 0x424375804b19b6 0x22410a85d50b6e) (w 0xdaa192c10d0442 0x237c05a889712c2 0x8542ea85b7064a 0x22ca05ac2210112)) (q (w 0x4dc31786d90732 0x1544f68a97082a 0x87410a80b50d66 0x179434c85d50432) (w 0x42425883250442 0x18fc1b5833e80ab 0xc9402a87cb033a 0xc8412385b7021a)))))) (q (q (q (q (q (w 0x42426d85d5042a 0x1b9202ac2210112 0x2d608484b114ce 0xe0440d80df1125) (w 0x2d4643810901f6 0x2d62f28055048e 0x152433283bf02a1 0x1a6405a84e709ca)) (q (w 0x16dc33d850b0212 0x8840488137082a 0x1b9c46d82150baa 0x321a05ac0550bca) (w 0x32c40dc410d8106 0x332406f80e51036 0x4341908c81049a 0x15405a8943048e))) (q (q (w 0x236a086c1090bca 0x12c08681518dd6 0x42402a80b51286 0x57c0b340558bca) (w 0x154c1d58bc702ba 0x17ec1018492816b 0x4362fc86d28213 0xaa0aec695116d)) (q (w 0x2a6455a415f8c52 0x9ec50a416787f2 0x834015419d8422 0x9361bd88068407) (w 0x9a192c2450bfd 0x29cc40440278266 0x1b6410a81b48267 0xb9c1dc41b58e72)))) (q (q (q (w 0xcfe5338814864f 0x316440f86a91302 0x3bc33081890a92 0x10540fb8663065e) (w 0x1a642ef82210b8e 0x83610684d686b7 0xdae14a829304a9 0x3034308820d0056)) (q (w 0x2dc2106c5771036 0xcfc10683bf8a6e 0x88433085db06b6 0x4c2106c5df03ee) (w 0x15dc1df8c0d0c22 0x205c0c0880f067e 0x206c3da880b041a 0x1bac0fb86610bb6))) (q (q (w 0x2afc40341318266 0x2da45f541318262 0x21c4b1420d9762 0xd6e0518a2a867f) (w 0xd6c19f83cb1455 0x3dc01b85df1076 0x11c5a3435b8552 0x1db43b9814109e2)) (q (w 0xaa407b835b0832 0x177c1108037041a 0x7dc2e3894d0b02 0x1a64651896f164e) (w 0x21d409882210bbe 0xdc446241318262 0x37c533892c841b 0xdc653e889286b7))))) (q (q (q (q (w 0x7dc330813106b6 0xf942d9435b8bb6 0x230427c8188877f 0x12c62c85491542) (w 0x694373800914f6 0x2acc1ba81310d32 0xefa1fcc3890166 0xd4c06580db154e)) (q (w 0x32cc43f43bf8d16 0x4c41df86e7112e 0xac31481f70aee 0x133c46a43bf86b6) (w 0x14dc2d983ed01be 0xefc44080b30d16 0x19842bb813107f2 0xd6c015862903ee))) (q (q (w 0xf4154833e877f 0x74c1df43f984aa 0x25bc0b0803707f2 0xefe2ef894d0442) (w 0xe2c0c9c1931119 0x7dc330813114ce 0x23521fcc3bf03ba 0xd4c06f80d71832)) (q (w 0x11a465a4437934e 0xfe421b846708be 0xd6c0fb86610262 0x22321adc0b9077e) (w 0x4c406d8a6701ba 0xefc0ee81f70cc2 0x4c408d86f906b6 0x25bc01b8699164e)))) (q (q (q (w 0x160433182210bbe 0x7761df81df03ee 0x5043828c3500ad 0x7740c080fd09be) (w 0x2c9c098811b03be 0x25bc01b86990b8e 0xefc14781f70b02 0x1ba202bc5df0442)) (q (w 0x25bc0b0803706f2 0x954154803d077e 0x177c4a6822100ae 0x10ac29a847a83bb) (w 0x1b5c20c851f160a 0x1dcc0ee804b0666 0xaa4149829109e2 0xa3c02b8255007a))) (q (q (w 0x1a642e38b27077e 0x8844b78161006e 0x15fc32d85df129a 0x249c2b8405783ee) (w 0x7743b8841883bb 0x14647780a100a2 0x106421683c704b1 0x13c43cb877303ba)) (q (w 0x177c1e48051095a 0xe640b080370442 0x25bc34c85c7072a 0x177c4a680570442) (w 0x1bdc61a844080a3 0x145a050cb6904b2 0x28416883cb08ae 0x1440c080fd09be))))))) (q (q (q (q (q (q (w 0x5842c08057072a 0x7dc2e3894d006e 0x177c34c896f164e 0x177c4a640518442) (w 0x286550888c80af 0x29d207ec4170b8d 0x171c32d84df0dae 0x1bac3728c7703ee)) (q (w 0x14411085df0d32 0xe0437588d68303 0x1baa0c0c18100a2 0x1ecc46b429180a2) (w 0x2fbc44042a98522 0x606148818105a3 0x1b9402b83991261 0x11141f689a511aa))) (q (q (w 0x14425285f700d6 0x60414882a90086 0x3f44ae88ce8087 0x1ae34c85df0442) (w 0x4c403585070085 0x10e14882a900a2 0x10c2ed820d11b5 0x1bac46f40438522)) (q (w 0x157436b838100d7 0x7dc0c4865b0a92 0x14402184fd0d32 0x2d2443f40fd8262) (w 0xa44440418181fa 0x277207ec0fd0302 0x13f40c441818722 0x13f42ae81888523)))) (q (q (q (w 0x62609880510086 0x4c402882910085 0xe6441988d48087 0x2102148c931125a) (w 0x62407e8385089e 0x15240fb865b0dae 0x269c13842a98d32 0xa4415488df06a6)) (q (w 0x196c36b894301be 0x3f4098869903ee 0x15240c485db00ae 0xdd444b40438086) (w 0x88439c884101ae 0x1c7c28f405786f6 0x60207ec4b302f6 0xbf44b286e50dd6))) (q (q (w 0x13438c82ae8263 0xf7c1f185c482f7 0x2d2437380b28303 0x245a0c4c13106f6) (w 0x1d2c3c0849f00a6 0x11cc0bd808708ae 0x5ee11083a10ae2 0x96412b874b04a1)) (q (w 0x63c08e80870916 0x7de0518258823b 0x47204ec6fd013a 0xcd208ec2210bbe) (w 0x1e4c29a85310396 0x7742b9830f0f2a 0x29c157425181f6 0x1b3c300848d009a))))) (q (q (q (q (w 0x4740bd82510ace 0x62440f8ca30d72 0x1ce41cf8b490086 0xe841908ba7065e) (w 0x60409882fd12ca 0x15c34c85df0442 0x39c3d740578312 0x47614d802a814f)) (q (w 0x5ee15982b51375 0x14c4092801d00b1 0xfec38740598576 0x19fc20a852e8313) (w 0x2a14023814084a3 0xbfc180841b0eda 0x9c607d8bbb152e 0x1102147c053051d))) (q (q (w 0xb3c16586f70e6e 0x2ec448081df0e9a 0x88402980eb1076 0x1b540b283ae81d7) (w 0xbf42e284190de6 0x1d743b680f50cc6 0xb3c3ba4165856a 0x59419780f70636)) (q (w 0x328c0ef8141056a 0x106207bc1d50442 0x320c19485c501f6 0x7540a0876d01ee) (w 0x3de1108ca303be 0x1d341978bdd02c9 0xf45d480470e86 0x10c07580f704ae)))) (q (q (q (w 0x1a6411085df1946 0x9545d482d281d7 0x1d2410d85c3007a 0x1a542ef855b0e1e) (w 0x5960268b8081ef 0x1d340778a8d02e1 0x7fc01541d592ca 0x7fe172802a83bf)) (q (w 0xaa107c20f0055 0x7e4015420b8416 0x956315802a83f3 0xaa148c6230055) (w 0xa74015429b8546 0x1de03b802a853b 0xaa14fc29f0055 0xa2c14342a392be))) (q (q (w 0x84e1458212850f 0xaa154c2e10055 0xa14015407580ea 0xa0e141802a850b) (w 0xaa039c0730055 0x271c01542af933a 0xb3e4e9802a8577 0xaa062c0c50055)) (q (w 0x2e2c01542d385ae 0xb864c4802a85af 0xaa172cbcb0055 0x2874015432996ca) (w 0xa86150802a866b 0xaa1adcaf70055 0xa2c1be43918c5a 0xe563ec802a86fb)))))) (q (q (q (q (q (w 0xaa1d0c9cd0055 0xec401543bf8aea 0xa2e14586748763 0xaa16ac2d50055) (w 0x162c01543c78c7e 0x26004802a8793 0xaa1e5caa70055 0x221401543f98b5e)) (q (w 0x10ae243802a8837 0xaa216c8a30055 0x234401544379112 0x4be097802a888b) (w 0xaa019c0330055 0x43401541098212 0xdec003882a8057 0xa7c21b8878800f))) (q (q (w 0x112e06f8c9e821b 0x1a42227c3fb1469 0x77c42d4457831e 0x3d4402445f8406) (w 0x16ca237c89b114e 0x17e42c3447395ea 0x11ee055824a88ef 0x7bc139448790be)) (q (w 0x203c07a890483df 0x89410d884684e7 0x32341c581588437 0x153c4ed856f014a) (w 0x1f5a0acc5310d66 0x1aa244c3c505ea 0x1236498806b81ea 0x126e53d889701ca)))) (q (q (q (w 0x1ea2253c8df19ca 0x9aa254c0e701a6 0x23241cf88ff036e 0x29ec44b80ab10be) (w 0x225c24684a90d32 0x7e43d4426b94f6 0x12a65bc80e701a6 0x1a34253826b1162)) (q (w 0x9ae53d8897091a 0x9ac24d838b1081 0x18e403e8a7e84d7 0x1e743d0878b0f0e) (w 0x16441e4861f00a2 0x29ec44b80ab10be 0x1b7203ec24f04d6 0x9d62f282750442))) (q (q (w 0x210417480770219 0x31ac07a8b0b11be 0x5cc20f84fb1262 0x1fe44878275048a) (w 0x225c055885f11fe 0xc84127826b14f6 0x1f44a18a2b1272 0x15bc308854b0a2a)) (q (w 0x217c29483bb061e 0x9ac53d88970156 0x13dc48740778a22 0x217c25f8a2b151e) (w 0x24c203ec6b10156 0x24e403e810d8022 0x22c4294856f0a96 0x9ac53d889700ee))))) (q (q (q (q (w 0x7740b1857080ef 0x2be4515811f0e52 0x9ac03b855f0f2e 0x225c055885f11fe) (w 0x12a446f407d94f6 0x1f407d88b111ca 0x93c498811f0d1a 0x243a03eca7b112e)) (q (w 0x1ea419485f71456 0x2ac42f80d301ce 0x58e1278a7b112e 0x17940a381d90671) (w 0x1c3c5d281478a62 0x2f8c298857315ba 0x1dc22a876900fa 0x2ac42f88ff0ff2))) (q (q (w 0x1de53d889704d6 0xf240288b791161 0x250c300868b0406 0x14c435a8abd0d9e) (w 0x2ac42f80f511be 0x29ec44b826b049e 0x2af429b8a5080fb 0x24c413581631286)) (q (w 0x1f653d889700fa 0x58c4a185e51835 0x1b3c32e84cf1262 0x14d42b9847508e2) (w 0x225c13580ab10be 0x1de03e807714f6 0x1f6177834b0d55 0x61442080e50495)))) (q (q (q (w 0x24c403b86eb11be 0x85c506406b80d6 0x2ad455e81f30dfe 0x24c42988b4b15ba) (w 0x1fe446486b901ca 0x29ec44b85e511fe 0x58e0c38a508157 0x29ec44b80ab021a)) (q (w 0x5fc0c781871082 0x2ae243806b00ee 0x1dc53d8163112d 0x17d449c410d80d6) (w 0x8bc4f2890f04e2 0x22c40758a410c22 0x27243fc88ff10be 0x24c429880eb0026))) (q (q (w 0x22c447f87f9021a 0x2ac4a182c9068a 0x29ec44b81871082 0x64446f847b10be) (w 0x2322086c07700d6 0x22c408683c900ae 0x29ec44b82c9068a 0x2ac4a1847b10be)) (q (w 0x6440c388df1082 0x2202035c07700d6 0x2c043f840778712 0x1c6419f403b8076) (w 0x436373806a8157 0x4042a68c8d0771 0x5ce102870e82c7 0xdd400481a5100d)))))))) (q (q (q (q (q (q (q (w 0x3bc61b417f870e 0x2974388418587b2 0x1f4c2ad837300fe 0x1fe22a82f913ea) (w 0x1eac0a982250c6d 0x29404381410772 0x153419982b506e6 0x27d43e9807f0202)) (q (w 0x2b1c153833e80ff 0x20a2043c49d00ce 0x1b9c420415386f2 0x32c06d87b08323) (w 0xfec0b941dd934e 0x1bac2988c91060a 0x32c3d881b71052 0x15e4309861901b6))) (q (q (w 0x1ee408d81dd107a 0x20941e28695105a 0x5ce0c886b31562 0xe3409c866506d1) (w 0x14c43e98a67071e 0x1acc1e286eb07b2 0x2d020eec01105d2 0x1f4c41482fd0272)) (q (w 0x5ac37588270a62 0xc7c33481dd015a 0x3a405c830b0186 0xa7414d82770052) (w 0xba435988250996 0x2e407b40ad8022 0x82c227882101d2 0x1c9405681d303be)))) (q (q (q (w 0x4422d855f0eae 0xf14265882d0f72 0x175c2bc8ab1104a 0x184c30c86950322) (w 0x2b60b986110c36 0xc2c14d80290f61 0x269c17482d71766 0xc7c34185b281ef)) (q (w 0x5ae345802d005e 0x18d410f83a5056d 0x2cf431282cb04f2 0x177c41481650022) (w 0x292418f882103a6 0x1ee40b580e90616 0x64434a84cb105a 0x2ac4412868b0ffa))) (q (q (w 0x20f407b861d0c2e 0x2ac44128173015a 0x1acc47d40ad8c22 0x147a056c0ad0322) (w 0x14e4296838d0eb2 0x22c2af40e995d2 0xfcc13a40f7905a 0x3dc228889f0c3e)) (q (w 0x6e41c687550f1e 0x32cc021863101d2 0xd4441087b901d6 0xd1441383530ffa) (w 0x2ac40c880ad104a 0x2b612d882d078a 0x310a074c2071079 0x3de1aa80cb01b6))))) (q (q (q (q (w 0x20e20b2c6c11199 0x142c21488410372 0x5ce1c183c882d7 0x15f42c28413013d) (w 0x20e40cf8429083e 0xd4c06d8cb707b2 0xba405682450a62 0xb8c0a3419f8d66)) (q (w 0x2b740bc86ff0ae6 0x1ee43fe80f11696 0x59c26585e5105a 0x1b620a3c531157a) (w 0x32441c7859d173a 0x51c08d819f040a 0x1a4c57487d304fa 0x1ee437388410d66))) (q (q (w 0x17941e280ad105a 0x20c42988abd02ce 0x2acc412825b0922 0x1bac2f2853103c2) (w 0x54c1e4414784b6 0x20940a3883d015a 0x3a441241479566 0x1bac29883751466)) (q (w 0xd2c414883104da 0x2b421282390f7e 0x3a60a3882105de 0x16602c81790189) (w 0xddc159860105b5 0x2ae4414873906ce 0x2b441687b90dd6 0x67e07488270d66)))) (q (q (q (w 0x20a43cc866d01ed 0x20842128ab3104a 0x209c0b586b3028e 0x67c3fe80ad01d2) (w 0x20c41540ad8322 0x15f43f940ad815a 0x3a621180690466 0x237207bc2a90211)) (q (w 0x1f1c64f4109897e 0x51e06f80d301ce 0xa720b5c15f0be5 0xd4422241918c22) (w 0x20dc4108ab3104a 0x67e0a9825b015a 0x155c41380570791 0x96c0cf8ab3104a))) (q (q (w 0xa820a9c82902a6 0x1b9c12d419f850a 0x20c41fb89f083bb 0x15343bf82db0dea) (w 0xf0c07988390a92 0x32cc2f2839f0432 0xddc1b389ed0e72 0x209c41087fd0372)) (q (w 0x11141a2835106a6 0x96c056883706f2 0x54c41e8375104a 0x1a4c59487b9105a) (w 0xb320a9c1dd1082 0x6e409888390806 0xd141a888271042 0x20940a98379088a)))))) (q (q (q (q (q (w 0x96c056883706ea 0x20a40ee88410d26 0xd5c4c68844815b 0x1ac40f4131878a) (w 0x1ac06b8bce80d7 0x54e1c580ac80d7 0x2bb2035c06b0495 0x3a20dcc23b0506)) (q (w 0x2702074c4ff0852 0xa5c41a41dd83ae 0x36405641e1815a 0x2363d6808c81b3) (w 0x23210bc04b10ad 0x23618384350d62 0x1e8a125c0e50159 0x622127ca5f0b12))) (q (q (w 0x13540db8add157a 0x1e8c2988ab50022 0x39407080cf10aa 0x2b435c87bd109a) (w 0x93c42a418986f6 0x1a2c06780e501c2 0x2b40c4885b08be 0x6263c6884906f6)) (q (w 0x1ca2024c49d0091 0x96e024824f959e 0xdf4135c3871101 0x2ce059884a84e3) (w 0x18d432d82e70ca5 0x9e65d38145191a 0x9f63598ab90519 0x2ada142c3871089)))) (q (q (q (w 0x2d402882790daa 0x2d61c3888e80a3 0x2d605a804b191d 0x2152139c273119d) (w 0x24b213cc84b01ea 0x5a214bc8db0106 0x5a619d833d047e 0x206211fc37b1171)) (q (w 0x150c50542a18746 0x39409f42b58d12 0xade1a588f2827f 0x6d2164c6990599) (w 0x6d633b86810d7e 0x19bc262839d0e5d 0x8f42be863b07d2 0x2b2166c2bf083e))) (q (q (w 0x150405640e381c6 0xc1639c88c485cf 0x5ca187c8ad00aa 0x2f520b9cbef0bbe) (w 0x4fc14b43298d66 0x5cc1064297878a 0xdd40be41738bca 0x12c406f892c82fb)) (q (w 0x22b415f83070ab2 0x22b204cc6930132 0x23410a820d860a 0x177c04c893500be) (w 0xd4c2f4890b0d26 0x91c0be83311036 0x1ac0b985e511b6 0x24d427b815680bf))))) (q (q (q (q (w 0x29a04cc8ad0096 0x29e11e84f70bda 0x29c49a854f1821 0x177c04c80e5015a) (w 0xcc42f285e91216 0x17c08d824702fa 0xe5c3d740a780d6 0x2de4624802d1822)) (q (w 0xbcc0c2863c805b 0x1b643fd8549071e 0x17fc31785850dae 0x1acc016866d0cde) (w 0x132449a847d047a 0x177c2ea8307068a 0x17942f4890b0d26 0xb61238c870662))) (q (q (w 0xc3a072c0550419 0x5f402f80a7005a 0x1ac2f2817311b6 0x17940b988db0dd6) (w 0x17e06b80ac805b 0x2bd45ff40a7901e 0x1acc48280890d16 0x33e06780ac81af)) (q (w 0xbc444581578716 0x189c34586a713ca 0x224229806b01ae 0x194421c813681af) (w 0x183c14382df057a 0x44412041378a7e 0x194418c83d10572 0x19cc221877d0872)))) (q (q (q (w 0xc2c00b853f026e 0x91c4f286a707ca 0x1a2c54a819d08a6 0x2ab403540178112) (w 0x5c3088621101a 0x5e044868b152a 0x12c45388c302a5 0x2ab432183251252)) (q (w 0x446308808908a6 0x2240ce815708cd 0x27942ef802d0d16 0x1bac06b80170222) (w 0x17a403585d508a6 0x5e2ef802d0112 0xe1c174815f0539 0x21f439c887e81af))) (q (q (w 0x30410a846301ae 0x334a06bc089048e 0x35a088c87d0096 0x12c44784290d92) (w 0x224123887d0222 0x102c1cb83e481af 0x2ae430885b518b2 0x18bc32f86b30d26)) (q (w 0x4de15f8089013e 0x21fa0a9c6b303d1 0x1f54107815786f2 0x4dc62c854918c2) (w 0x27c3178153111e 0xafc04486930cbe 0x105461d8cd2826f 0x5f444380d7026e))))))) (q (q (q (q (q (q (w 0x177c2f4806b0baa 0x1bac00b80a1005a 0x2243258452802f 0x4de1c480b281af) (w 0x175400b80d703e1 0x5e01685df02e6 0x328206bc38b0165 0x99a0a9cad901be)) (q (w 0x21f428d8213057e 0x1a2406f832301ba 0x327a06ec4c10b96 0x54c06e880303fa) (w 0x2241e38a951402 0x3762e584070d12 0xf1c1c38157078d 0x5ce1c5824a82a7))) (q (q (w 0xb400b83c702a6 0x5cc22941538bbe 0x177c01680170112 0x25b444340178baa) (w 0x54c2f48017005b 0x46c0bf8ab2802f 0x5f623c86ce82a7 0x5fe29c861d0d9d)) (q (w 0x61601a803904ad 0x3c20686810569 0x12942fb81cd1402 0x1a241328501080e) (w 0x676372806a801f 0xdc01c8a790f91 0x2ea41d286d8806f 0x10820e6c6bf0d26)))) (q (q (q (w 0x17602e86e109b6 0x12aa041c0830331 0x10a42be420d8d62 0xae0af802a8427) (w 0x5a012c01b0049 0xd2c0134017824e 0x49e0fd81b8804f 0x5c20cfc46b033d)) (q (w 0x12cc18141718cb2 0x3f61f080fc8373 0x1de2046c3490119 0xafc0b4424187ba) (w 0x70634d81c082d3 0x59a02ec05d015d 0x1a2c23f40af8a72 0x9961d482aa82cf))) (q (q (w 0x1b5a133c065069d 0x14d40be42878d26 0xaae2bc836482fb 0xb0a15ac30d095d) (w 0x1a740ac42b99632 0x75635181d482b3 0x3e215ec7d306e5 0x13dc4bd40f999b2)) (q (w 0xb7e354806a8587 0x1aa178c50b00d5 0x24403542f38dce 0x106368804080d7) (w 0x1b1a048c6d10ac5 0x1b442b243038da2 0x52e0a580ac860b 0x2b2187c5470159))))) (q (q (q (q (w 0x32405640d181a2 0x6960d280ac8193 0x2b20d3c1a70159 0x384056414f829e) (w 0x35606a80ac81c3 0x2b203ac0750159 0x66c056407380e6 0x1e60a18078815b)) (q (w 0x50e07080cf0fc5 0xc6c42782dd0571 0xb762428a5c8337 0xc6606880e30fc5) (w 0x18f2191c4170865 0x1b6a198c54901de 0xcce35f8369165e 0xce615989f10eed))) (q (q (w 0xcee33686690181 0x66219ec38519e1 0x2d620ccca7301ea 0x12c460434983ea) (w 0x11c4120434f9132 0x17dc20382e486ab 0x125c2b5870685cb 0x10742a6849486cb)) (q (w 0xd021b4c8590ada 0xdec46243418fa6 0x39c18487ae86e7 0xc26069868d063e) (w 0x13b21cec48300f1 0x34c263863d0a1e 0x7e402b87af0852 0x1f7a105c45f0416)))) (q (q (q (w 0x24b41758c9108f2 0x3bc2a4820b0612 0x27b41b383770202 0x1a4c08d88f70746) (w 0x252105c04b126a 0xa5c0a842eb834e 0xbcc1bc820a82a3 0x231414b88db02a2)) (q (w 0x185c3bd870e8417 0x2b744e484790526 0xee62988c910022 0x5c1c5824b125a) (w 0x5e0fa81c310b6 0x70e14b82f311b5 0x5a0fac38b1891 0x1fc40fa81b70392))) (q (q (w 0xdcc624401791ee 0x100200bc01703f2 0x6c414d814f00e6 0x14c41b98a3905d2) (w 0x5c0e18309125a 0x82c456829711b6 0x5e14b88db0dd6 0xd020a7c2190e1d)) (q (w 0x6de35985290a9a 0xb2c10e8ca3172d 0x70e34c8455117a 0xcfa0e4c3bd1189) (w 0x28bc12541f584ca 0x1bc40fa825883f3 0x6ae0c781aa8417 0x14c41fa8a810416)))))) (q (q (q (q (q (w 0x242c02981f9125a 0x97c34c88f70fe2 0xd4442d8a39021a 0x236c1a288ad02a2) (w 0x216a0fcc017052e 0x5c0a8835115f2 0x24b2105c29711b6 0x2d441108c910132)) (q (w 0x7d40fc811b16d2 0x216c086825f0416 0x1a6451c815106a2 0x5c46d8345115a) (w 0x82c0e487f1052e 0xd4442d810d11ee 0x236c00b8345115a 0x39442d4099852e))) (q (q (w 0xd1445683510132 0x43414b88db002e 0x17a00bc29711b6 0x17c40d40998716) (w 0x5e462837b002e 0x39634b831b142d 0x436154834b07b1 0x4b200bc01706e1)) (q (w 0x4b633084b50726 0x2fba0a8c0d90fd9 0x7e63f681c98496 0x2764105c24b1101) (w 0xc4c3658666843b 0x1c459426593ea 0x7c414bc7ed000f 0xa741ce811c8597)))) (q (q (q (w 0x92c165411d81b6 0xe140e442cb83e2 0xc261c4887e8393 0xb440ce8bef026d) (w 0x4de09b88808627 0xdc60ce8cf10165 0xdc41c2805f14e5 0x1cc47443138626)) (q (w 0x440c1872886e7 0x15cc55e8a2f015e 0x306a008c537030e 0xeec2b98abd06aa) (w 0xdc407a81f88307 0x7e61b883850626 0xc4e0298b1d00cd 0x7c41d08a33119d))) (q (q (w 0x20240a883558a62 0x1fb406f88810712 0x22020a8c80906aa 0x1fb44d08059000e) (w 0x61c3c44355848e 0x6741aa81f886e3 0x1d40d9881286ab 0xe4e14d829d00e6)) (q (w 0xd540f88cf10495 0x7e40ce801702a2 0x7e65b8880282a3 0x1fb21aacc7f02a1) (w 0x5441aa80f50392 0x27ac0f740f58516 0x5600a8b2282a3 0x11a20e4c38702ad))))) (q (q (q (q (w 0x3d20f7c0cf01c2 0x2b417540f585e6 0x3ec084888e85d7 0x14d40e1410981de) (w 0xe76211849286ab 0x168432a8ba7032d 0xba406243bb95d6 0xdec18440c5834a)) (q (w 0x122c3b38b86877b 0x17c07f43d18c4a 0x6261a8818887e7 0x1bc0a480bb0279) (w 0x127c3c1870b0e42 0x47c5e381830c32 0xdec5f18a2f15f2 0x31540c3896b0a6e))) (q (q (w 0xea416c406f8bca 0x4f60e584548177 0xbd40ee87dd038d 0xc42d341498d26) (w 0x175c1db80e9073a 0x18c43054031802e 0x8ac36181be81d3 0x2a20c1cca301e6)) (q (w 0x13e0c7804f093a 0x1dda054c0bf023d 0xe8c1cf83670202 0x1c9409d8ae4837f) (w 0xcc209dc55f0e1e 0xe8c1bb89ed036a 0x1ffc48187b6836b 0x1acc64e8016838f)))) (q (q (q (w 0xe0c059422b81ea 0x8ac12588aa85b3 0x107c0da422b8392 0x33bc59083368663) (w 0x9d219bc7d11196 0x15e462e82210302 0xe2c11541818bae 0xae61d482b88457)) (q (w 0x8ae11586eb0515 0xe7634f8691150d 0xb2626c82c911ad 0xf62160c2c10081) (w 0x20fc21f816d02ea 0x5d618280f482db 0x259a1dbc7590719 0x13fc018857912ee))) (q (q (w 0x12c3ea888f0426 0x21f401989d7042a 0x17f403486ed025e 0x3d434980170742) (w 0x6c1ab822b05d2 0x221c11f805e8063 0x54c0188a3302a6 0xc60ba8531002e)) (q (w 0xba4019c059195d 0x64455c412f8456 0x3d4359822b0366 0x131c061816c8323) (w 0x6440e38429046e 0xd4415d80230946 0xba4401881703be 0x3d402583210456))))))))) (q (q (q (q (q (q (q (q (w 0x9fc3f341918bfa 0x4e41c68635044a 0x1d143ac815d0b8a 0xd040f98be70e4e) (w 0x15e42eb8c5d036e 0x2bc35986930456 0x5c2988bab01ea 0x6d41db81f28273)) (q (w 0x1f144478111036e 0xc8435986930456 0x2ba430980af0096 0x5c2988bab01ea) (w 0x1c3c33284648223 0x2c84533821504ee 0x77c251829d1632 0x32441fd859d0222))) (q (q (w 0x184c5d58add0272 0xdc412f80af0c22 0x5c2fe819115d2 0x8ac174853101ea) (w 0x240c3cd40af825e 0x18441c980e1019e 0x77c1a88ae906e2 0xc840578887101e)) (q (w 0x8ac174853101ea 0x248c3db40af825e 0x217403086690126 0xaec5bc834905da) (w 0x200c40281df06a2 0x195a049c5fd05d2 0x18d43288afb092e 0xd045f3815d0c5e)))) (q (q (q (w 0x184c30c8c5d1756 0x15e42eb8ab90c22 0x3d43598693002e 0x19a40b641118a62) (w 0x30c525831f1152 0x20bc11b8bad018e 0xaec48184a300c2 0x1efc43e81df06a2)) (q (w 0x14c42fe80930222 0x241a030c22b05d2 0xd042a4854f09d2 0x19bc55c86130c32) (w 0x10b45bc803f0cd2 0x2384450850f03be 0x2bc03088870fb6 0x1acc34980170456))) (q (q (w 0x5d4018812f0a62 0x5c51980f50106 0x54c0ba40318a62 0x171410d870e80c3) (w 0xfec5f381b70316 0x324430986190682 0x5c2bc85d71572 0x14c407a86b30d26)) (q (w 0x118c08e40938642 0x104c133805f1122 0x914109841f162a 0xba421384ff0126) (w 0x211406d87bd109a 0xc840ba822b00c2 0xc407a804b10ae 0x3bc64c8c78815f))))) (q (q (q (q (w 0x215c334854f19d6 0x211c5d6808d04ba 0x36c2488851015e 0x5c03088450262) (w 0x8ac0ba80f50d26 0x6d442440618062 0x12c0498857083e 0x124442887bd109a)) (q (w 0x24e00b80f50d26 0x85431282011355 0x5742e286b10c6a 0x153c2a98be710ae) (w 0x184c30c81b70682 0x5c2bc85d71572 0x14c407a86b30d26 0x3182057c7bd109a))) (q (q (w 0xc92061c20d1936 0x19b4224829b0c8a 0x2de4011802f0052 0x9141748b150f46) (w 0x107c061841f047a 0x18641a0854f10ae 0x211c0578ab90c26 0x62424888510126)) (q (w 0x1843ff8059108a 0xba4018884d0f7a 0x20c115853102ea 0x3d43598693002e) (w 0xbe1bd88be8047 0x72c0ae86d50659 0x6dc1a0845517ce 0x199c5748abd0c32)))) (q (q (q (w 0x1acc00b86930af2 0x3162018c2f501ea 0x1bbc31880f31476 0x27e42cf81db0482) (w 0xc429485350d9a 0x2fa434985790bae 0xc607a801705ea 0xb42030c1470fc5)) (q (w 0xb24459409393b2 0xdec5fc40af9136 0x1a341a8824b1352 0xcf412582d0818f) (w 0xd141e5844a8223 0x37c1de411d8d1a 0x2be057813281bf 0x335a097c6eb0679))) (q (q (w 0x4c634983a50c6a 0x1bac0f8812f0495 0x4bc1c08110825f 0xf4c07841118dd6) (w 0x1bac1158006825f 0x7c2003c1110106 0x1c08880830dd6 0xe8c1d38332800f)) (q (w 0x4b4269413993da 0x1fb2096c5e50b3a 0x44400381478dd6 0xb8c0528194800f) (w 0x1d5c2af872b0a9a 0x3d426580830eaa 0x6fa088c0070a62 0x1f5c088838d1966)))))) (q (q (q (q (q (w 0x184c26580830456 0x1f4c5d58ae90c32 0x1a4c00b86b30a62 0xcba0aec00701ea) (w 0x199407e8a0f029e 0x46c5d58b2109a2 0x1f4c57486190c26 0x2b742f2890d0d66)) (q (w 0x14c407a8693002e 0x5741bd8899000e 0x2d6a07ec11b02a6 0x1cb43c081951466) (w 0x40404b81f30b2a 0x6941ec838f0fde 0x2eac08d84cb0106 0x1acc29887d3002e))) (q (q (w 0xd3400380f50d26 0x230404688b8829f 0x53c1bd83090922 0xba407e834d196e) (w 0x2ba430c86130456 0x5c00386b30a62 0x1a046c0f50d26 0xcda011c4cb0046)) (q (w 0x184c30c8b4b15ba 0x2cc03b85e515d2 0x132c0418017011a 0x91c003853101ea) (w 0x153415e40778046 0x1fec11d89aa811b 0x3f635883070fde 0x53e0118caf02b9)))) (q (q (q (w 0x25c01e87ef0351 0x200c1c681cd08da 0x132c041822b195e 0x32442ce87d30222) (w 0x153c40b814f0d62 0x186430984910682 0x1ed435985e515d2 0x5c34980231756)) (q (w 0xf607a80070a62 0x2bec3ac81cd0719 0x6dc1a0867103e6 0x8ac16e8491025a) (w 0x184c35984cb0106 0x2eac2f28ae90c32 0x14c400b80f50d26 0x156a088c023000e))) (q (q (w 0x245c2ce87490372 0xe403d808104ae 0x20c01e8111006a 0x2ba430c86130996) (w 0x3d40118bab0bca 0xd60038531002e 0x2eac01a8011049a 0x8c0038531002e)) (q (w 0x44099403580ee 0x1dc01a80b31196 0x132c0418007002e 0x40a008c023048e) (w 0x1c6c37b821905fe 0xd653080168047 0x157a01cc3f31119 0x18643aa8751011a))))) (q (q (q (q (w 0x5c5748abd071a 0x1acc00386930456 0x18640df403d81ea 0x1a4c5748abd007a) (w 0x1de00b800701ea 0x1eda03dccaf03f1 0xe2040c0e301a2 0xe600888bf06ea)) (q (w 0xe601c80d900f5 0x86430483f70271 0x1ce40df8339120a 0x22fc17e83670662) (w 0xd403b85290a6a 0x3d402589290d26 0x443f280170bca 0x75201ac3c5000e))) (q (q (w 0x1c6428785490daa 0x2ec42138635067e 0xd411082750bb6 0xf1411580170bca) (w 0x97c02589290fca 0xe408d800701ea 0x1bbc2cf40358022 0x1de0088017032e)) (q (w 0x213c090818f0175 0x1dc03dc0f3023e 0x2a82041c00701ea 0x240c5c4408d8022) (w 0xd442a808d111a 0x9b205dc011114e 0x8540778549087a 0x19bc39c89ed06ee)))) (q (q (q (w 0x1f0c4d488bf0cd2 0x6240ef80e1019e 0xaa405d808d111a 0x12c494803510aa) (w 0x3d41158011114e 0x1b341dd4035800e 0x52433885290a6a 0xbec01b87d70fba)) (q (w 0x1c2f283c503ca 0x23607a8039002e 0x15ec37a81e70b41 0x3cc16d83c30c26) (w 0xe7c08084310432 0xd9c39c89ed06ee 0x97c2f2822b0746 0x3d43498017000e))) (q (q (w 0x2ec125887e8177 0x1c3a05dc039011a 0xf40ec85290a6a 0x1b7465180670c62) (w 0x8842ed81810076 0xf1402580bb1966 0xe400b80070bca 0x1f5c04680f50d26)) (q (w 0x76c041403b878a 0x47c22b884e8107 0x1fc0db80f30ab6 0x8ac5748abd0c32) (w 0x2fa41ba86b30d26 0x5c07a800705ea 0x1b3404183d4811b 0x97c04685290a6a))))))) (q (q (q (q (q (q (w 0x3d400b800717d2 0xea4427408385ea 0x3d400280f30306 0x186403f408d800e) (w 0x1acc1158ae9157a 0x5c07a800706ea 0x20c04681cf00ff 0x97c02586930022)) (q (w 0x3d400382f517d2 0x166c4e04083802e 0x23600b80f515d2 0x164c333807b07dd) (w 0x1a4c00889c103b6 0x2fa412f804b0d66 0x178c07a800705ea 0x20c0468529002e))) (q (q (w 0x89c312407b800e 0x3cc65184bb0d86 0x2ba455e807f0c32 0x440188be904be) (w 0x1a4c00385790cce 0xbd407a86b3002e 0x189431882868107 0x47c36182270ad2)) (q (w 0x76c1f780f31946 0x14a429a86cd13f2 0x15e401886670106 0x97c17a8be900f6) (w 0x1a4c00b80110096 0x1f5c07a80070d66 0xc601c83c5006e 0x1ce41bb82b305b5)))) (q (q (q (w 0x1ee07a800706ce 0x20e00b8abd007a 0x2e1c2d0802107f9 0x1d543b4855f0af6) (w 0x8600880170ea6 0x3cc3f381cb0e45 0x27b403d860903d6 0x1a4c00882fd06ce)) (q (w 0x3d4003825f0d66 0x1a443198cd680f7 0x157c20e8c75095a 0x1d543a880210ede) (w 0x1a4c115838d0ea6 0x3d4003825f0096 0x2ee00e8124811b 0x1ec29a86cd0119))) (q (q (w 0x23600380830a52 0x140dd87150ccd 0x8ac1fe85a503da 0x3d434980170022) (w 0x63c2b4839c81e7 0x1692081c00701ea 0x3cc081801f0176 0x1da4398855f0af6)) (q (w 0x1d4c3aa87510eb2 0x1acc008822b071a 0x1ec29a80f50096 0x178c00380830a52) (w 0x47a03dc017011a 0x42444340bb8396 0x32ec2b4824b023e 0x2342f1807b0c26))))) (q (q (q (q (w 0x1a4c04185290a6a 0x3d400380170d66 0xf1401c803b0062 0x265400e812280f7) (w 0x4420c801f02e2 0x175c07a80070096 0xc0437b8c39002e 0x40c05d866705fe)) (q (w 0x11542ad87690ede 0x3d435986930022 0x14d429480170af2 0x1ccc3aa401d800e) (w 0xd9c0de81ed071a 0x3a44fc82ab0b86 0x1a4c11586130c62 0x175c2bc80f50d66))) (q (q (w 0x40409e401f802e 0x18641d189ed11fa 0x7c00e8ae9007a 0xf14008807b0af2) (w 0xe401d80310d26 0x7607a8007002e 0x2a00fc24b0f89 0xec018801f003a)) (q (w 0xad4083400b806a 0x3d434982bf084a 0x29b4571401d8696 0x63c3f7810d015a) (w 0xd2c1158625012e 0x335a018c039000e 0x184c31880e906c6 0x15e407a86b30d26)))) (q (q (q (w 0x14d40184035802e 0xd40988b290a52 0x1a4c003884510fe 0x5e4086403b81ea) (w 0x1534080856f071e 0x1ee003822b01ea 0xec57486190062 0x21fc5948131006a)) (q (w 0x5c00f8845003a 0x3d435980070d26 0x76005822b0e2e 0x15242a7877f10ad) (w 0x7e428800701ea 0x153c2b480a907dd 0xc600380f50022 0x1c07a801f0681))) (q (q (w 0xdd403e8848803f 0xee01c801d0016 0x2a1c646863106fd 0x9942408031050e) (w 0x1b344fc82ab03b6 0xdd435985290a6a 0x15e434985d718ba 0xc600b80f5000e)) (q (w 0x15e40018c6d04c1 0x45416a89908007 0xa6c279804500ea 0x2fc0e984150242) (w 0x1433383150452 0xc03f82f90172 0xaf425f86b10a92 0x156c460873f0ede)))))) (q (q (q (q (q (w 0x1ec65b81f308aa 0x317417483750696 0x8ac2bc86930bae 0x1b3c30c8611157a) (w 0x1acc1e283210062 0x5c07a80070072 0x2c00e803b1536 0x402384588007)) (q (w 0x223c3bf88868003 0x159c20e8859000b 0x3d400385490a9e 0x1acc22a876f1976) (w 0x14d429480f50d26 0x28ac002401d800e 0x1c2a4854f0ad2 0x1cdc1d6403181ea))) (q (q (w 0x1d3c010875b00a6 0x5c2f2822b071a 0xf4405f8c8a8043 0x1c5bd801100ee) (w 0x285a01dc0170bca 0x24442454075817e 0x8b40a083ef04b2 0x59401d805300ea)) (q (w 0x32340108b2906c2 0x16840f38031150e 0x74309857b16f6 0x1acc00885290a6a) (w 0x1a4c00b80070bca 0x21a00ec7c501ea 0x14c1b4876f020a 0x153c2a6800508aa)))) (q (q (q (w 0x1c2f2822b0a92 0xc63e280f5002e 0xa1c64680a50899 0x2af43e986190062) (w 0x1c359801d0d9e 0x1f1407a8693002e 0x87c12489de803b 0xff42e282c3132a)) (q (w 0x17940088be7110e 0x152400b85790d26 0x3d4003854f111e 0x1d9439e80011456) (w 0x157c2ca845b0e3a 0x3d400385530a9e 0x335c15680208003 0x184c318803501d2))) (q (q (w 0x15e407a86930d66 0x1c29a8529002e 0x635880008043 0x3d42a78569111e) (w 0x2aa018c321000e 0x8ac0238b8f0e6e 0xee00b80070bca 0x15e42f286cd0b3d)) (q (w 0x1c640274075802e 0x90402987370c4a 0x323401d807100ea 0x16543848031150e) (w 0x4429485350042 0xf14190801d0d66 0x1c07a86930f8a 0x86115824b0072))))) (q (q (q (q (w 0x2bec447818f0001 0x1c07a854f0a9a 0xd92000c7c50642 0x15bc2b6842706de) (w 0x186409880010682 0x1b3c55e803d0c22 0x1f1400e82e90042 0x91c3598321078a)) (q (w 0x1a4c01c8017000e 0x6115824b01ea 0x5c2f286cd091d 0x2e3c15386dc803b) (w 0x1fc30c81630c4a 0x1b3c55e87d30ce2 0xdd40c2801d0043 0x179400081e505f6))) (q (q (w 0x2c19083c50006 0xe40038693002e 0xa8a000c0f50d66 0x744141864900e6) (w 0xd245e180fd066a 0x38406787c30462 0xc1c0ef866d0cd2 0xd2c15480110762)) (q (w 0x46c45f84cd0456 0x44000800b0072 0xa9401a88bc8007 0x69c594809502d2) (w 0x3c409788bf015a 0x1f9408d85290a6a 0x3d43498039000e 0x444468307068a)))) (q (q (q (w 0x74c039829a8063 0x3d415281cd0ff6 0x2af445e40358456 0x1acc36786190fa6) (w 0x5c07a8693000e 0x153460e81008077 0x184449480350076 0xc4367803d196e)) (q (w 0x22341a2830705d2 0x1acc005822b078a 0xc42a8c870fca 0xe400380010022) (w 0x82018c0f50d26 0x79417d801d06ea 0xc42a8c870062 0x4435980010fca))) (q (q (w 0x5c0058321078a 0xe400380f50d26 0xe12581068003 0x69c3f787910129) (w 0x22d2005c2bf015a 0xf8c1f080f505ee 0x23ac125801d9106 0x1fb2000c0010022)) (q (w 0x2fb400080110416 0x400887ed0496 0x8400089d88043 0x152406380048003) (w 0x2d74608897d003e 0x15cc57484750c26 0x1acc3498017030e 0x4003853701ea)))))))) (q (q (q (q (q (q (w 0x200c481844a800b 0x31c423401f8ffe 0x3044024802190fa 0x2ba424c861316ba) (w 0x7c0c380050ae6 0x14dc07a86b3002e 0x1ba002c001000e 0x1c00080110456)) (q (w 0xc6403801f802e 0x16000800506f6 0x1c0008187049d 0x15cc4b5852b0092) (w 0x429b86b3030e 0x1a4c2bc800718ba 0xd600b85d701ea 0xd43ff80c71005))) (q (q (w 0x184c30c80310042 0x5c002837b15d2 0x4003853701ea 0x3044295825a800b) (w 0x2ba42b986130c32 0x1f9440a88a7030e 0x1acc00b8011000a 0x4003853701ea)) (q (w 0xef2002c001067a 0x7c000822b0e2e 0x4744014007800a 0x161158005000e) (w 0x160028cf10001 0x1e0008011005d 0xe240004005800a 0x37c0004005800a)))) (q (q (q (w 0x1adc5b54005800a 0x5e1a6810f019a 0x2002c005000d 0x1a4c39a4001870a) (w 0x1e000800501ea 0x34c07383cb07b5 0x1c00e83450d1a 0x8ac465801111d6)) (q (w 0x1644000c001000a 0x106c1e48844800b 0x2112003c00102be 0x98c43f4011862e) (w 0x4c025888f0852 0xbcc37580010112 0xf24000401d90fa 0x92c010c38b003f))) (q (q (w 0xb4200ec01d005f 0x21fa00ec01d005e 0x7ec08540318542 0xe61c180d6806b) (w 0xafc013834b00b9 0x8540b740278002 0x17a41f680670866 0x221c35381d300a6)) (q (w 0x1a241e3815f02d6 0x400988030112 0x211415f81570077 0xf60008689004e) (w 0xa1c3178013013d 0x153c35980890842 0x372024c001111e 0xafc190804904f6))))) (q (q (q (q (w 0x1a2400b811b004e 0xf417986eb0002 0xec0034017803a 0x5aa003c3d7057e) (w 0x1c0008689006a 0x5c1eb801d002e 0x5e3448000800f 0x200ec5fb0001)) (q (w 0x10140004027880e 0xee3458000806b 0x201ec2070001 0x57c00040498bf2) (w 0x19e2298000809f 0x2037c5890001 0x16cc00040718b6a 0x1de2d6800080eb))) (q (q (w 0x203dc5ab0001 0x141ff407d881e 0x20e205800080ff 0x2043c5f70001) (w 0x7f4000408d8b52 0x2961088000812f 0x263a054c5b10001 0xabc00040ab800a)) (q (w 0x2ee16780008173 0x205fca070001 0x71400040c79492 0x35e2ab8000819b) (w 0x206ec0050b31 0x30fc00040df85c2 0x3ce570800081d3 0x207ac9a70001)))) (q (q (q (w 0x271400040fd94be 0x40e63380008203 0x2082c35b0001 0x279400041079952) (w 0x42e0d180008213 0x2088c3950001 0x2ffc000411582ce 0x47e1df8000823b)) (q (w 0x2090cb910001 0x17cc000405b80b6 0x4e00980008247 0x2096c3cd0001) (w 0x17d4000412f8b1e 0x4f62f580008273 0x2044c0890001 0x2424000400d801a))) (q (q (w 0x5762048000829f 0x23a0afc42b0001 0x174000408f800a 0x58e16b800080bb) (w 0x20b2c1fb0001 0xac00041678722 0x5a61fc80008057 0x20b6c2030001)) (q (w 0xfc400040f781ee 0x5c6107800082df 0x2093c1270001 0x11cc0004175833e) (w 0x5ae0b580008303 0x20c1c4770001 0xa040004185859a 0x3e00780008317)))))) (q (q (q (q (q (w 0x682072c00501c9 0xb940004005800a 0x647a80008323 0xd14183838b02c5) (w 0x39c0698060832b 0xafc1a3805c80c3 0x1e017800680bb 0x1ec445838901a1)) (q (w 0x5940098089009e 0xbe003801702d6 0x1a0b5c7e90629 0x2efa003c02f070e) (w 0x26c402402f8bd2 0xf7c01788e08137 0x3444c8419787ba 0x85c42340d186ea))) (q (q (w 0xc6018887c833f 0x4f20d0c16f0019 0x224122841f0d92 0x4c08e41a38852) (w 0x69e0448007023b 0x118404481a30239 0x5aa08ec1a1000e 0xa640d3813d03a6)) (q (w 0x4f6230811d823a 0xa742088a19025d 0x5bc15481690536 0xa720b5c46b000e) (w 0x4bc364846305d2 0x6860448245083e 0x3340d1c4110535 0x4c1748a27034f)))) (q (q (q (w 0x143c01887e9000e 0x19bc334816b0342 0x2e2018c007027a 0x104450c833b0876) (w 0xaa40b4829b053a 0x11ac003842502de 0x118c04681288173 0x52c14d8437053e)) (q (w 0x2b416980910a46 0x2e40cf838901e2 0x19a433780310532 0x1c2358089027a) (w 0x234335811c811b 0x13c046c1c908c2 0x1c046861104fa 0xa645608aa0811b))) (q (q (w 0x23400383c50062 0x23429281b10392 0x22400982628063 0x23643f887d0852) (w 0x694048c0091541 0x2b604680070712 0xdd41a740318062 0xc601880b98532)) (q (w 0x2d408ec3870119 0x68c0b440318062 0x4f6003816f0552 0xa7401a860d0511) (w 0xd60b782a902d2 0xb1401a80150271 0x22412285ff025e 0x52200ac0070062))))) (w 0x201c44c884915f2 0x2a84298837515ba 0x23434980370e6a 0x560038015027a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15234908292),(1,117108860420124),(2,29319587369415102032977926),(3,1744998),(4,869282694717415468),(5,7121267470700303400988),(6,1099008062793220198),(7,14295834720),(8,756650920376598556),(9,1908838),(10,39216587071619671290265192180440899628),(11,2007253),(12,128657491853475),(13,106115154387097),(14,15638012073),(15,12147540012),(16,12147539997),(17,65965332828105317152397008694216278020),(18,8560190076241860485289),(19,14295834821),(21,16577273900),(22,13423247432),(23,328801260268757017),(24,66195809886867495953678433),(25,435800836588650404129039286312),(27,12214247431),(28,105564391350317),(29,2007221),(30,12148088997),(31,13423403111),(32,1076488965479981159),(33,60480052191273),(36,1908905),(37,69825498636343),(39,1941548),(40,136200170558174712865529352214260090995041693040082968),(42,57728051781671),(43,56628808704041),(44,435784213415814263568765091865),(45,8560158546095726796933),(46,9002911928513197318246),(47,12147957788),(48,117110874742946),(51,127558516908076),(53,16040050790),(54,900803498022609028),(55,1859747),(56,129757942939812),(57,79724055724060),(58,1099008066618687652),(59,1099008067021586596),(60,918813498284212253),(61,1099008067021586628),(62,14295801989),(63,1459208065542299652),(64,959355791272542232),(65,13490495621),(66,119989909369802270039154694),(67,1908937),(68,1859686),(69,7315562573),(71,128105185615924),(72,954869234612477996),(73,1573044),(74,11678236816),(75,12148056227),(76,12147957805),(77,7896026202251276853272),(78,17281262133321416560663844531669762054),(79,9076870068534930620518),(80,14228553812),(82,12148056197),(83,900819436108480536),(84,1099005867595432100),(85,128106594992180),(86,532372554278935498948669653036),(87,527422910110922191573818802240),(88,8781713156152967176329),(89,864783493941952540),(90,7896026217644439642157),(91,572010484829044758),(92,963870387896049761),(93,101166412267564),(94,117660630548566),(95,1044959372659466373),(96,9076843043636752203878),(97,64987068543702453739053174),(98,58336315882933569058078748),(99,106115020243113),(100,10268860444),(102,127556503502892),(103,12147908636),(104,959355789930569756),(106,10268745756),(107,869295345543512092),(108,14295441436),(110,4021867639112307589164),(111,1044942878038990892),(112,12147793948),(113,14295277596),(114,115706971999730734210699116006133125398532),(116,12953395245),(117,255041340201673087950111580166),(118,7896161326732772384852),(120,116558971207721),(121,9003056044251096096901),(122,12349513891),(123,905329639316201516),(124,160630891546948053090477305826039398866960),(126,1099002564898988117),(127,815235101075144728),(128,1044959372659728548),(129,135805525622948),(130,129204428759084),(131,106115020169382),(132,129757942816931),(133,99516876472360),(134,7121298996997743968300),(136,86870814924844),(138,8560307180278673481892),(139,74356907868128918665347224),(140,74356833941526190629372056),(142,7932919705791858786349),(143,13154721836),(144,1099008064605159587),(145,134156257624166),(147,824256600089059372),(148,9076870068534930358374),(149,869299193029853337),(150,8560118013149794607267),(151,118210990227558),(152,69825901060143),(153,12886147096),(154,69826236817437),(155,864790095776718912),(156,7933005275287042408550),(157,9683451996559799469002466911959482389316124065796),(158,8707764028830596775980),(159,14295670849),(160,14499438098204019703812),(161,864790645129609244),(162,1967626492089252924174547663650822),(163,14227865684),(166,9076897086833958805682),(167,124259109773476),(168,574461911225524617121948041319),(169,106113140432949),(171,12080021549),(172,38386973832974675795443718),(173,9076766475296261193824),(174,8560118009301034016901),(175,99517145047084),(177,101167217917996),(178,11074297900),(179,1044952225296973868),(180,1062957275541192748),(182,12148056108),(183,11342749740),(184,11074052140),(185,14295670829),(186,129203556155436),(189,61026586763311),(190,67076719484997),(191,67075914178605),(192,73752813807609391480578133),(193,134156190556324),(194,968384433085423718),(196,869296445055574056),(197,9224471033375448555683),(198,10201243713),(200,117111478722604),(201,810732051203784732),(202,106115154485277),(203,109955659407385),(204,14228324417),(205,130679396326815999583879968111309306855428),(206,1032288),(207,7896026211047369875496),(209,71334445677578613339488300),(210,106113677860892),(211,71335183601386406517440556),(213,436899746288967697),(214,74356059173768744743911568),(215,74356870965626973914816608),(217,100067035111527),(219,2576158205553146791593502254317574),(224,572013784169455703),(225,1182081069105477190845462718329846433241571334),(228,1474605),(230,4685941401522220113956),(234,549710667369536414716009046057),(238,30240126869539),(240,73752592536779440232890396),(244,4990047234985534171455083749498965),(247,129204764295196),(248,12886376512),(250,2576158192857875969968924962979846),(251,3837107435809244585992),(255,11879653420),(258,21103887997606946652363135228766781446),(260,11601985130493209167369583337635347600329226190854),(270,117110873784348),(279,490932494578032665),(281,968384432145981542),(284,100616656707686),(287,13422362653),(289,65289927228437015951573145),(290,15638012006),(293,14295670812),(294,10200784920),(296,70122383470058209267867673),(298,15906480172),(303,572010482681241625),(308,3800421122591875735577),(309,105565196386349),(312,12886376493),(313,954873085051469896),(316,954868685393428505),(321,96218744381484),(322,98967321157672),(325,1572909),(326,116560312827949),(327,3837251554846148182041),(328,15906725932),(331,954868686266040364),(333,1062946280089681964),(334,1062946280492531756),(337,8707917141872414392364),(340,106114751733804),(346,4990047222293879285499063180378214),(347,7932969247040450404496),(348,2576103723496442588155909803024406),(351,16577388646),(352,1076488965278654567),(355,3837386664484236722211),(357,105557411594268),(364,864783493941796892),(367,16577650814),(371,121510733455388),(372,12953460780),(373,106114550341660),(374,70125113998062017867710609),(376,16576921702),(377,1581182),(385,138004414546047),(386,12885942369),(391,121510330736668),(393,4989943235028162985840326029344793),(396,959372284618342428),(397,163424709612943488351884935172),(398,10804731912),(401,3837386685926861209608),(403,160630559239959003430020217225846764732422),(404,69826371133527),(415,19344621101943064459608070),(426,1182081069105538072736594773331765972170907654),(437,490949537008263206),(438,810731501515186228),(441,60755016410209124541104156),(446,12080128045),(459,968382783817932895),(461,572024229798092847),(476,2109610784839503927576969689112582),(478,1474589),(480,815240603264761988),(485,1098979476296196140),(487,163424709612975018497682907140),(498,108312768168068),(499,109412279795844),(500,116009349562500),(501,124805442584708),(506,50583239729157),(530,15637749862),(532,16577650790),(535,64987179224166896868991112),(544,1783450743219552262),(549,117110136389656),(558,55617339782617703566205001),(563,120407396073604),(567,954868686333870134),(576,4686022498754461163545),(580,869294787197820956),(581,1765436344710070278),(592,29017208385589903601303558),(612,6510272597),(632,1841997538375368710),(634,119311441764448),(646,977398780306587745),(661,572010485097168925),(685,1769972933713297474),(742,109962437927015),(748,69826907758642),(767,8781695138458540515430),(786,262470491963644309505084358662),(800,94019519832167),(815,1044943977483362406),(824,31435650392684366317953041),(831,391851654649405465),(840,14462819345579271913478),(855,2393487760056462351299445629517828),(866,237703832053155936910962720774),(868,609136625364764877852272533606),(885,1581152),(889,423386199433338905),(891,14647012050793696116740),(902,210465826642909663278395498505),(943,980480551227206587906200436742),(945,89070240825351),(973,900808995714924616),(977,756693807639068712),(987,729666712316706840),(991,905329640255856742),(1001,4686022498754461663263),(1002,810737003167514676),(1003,100059853537308),(1006,30240126869509),(1012,12214247475),(1013,53331481927712),(1014,14228652116),(1015,106115691372688),(1018,75566940622974765004636292),(1019,108314177724548),(1030,1053962173800874068),(1068,360328107062009881),(1093,108312969625746),(1109,14227767341),(1117,55617339782617703767531593),(1144,968391031162069145),(1165,100067638255670),(1177,9002875898615861289024),(1193,7379512870086615040028),(1206,13422362677),(1209,5839167517),(1236,1098979476296245411),(1244,8560081976655387877385),(1245,34088551882790),(1248,3691421732),(1252,7248511061),(1258,463924643527991334),(1278,14362001461),(1282,69825498636350),(1301,40134926139417),(1303,436889298781052953),(1311,50583374045252),(1313,109413689352324),(1314,99516674498588),(1326,50583239565348),(1351,609131789255712046175146475545),(1352,12885426229),(1356,67626139820100),(1357,11274723368),(1371,463904850171043881),(1372,67077457846357),(1379,328789163828871193),(1384,83018027180057),(1390,6174711827),(1396,8523710556),(1404,53329065615377),(1420,204807),(1428,572022030372134943),(1432,572024230804463647),(1448,3837233542096906035205),(1453,101553347930352102320373776),(1454,2147688455),(1460,468400752277372933),(1462,436899746758762513),(1463,35736879570961),(1468,1098984424232886436),(1476,954862637677183004),(1478,468400752277348360),(1491,100063477383175),(1493,6174711875),(1516,572024229194113079),(1527,1474625),(1529,1253441),(1534,11990680904179520684036),(1543,968374536876777616),(1544,53332622417945),(1545,117108860469276),(1557,99517815881786),(1578,53331682893849),(1583,436900845800652817),(1594,3837359656632313913361),(1595,463901001746030614),(1596,74356059205296692592320662),(1599,532504),(1608,6510256196),(1617,531454995149824019),(1623,10200981528),(1638,117655663714311),(1641,7416487432919978786868),(1642,88515585318937),(1643,69826908110910),(1656,12885426205),(1662,963840147165290563),(1667,21103746035596512866925192324785225734)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479892 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa4457485311019 0x1c00a861104aa 0x5605c80ad0062 0x1a4417f82230655) (w 0xc62ad86250276 0x1c201ac11d0029 0xd405a408d87da 0xbc4824015802a)) (q (w 0x4e41f68011082a 0x1ec1c5803d0d92 0x4c03381230212 0xec1888089102a) (w 0x460038429002a 0xec044816d01f9 0x1ec067888a806b 0xe2c00981230212))) (q (q (w 0xec0448011006a 0xf9403a4011802a 0x26401d816d01b6 0x1ee1a980cb01ea) (w 0x4600a80890022 0x3601d803d0019 0x2ae400988ab00cd 0x5400380890d66)) (q (w 0xc2008c0110c22 0x154129804d008e 0x8bc45481b70386 0xde414a82930c2e) (w 0xd4264838b02fe 0x1f4c6668cfd0136 0x340cf86930d66 0x3b42988ae90c22)))) (q (q (q (w 0x2ba4308807b000e 0x22400880ed0a62 0x3242008c015000e 0x2ae4308816907da) (w 0x220409b86b3070e 0x5600387ed17de 0x18440068039003e 0x1c3f686b31572)) (q (w 0x460088031802a 0x75c07283a90d5d 0x97c3ee89c115f2 0xbca01ac2f50d26) (w 0x3cc1f240118022 0xec06380f50616 0x2a6455c403986a2 0x1dc1f686110a62))) (q (q (w 0x4404940478152 0x1fb4044804680ab 0x44212803d000e 0x15203dc0550076) (w 0x4c0944055803e 0x1ae178808900d6 0x15403d801105b1 0x441c580548023)) (q (w 0x9442aa82b88023 0x1baa02ac0fb0de6 0xdb4440407b8022 0x1ee03d80928133) (w 0x4f204dc0c90fa9 0x69a056cae90c22 0x4c17480b5809e 0x8cc46b40b9800e))))) (q (q (q (q (w 0x24cc099814300aa 0x1fb4212803b0706 0x1c0448115000e 0x7e00f803d084a) (w 0x7c44d8bf308dd 0x2a400880070072 0xec01e8089084a 0x4d40a3401f80f6)) (q (w 0x7c003800d0c22 0x31fa006c07b0022 0x50a00fc84b04f2 0x17c0cc835d01ea) (w 0x1ec00686eb000e 0x67403d80210022 0x234648400d8022 0x20c0b880708023))) (q (q (w 0x1f541cb86d680ab 0x334c2ff865f0c5e 0x1ee1228089111e 0x5e457c808b16b5) (w 0x201c04280f10f0a 0x1ec1ba88490f9a 0x2eac0f4861100aa 0x14c43598ab90392)) (q (w 0x109c15f80890142 0x3400a87bf048a 0x28203dc693000e 0x19c419f4083800e) (w 0x2e40e98ac7039a 0x211443f88870bd2 0x2b40cc87c51006 0x1acc29887d30392)))) (q (q (q (w 0x3c2042c0070d26 0x21244038053063a 0x2b404283751172 0x20c29880070392) (w 0x2a6a00ac01500f6 0x2cc4362407b81e2 0x1a4c56383130146 0x7c400a86ea8107)) (q (w 0xbcc00ac0070332 0x23613c87fe810b 0x2fbc059823900d5 0x6740428015001a) (w 0x1fb404c8389002a 0x223a00ac007010a 0xafc044818503d2 0x1c44686b3048a))) (q (q (w 0x1ae3758015001a 0x3bc63c80d51485 0x281420a838f016e 0x24a4194862f013e) (w 0x3415f80070112 0x54c122800d030a 0xbcc375806b002a 0x2e40b8809a80d7)) (q (w 0x4c15a887f06f2 0x34359834d057e 0x1ae349806b002a 0xe1c0d280070121) (w 0xef4179806b002a 0x2fbc05940158126 0x119c18187f480d7 0x3d406780e103de)))))) (q (q (q (q (q (w 0xc1c01d82bf068a 0x3400a8031010b 0xd1c09781188063 0xec15f823900ba) (w 0xa2c033405d860e 0x24612280850112 0xac405481d30105 0xbc66b83ed071e)) (q (w 0x30409484150c5e 0x4c033828f042a 0xc1c01d82bf0112 0x9cc2f486b30d26) (w 0xc402e801f0122 0x66404281330fa2 0x17c00a800d000e 0x3c40854013802a))) (q (q (w 0x1c0058b79019e 0x634059400b8076 0x17400580070fda 0x4c0ce800d002a) (w 0x54010801500be 0x38c0688002800f 0x211402b887e8017 0x53a006c00710fa)) (q (w 0x32009c06f02ca 0xc9c5024015870e 0x7e00386950382 0x402010c3751825) (w 0x55c03781650156 0xbc1c38012805f 0xeba005c24b0016 0x1d7412c875f0c62)))) (q (q (q (w 0x50437b804d031e 0x328c0bd81610636 0x8840218ab718ee 0x1a542ef87dd03ba) (w 0x2c0504013800e 0x7401c80de805f 0x229c02b88550312 0x22ac00388bf01ae)) (q (w 0x2112005c00b005e 0x220c3e2880301d6 0xbe1c3800710fa 0x1ae455c86110021) (w 0xcc0b7801d10fe 0x461548247078a 0x4e40380131091 0x2e9c5d583751132))) (q (q (w 0x1a54298800d0fd2 0x2c1e28011000e 0x44074802e8023 0xbac08640118016) (w 0x9b417682350fde 0x74154816f0696 0x303c14187d4803b 0x1fbc44783430226)) (q (w 0x1fdc3208073147e 0xa6c02a810307da 0xba404380cd053a 0x1fa017c007003a) (w 0x32440458b510ed6 0x4c4594833f09e2 0xbc0e9867105e6 0x177c35c8ab90c22))))) (q (q (q (q (w 0x1f14401884510fe 0x14c400e8427078a 0x1fa017c0070d2a 0x22c0f181d717fa) (w 0x1f3452e89c91922 0xbc56e83751092 0x7421385311756 0x55c008c0110016)) (q (w 0x3f2008c011070e 0x5b401d80e10002 0x1541f2401d819e 0x13c043810900e2) (w 0x3841f5402f82da 0xba018c0cf00de 0xc4023402f819e 0x1d8c07540338076))) (q (q (w 0x1c05280970216 0x21c3eb8033019e 0x14c45d5802f078a 0xe60178379100e) (w 0x272414982c70771 0x42c3db87630bbe 0x3d40e980a5148a 0xe41a28b79019e)) (q (w 0x1c01d8531005e 0x282005c00b0022 0xbbc0a8401181b2 0x21c1ab80690256) (w 0x24006402f800e 0x260d2801101ee 0xba41ec83730fdd 0x24005834d034a)))) (q (q (q (w 0xbc14240098016 0xdac574402f834a 0x5201cc0070bbe 0x6b200ac02f048e) (w 0x10bc27f80650486 0xbe1a686b1021e 0x1f14447815905e5 0x46c00a802f070e)) (q (w 0x2c0088009034a 0x26375800b00be 0xec5bc80cf0215 0x461de80088017) (w 0x5b4308812107cd 0x1141c58ae9088e 0x125c547812505be 0xec29b81870ae6))) (q (q (w 0x13dc25f80e7004e 0x25c0a7401581a6 0x34c00080150896 0x6008800901ce) (w 0x226445a87cd0009 0x934002c37b117e 0x440ca80010012 0xe2c0c840018012)) (q (w 0x1200ac0110012 0x205a002c009032a 0x24002881512e6 0x60088001002a) (w 0x32002c1650241 0x36c1e040098712 0x561a980cb01ea 0xd4c06d8c2b02c5))))))) (q (q (q (q (q (q (w 0x400a8010804f 0x1b413740018dd6 0x1f414e80730366 0x13c08f816f0536) (w 0x4600382ef0002 0xb0200ac08f02ae 0x5bc328829d0306 0x31541c58497009e)) (q (w 0x23c00b8803002a 0x1e200ac00705de 0x59c14d80bb00c6 0x2ba41c5861102de) (w 0xd5c0ae80d90a6e 0x5604782ef002a 0x5402483870021 0x5ba008c0150712))) (q (q (w 0x26ec10a826d070e 0xf143eb812b071e 0xbbc02481a506ae 0xa740d9826c805f) (w 0x11e003804f02de 0x46008802f0029 0x4600883890029 0x560b780490169)) (q (w 0xa34017c0010552 0xdd400940118022 0xdc1e287d7078a 0x1c34d84890bb2) (w 0x18d4683400d801a 0x200c0218c551822 0x1f14422887d110e 0x41c480071106)))) (q (q (q (w 0x1892006c011001a 0x14a429a809d18be 0x1b541d583a90c62 0x2adc110804300a2) (w 0x23ac453885505ea 0x64c01b80d9120a 0x1a6c00083c50b9a 0x1c006811b0022)) (q (w 0xada004c0110012 0x1f5402d80bf0d06 0x221c45d888f0186 0x4b434d8001007e) (w 0x1c024834b05de 0x1b402080b0801b 0x2ec027818300fa 0x1c00b816f023e))) (q (q (w 0x1241778025070e 0x400d800d0696 0xe1c00a400d8012 0x400682ef111a) (w 0x1bc0b28076801b 0x25460781768023 0x1cc290814d0fde 0x49c14d830305d6)) (q (w 0xc340b2818b020a 0x1ac4001801380de 0x3e2001c017097e 0x153c63a817d0c62) (w 0x223c20b83230652 0x220c43f81310006 0x444386b31006 0xba402780070d36))))) (q (q (q (q (w 0x8bc5744003877a 0x28ac2408208802b 0x14a4359869b15f2 0x87c00a80070a6a) (w 0x17340298003051e 0x1f144438803108a 0xe00380011106 0x13c17480170025)) (q (w 0x4e01086b1097e 0x230200ac01703c1 0x2c6457c8375003e 0x2540aa8caf078a) (w 0x41409382a300e6 0xc840718015061a 0x4286804f05d2 0x6e00088b8802b))) (q (q (w 0x1f3420b8c75003d 0x1f4c00d800713fa 0x1a6c1e286b306ea 0x20429280070642) (w 0x6c08280188037 0x4c00a830f05ce 0x42e682e91536 0x1c004800d0006)) (q (w 0x3400480030712 0x340048003070e 0x221c45d888e8007 0x28144fe400d800e) (w 0x69417483d9071e 0x401f88f1069a 0x23c40068389000e 0x1c000834d007e)))) (q (q (q (w 0x23c41c3800c8027 0x1c000834d007e 0x28400480030026 0xcfc5c681408007) (w 0x14c43f81310916 0x132c1e2802f108a 0x1acc3e987c51106 0x17740d583f515ba)) (q (w 0x221c40185310d36 0x55c00380030002 0x4e000896c8013 0x1ec4038cd51091) (w 0xbc00984cb06ea 0xe1c00480030996 0x1fac06e40098012 0x14c43e98205013a))) (q (q (w 0x4e003869b0d66 0x7d42208b690045 0x10c31a82210d36 0x12745b64015800e) (w 0x18c40098add002a 0x12c02182210c6a 0x2ba43e2888310fa 0x1acc29885dd0fa6)) (q (w 0x4e00388450d36 0x4441f481750545 0xecc1da84f300e6 0x5141ec85490fde) (w 0x21fc1bd8131034a 0x34061810f0d62 0xba40178013069a 0x1f1408d803f078a)))))) (q (q (q (q (q (w 0x1f4c57486110996 0x1acc2988001110e 0x360ab80070d36 0x341e283890189) (w 0x341c380030012 0x1bac17980090006 0x260cb880a8007 0x1d2006cad102b5)) (q (w 0x33c4a940138346 0xec00083511352 0x7448240158006 0x6600080030496) (w 0x6401c852906a9 0x1734021863104be 0x214411087db11c2 0x29c0038001002a))) (q (q (w 0x8fa00ac0030002 0x445080150002 0x2e241f28180802b 0xc7c12580e10d06) (w 0xec06780f50216 0x41c3d140198006 0xa6c18581b30052 0xba41e58163053a)) (q (w 0xc01d816d009e 0x62400c838b000e 0x4a00cc6b30006 0x4125804f05d2) (w 0xc018816d0076 0x14c414780fe8027 0x88400a85e10072 0xc1e287d70026)))) (q (q (q (w 0x1892009c0070032 0x2d740d587eb0a56 0x18c431a8537030e 0x240218807000e) (w 0x14dc3e9837b0002 0x26003869b0d66 0x640048a2f1009 0x17c004c0150026)) (q (w 0xdec01340138006 0x4c004838b0006 0x17c00140098dd6 0x2600482f28027) (w 0x1edc3cd822f1571 0x2de407a80a51712 0x4125800b019e 0xc1c1a281630076))) (q (q (w 0x1acc1c580030012 0x24183834502c6 0xe2c00940018006 0xc1c1a281630002) (w 0x1bac17980030012 0x45a001c3050003 0x13d4007803f0056 0xc1388007097e)) (q (w 0x11419140098002 0x1c08f80bb07da 0xd6400480bd04e2 0xc007802d0bba) (w 0x7c2004c0070002 0x15240ea400b8002 0x246c5ec88450732 0x1acc27a800b0702))))) (q (q (q (q (w 0x9a4440400b800e 0x4003889b1096 0x246c1cc867e8027 0x2c05e84170026) (w 0x3c01685dd0012 0x400381330006 0xd40ff80588013 0x232c1c3838900d6)) (q (w 0x2e00087ed0fa2 0x4e02481ff008d 0x66c1e7870d03ed 0x1f740ee86350756) (w 0x10c11085df156e 0xc540058013011a 0x232c1ac8389070e 0x26423782f50332))) (q (q (w 0x1c00487ed0266 0x413540098002 0xc8c4dc89d48017 0xf942bb81af017a) (w 0x441f6807d00ee 0x47c015816f03fe 0x177401f8017009e 0x1c024800f005a)) (q (w 0x413580118002 0xc004801106fa 0x36358800c8023 0xe2400280010631) (w 0xfb41c38017009e 0x14c00680bd0646 0x177401f88811096 0x4003800f005a)))) (q (q (q (w 0x11c45b784a0800b 0x117419188590aaa 0x14c00680bd082e 0xe041cd87c5108a) (w 0x1774008835f000a 0xc007803f005a 0x1c00481330d66 0x2a4404c40058002)) (q (w 0x400287ed0332 0x140af8060800b 0x2600281730002 0x235a008c001015d) (w 0x4841f68323001a 0x14c2ee803b00c2 0x13c00880070002 0x233c01f800502da))) (q (q (w 0x212c0018133001e 0x5cc00380010012 0x4fc0024003800a 0x414b40038006) (w 0xc0cc80050516 0x410e40038002 0x33c400082ca800b 0xe2c00240078002)) (q (w 0xf40194005800e 0x405980490016 0x143f680070716 0xe001819d0002) (w 0xa002c24b17de 0xc0cc8005070a 0x1600080928007 0xa000c0011165)))))))) (q (w 0xdec001c00500be 0xe1400140018002 0x2 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h28 h30 h44 h56 h58 h60 h62 h64 h74 h93 h120 h126 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u94 := (R u30 Z1500 30)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479892 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3941,(R u1 Z5 1),(R u1 Z5 1)⟩,Z902,Z1737,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z312 7),Z4019,(R u7 Z312 7),(R u7 Z312 7)⟩,(R Z1047 u5 5),(R u101 Z1938 101),(R u121 Z2942 121)⟩,⟨⟨Z514,Z4102,Z514,Z514⟩,(R u57 Z1251 57),Z2260,Z3328⟩,⟨Z768,(R u62 (R u30 Z1513 30) 62),(R u57 Z2503 57),Z3689⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,Z1813,(R u120 Z2780 120)⟩,⟨⟨(R u7 Z341 7),Z4038,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1127 u94 94),(R Z2035 u56 56),(R u57 Z3013 57)⟩,⟨⟨(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),Z4122,(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z570 u10 10) u28 28) u44 44) u140 140)⟩,Z1341,(R u101 Z2322 101),Z3443⟩,⟨Z794,Z1565,(R (R Z2563 u58 58) u178 178),Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3979,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z1857,Z2858⟩,⟨⟨(R (R Z410 u10 10) u137 137),(R Z4057 u93 93),(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u57 Z3123 57)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4153,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,Z1392,Z2362,Z3519⟩,⟨(R Z833 u145 145),(R Z1603 u93 93),(R Z2615 u179 179),Z3901⟩⟩,⟨⟨⟨Z183,Z3999,Z183,Z183⟩,Z1000,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨(R u74 Z483 74),Z4079,(R u74 Z483 74),(R u74 Z483 74)⟩,Z1219,(R (R Z2191 u44 44) u171 171),(R u128 Z3247 128)⟩,⟨(R u7 Z722 7),(R u30 Z1448 30),Z2432,Z3612⟩,⟨Z877,(R u37 (R u1 Z1677 1) 37),Z2657,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3945,(R u65 Z19 65),(R u65 Z19 65)⟩,Z906,Z1753,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z319 71),Z4023,(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1075 u69 69) u93 93),(R u37 (R u7 Z1971 7) 37),(R u121 Z2980 121)⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,(R u121 Z1270 121),(R Z2270 u124 124),Z3372⟩,⟨Z773,(R u62 (R u30 Z1519 30) 62),(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z3964 u93 93),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z938,Z1819,(R u120 Z2792 120)⟩,⟨⟨(R Z360 u136 136),Z4042,(R Z360 u136 136),(R Z360 u136 136)⟩,(R u7 Z1137 7),(R u120 Z2056 120),(R u121 Z3037 121)⟩,⟨⟨(R u74 Z575 74),Z4132,(R u74 Z575 74),(R u74 Z575 74)⟩,(R (R Z1362 u28 28) u155 155),(R u62 Z2332 62),Z3469⟩,⟨Z799,Z1571,Z2582,Z3823⟩⟩,⟨⟨⟨Z156,(R Z3983 u93 93),Z156,Z156⟩,Z973,Z1867,(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R u74 Z467 74),(R Z4064 u93 93),(R u74 Z467 74),(R u74 Z467 74)⟩,Z1177,(R u121 Z2109 121),(R u62 (R u30 Z3167 30) 62)⟩,⟨(R (R Z674 u10 10) u142 142),Z1423,Z2382,Z3546⟩,⟨(R u65 Z847 65),(R u30 Z1609 30),Z2641,Z3905⟩⟩,⟨⟨⟨Z187,Z4003,Z187,Z187⟩,Z1014,(R u101 Z1899 101),(R u121 Z2930 121)⟩,⟨⟨(R u74 Z488 74),Z4084,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u120 Z1223 120),Z2217,(R u128 Z3300 128)⟩,⟨(R u71 Z736 71),(R Z1473 u157 157),Z2439,Z3635⟩,⟨Z882,(R u101 (R u65 Z1703 65) 101),(R u60 Z2667 60),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z910,Z1760,Z2753⟩,⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1090 30),(R u101 (R u71 Z1997 71) 101),Z2999⟩,⟨⟨Z531,Z4114,Z531,Z531⟩,Z1288,Z2276,Z3385⟩,⟨Z777,Z1554,Z2541,Z3750⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,Z945,(R (R Z1839 u44 44) u164 164),Z2817⟩,⟨⟨(R u71 Z367 71),Z4049,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨⟨(R u74 Z583 74),Z4139,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R Z1366 u28 28) u155 155),(R u62 Z2341 62),Z3491⟩,⟨Z803,Z1579,Z2591,Z3866⟩⟩,⟨⟨⟨Z160,Z3987,Z160,Z160⟩,Z982,(R u37 Z1875 37),(R u120 Z2908 120)⟩,⟨⟨(R u74 Z473 74),Z4068,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1199,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),Z3211⟩,⟨(R u74 Z696 74),Z1431,Z2389,Z3599⟩,⟨Z859,(R u128 Z1641 128),Z2645,Z3909⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4008,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1020,(R u37 Z1906 37),(R u121 Z2934 121)⟩,⟨⟨Z494,Z4088,Z494,Z494⟩,(R u120 Z1227 120),Z2221,Z3318⟩,⟨(R u71 Z748 71),(R u62 (R u30 Z1504 30) 62),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩,⟨Z889,Z1724,(R u120 Z2679 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,Z919,Z1787,(R u62 Z2770 62)⟩,⟨⟨(R u7 Z336 7),(R Z4034 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1109,Z2022,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z541,Z4118,Z541,Z541⟩,(R u74 Z1328 74),(R Z2299 u173 173),Z3424⟩,⟨Z785,Z1560,Z2551,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3972,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1845,(R Z2830 u56 56)⟩,⟨⟨Z387,(R Z4053 u93 93),Z387,Z387⟩,(R u71 Z1161 71),(R u57 Z2080 57),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R Z621 u5 5),Z4146,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1388,(R u62 Z2346 62),Z3500⟩,⟨(R u1 Z814 1),Z1588,Z2600,Z3897⟩⟩,⟨⟨⟨Z164,Z3992,Z164,Z164⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1883 37),(R u57 Z2922 57)⟩,⟨⟨(R u74 Z479 74),Z4072,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u120 Z1212 120),Z2164,(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 Z713 7),(R Z1443 u124 124),Z2408,Z3604⟩,⟨Z868,(R Z1653 u94 94),Z2650,Z3914⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4012,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1025,(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨⟨Z500,Z4092,Z500,Z500⟩,(R u57 Z1244 57),Z2253,Z3323⟩,⟨Z758,(R u62 (R u30 Z1509 30) 62),(R u57 Z2490 57),Z3665⟩,⟨Z895,Z1729,(R u120 Z2686 120),Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3942,(R u1 Z6 1),(R u1 Z6 1)⟩,Z903,Z1749,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z315 7),Z4020,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1050,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z515,Z4104,Z515,Z515⟩,(R u57 Z1253 57),Z2262,Z3351⟩,⟨Z769,(R u62 (R u30 Z1515 30) 62),Z2511,Z3690⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3961,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z928,Z1814,(R u120 Z2783 120)⟩,⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1128 u94 94),(R u120 Z2049 120),(R u57 Z3014 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4123,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1353,Z2325,Z3445⟩,⟨Z795,Z1566,(R (R Z2565 u58 58) u178 178),Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3980,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,Z1862,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4058 u93 93),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u121 Z3142 121)⟩,⟨⟨Z652,Z4157,Z652,Z652⟩,Z1393,Z2366,Z3524⟩,⟨(R u65 Z840 65),(R Z1605 u93 93),(R Z2616 u179 179),Z3902⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,Z1002,(R u101 Z1895 101),(R u57 Z2927 57)⟩,⟨⟨(R u74 Z484 74),Z4080,(R u74 Z484 74),(R u74 Z484 74)⟩,Z1220,(R (R Z2193 u44 44) u171 171),Z3263⟩,⟨(R u7 Z723 7),(R u30 Z1449 30),Z2433,Z3613⟩,⟨Z878,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3946,(R u65 Z21 65),(R u65 Z21 65)⟩,Z907,Z1754,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z320 71),Z4024,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),(R u121 Z2981 121)⟩,⟨⟨Z525,Z4108,Z525,Z525⟩,(R u121 Z1271 121),(R Z2272 u124 124),Z3373⟩,⟨Z774,(R u62 (R u30 Z1520 30) 62),(R u121 Z2525 121),Z3701⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3965,(R u65 Z68 65),(R u65 Z68 65)⟩,Z940,Z1822,(R u120 Z2795 120)⟩,⟨⟨(R u71 Z361 71),Z4043,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1139 7),(R u120 Z2057 120),(R u121 Z3038 121)⟩,⟨⟨(R u74 Z576 74),Z4133,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R Z1363 u28 28) u155 155),Z2333,Z3473⟩,⟨Z800,Z1572,Z2588,Z3824⟩⟩,⟨⟨⟨Z157,Z3984,Z157,Z157⟩,Z974,Z1868,(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨(R u74 Z469 74),Z4065,(R u74 Z469 74),(R u74 Z469 74)⟩,Z1183,Z2117,(R u62 (R u30 Z3168 30) 62)⟩,⟨Z680,Z1425,Z2383,Z3550⟩,⟨(R u65 Z849 65),Z1614,Z2642,Z3906⟩⟩,⟨⟨⟨Z188,Z4004,Z188,Z188⟩,Z1017,(R u101 Z1901 101),(R u121 Z2931 121)⟩,⟨⟨(R u74 Z490 74),Z4085,(R u74 Z490 74),(R u74 Z490 74)⟩,(R u120 Z1224 120),Z2218,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u71 Z739 71),(R u30 Z1501 30),Z2444,Z3641⟩,⟨Z884,(R u101 (R u65 Z1704 65) 101),(R u120 Z2674 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z911,Z1763,(R u62 Z2758 62)⟩,⟨⟨(R u71 Z330 71),Z4028,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1091 30),(R u101 (R u71 Z1999 71) 101),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z535,Z4115,Z535,Z535⟩,(R u30 Z1293 30),(R u37 Z2278 37),Z3386⟩,⟨Z778,Z1557,Z2545,Z3752⟩⟩,⟨⟨⟨Z88,Z3969,Z88,Z88⟩,Z947,(R (R Z1842 u44 44) u164 164),Z2821⟩,⟨⟨(R u71 Z368 71),(R Z4050 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨(R u74 Z588 74),Z4140,(R u74 Z588 74),(R u74 Z588 74)⟩,Z1378,Z2342,Z3493⟩,⟨Z804,Z1584,Z2592,Z3868⟩⟩,⟨⟨⟨Z161,Z3989,Z161,Z161⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1876 37),(R u57 Z2919 57)⟩,⟨⟨(R u74 Z476 74),Z4069,(R u74 Z476 74),(R u74 Z476 74)⟩,(R Z1206 u56 56),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3226⟩,⟨(R Z702 u94 94),Z1432,Z2392,Z3601⟩,⟨Z864,(R u128 Z1642 128),Z2646,Z3910⟩⟩,⟨⟨⟨Z287,Z4009,Z287,Z287⟩,Z1021,(R u37 Z1907 37),(R u121 Z2935 121)⟩,⟨⟨Z496,Z4089,Z496,Z496⟩,(R u120 Z1228 120),Z2222,Z3319⟩,⟨(R u71 Z749 71),(R u30 Z1506 30),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3651⟩,⟨Z891,Z1726,(R u120 Z2680 120),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,Z1788,(R u62 Z2771 62)⟩,⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1123 u94 94),Z2026,(R u57 Z3010 57)⟩,⟨⟨Z546,Z4119,Z546,Z546⟩,(R u74 Z1330 74),(R u101 Z2310 101),Z3425⟩,⟨Z787,Z1562,Z2554,Z3767⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z1848,(R u120 Z2833 120)⟩,⟨⟨(R u1 Z398 1),(R Z4054 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1163 71),(R u57 Z2083 57),(R u57 Z3116 57)⟩,⟨⟨(R Z623 u5 5),Z4147,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1389,(R u62 Z2348 62),Z3501⟩,⟨(R u1 Z819 1),Z1589,Z2601,Z3898⟩⟩,⟨⟨⟨Z179,Z3993,Z179,Z179⟩,(R (R Z996 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57)⟩,⟨⟨(R u74 Z480 74),Z4073,(R u74 Z480 74),(R u74 Z480 74)⟩,Z1213,Z2170,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u7 Z714 7),(R Z1444 u124 124),Z2409,Z3606⟩,⟨Z873,Z1659,Z2651,Z3915⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4016,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1034,(R Z1931 u166 166),(R u121 Z2939 121)⟩,⟨⟨Z503,Z4093,Z503,Z503⟩,(R u57 Z1245 57),Z2254,Z3324⟩,⟨Z762,(R u62 (R u30 Z1510 30) 62),(R u57 Z2493 57),Z3666⟩,⟨Z897,Z1732,Z2689,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3943,(R u1 Z15 1),(R u1 Z15 1)⟩,Z904,Z1750,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),Z4021,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1056,Z1958,(R u121 Z2944 121)⟩,⟨⟨Z519,Z4105,Z519,Z519⟩,(R u57 Z1254 57),Z2264,Z3352⟩,⟨Z770,(R u62 (R u30 Z1516 30) 62),(R u121 Z2516 121),Z3691⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3962,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,Z1817,Z2786⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1129,(R u120 Z2054 120),(R u57 Z3015 57)⟩,⟨⟨(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),Z4130,(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z572 u10 10) u28 28) u44 44) u140 140)⟩,Z1355,Z2329,Z3446⟩,⟨Z796,Z1568,(R (R Z2566 u58 58) u178 178),Z3820⟩⟩,⟨⟨⟨Z141,Z3981,Z141,Z141⟩,Z969,Z1865,(R u120 Z2888 120)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4059 u93 93),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨(R u30 Z655 30),Z4161,(R u30 Z655 30),(R u30 Z655 30)⟩,Z1421,Z2370,Z3525⟩,⟨(R u65 Z843 65),Z1606,(R Z2618 u179 179),Z3903⟩⟩,⟨⟨⟨Z185,(R Z4001 u93 93),Z185,Z185⟩,Z1006,(R u101 Z1896 101),(R u57 Z2928 57)⟩,⟨⟨(R u74 Z485 74),Z4082,(R u74 Z485 74),(R u74 Z485 74)⟩,(R u120 Z1221 120),(R (R Z2194 u44 44) u171 171),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u7 Z725 7),(R u30 Z1450 30),Z2435,Z3632⟩,⟨Z879,(R u101 (R u65 Z1692 65) 101),(R u60 Z2662 60),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3947,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1755,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z321 71),Z4025,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1080,(R u37 (R u7 Z1974 7) 37),(R u121 Z2982 121)⟩,⟨⟨Z526,Z4109,Z526,Z526⟩,(R u121 Z1276 121),(R Z2274 u124 124),Z3382⟩,⟨Z775,(R u30 Z1521 30),(R u121 Z2529 121),Z3703⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3966,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z943,Z1825,Z2798⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1143 7),Z2059,(R u121 Z3039 121)⟩,⟨⟨Z577,Z4134,Z577,Z577⟩,(R (R Z1364 u28 28) u155 155),(R u62 Z2335 62),Z3475⟩,⟨Z801,Z1574,Z2589,Z3825⟩⟩,⟨⟨⟨Z158,Z3985,Z158,Z158⟩,Z977,Z1869,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨(R u74 Z470 74),Z4066,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1187,Z2122,(R u62 (R u30 Z3178 30) 62)⟩,⟨(R u74 Z683 74),Z1426,Z2385,Z3551⟩,⟨(R u65 Z853 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2643,(R Z3907 u93 93)⟩⟩,⟨⟨⟨Z189,Z4005,Z189,Z189⟩,Z1018,(R u101 (R Z1904 u69 69) 101),(R u121 Z2932 121)⟩,⟨⟨(R u74 Z491 74),Z4086,(R u74 Z491 74),(R u74 Z491 74)⟩,Z1225,Z2219,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨(R u71 Z740 71),(R u30 Z1502 30),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩,⟨Z885,Z1712,Z2676,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z917,Z1765,Z2760⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4029,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1094 30),(R u101 (R u71 Z2000 71) 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z538,Z4116,Z538,Z538⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3388⟩,⟨Z779,Z1558,Z2547,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3970,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R (R Z1843 u44 44) u164 164),Z2824⟩,⟨⟨(R u71 Z369 71),(R Z4051 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z597,Z4141,Z597,Z597⟩,Z1384,(R u62 Z2343 62),Z3495⟩,⟨Z806,Z1585,Z2593,Z3895⟩⟩,⟨⟨⟨Z162,Z3990,Z162,Z162⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1879 37),(R u57 Z2920 57)⟩,⟨⟨(R u74 Z477 74),Z4070,(R u74 Z477 74),(R u74 Z477 74)⟩,Z1209,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3231⟩,⟨Z705,Z1434,Z2401,Z3602⟩,⟨Z865,(R u128 Z1651 128),Z2647,Z3912⟩⟩,⟨⟨⟨Z290,Z4010,Z290,Z290⟩,Z1022,(R u37 Z1908 37),(R u121 Z2936 121)⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,(R u57 Z1239 57),Z2250,Z3321⟩,⟨(R u71 Z751 71),(R u62 (R u30 Z1507 30) 62),Z2483,Z3661⟩,⟨Z892,Z1727,Z2683,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1791,(R u62 Z2773 62)⟩,⟨⟨(R u7 Z339 7),Z4036,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1124 u94 94),Z2029,(R u57 Z3011 57)⟩,⟨⟨Z551,Z4120,Z551,Z551⟩,(R u74 Z1334 74),(R u101 Z2313 101),Z3427⟩,⟨Z788,Z1563,Z2560,Z3810⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,Z1852,(R u120 Z2837 120)⟩,⟨⟨(R u1 Z401 1),(R Z4055 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,(R u71 Z1167 71),Z2086,(R u57 Z3117 57)⟩,⟨⟨(R Z625 u5 5),Z4148,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1390,Z2356,Z3505⟩,⟨(R u1 Z823 1),(R Z1601 u93 93),Z2606,Z3899⟩⟩,⟨⟨⟨Z181,Z3994,Z181,Z181⟩,Z997,(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z481 74),Z4074,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u120 Z1215 120),Z2185,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u7 Z716 7),(R Z1445 u124 124),Z2414,Z3608⟩,⟨Z875,(R u37 (R u1 Z1666 1) 37),(R u60 Z2655 60),Z3916⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4017,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1044 u5 5),(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨⟨Z509,Z4094,Z509,Z509⟩,(R u57 Z1248 57),Z2256,Z3325⟩,⟨Z764,(R u30 Z1511 30),(R u57 Z2497 57),Z3668⟩,⟨Z899,Z1734,(R u120 Z2692 120),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3944 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,Z1752,(R u37 Z2714 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4022,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1070 u69 69) u93 93),(R u37 (R u7 Z1962 7) 37),(R u121 Z2945 121)⟩,⟨⟨Z522,Z4106,Z522,Z522⟩,(R u121 Z1265 121),Z2267,Z3359⟩,⟨Z771,(R u62 (R u30 Z1518 30) 62),(R u121 Z2519 121),Z3694⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3963,(R u65 Z65 65),(R u65 Z65 65)⟩,Z935,Z1818,(R u120 Z2791 120)⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1135 7),Z2055,(R u121 Z3036 121)⟩,⟨⟨(R u74 Z574 74),Z4131,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1358,Z2330,Z3449⟩,⟨Z798,Z1569,(R (R Z2567 u58 58) u178 178),Z3821⟩⟩,⟨⟨⟨Z155,Z3982,Z155,Z155⟩,Z970,Z1866,(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4060 u93 93),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R (R Z3155 u93 93) u126 126)⟩,⟨(R u30 Z668 30),Z1422,Z2373,Z3545⟩,⟨(R u65 Z845 65),(R u30 Z1608 30),(R Z2619 u179 179),Z3904⟩⟩,⟨⟨⟨Z186,Z4002,Z186,Z186⟩,Z1008,(R u101 Z1898 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u74 Z486 74),Z4083,(R u74 Z486 74),(R u74 Z486 74)⟩,Z1222,(R (R Z2195 u44 44) u171 171),(R u128 (R u120 Z3299 120) 128)⟩,⟨(R Z728 u143 143),(R u30 Z1452 30),Z2437,Z3633⟩,⟨Z880,(R u101 (R u65 Z1698 65) 101),Z2663,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3948,(R u65 Z23 65),(R u65 Z23 65)⟩,Z909,Z1758,Z2748⟩,⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u30 Z1087 30),(R u101 (R u71 Z1988 71) 101),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z529,Z4113,Z529,Z529⟩,(R u121 Z1277 121),(R Z2275 u124 124),Z3384⟩,⟨Z776,Z1553,Z2537,Z3706⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3967,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z944,Z1831,Z2806⟩,⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1145 7),Z2064,(R u121 Z3040 121)⟩,⟨⟨Z579,Z4135,Z579,Z579⟩,(R (R Z1365 u28 28) u155 155),Z2340,Z3488⟩,⟨Z802,Z1577,Z2590,Z3854⟩⟩,⟨⟨⟨Z159,Z3986,Z159,Z159⟩,Z980,(R u37 Z1873 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨(R u74 Z472 74),Z4067,(R u74 Z472 74),(R u74 Z472 74)⟩,Z1194,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u74 Z689 74),Z1428,Z2388,Z3598⟩,⟨(R u65 Z856 65),(R u128 Z1639 128),Z2644,(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4007,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1019,Z1905,(R u121 Z2933 121)⟩,⟨⟨Z493,Z4087,Z493,Z493⟩,(R u120 Z1226 120),Z2220,Z3317⟩,⟨(R u71 Z745 71),(R u30 Z1503 30),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩,⟨Z887,Z1723,Z2677,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z918,Z1773,(R u62 Z2762 62)⟩,⟨⟨Z334,Z4033,Z334,Z334⟩,(R Z1099 u150 150),Z2011,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z540,Z4117,Z540,Z540⟩,(R u74 Z1317 74),(R u37 Z2291 37),Z3390⟩,⟨Z782,Z1559,Z2548,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3971,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R (R Z1844 u44 44) u164 164),(R Z2829 u56 56)⟩,⟨⟨Z386,(R Z4052 u93 93),Z386,Z386⟩,(R Z1151 u151 151),(R u57 Z2076 57),(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z620 u5 5),Z4142,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1385,(R u62 Z2345 62),Z3496⟩,⟨Z811,Z1586,Z2594,Z3896⟩⟩,⟨⟨⟨Z163,Z3991,Z163,Z163⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1880 37),(R u57 Z2921 57)⟩,⟨⟨(R u74 Z478 74),Z4071,(R u74 Z478 74),(R u74 Z478 74)⟩,Z1210,(R u74 Z2158 74),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z710 7),Z1437,Z2404,Z3603⟩,⟨Z866,(R u128 Z1652 128),(R u60 Z2649 60),Z3913⟩⟩,⟨⟨⟨Z293,Z4011,Z293,Z293⟩,Z1023,(R u37 Z1910 37),(R u121 Z2937 121)⟩,⟨⟨Z499,Z4091,Z499,Z499⟩,(R u57 Z1242 57),Z2251,Z3322⟩,⟨Z754,(R u30 Z1508 30),Z2488,Z3663⟩,⟨Z894,Z1728,(R u120 Z2685 120),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,Z1799,(R Z2776 u56 56)⟩,⟨⟨(R u7 Z340 7),Z4037,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1126 u94 94),(R Z2034 u56 56),(R u57 Z3012 57)⟩,⟨⟨(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),Z4121,(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140),(R (R (R (R Z569 u10 10) u28 28) u44 44) u140 140)⟩,(R Z1336 u94 94),(R u101 Z2316 101),Z3430⟩,⟨Z790,Z1564,(R (R Z2562 u58 58) u178 178),Z3814⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,Z1853,(R u120 Z2839 120)⟩,⟨⟨(R u1 Z402 1),(R Z4056 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨Z629,Z4152,Z629,Z629⟩,Z1391,Z2359,Z3506⟩,⟨(R u1 Z828 1),(R Z1602 u93 93),Z2613,Z3900⟩⟩,⟨⟨⟨Z182,Z3998,Z182,Z182⟩,Z999,(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨(R u74 Z482 74),Z4078,(R u74 Z482 74),(R u74 Z482 74)⟩,(R u120 Z1217 120),Z2188,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u7 Z720 7),(R Z1446 u124 124),Z2421,Z3610⟩,⟨Z876,(R u37 (R u1 Z1672 1) 37),(R u60 Z2656 60),Z3918⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4018 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1046 u5 5),(R u101 Z1937 101),(R u121 Z2941 121)⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R u57 Z1250 57),Z2258,Z3327⟩,⟨Z765,(R u30 Z1512 30),(R u57 Z2499 57),Z3670⟩,⟨Z901,Z1735,(R Z2697 u124 124),Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
