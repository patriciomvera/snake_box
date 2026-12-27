import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 6107603027) (lf 139105000063164)) (node (lf 3288604689) (lf 12550856883) (lf 9150593986187843141784) (lf 3440961)) (node (lf 14563877001) (lf 106115557187757) (lf 108203214782563847118798886) (lf 12214919222)) (node (lf 2617548835) (lf 56630687899719) (lf 1957999) (lf 13892911144))) (node (node (node (lf 11074117765) (lf 138551887888456) (lf 11074117765) (lf 11074117765)) (lf 97318390243469) (lf 119311307415701) (lf 794689)) (node (lf 10403111059) (lf 11437512784544503578646) (lf 1826911) (lf 3391829)) (node (lf 18143888236565) (lf 4228341815) (lf 128108608659625) (lf 15301640199)) (node (lf 6778298373) (lf 114912455598217) (lf 1007715) (lf 117659287601196))) (node (node (node (lf 40134925950981) (lf 126458065109076) (lf 40134925950981) (lf 40134925950981)) (lf 16040452263) (lf 9076798002144061472918) (lf 3293455)) (node (lf 117108525670547) (lf 16711688345) (lf 123709622460577) (lf 3424613)) (node (lf 10805829783) (lf 4362575905) (lf 7449976939) (lf 10201194520)) (node (lf 56628540153895) (lf 1053962173398220994) (lf 1728691) (lf 126456051843126))) (node (node (node (lf 95118293049477) (lf 138553901154406) (lf 95118293049477) (lf 95118293049477)) (lf 12953460909) (lf 136904298930391) (lf 3309867)) (node (lf 100615985488019) (lf 9224227824150619963546) (lf 15504007331) (lf 3449251)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 16980484331) (lf 10469629980)) (node (lf 10920940888539839889416) (lf 1695943) (lf 16712130777) (lf 12885450816)))) (node (node (node (node (lf 1597573) (lf 2031683) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 14698586323) (lf 1007727)) (node (lf 10805715081) (lf 12550824083) (lf 14967070875) (lf 3342661)) (node (lf 50031738724379) (lf 139100906021037) (lf 9076870068535266394278) (lf 12886007872)) (node (lf 12013854883) (lf 8486430125394151096454) (lf 16040943847) (lf 125355600674856))) (node (node (node (lf 13221798021) (lf 14362992726) (lf 13221798021) (lf 13221798021)) (lf 8707655931444491223180) (lf 117112082825364) (lf 3252619)) (node (lf 1677893651) (lf 12282388631) (lf 105784551419033653416149022) (lf 3359063)) (node (lf 86322065875085) (lf 106115691405487) (lf 136904835915977) (lf 2031751)) (node (lf 95119098552453) (lf 8560262138234951729288) (lf 811059) (lf 16644407340))) (node (node (node (lf 40134926082057) (lf 125358687682646) (lf 40134926082057) (lf 40134926082057)) (lf 26941055115281) (lf 48934106603545) (lf 3473689)) (node (lf 117108525670533) (lf 136352328122520) (lf 1013431976446263456) (lf 3359079)) (node (lf 12819095707) (lf 12953559217) (lf 15906726115) (lf 123155503644696)) (node (lf 96218610196643) (lf 15906513101) (lf 974935) (lf 12482797626))) (node (node (lf 9961593105864873607174) (lf 11879653521) (lf 123709622493385) (lf 3309873)) (node (lf 7896026205551422750854) (lf 4362575931) (lf 13134568226422340206660) (lf 3441021)) (node (lf 123708011454623) (lf 97926681115943859833552900) (lf 139104127639725) (lf 123155772080156)) (node (lf 11342766217) (lf 53331750395977) (lf 1007723) (lf 13893107776)))) (node (node (node (node (lf 1597587) (lf 13422420040) (lf 1597587) (lf 1597587)) (lf 26941055131685) (lf 14698569875) (lf 909375)) (node (lf 14027071633) (lf 3355738132) (lf 53332555817045) (lf 3457353)) (node (lf 102814874558611) (lf 139101174472861) (lf 1908841) (lf 1695751)) (node (lf 24741763391523) (lf 44535120453641) (lf 15906709713) (lf 100067101294636))) (node (node (node (lf 319495) (lf 15436734566) (lf 319495) (lf 319495)) (lf 7449468971) (lf 103367511432038939215151126) (lf 3350935)) (node (lf 46731190542357) (lf 12953510057) (lf 1008928926708908190) (lf 3539287)) (node (lf 720662262378037388) (lf 105015911309487) (lf 15638241449) (lf 92369177608216)) (node (lf 774711505958748292) (lf 12175328519692063703106) (lf 2023651) (lf 13087719478))) (node (node (node (lf 110512261177481) (lf 125359358771296) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783085) (lf 53332287332425) (lf 3178785)) (node (lf 954848893111279748) (lf 138001528627387) (lf 7181475939) (lf 3457387)) (node (lf 1318945) (lf 565315) (lf 16846250155) (lf 138548666662936)) (node (lf 127005875364007) (lf 15906480269) (lf 7986667575) (lf 13893058618))) (node (node (lf 1695889) (lf 450611) (lf 119311307448473) (lf 3424567)) (node (lf 10330573015638421454868) (lf 33539064438813) (lf 128108474179749) (lf 3441023)) (node (lf 123705863938193) (lf 125907571875973) (lf 16980484301) (lf 138548935098396)) (node (lf 11879653513) (lf 15101206733) (lf 16980598971) (lf 125357211287616)))) (node (node (node (node (lf 10000343173) (lf 123158724870216) (lf 10000343173) (lf 10000343173)) (lf 90673421238059478307602444) (lf 12544200349672429731860) (lf 7449862207)) (node (lf 10134659219) (lf 34638307680279) (lf 68725987057749) (lf 3260747)) (node (lf 120409073868947) (lf 4362592315) (lf 57731139051561) (lf 14228185172)) (node (lf 2751766533) (lf 99135754527527676485877768) (lf 130857454665904) (lf 109962706092076))) (node (node (node (lf 1368199) (lf 16913129596) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 122610110881991) (lf 3178761)) (node (lf 5704491029) (lf 16711606441) (lf 6510338141) (lf 3408225)) (node (lf 846764701413179532) (lf 1581121) (lf 16712016073) (lf 105563317338136)) (node (lf 1368103) (lf 1794255) (lf 2056403) (lf 116560447045686))) (node (node (node (lf 24740957921293) (lf 126459138850916) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 123709622509781) (lf 3424553)) (node (lf 30238650343447) (lf 138001260044443) (lf 15504023779) (lf 3473779)) (node (lf 35736342700049) (lf 1614019) (lf 59930565189677) (lf 102265050841116)) (node (lf 1384489) (lf 647239) (lf 16577781975) (lf 125356808634426))) (node (node (lf 1695903) (lf 3959873587) (lf 136904298930329) (lf 3391803)) (node (lf 10805780629) (lf 8389140541) (lf 1062975421309026468) (lf 10470088732)) (node (lf 123708011454617) (lf 7822338331541218279556) (lf 139104127590573) (lf 105564391079976)) (node (lf 32438613270563) (lf 15101206673) (lf 2072701) (lf 13423370312))))) (node (node (node (node (node (lf 1106053) (lf 15033983072) (lf 1106053) (lf 1106053)) (lf 102815948431523) (lf 6107619411) (lf 16980590780)) (node (lf 9731940489) (lf 12282388643) (lf 6376104027) (lf 3522881)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 108203214755541699262988326) (lf 12482723847)) (node (lf 11208532131) (lf 98531217821735768159698950) (lf 7449960551) (lf 116559507521576))) (node (node (node (lf 13221601413) (lf 14227767375) (lf 13221601413) (lf 13221601413)) (lf 130303739076749) (lf 118761551708356) (lf 3162371)) (node (lf 12013723795) (lf 11437512780695877238806) (lf 6510338135) (lf 3473749)) (node (lf 18143888187405) (lf 4228309039) (lf 16712016103) (lf 15301927012)) (node (lf 95119098552483) (lf 8560262142083443769540) (lf 1007699) (lf 123156845821996))) (node (node (node (lf 22541666230281) (lf 16644735060) (lf 22541666230281) (lf 22541666230281)) (lf 16040583343) (lf 1777753) (lf 3326223)) (node (lf 86321931657349) (lf 16711491737) (lf 123709958062288) (lf 3457381)) (node (lf 12819112095) (lf 11806208975238779502624) (lf 7449960491) (lf 13892780056)) (node (lf 56628540137507) (lf 7315529805) (lf 1126035161941164210) (lf 16644489270))) (node (node (node (lf 112711552966797) (lf 16913465468) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 123709622509721) (lf 3440941)) (node (lf 118209782145171) (lf 9224218816401005428890) (lf 15772442787) (lf 3187075)) (node (lf 106113677910173) (lf 55530505183301) (lf 15906726061) (lf 13892812828)) (node (lf 10920940892388331929608) (lf 1827023) (lf 16712016089) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 2031811) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 14295916691) (lf 1007679)) (node (lf 11879456905) (lf 837769598262853778) (lf 14698569883) (lf 3342663)) (node (lf 10404368998033204142098) (lf 139100906021021) (lf 8781695141208057757862) (lf 1597575)) (node (lf 15235113123) (lf 8486466157489704943750) (lf 16040911023) (lf 126455112319016))) (node (node (node (lf 1105927) (lf 15034081376) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 118761551593620) (lf 3285391)) (node (lf 1946329107) (lf 12819292327) (lf 123710025195735) (lf 3408215)) (node (lf 103914654638229) (lf 106115691405471) (lf 136904835915945) (lf 16912449543)) (node (lf 125905692598437) (lf 8560262142083443769480) (lf 679987) (lf 138550008840236))) (node (node (node (lf 79791760605864921497911300) (lf 126458199326806) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416572945) (lf 53332287348809) (lf 3490073)) (node (lf 702645114753925252) (lf 1531963) (lf 123709555343520) (lf 3457383)) (node (lf 14966579355) (lf 12953559201) (lf 16040943843) (lf 125354526933016)) (node (lf 127004935774371) (lf 14027432077) (lf 974903) (lf 13087752250))) (node (node (lf 1187975) (lf 12953460881) (lf 136904298930389) (lf 3326257)) (node (lf 1253401) (lf 4094124077) (lf 13134568226422340206628) (lf 3473789)) (node (lf 106113677893785) (lf 117111747322053) (lf 16980484325) (lf 125354795368476)) (node (lf 11879653541) (lf 53331750363153) (lf 1007675) (lf 116561118134336)))) (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 33538393350187) (lf 1744981) (lf 778303)) (node (lf 14027202705) (lf 32988704571412) (lf 68725987057755) (lf 3490121)) (node (lf 120407060603027) (lf 139100905906333) (lf 57731273498697) (lf 1105999)) (node (lf 2751766563) (lf 99135754527527676485877828) (lf 130857723298000) (lf 102266124582956))) (node (node (node (lf 581639) (lf 2031695) (lf 581639) (lf 581639)) (lf 4228243495) (lf 103367511405016791359471638) (lf 3482023)) (node (lf 1677893637) (lf 12953510041) (lf 1008928926440472734) (lf 3277149)) (node (lf 846764701413228692) (lf 105015911309471) (lf 136904835899593) (lf 94568200896536)) (node (lf 1026915284316102818) (lf 1695949) (lf 2023635) (lf 109963377180726))) (node (node (node (lf 6198790635083801870468) (lf 126458870415456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702701) (lf 53332287332377) (lf 3309863)) (node (lf 1237015) (lf 138001394393243) (lf 6778806307) (lf 3482023)) (node (lf 53328528793625) (lf 581699) (lf 9224444023324234498218) (lf 92369446043676)) (node (lf 6715398561535624495238) (lf 1062963875027648652) (lf 16712130791) (lf 116560715481146))) (node (node (lf 1302663) (lf 483379) (lf 136903762026649) (lf 3473719)) (node (lf 10330573011789929414664) (lf 68723570860077) (lf 1062977070778040516) (lf 3539327)) (node (lf 123708011454621) (lf 125908377247941) (lf 16980484269) (lf 94569274638376)) (node (lf 8560081976655523119240) (lf 14027432081) (lf 16846250171) (lf 126456722931776)))) (node (node (node (node (lf 11074084997) (lf 125357748158536) (lf 11074084997) (lf 11074084997)) (lf 97318390292621) (lf 12544182333624451366932) (lf 14093861976347205419070)) (node (lf 10403094675) (lf 34638307581975) (lf 53332555767837) (lf 3342667)) (node (lf 981871590655615122) (lf 4362592311) (lf 15638257893) (lf 14362001415)) (node (lf 6778331173) (lf 99135754527527676485861384) (lf 129757943038128) (lf 11543371820))) (node (node (node (lf 1630343) (lf 117661971955796) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 9076798002144061571270) (lf 3162383)) (node (lf 5704425477) (lf 16711606425) (lf 53332689952801) (lf 3514795)) (node (lf 2214846491) (lf 35738356260913) (lf 16712016041) (lf 10201096216)) (node (lf 30239321546787) (lf 1925327) (lf 2056371) (lf 117659958689846))) (node (node (node (lf 86321394720901) (lf 16644866148) (lf 86321394720901) (lf 86321394720901)) (lf 97318390276241) (lf 119311441764553) (lf 3457321)) (node (lf 47830836387863) (lf 7010609527555859234970) (lf 15772459235) (lf 3506547)) (node (lf 53328528744465) (lf 1630403) (lf 68726792429645) (lf 105563585773596)) (node (lf 22542605918217) (lf 778319) (lf 16577781943) (lf 126456320278586))) (node (node (lf 1695919) (lf 3691405347) (lf 136903761928345) (lf 3522875)) (node (lf 10268876937) (lf 4094009373) (lf 1062977070777794724) (lf 11274616839)) (node (lf 123708011454609) (lf 8412634141899923931268) (lf 130307497500845) (lf 13087604776)) (node (lf 58826892337187) (lf 8265082710607389065360) (lf 14020088513050138345532) (lf 647235))))) (node (node (node (node (node (lf 1204357) (lf 15302418532) (lf 1204357) (lf 1204357)) (lf 129205167038635) (lf 5839151123) (lf 139105000063164)) (node (lf 10805715085) (lf 12282388627) (lf 14967070931) (lf 3547567)) (node (lf 1269787) (lf 139101174472891) (lf 108203214782563847118569510) (lf 12483354682)) (node (lf 11476967587) (lf 127008023060679) (lf 61030076833839) (lf 117659019165736))) (node (node (node (lf 11074183301) (lf 14228774996) (lf 11074183301) (lf 11074183301)) (lf 6936768500368374268044) (lf 118761551708308) (lf 3195139)) (node (lf 7748434236364146507923) (lf 11437512784544503480342) (lf 6376087639) (lf 3490133)) (node (lf 88521223397525) (lf 4228309023) (lf 15638257865) (lf 15436144742)) (node (lf 125905424130211) (lf 7969930299079227113608) (lf 1007667) (lf 125355869110316))) (node (node (node (lf 40133852274697) (lf 138552693194836) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 53332287348821) (lf 3375385)) (node (lf 117108525703317) (lf 105565331456152) (lf 123709958062240) (lf 3506533)) (node (lf 14966595743) (lf 12953575601) (lf 109412288176133265261609002) (lf 116558433779736)) (node (lf 56628540203047) (lf 6241755205) (lf 2023543) (lf 138550679928886))) (node (node (lf 918820095555379332) (lf 106114751733905) (lf 136903762043081) (lf 3522861)) (node (lf 118209782210711) (lf 9224227823600260169882) (lf 8634112179769926238370) (lf 3219847)) (node (lf 123705863954589) (lf 55531042054213) (lf 139104127639781) (lf 116558702215196)) (node (lf 10920940892388331913224) (lf 1958095) (lf 136905708339416) (lf 109964048269376)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 14698602707) (lf 974911)) (node (lf 14026940553) (lf 4026941476) (lf 16846119067) (lf 3375433)) (node (lf 87421711769747) (lf 106115557073053) (lf 9076843046387410583718) (lf 13422878792)) (node (lf 8338730055520019054755) (lf 1646665) (lf 1076488969238724782) (lf 16644374568))) (node (node (node (lf 73735) (lf 15301640271) (lf 73735) (lf 73735)) (lf 8707709976289488437388) (lf 1761367) (lf 3293443)) (node (lf 5704425491) (lf 12819292311) (lf 123710025195679) (lf 3473751)) (node (lf 103914386137229) (lf 106115691372719) (lf 16712016101) (lf 16912539772)) (node (lf 125905424130181) (lf 8560262142083443753096) (lf 13651140118577370775602) (lf 102266795671606))) (node (node (node (lf 110512261111941) (lf 16644751446) (lf 110512261111941) (lf 110512261111941)) (lf 11215908654132681342992) (lf 53332287348761) (lf 3522841)) (node (lf 954848893111279762) (lf 94905178124558541550665770) (lf 1859683) (lf 3506535)) (node (lf 14966579351) (lf 12953460897) (lf 16040943787) (lf 126454038577176)) (node (lf 127005338427555) (lf 15906480325) (lf 7986798679) (lf 109963645616186))) (node (node (lf 1302673) (lf 7084346957107568115856) (lf 123709622493337) (lf 3359031)) (node (lf 13745439023113) (lf 4094124061) (lf 13134550210374361710628) (lf 3383707)) (node (lf 123705863938201) (lf 125907840344261) (lf 15906676941) (lf 126454307012636)) (node (lf 11342749833) (lf 12396644407632502292496) (lf 16980599019) (lf 117660629778496)))) (node (node (node (node (lf 873787397950718084) (lf 116561655005256) (lf 873787397950718084) (lf 873787397950718084)) (lf 33538393350181) (lf 46734814781461) (lf 8255299679)) (node (lf 7674638256168252833928) (lf 4026826772) (lf 68725718605909) (lf 3539273)) (node (lf 120409073885339) (lf 864795044787617948) (lf 57731273498665) (lf 1695879)) (node (lf 3020234789) (lf 99135164195684672269221896) (lf 130857723297968) (lf 105564659515436))) (node (node (node (lf 1122439) (lf 2031823) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 103367511432038939215052822) (lf 3514795)) (node (lf 5704458261) (lf 16711688375) (lf 1004422578034032798) (lf 3244383)) (node (lf 846764701413228684) (lf 864796144030826654) (lf 136904835899561) (lf 100065759117336)) (node (lf 1026913085091496068) (lf 1794253) (lf 2023603) (lf 12214460470))) (node (node (node (lf 7379382255801213173892) (lf 16644833376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 106114751783081) (lf 48933972287513) (lf 3375401)) (node (lf 30238247673875) (lf 105015911276699) (lf 7181492323) (lf 3359091)) (node (lf 35736342732825) (lf 680003) (lf 1941613) (lf 94568469331996)) (node (lf 8486285992611741450374) (lf 1695823) (lf 16712130775) (lf 117660227125306))) (node (node (lf 1433735) (lf 417827) (lf 136904298930377) (lf 3506487)) (node (lf 10330573015638421454856) (lf 4362575917) (lf 1062977070778040484) (lf 10200743943)) (node (lf 106113677861009) (lf 117111747289221) (lf 15906480301) (lf 100066832859176)) (node (lf 1400875) (lf 15101206729) (lf 16846119099) (lf 16644571200)))) (node (node (node (node (lf 13221568645) (lf 126457259802696) (lf 13221568645) (lf 13221568645)) (lf 130304007577771) (lf 12544200349672429617172) (lf 1024097)) (node (lf 12013707411) (lf 11437260579116744491030) (lf 68725987057741) (lf 3178833)) (node (lf 981886983952621714) (lf 4362592303) (lf 136904835916005) (lf 14362402902)) (node (lf 55528088969221) (lf 128106595147973) (lf 974947) (lf 13892943916))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 8191327264458147414166) (lf 3211535)) (node (lf 86321931657363) (lf 12953395353) (lf 106389051217826615441096736) (lf 3375461)) (node (lf 4228128799) (lf 4362592317) (lf 15638012073) (lf 13087473688)) (node (lf 56627600613411) (lf 1794243) (lf 1859795) (lf 123157516910646))) (node (node (node (lf 95118293082253) (lf 138553766936676) (lf 95118293082253) (lf 95118293082253)) (lf 11879686313) (lf 136903762043093) (lf 3506473)) (node (lf 47832447000599) (lf 9224227824150620029098) (lf 15369789603) (lf 3539315)) (node (lf 87045020344130017658339344) (lf 1728707) (lf 68726792429613) (lf 13087506460)) (node (lf 10920688686960707141640) (lf 909391) (lf 16577650871) (lf 16644522042))) (node (node (lf 927837191354318982) (lf 3691405331) (lf 8265118743802991411352) (lf 3350935)) (node (lf 14563877013) (lf 8389107757) (lf 1892455) (lf 11275395112)) (node (lf 7084274890716363292816) (lf 8412670170696942895236) (lf 139104127393965) (lf 109962437656616)) (node (lf 10994736874783114616866) (lf 1728595) (lf 139105067180221) (lf 14227767363))))) (node (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 102816082649251) (lf 14430150867) (lf 16980476092)) (node (lf 14026940557) (lf 12550824099) (lf 16846151899) (lf 3178821)) (node (lf 32437673631771) (lf 103916399599773) (lf 9076870068535266394310) (lf 12885426183)) (node (lf 11476983971) (lf 7896134315035445444742) (lf 7449927727) (lf 123156577386536))) (node (node (node (lf 13221666949) (lf 14362001487) (lf 13221666949) (lf 13221666949)) (lf 8707709976289488486564) (lf 972894631594852500) (lf 3227907)) (node (lf 1220629) (lf 12282388647) (lf 6376054815) (lf 3539285)) (node (lf 88521223397517) (lf 106115691405495) (lf 15638257833) (lf 2031623)) (node (lf 125905692565667) (lf 8560226109437932765320) (lf 811091) (lf 126455380754476))) (node (node (node (lf 40134926016521) (lf 123159664394326) (lf 40134926016521) (lf 40134926016521)) (lf 35737416605737) (lf 48934106603593) (lf 3408153)) (node (lf 117108257235077) (lf 136351657033880) (lf 123709957996704) (lf 3539301)) (node (lf 10671579287) (lf 12953575585) (lf 16040960235) (lf 117657945423896)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 974951) (lf 105565599039546))) (node (node (lf 918828891648401540) (lf 12953460905) (lf 136903762043033) (lf 3178801)) (node (lf 6715326495144419672198) (lf 1548349) (lf 1876069) (lf 3416479)) (node (lf 123705863954585) (lf 55530236715013) (lf 130307900350637) (lf 117658213859356)) (node (lf 11342766245) (lf 1712209) (lf 1024123) (lf 12885549120)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 14430134419) (lf 909407)) (node (lf 11879587985) (lf 4026941460) (lf 1126021967331868826) (lf 3408201)) (node (lf 102815008792731) (lf 139101174472877) (lf 9076870068535266164902) (lf 647175)) (node (lf 1351717) (lf 40136939708425) (lf 16040960209) (lf 138549740404776))) (node (node (node (lf 188423) (lf 15302516836) (lf 188423) (lf 188423)) (lf 3288719399) (lf 103367511432038939215151174) (lf 3326211)) (node (lf 1946361877) (lf 9076653868811560468630) (lf 123710025162911) (lf 3490135)) (node (lf 6936696433977169445004) (lf 106115691372703) (lf 15638241481) (lf 85772107743256)) (node (lf 125905692565637) (lf 647245) (lf 2056439) (lf 105565330604086))) (node (node (node (lf 110511187435657) (lf 138552827412566) (lf 110511187435657) (lf 110511187435657)) (lf 97318524526761) (lf 48934106505241) (lf 3244315)) (node (lf 954846693886673028) (lf 94905178124558541550665754) (lf 6913040483) (lf 3539303)) (node (lf 14966841503) (lf 869299194305052832) (lf 15772442795) (lf 16644243480)) (node (lf 127005875298467) (lf 13758931085) (lf 7986798647) (lf 12482895930))) (node (node (lf 1433745) (lf 1466419) (lf 136903762026697) (lf 3408183)) (node (lf 10330320810210796666888) (lf 8389107771) (lf 130307766132933) (lf 3408255)) (node (lf 106113677893777) (lf 125908377215173) (lf 15906676909) (lf 16644276252)) (node (lf 15637749925) (lf 14027432137) (lf 16980599003) (lf 123158187999296)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307651620) (lf 12544200349672429731908) (lf 8255299647)) (node (lf 1812111379) (lf 1499191) (lf 53332555767885) (lf 3244363)) (node (lf 120409073901723) (lf 1564735) (lf 57731273269289) (lf 14227767303)) (node (lf 55528357437477) (lf 99135754527523827993837576) (lf 130857723101360) (lf 13087637548))) (node (node (node (lf 1237127) (lf 16912449615) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 119311441748119) (lf 3547567)) (node (lf 1946329093) (lf 12282306713) (lf 1843297) (lf 3318163)) (node (lf 846763051944411276) (lf 860289795624386718) (lf 128108474212521) (lf 102264782405656)) (node (lf 1026915284316102788) (lf 1925325) (lf 2056419) (lf 13893025846))) (node (node (node (lf 7379454317793297612932) (lf 138553498501216) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 12953460911) (lf 53332287234073) (lf 3408169)) (node (lf 47830433718291) (lf 105015911211163) (lf 6913024035) (lf 3391859)) (node (lf 53328528777241) (lf 811075) (lf 68726792478821) (lf 100066027552796)) (node (lf 8486322024707295297670) (lf 663631) (lf 16712130743) (lf 123157785346106))) (node (node (lf 1433759) (lf 417811) (lf 123709622395033) (lf 3522871)) (node (lf 10330573015638421438472) (lf 4362575901) (lf 1044961022799544484) (lf 10201653272)) (node (lf 123705863905425) (lf 125908377182341) (lf 139104127590605) (lf 102265856147496)) (node (lf 32438747504683) (lf 14027399313) (lf 1135045110511911098) (lf 138551351017536)))) (node (node (node (node (lf 10000375941) (lf 16644636744) (lf 10000375941) (lf 10000375941)) (lf 103915728511141) (lf 119311307530437) (lf 1024065)) (node (lf 14161191059) (lf 11437512784544503578662) (lf 105181121531399715726917660) (lf 3375445)) (node (lf 1286173) (lf 4362592287) (lf 128108608659657) (lf 15033491552)) (node (lf 6778363941) (lf 119311039013061) (lf 974899) (lf 116559775957036))) (node (node (node (lf 22541666164741) (lf 125358553464916) (lf 22541666164741) (lf 22541666164741)) (lf 12819226791) (lf 9076770979996205891734) (lf 3244303)) (node (lf 117108257235091) (lf 16711688361) (lf 123710025179345) (lf 3391845)) (node (lf 4228112407) (lf 4362592289) (lf 136904835670185) (lf 109961363914776)) (node (lf 30239724216359) (lf 1925339) (lf 1859763) (lf 125356540198966))) (node (node (node (lf 112710479126669) (lf 16644882534) (lf 112710479126669) (lf 112710479126669)) (lf 106114751766673) (lf 123709622509769) (lf 3522857)) (node (lf 47832446984211) (lf 9224227824150620029082) (lf 15772475619) (lf 3252619)) (node (lf 87046200935750735069642768) (lf 1859779) (lf 15906726117) (lf 109961632350236)) (node (lf 10920940892388331929636) (lf 1712335) (lf 16712130793) (lf 138550948364346))) (node (node (lf 2214731785) (lf 3959840803) (lf 9150562459341049888920) (lf 3375425)) (node (lf 10805780617) (lf 8389107741) (lf 108203214782563847118798918) (lf 11543830572)) (node (lf 8265006124671624741008) (lf 8412670172895966150788) (lf 9298226494919463764140) (lf 11274936360)) (node (lf 96218878664867) (lf 5839167571) (lf 16980590828) (lf 14228676692))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ea32fc6850cbd199634286648c7f1b9c31f46798dce19e2357c6bb0d5d1a4e35d86928a8b1b4c2a246cb8da61b2a348c6d30d2116b636c85ac8da31b6c2d646418dba16b231fc6d70b591516368854480d31904034463b8c7601a2316c63f00d1000631680008c5f18bc00044d5850223e21abc35709a923161ac88e49173231445c48758a2a21d2025c02d0095265e224899692df0c9c4b748f5850223d247dc27911f5071e01881c689530f6c254436986a20da21c1c03307050fb61eb83ec92cf0f944b3491787c6245a465c35b11950de61ac837880a700d40294055806a01521fdc3df07f503a601b80e881cf00dc073487f847221fa0eac03903a9074e01c81d283af00e40eb44b187c612c21bdc35906f50df61ac837c89cb0d7c27244b587c612d2259c3e309650e2e1ad838a870f0d6c1c3458d87ca16321c4c35b0711015e01a8056912300dc448499b899e14024ccc5d9070a141a4cbc3ff01ba10c24cac0dd0fa918963128000932707040f048bf81a610fa33dc6850cf51bb604788be8c731bb431c464f84c6094c03e46278be60b72085c10b0002189c327499185ae08924a4c949051d263e140830713152636140898b8be6081416e49898e62066c3a549878ade13ea4c2c1890b85260e17f82ef0eb1105e20a84168ca31944034415d80d20574328c63b0dc61942220c56f035613ea19bc06f00da0cda21ec3e307be1322170c43d0b66110216dc2e10b760b6a4c0c19b0f4925fe138892092fb1f5c25187d486ff0d641bf44158b4e1054276497b87fe10624bcc32f065a01f24bbc3030ead25d60cf81950f1125ce138888484ab099412a497187ca0f7c2cc496f85020c0c16f496d87fe10ca4b5c52f09e525a62cf828e92cf136426d858c92cb06b427a49638346080c1124961822204ca311c6e30c4600024afc5af12bb15c42ff469b887e110420684b0890310a4215840709010ec634d83b09283133c28a891f128213aa4adc27305d20a3a4acc2710545255e2d984228d870fac1cc46a38b4a16a42fd86c309d5135e1ff844706ca106c35184e889ab135426b869692ab126420c495384e224624a8c19b129f09c4148494d85de21ea4a5c291129316ac20c494781ba1744150492f8702140a375c25f04a201f2361c6eb0d85193622b892e8c6f18dc326463d8c7a01a24a1c5b9128525162dc842301fa10a24a1c4cb078e108a370c14b0239196e29485e48c6718cc32d46598dc21962443c51b09e91a8644386a092831afc32b493f807a079249ec4ed0b4e106a49cc451127124ee1b288b692730d9420e492f82ae24ba49bc1ab09e924d623a89338a661792498c455125f012407b492d861e181a495c0b508351a661b984f88c570ec431586989253018c116464b8d76192a493c5b70bfd2496175817784e622120b3c16702ed248e26c85d9070a147c28649218b9e070414f491f8a2a07040ef491d8382145c0f0491b88d610aa354c0b5052906de37686a8836706cc00381b692330bf41464917828a023c03e491586e6108a489c4d906de147c27b49118b12137c283490f8956103421d490d8abe136c279490b818e109a484c26b04ae01f2483c27305d20a32472c6070c0615842b888e4920b0ffc2184903816a115414785ab083524062f582cc91ff169414648fd8336216a47dc5cb06420a8247cc8f500fa043c19982de91eb080447a48f786de13ca47ac33105b923ce3d682eb0f2123c62b587f091df080c17148db880e1092460c3291181050e16f82e30286236a476c5390bc923ae310878691d30dbc21548e78b7a1092472c5ef0781238e188860291c3187c43148df8c42215246ec2f505f21eaa46dc23b00f9236626c84f291af15e427a48d58ad613d2469c25d0ae6166a0bec4c3099605140be48d1879a17fa467c6210e9123361c285d9087d232e2e985d5071523262d884f48dd71b4c37548c786de13da462c35906b60ea2461c225044e0f4403248c1865601f2351c6c30da61a8a45fc235028601f212ac25500f91afe37386be917b15cc30048bb8812109245cc3ab07520f1c1bf48b787fe106a45ac25d04ce1e52459c2c10f1922c62bc86008fff1ffc00a48af87ea0eaa23bc47b08ee2152456c8ab0f1a0b043bc48ab85860af43fa48a98e32209403e48a787ea132a331c6630d831b8436047cb8f961c1400a48a584ce1662451c5d30a3a1792450c2a3113f21c432a489d81e219b633686ed0c89107e2de841f09ed226e29685e4913310a41e68606912f11ac21248958be2180a449c407087d19de31b86769123051c05080e6911f1bc4338c6e10ce1223620485c2911715bc131822d010e166a444c4070875221e37386468dab02fc205842482ef05dc03e46398daa16b2025c069009618ec37186388c870174116463180d218c43214885832a0a32441c2fd1103067c146487f830e075a43ec52d0ade13d2352c19b051918d631a86a490f709cc1474879845a08ac0c2820c90ef0fe426348758b9e133c0cb81c109d61404439c6bd0d931bb4364467f8b9e091c0e08343053e19fc438c6ed0cd921be00080690c4a1b9431e46298002189e314862690db1b4c361486b84e20a3a341c6370d051b7e37386a08d2f00041d886270dbe1a5a134c3f904d21662434c30705ae08aa433c17102ca01f2432c36f0845) (ReplayFast.packedGroup 6 0x13b4362863512060a3439b827105761eb2529c4c314a3051425a49318fb2181c49887cd08ea17942d785fe949f0b0c5258776926326d43ea82e712621cdc16182bb0eee29363d68a4b83362912498c44706ca292c3ac80b102aa22dc3538637126203c43bb80dd05721eb2525c2e706261e4c0cf86a89493148c3ed44f189e229243e94a31816a21aa278c92708d617fc2dc85af1462108c27885e4949328dc17389270a5a13d40c78a47948e0aec3548736948f1eb4522c2710519290e23a85e4948328e43ec4a3f8ad613ca51ec5d70bc928c63e885ef0bda28c434c89a6947718843eb415782ae03c2366c3810d9928e62b58601118a16dc27946818d020d0a51bc6030bde28c43034a358ac2269a519c5ef13e528c63e885650aee269a517c52d09e928b626c850c945718743eb48d58a62235211cc5d508ba22220c3c239030d28a60d08290944f0a2408882de8e2b251c4ff8714944b02e45104187830e0822511c5e50a4614e41c14a2185ee21aa50fc6df1205278e0cd89e30b520a4250ec2b50f89286e05885110a4614ec29c852d10c21e3c410885d08aa0d9426789e38336278a50cc3f50759285e0628424942b0704490850514271b2c3394a118846283e2128a0d804e0dea505c3f1099527f62ac89fc84fb100c202869681b70a0c142835881af036c06b886e84f709ec13e86248d9b173c28b86cd0b52169c49089ff085d1b362e781c10a061b3c36686770d5e24842d5842e94130dbc27b8a078b7a109a502c261061a0d3a4e4c55d1391280e2e9850d0a0e090612081d2936b17544da441b88361a8635080f294030fd423a84ca926302c40aa8930933f173c22a83ff070203744cf82a293ff1abc33a440f8f460c343b440e381c6103c46648b7889222da321c25f0c8527f626889c893f3169c28146698bb613840e785088c7b18f403486250cd209344fc40d982a6036407a49e193c203d24fdc4dd09f127e60f2818103c527de03183d293c327840f149f59072004c00480110dcd1d76412875c893f17bc2f687430012127a4f9c56b0bfd26e62b589b893e315c44db49b9905e15c40098009137127be2b587a493570c94191863c8d670b9c18786a9032a1e4a24fc7430bda17bc4d54483890610641e2849e8c5700bc01680f486bf0d741af85c2878b10641e2841a893f18ac359849e93db0d541a8841a89071004241841893d702d44ad41618ca205824f3c78113cd27a636584fe93cf002400980110d6d275e05a819b13ad279604d80ce92d70db44b5475d80121d724f1c4ed0d8a18d414885ab125527860dc80d3055d277e3ca82b50f2126de3f489b693bb15e4303892d05ce276e3e389d984e626a24ebc4551279269600489a4930306544c049d587e2166a4e9c02f005a03ca072c0e5087d18b618e831f0c592746267851509d5273e1cb84ed0d7e1a3a4e6c6071397180c2b085710bde271a4e4c19709d5271e3db80130012004436e46618baa1982258c1b70c89039607284b10875271626c851d09e902ee1b084ec815b02b405d86968763124424b83b093871194499493d8a320d9449e49c18ade26fe2968594934f00244d34529888611542f285290f9907f618781fc937b20d430385610ae226842f7860293770c3c4d6c5730c0d268600489a0849320d44d989ac807f00fc0f040598492016410c49af8f3a15c400489ae9373004435d49b78026004400486da936b11842f241fd8fa207f24d4c0b5051d1986294854388ca17920fec9b3135100062a180010cc207f24d9c6030c0e17b42f7857d001126c62e9865a935f00440098684935b180c30385ed0bde15f44d049ab8026004437249a98c06181c2f685ef0afa269e00980110f95269600980110da51d76009875c934703744ce49a180260044371499f8cea1abc219499d81e6191443888fa832306ec0c881e0932f147426c898b89ee13d41e6837883f307e4480496f8ba623e629185e491cb065c0f241478b960a7a074c147014203a2465c30700ba089243fc5b90849203e18386428c4f080c313801290170a244c58010891f17d4247480785120a1c1de4805822a17d44b7480384ea09dc3144801879e10a23ffc3cd08511dee2fa877b05bd1fe6087833305b50946180825104be1f8e460807d021e0b6a3d8c28705c51e5e3a9819b0ed50a8613882a08a1f09c414f450b8a1616c4287477b82320ef23aec0110df11cf61ac84288e3f08ac11285630ade004c00481b48e331fa410280090fd2080c10280110db5135618384d48e2b17444cb40158e3e0052373c72d0dcd1b9637b86e48dc71ca437146dd8e021b7236dc7090db51be638c87fe8db31c7436c46d78e4a1b5a369c6f90da51aee39186ba8d6f1bf435b46858dfe1a1233ec70d0cf90f0638a83c086b700ec1ad470b87c2232a1c5c03910fd0e261f0838a870f0f841c3438387c20e221a9c3d906a60e0a1e0c70b0781004e00983c0801300241e0401180220f0200ac80300291b9e40780148dcb1cf400a46e39016005236ec7b100291b6e3f180148db3200400a46d7900e0052369c75d00291aee40280148d6f1dec00a46858f2e005233ec7f900290ef61de801486b70d6c00a435d86ba00521acc35900290d7e1af80148c5f19f4317466b8cfa19aa034c6b700d1000635b80008c4b1b94312463b8dc6)) (q (ReplayFast.packedGroup 6 0xf9c35382910c6e293e0ed80f2829b03444ee86350f59039e0a680e692cf054c3ed85230faa259c4da87d6945709842b784f309ea166c0d783c706f1275e4ee82710f591e4e1b0842282a703444ee87ad01da1f7c2e781c10f26054c221847508de11943eb87d30faa0f9e06e827112fa0f9c15141538f2603440ec80eb01da1f7c38281530a2214543ec89330e162964515415393ba1eb413887930382173c27e8a4f01a2076407580ed0fbe1c1429c89d70faa0e2406e8a5905461f5c337844d0dbe25f40a987d293af1a243c9c9dd0f5a07042e784fd01a21c143e683830092145c50987d50baa1e4c2f2852d0fb209c40cd891d0caa195c43886df0d7e0a8c4eb80d314b51e4e4ee87ad04e227743d680d103821f3428b8a130faa118422e87d30886293c3e380ed0fbe274405a87d90a5a26a414882e705fa260c0c7879304c215bc445892907f6166a52dc8930fa5284e2e780dd089e0e0452d84330b56169c1518a130a05296e2e786b10d5a19dc36582a30b52140a52cc47507ea0e8c1d5801d00a602245004a578b5610ca52ac40708ba175404c8424934f173c06e838112d90b8623082e081a303b43ef80d1134d0e3e2e781c1123a0e3c2814a4f81da187c3ef4a4d8c221412521c46f11d928ee4b387d693bb03b43ef82b5134d27461b289e2934f187c3e3497d87fe02d44aa496781da18743ef49318a72290a141c2830bb6073c157489d8ba617923e8c6050b6e13d2150c89d0541026621f843b029a0264073462f8c5e13ca3e4c3ff085d1d6620384228e0714b427983c70d67166c2c982370b191a2629c84ba892f02bc32644918b36164c11b896683df066c4e840ed83de1f1c0768a3a815b124424b80ac8cb72344317c02906f1161e1c084fe8a5318bc34444f18ba611bc32d41ef83de1f44278860683df0b0439b81ef05ce0c4418787590f2602bc29d852d12ea0a52068c2c10e6d0336066800501a10a2e22e88da83df0ad43d6827103de1f6c2e985e505820afc39b877705161f54232845d0f9a1f4c05a85290fb224c4148428b83de1f6c2e982bf0eee0b0439b85e508860ad43d687d10e0a10b42e880dd05161f4c23787cd070e01242a180a7015e1d6418886070c0616e42f785ed0ffe269a2a1c271148e06e428684d912a21f62145c271016a0a444a889310fb107be14581ee897717542a1428b89760b0439b80ed06720ad43d6828b02a61f4c05a8271052225440ca87d913ba1e4a0a9c1c10b9e09c43eb87050e061f243e7846f0bca1754385897d0faa113406e82a30cde19cc33a86bf0d961abc21885a7080a14042c38153007a0ea41b0836f0fb218f60cd84ec82a709c415186750c9619cc3198a4703c203d4059819502a6056c31e44bb856a1eb4138828b01da1f5c3e682c1057e1cdc3bb81c1009212ec3ea86b30baa1f4c520c45d0bc91ace1608737057e1ddc15a87ad016a1f4435989511481291e151866d01e512ee22b85cf0702037415186730cea1a4432586af073203d425d843491d3126c1ff841911d210ba51bc9a905ce28e2474c6df0d550a2e15a87ad11d209c414587d90fa228e451ac2e7051d23a614587d9014e28d43e682c10e6e02d43e9846f11d128d651a87db0a2e07ba51ac28b0fb21f441608737146e02bc51a4a3785161f6415f877712620ad44a787ac946b1d641888a389263063c0ca89c50af21e4a145c2b50f5a0a2c3ed85d30bca0b0415f87370eee14643e6846f0fa618d605a8950851714540f7c2bf0eed03b60f787d301da0b0415f82b50e6e1ddc14587ac89af14744da428b816a1acc4a88a370fb107f62b8860683df03b43e8846b03de17bc2f68a35134e181c1a5894283df11ac0f785e501da17fc301834b126107be07681fd0f260afc3bb81950b6616bc44b8603014e0b9c14a40ed83de0a2c07687d308d6179451a85b30bae180c44b87ad05ce0e4e053886a81db0a2c07687db0ba6179423c84750e6e1f3426b87ad05721ddc1c987d90a5314642e983650a51135e14580ed0fb6174c2f284750f9a11e439b8443136a1f541ff87c70ba203741c987d906ca0c6c150892b07cf18d433a43938ad607ba076c3e708ea1f340f78555051626d43ea83930a2603b21f3c28b0bca175c3d685af03de180c1c982e7149e28c439b43938ad61f62076c447070217341ff84cf06ca135c27486bd0d8a06dc3498433085e0e4c1cb84a107ce03b426184790e6d0a2e0f7856b03de15cc52682e705161f4c3ec8793033e291a526c1ef0fa213c630185ef0bda15c44d3428b8fb2177c2f181ef0fa228d430182e709e20ae429f87ad04e229341e6837b000a001c013828b11ce223414689a7033e15a43c94a4d84e2246c524c0a7051d13c60f785e3146a180c17387d90eee13c439b82bb149913c60f785e3146a13c43014a358fa216e42f785ed08460f344d344f18eee1f640cd82e709e20c4c3ac8903815e0a52278c5e303de0c54278890312631644265490383de1f440958897081228d2278c3cd0792246c09584ca83df1f44278860712061f4c23585ff0b7216bc2f785ed10fe108c2f289a706ea0f3c1e3894301f204ac0be80cb062a01bc047800f041a08a40f781b4920713c43ec87c71262181c4818a488a5314a44f1c0b513c5240e481853b0eed240e267851105ce066c29c87cd06ca) (q (ReplayFast.packedGroup 6 0x15a400948e7845615d438f48698c3a2182401c46708f60e1a361c0470d851f8e19081468dbb02dc40142d5860e04542fa880711dd016e19482da804300840b987bd00b61ef44e58056830b008c033405f8b320f242ca405b8c0e015e30e87c48043008450280570042098438087b71182017409a8869022a15d42b189c680af00844dd87c504c21c043db87ad04e60bbc02b8139026601741a7814900fa090c3e1828d057e27043ba819b0f7d015e01089bb0f8a1f8c3d640218042015c09c805f026609ac02d87c5151a0d3c4e38115066d016e01080570272021c099806d14ca21dc2658489096a11843e14057939a1f14010826b069e0cdc02d813501360b5c16a805707f2299202bc26b012a061407d80190f7e033c36e88e7058e015c2378a430b662192473c4dd034a07a40c6405b804227343e2805b010e09ac1a7833700da18743de87c310ee132c160846b08c2033c08c84b4830b18743de87c309960afc1608a0108d61dd439a87b313a21ee2010c021139a1f12010c1850f5a00843f1c0a71299061601087910e021edc46088950f8a239c3df834f1212095c08787e3026a007c03383b7079e0f4410484dd030a13e2473c0a705fa05de0cf8294804304cc38087b7004223040878909069d00863d6813900420f2c1e881330f2205dc0a4834f04ce24943ba41778e021edc484807d069e090c2cb402182721e4438087b700ce00840bb8909069e23043d688e7151e1f143e182bf12ce28ea547c7b7118a1efc0cf8273051905de099810f0292239c3d68791069e099c0bb8774951b1584303415b80c208b2021c15b008603d2545c9d10f7d2a261608a5892971b7c4a547b18be61ec250dc55f09e924fe1008224924317d4479c11505bd239e47387c505de1eb2473c2e7112a23942b988f291cb0b9c30347938ac2271a340c31b0f7d18a60cc81930c5119462b6855f13e9057e328815e8cb304440318134871f1964340434194361dc219dc51911c903be490853b0f1e148c430852d10ba14e441085110676034c15487c5056a0aec07742a98336133c13885cf03820a8c33786730d7e18cc365838f09d903be3fb89210a761e3c296885d0336148c43085391042144419d80d30baa1d4416289d10552211420383410f2603bc053887e8f27066c2678792868321743a889d1108a101c0cd8861099e170c1a080ef0f2721b43c984ec8683029c47340ef8c9201240778341052924862ea85e4875b1454267819b0c6621b40f784ed0aaa0d842cd83ad048a24fa19dc5d511da17544108a89112621142f285110a5a148c29d885d10c21e3c19d89d10ea20aec52587c486770d94267819b13a213b43a886bd0d8e0b0415d88710cbe1fdc3e2827112420cec48f4a898baa23e41c14a878aea158c4fa4a85822a04da538c2050ac616242a94a0781720a3a4f6c115091d11c647b836f08e2281a1f3c9ed07cd1c0e2b6870294471c2c51141198016046252fc40714bd120e1f083e50a150f9e1ed8482871f145c1c74351889a0f9a0a6c35114e100c6018814c81af00bc06b4a158b9e2852537c44f14dd177628d815286ab0bdc481427d86aa09f2072c5dd01c91f8e18187e28c4f0a1c31349a7888e269a2a1c5750a8525f6229897c94b314e452c4a238076288a08cc5f50231270613089c0910f1364443496b8ada25aa321c30d0c8526be2b989ae942f11b450b47cd8a4a1f323ecc56b0fb127be2b989ee938717544e149a1906a26824ebc5f313ad1c2e01d870a871300ec1c4438380760e0a541c5af13e52a0605a829094ff251c33b8640931716c44c548c78b6214cc4634a7d840a0b8a53dc5690c0129e606e844d02ad0d9e0e08a7883430d9c0d084ec94f3145c5094a178b66285a3bdc843080e213211dc4a30e29046608c8289001e00141df877b04760b8a53bc53709e514862908a2c841b0834114438780760e1a53ac3110c0d142627081cb0a1129ce1838111026d24be28984cf125d1ba6374874494e30d8c1b3869694df133c2898365134e29bc2764a618c421eba374c46b119d1b0630f8750812316542cc83c901220fea134c05500de09a41fc858d0a8e166a2fdc59b14c2166225cc6bd0d8206dc3748435097217ea439c87309fd1b4621986af0da129be35786c494db1d5c186879094d70bbc17587aa94d318843de423b84760822533c61d0fdd299630e87bc94c718744154a618a8e1632462c56b118a18042db84f894bf1164212437f803a0dfa4e8c4550a32274252ec005001e06d252dc0b9015e1d124d2c2ff05ee1fda3b1c7631349293e2038459142128ee139891893f320d42b285771341277641a85710ac2268207bc04908ae03da4ebc5f10bea27d211fc23b047e06324ccc0110012032a4b3c791032a1dd2453c469114d24de52782a29253066c13b80a9052121be21280a705291f76055828e8fb3146c46c41bf82de06fa3e6c58909be26623bbc58909be1422382c0d10fb9150e12e8928837f058c03e415389b215bc49b40ed93f210ba068c0d10eee03b43ef861f057e1f1a068c1530fb6148c068414d837e06ec43740d181a21f4c0a987db0ba628ec23585e481a327743d680d112ce03742e8842d13ae054c3ed85d301da1f7c3828449016a05343ec8a5b0fae24d43e683870092150a52dc0b508920ffc06e85d112aa) (ReplayFast.packedGroup 6 0x1b762e3865110be13642e4848308261dec2e587c30b8a0a042e185f10be617d443189a106e613642cf8429014e1b743b780c901821b8c11187a9032a246236ec59f05fe0a3a328c3e50b8e19443f984830b921b743f646518b8a171c2e585c90ca2120a36ec45d1145194615a87c10f7614745204503856a1ef2206c40d13d9120e038848307ca17242e3859f0a061fcc3f687eb0a4625bc23287e513a21fc43288a370fed194605a859f12d20bf43ca82910ade063c4e245038906172c2e385410b8e172c2e484830a060ad43284663902e20ec4e888488ca31f143dd8523136a2992281c1d90a82140c15a82e7061e0c444b389030ead150615a87c08a0701c428182b50f661ee42918a391515140e33084e3856a1eea241c59f108602d4241845f0f51132618889bc89070f943fa8843090626ec43144a5894a1ea222fc19505210eee42d884d10be207c1dd838508be147c0e7890f01c61b8c4fc837111b11296187824889070f943fa848305ce0bbc17f82fd0e0a1dbc3d482610b961f0c3d88071064e263c40289a100c6068c0b98139026a026c3718003004a0064112822d05b20f2404a84d48907167c4d443e58c3e0f9221ec52d13690f9631085c907ca218c1f1c84f07c603ba1f2c6210b92171c1f2843d1096214c4da84830a5a2162241c5c70b9210f4241859f03360a42241c0a7016a0f5221ec6210b3e25bc21e846108ba119441e8819016a274442884d90a3a26a414882f5031e235c3d1443d80e217242cf884708d611d441d8817016a274442489a905220b9c0c788c487cb0ce40ec80eb05910f8e431885708c2213a1f0c425004e036a1efc9ef0ade1eaa1eac84b051621021e1c8bd0f3d0eee42f884d103e248c42d43b98be218121d9c2e705f20ba443188950e090b861b2892a84730c1430042178dba0a520dec0a712a101c61ef83e500e220d410b882f05c21fa40de874305860aec3c087b70766066c4188597048a138a0dec217105e20d4038871107aa0f7c1f285930b2e144429d85230a7209143c088311026133c0248239105217341c0844f0336079432a86570cba06dc36486bf0d26140c27f892903de13b40d08399037a15041e1827d029a12942174239906a14e4409853b0f02085c41783e107c608e44e8882485c3085c417883500e20f841ef83e307ca0ad415f82c10b261edc1d987810e8614e4418881306ce274417043b3906a148c24142e1905208e4412429d81a610d210bc83500e20f7c1f2852d0b25007600e80528427065414a41d58616181a0adc1c1053902860d4815a80f309e43f14071906a198c1dc83bb00f220bc4dc856f0ca21e7403887b700f706544a940718a5a076403d8071056a2a4203cc66305c215541dd83b309ce13243ce857f114a144429185391026084c2eb8831032e07640f786c70d06197c492870500f20c5c19387e9048e0bd40f283430c4201240a8882b0e8611e421e4079850217c41dc807b00f20b74172830b0236028400781d5055d084e29187b70a72204c418879d032e07bc13889410d4a084c10b48a58f3a065c0ec855500f601c41ef83e50b32091413682b50f6e120c4a0883089070f8403d83e50ba6141c24184e103a5132633183b90ae61324543483983360782264c3b907760f7c1d983e50c3e1fa4130859910720bfc3b18a6307be0f8c0b985e3099120e652587b70c3e0ad43f446638f02198c12e89cc8cc7198c3c0414784e20c6c0a346638f3a198c41c83bb076615fc54b8a948cc70ee41dd88a513710cd615c833485c30ee403d83bb03ea0b842b989af1372082c0c38555114a1e040cb8663090620c44e586c70cbe2a4c4b88245106a0ad448f87b6952701ec0388a9187be0f9454e49cb83de1e02331c7810be215544e588310cc6180a10bc1970d8e197c10b87e9056a1edc48e804905821d0a10bc665032e091c17a82168cc70b9c18287e903de198c54d48a595220f7c1f288a50fd220d415c87b7033e0bd452242e187760ecc41c8a9305c215fc54c8a94953b09b42cc4a9b848e065410b4a9987c22a5c3c0861d106a20ac15a852d15120b044da87b710261d0c1b38828952f14c4133897085c308744b8883905c22a4a54ac61f0fd10b862aa856f152a1edc54885cf0a2220bc26783e107c61e040e088350a72204c0f786bd10e21b242808503070220a4308861d053a20ac06982e0952b187c3f482b510692a4e4188a9307760ecc2bf821d106a148c4b84a93877615bc28d818709052a4629d8834951f066c4834a3b8cf219ba4e6c83507be0f9429d85989397148c41a49c1861622524b1c47508c20e1a09fc13f01e1239e327857504550a960cd8858853b0a942cf829c8f63187442a46998c42215a271c31b09c5189e4e887e48aa702d43a744e3923e227c4bf42d58c3e1fd2156c1d9058d08d630e878e8207187442740e982921bb411a807d0116040c15680e88347080c006800705aa0c1c0d1862705b6018c087864f12c6239a111c1a70af61a620d1c1a3001a088c37684e30292193a271c307026908fe13889468347088c101800d000e0b5418381a311cd088e101800d000e0b54183828700c6017400988c109c61ec42f9814909aa0cd411f82430446154a0d1c203001a001c16a8307050e068c4b188cb00c6004c27187b1047e052403e48ef8afa)))) (q (q (ReplayFast.packedGroup 6 0x18843ad87f508ce11ec40187ed09461f943f587790f5e02e439e83810fe6254412687f0872302e44354041808211cc42a8041064b11cc1f5432386e610a214dc02306f509362e9851d1365090644287948083235c02087bd0f0e1fbc30f885712721e8c17a897283f724e43d1415d822a04ca023c50d0a0e060c1204041823e110c46b80eb07d6119c23d88030bc2178c31087e70fc21c1c3d787790fd61fb43f2827109460ffc287832506461bbc3f989b30fe2066c28c80ad0d56195c35c89050e36037c14d81df03c2011c020839102ba26ac318863b097a1894333860b0c220ec4269824d0b5a15640fd85448ddf07041c085170e361ab43658a4c8a1f1fac25187e50ef21ebc38387e10fce27143f989b30fe2066c28c80ad0cde1bbc30e850f0fee06e4286850b0b6e160430d859f11fd27161c0897f13fe1c6a4d9c4d9140614340038183132d08be2bc822e9333018409c468f8d1e0e5a4bdc36f0a6e0ea24b8c53d12e125e606386e289df21fc27748d78576235a4b8c3f707551f760fa818c842f085c13b87dc92d31fc4478847092cf133c28a89c892930dbc29783a2927b133c31ec5150c7911c6297847091d30c4c113473d817223a205ec0c3017a005230ac61d10c516861ae873c8a03168430a850092730c4c4d6492b8dbe25220afc4a3085d00ce03f815e805f00bc01984348c53126c05c897a842f18a410b471b89461f2220bc02f006625b438d4217842e0a32056c3650d7e1b7c0cd84ed082e24f426884d30159105e1b286bf0dbe105c49c490b8c3e215a484c61d0fed073e27081ce91630c3c45843bb86ee242a071c0e312121d3c1dd85cb12470acc3e149098776038c48449178b961f122e4c5c9108d243e2e4884e92130b0415a83e091f31ea42ba8563134123be2b6855f1341239e004801100261aea46dc51d1459167e173860287cb030c05e86e28127164c0498594839f073c28643bb87760f942e587c287cb236c29188cd0b3e26d41f248db8b8e172c3e048cd8b961eba2cfc5cb14d10f962e585c90f750f862e587348777038c1dd82b9056e1d3a1ddc8cd0fea1e3446d88e10b9221342cf83e5077623f414643bb81c61d3c2e4884d08c6171c42f87290b8a139c26c83bb07c20e342b587d90a36221c014837907e2166c26584c30b2608dc48b43e187c21d642f685ef06e50f9617483e491b7233446bc8df0fe9233646680e305761b0439c48cd91b6038c2cf82bb0e7223342e488d70e8e26d428e89890519236e07182bb119e1ce246bc2e705d2225439b48cd8b8e1d323efc7df05de0be43e347df8fbe1fda3eac84f05de1f52462c84505de1f4a3efc2e90fbd230608a8834914b0dcc27b4889826604dc0a0808502fd219e176877087c3101c22c85c307c21d6241ac0110012004c00a4831801206c21b9c37706e620be1e0801100260d62415c0110026002436b457b86e615ec27d48298ac227c2412c2f7051d204e01b803b087d202e405846501dd202e3c78821100b21744e8884483a7060c0e942e188aa0b823f4c3131161140e28187ee8fc72074227884a8f9b10244f347b792ea26043b944ef885613bc2ff40e781ce10ea038c07111cd095603882548f6301c447740e980e203a20d1c07103451dee0388998837f01c40df474380e228e2004c0710011004603880108e3f01c44d946ed80e2202a375c0710dd5094603882508d3701c438f401380e2004a345c07112f119ae03886ec8c9f01c4327465180e21a6a2cec0711211059e0388166828701c40a144d580e21352295c071118101f6038807c89c701c4433448389b215bc47b440d90c20be43f943b391ba1fdc17e879486a703241ba842a85ab26943b882f90eb5038e1a983b310c6038c3c685cb0f860ac416a43e587ca1c121d9c3b306a6038c3c685cb0f860ac43fa840d08b727ac382440d86a6038c3c685cb0f860ac43fa83b30b92213422d859f13520f962f882e705ea0bdc3d4876f0c0a15a42be89a1095610321d9c3530b922134421845b08b20f942e587c301c61e342cf82b10fea0ecc147445b86a621542e587c301c6116c3c644818846009c212445b85620fae31087f487cb029c46d43b9884610944688a0c86a7172c1dc83530b921eec23087bd01c61dd415f8a6087730d4c07185c90772118415c878487730ae40718787056a18843bc439b8c3e1f121a9c0e30b96171c2e2839b01c6171c3d8835287371f043ba83858a5617921a9c2b90f1508be18483b881c71944271885b0b8a120c1f285c710be172442685cb0f86104c3bd80e3103e1464024848111fa03ac2ce859f0e86110c22c8855070a029c214836109da1b1c362839b0cbe1a4c1f5891903ca07841cb822f06a60934335868a870b167c14840e388b61f340718385119a222401b84250846009c1b580db0dc626842708781890e170a240c4e307ca1fd4431859f137626f43d482e711090e6e1c6859f0d8a1a4c148839b014e0d8424047438b3e1d0c21244e389060f942e585c70f0215042e585c909c611743d8c5c511f11e062e485c70b8a1fcc3f6845d11f1137e26f85f314e11d0e05382908dbb0bb414746518dba1c143a182ef0b92120c20986510ef621342cf878110aa11643ceca4908491e0630e87438ca2218c32885c710be120c3ec89f306e61c462f685ef1341) (ReplayFast.packedGroup 6 0x29144ba87b710f61d4c189880e90f7135c15d8a250ee91fa605c895a8ec717c41848602846f03ac46b404f8756164c2cd804f043e08dc13644d79052135c23a891f11ad135e41480ff082619643b180ff09ae206c0cd84510d511d8e26b882901fe114405a89d1082619643b1887b01a11d8e2f889c10c061dac18487b706a91c0e3038a8d0bde26ba376c5ed0bde26e4303468f8bda17bc3b1459f8afa271a26bc82901fe104c32c859f0576135a300c7b31496206a26bc4510d1e09c45258a4510d618043db80b913de135c3b5468f88a21efc0cd8295120e02e406889c10ead167e209882901fe167c32cc4bd0a5a15ac21e8927070e13d4279802906f20edc1f8870312be166c269821f039e06c22cfc0ff08262624155c451052a241c52d82ab01a1135e189860688a30ba43f4859e8557270439742a789ae134a07fc82901fe235c414861f07c610b407f87510f1e104c4108805054e1f14269836710c10a9e2098821100a14b441483e3085a0e1c39685d70d1e1364283850d0b16162415382ab0d9a0d543b8890709c61aa406882e705ea2374479865908a11b360c7819510fa1eaa347c413100a14b44e8872d10520ce4430868f05ce0bd446e82d50fbe0f7c30881a3035e1bb4373468f90520f8c1c0851708262014296804908921aa40c781950f56261c1b08415943e1a3a1f1c4b707c503fe30f8829082a11e407780ff071214e423c889c882b20a430f878f08f203bc4278821088e0aec3e2831b04e2105442e88a310c2145c1c086cd0c1e285220ac61f10521e3c41082bb0f8a11e4077884f082a25bc43044158636111c20a86cc92570edc381491f944603fe1fa84750a720eac07f8a0091af11d45118a588ddb1bb419883330c9e235c03e46ed8502263c49086b307e21bb2485c3670f7d2416271813491ff01240f148f393ae23cc4fa446788ce17cc008410d81c2043405248d787f2166a238c5af0b6214c42b5869b11a211c234dc5310ad61a6a45fc53d115d222628b878c90eb15ac49388d490530ce420985e8882304444448a73014a018c2dc841108cd13ae2ab84ea8047008c1bc48258ade166a407c9ad0ee5200e11e858c8fd317c406846ab8c0607f424f45e98bd21fbc35589088e37150c29d87090ade13d4113880f0e3616f4100871900fa053c4f6471b8a7606ac27a85430b6e16fc26d88f3136d1ae64e0875a8d57071c2f487ef0e721fac35586b90cce1c6c24d875b1382276a38dc66708a602d449586470e361de43e8c2b90e7b21ac3d7471b831e066c0ca87f111e21e5425e852d0626232427d84f50bca1d6c248864d073e1f92377c5790fa11ae62f487f48d5717a43f581c70e72199c354469b89e616dc4f9466785ce167c2f788290c0d17a62f486318c42242a308c52d0ade13d42db84d504c6203a305c1b9007a07ca304c5b709a917a62f48621107917a646f81c70c421d242f4860b06121822305c74905ce1e8c05a82130f0e0ae451887bc8c1327ac3eb45e9838e188446f85e9135a1e8a2f4c4bd0bd1181644a80d08bd31d240fd80b502ee21420fdc2f705ea07ec3b445a389b613d2191c5a30bd20f9a0efc5b90bea17cc19141c7838e077a238c96506f1077e0ef88548897283c3ac43eb83461b6a0efc3eb038f0b0c02041818302071a0aec30b02b902b6127893e808302b43f7890b11ae02b43de82710c0a1fbc3c3831b0082112c4b7885312fe19cc31981df0f4624e42b9876905ee292c428889b097a14b42d885d51192087c47b88470b2a20642c08517070228520efc1c1048e065417a891f052a077c42880a70a2e15ac23888188c0b02b43f7890b015a20f43f7878711ae1ef413886010f4624e43b480b91049180617a88848ab319bc35f84ec88972154056c6211212188446b87af008202b41f585590c02112c19087c70ef2181405389510be227cc3f84605808202b4300842488971de43d7896f0fda128c3f98389038225fc33786730cea1afc36586af01da1f9429c844b014e03ec4a883a906de1fc2225c42712d20d8449e40ed8896145c1c080ec8c03188405683eb0ef2235c3d780410b6616e42048829113618043f882e71495156605683eb0c421de446b87af0082101c2ea85e50a2214e4291852d0fca0e0c3f987f1117e0aa22a2c1a3060e17042dc840908160d7416e8353040a0022074c72d03460c1c06285c10b721024205835d06a60184004820505ba0b8c074869a8a030c242f885c10812102c12082050c0a15f43b1424185ba140417140ad8082235c1f586210f5e1de43f580ad06421f1c30e86110fee25bc2f887f304e2090445e84bd0c021e543f8855510e90906173830b140e1d6a056c621121218843f5877911ae0fac020896f0fe602b42d785d50fda0ffc22287790f5e09c44bf866f0ce61b7c36586290eb609043f88515099e0ec4304863e848312f43f482e7048102b63d787070fc21f9c2f285110a5a14e44bf87f10fca02b433745018292046a228c4e709b20f7c27a84f3035e069c1ac40ad88a202b220ac19b04e207044bf8515099e19bc33986bf0d96254428084150c7d143e45e87a489a70e1c12644678512044453e8010876307044cd4325838201e2020c04108e6215419280418082235c1d887ef08ce1da225ec52d0e85119e3de8a2510790ec6020844311ae)) (q (ReplayFast.packedGroup 6 0x68c183833306620774271807d081601743738681819204e233fc51903361eac46e82470676195c35f8295051a029c2d480bb085519ae235853b04ba17942d9842309020dec1e385458aea166a0ffc54503fd18ae06080c9002900be31584b1005d1996410884f06ce059c43044d183d610aa1c2ca57128d088e09b866b132107fe0d181dd884a108c24080c106b1059e235896e81cb117420380e5076a112a07cc457089e211a027c0e3009d02fe1f8857513ed013e07f8384805b0ce4016874f01c6071c02780f903ba088c42d88fd017e067c3c683f5018f1ea429e88d2817f11b42ad80bf018e063c394885b11fa0adc0cf878d0b7217b42f787a90846268412e894309a207fc0b345db89b6286a268c1eb06f60f3411440bf817e25e2117c22f0daa1b8a111c9f30be2088a07cc1dd09a200b43a7804f01c60ce40e3846d0ab603e4453422388da1b5411782230dc51346016874f009e038c19c81c703ba11b436a84d1045e1b8c2ed82238ab626f44f980c5062a17b42f782231341176e0ee81d509a108be1bb822e89a318b40ee802d009e038c19c874f038e11b42f882b7877217fc20489dc845f031c21541f789b2146c44384f3039e01660148358809f00b442180590c3e218c027818f10ea1e340ca87a9045e134438287e90edd07562f889f280b300b43a7884303ba04840ea878d10b60adc3e18059009f00b43a780e30672071c421804f03bb00b447041d5805a216c42180e306721d3c0e3819b0c3e218c027c121009d05760cf8a44827717b42ff412185d20bd417b87050f521dbc2b981d480b321ac0cf80b90f5224e43b7404f920e0a5438280a701721dbc0b681d502ba2772016c059058601640168339068603a402c804f005a038c19c81c70686187c3c782bb0f8a09c444d85b1142e1b3416a828c81d32a0c44d402d80b203a401682c30f1100b6074805906720d0c016896f10b100b602c804f01d2038c19c81c70c3e217415d87bf04e21a0422884b7068625fc33786790bb61c142f582cf059a00b42b985ff0bda17bc43f866511cd00b64bf86730c660704138882d0f4a2604123867f03ee0a540ee813b024200b22edc5f10c0617fc1848561130226e414a80a7117503a602c82c30c3e016402780e30672071c1a182bb01d21e3c3ba84510bb61a0c2ff86030ae215cc2b089e7062a031445d46838bda17bc43f89e70ccb03e450545db8ec61edc52240e98672038c0e383430bb60bdc22887df07661dc41ef80c501d210922edc19b1496176c316c9070e09176e3e285f10bb518a62b887928bb717fc43785710ac210244e3404f8672016407181c701fe176c30f884505860ce402745db81c603fc15d87b9107e187c42284511496176a1c2c61f10890d0e23c812381c6071a02cc0590e621ba430f81230ea108662e983848247233c07180ff0e8a0ae439a84510a7617942d98393112d016619c81d90dd2187c3a882c50bae226c07180ff0e8a114402c896f0e9901663a581d9131218a43a0873b0dea21bc2dc85ff0aaa07bc54786c70e6e1a0c33289c106120a543978733042e091c02c82190c5a048c1a146e981c603fc37446c18182032437246298c06181c2dc849f079a108a2edc2c30f05156e45d887f13ba17fa019c5d7006513a62ad84e88a9f044416b80cf004a232a0c5c54f031613921afc00900260d7a0a3c3e5028d14d612e85348763173c1d84445888a18a229ac1ab0e3503b62e680ec87870f0c42242a181c60a821a8c5d106a1135e183896089a30c4c12443b18a2a0ec2241c19b128103be30f80ee8553145c154410d850a0432233c05112e10f9e2e6892e87c70c1c23343df88c203ba1cdc51b09050c8e15f8a888447137411141cf8bb6073a155c4e707bd08e62f882388537258c51141eb879e0a6a019c5db10bd00b60168032828f04e403086e281ff20a420980ff055614d419182b9028e21d42b5869b035a0f8c1c6837907e2054e0f5859a828f0f9c41480ff05560ae429a84d10ba613640a988a3126223744b184d70a4206e40f384f706c2287c3378147073513461f380ff05720c8c19c87c1081a28c21f3c82901fe0aac16183230e9a174c45189630a42079c43a86c086470aac07f8829082613f421e838907ce21d42b5869b035a249c19143e789fa20a4155843d071203fc16186c107ce134430f8821146211d445f893111ba07b42d8887c89a309c418d861f109e251c4ff89a687cf03fc15c839a864724ac1bc847503da22fa155c2ab064603fc16182b908a21d2c51887be85570c8c07f845105720aac05a886b13d61aa4068819f0ec61e42155c0ff05720b0c228841307ce21ac05c872f0d560c4c399819f05550dfe29d837e87c720a407f82c307c6114426b8475136228c43e043e38e9a0f8c39f43e785861cd21f1c47513610dfe23a83f5117e24c41d185af11a20dfa191c3230c3e2172191c82901fe0b0c25b861f0ea20f8c1ff8449016a0ae43e2831b04e20c8c4a3871514fe289433784d107cd135e51887b2864709c418d83230e290f9e36f83e6864709c405a8449128e289433786df0645111e223893a81ff20a4209833901fe135c02788d70cb1013e296856b124e13d425e8479144619641fa804e89af03fc26b845113d61aa406887630f6d135e07f845109ae03fc39882bb0eea) (q (ReplayFast.packedGroup 6 0x14cc046402f80521a24017831881ff1204211836b105d03e62378533011a1c2c499408d86de0ea41d1808d00a6006c00c8a0881cb187c07f404f80521a24095804f005200b40728155063203e431087bd02a6214207cc46f0a7e03e20a9c2e7148a21ac0cf80af0f460c4c3b440e5805200b4075833902a611bc0ac853301ca17920acc1550c42013c173878710a2292c3de41558052054c23785d70bca14e40144153809e0c62096c03d0d7e02ee05d83a88257013c31840ff908a243c07f40f989e20dbc2f28389075203be0f688c681cb175c162404f805200b4075804f01ca14cc1fa88d70ad6054c43a40e5805211d402789b1005e14fc4da85e5071216cc072889701de04ac50040ef805200b4075833907ea119c0be40e588ea26c429f89b507120dfa027c029009e00bc15c847505ce187c3e28a430b661c52017c02d046e00a601480ef137a00a446f802f01ca297c05380f90e0a09cc51a40f981f2075407740f9805203bc2f8802f01ca237c22c82b6805f00b4014884308b600a407c878d01de00b42f8830906161ea43b7802f10b61a6c32d887481f300a4016884301de116c184830b0f521dbc0ca835481cb00a4077862110aa26f401480ef005a03943d483130ede02bc07c895b0e09039607c80ef01ca00a401680eb0672083c18a856b13e616e42f685ef13420fc4096847f09862944265412d86e60f4c096842881f303bc2f889f301cb00a407789bd01de00a401680e50e0a03e4189876f015e256a07cc85b0e0a1ea40cf890681cb00a442d80ef0be2180c077802d00520c2418587a90ede00be0cf8354805300b407580e5005200bc22e82b914aa08641c1402f805203bc1c3802f05ea00bc01480e901dd00be072802f01de00b40ac80f9057218840fd815510a21ef449c815d0f45055631088470f7a05543b4415980520394077846b0a7617942d985af0771055606e81548053039419c8029053a172c2f4853b136900a6072802f01de0e1c0ac84710d3615ac43a8029124e079c1bc8521125505560aa80af0541056607180ff08a200b441d883f02b21d944e0870504e6092c4a3866f0cf2241c480818f033e07d43cf825d0ae623a20acc0af1442092a072c0e502b21754106824788ba226a106c0e502b20ce421e833081cb039401680ef02b223ac075833908c2038c07f820d0f0503960ac802d01d60ce412382e908ba25bc162838301c90ba6123802d05d2188442889d11079091e0778159005a03ac19c846101c603fc123820d85ee0832123c02d005e03bc1748247063a1c12123c0490bf217c44e0845101c603fc41f876502aa091c3cf830907850ba640a80e301fd08362038a5f149e0ee42408423076e250c1e681eb078e181c09580cb02fa0c540078a5d00de023c106415981de05641c3833901c60ba42f482f5863e188417a431f8a5a174c3ec891114660dca17ac56b0bfe16dc2f685ef125620d2174c65901d311ac074415981de00b417a870501c603fc174878311d612dc23581590bda17bc18f89e685d30ba43108a8f10a10ba607180ff063a0ba41398a8f149211ac48d887f117623442ff856111cd0c7e1f88a5312850c76547883e86371d9c3ab83670ed90c6631085c901fe20f2123c247071e0cea17ac2f505ee2704310878710a21da40fd819b12050bde2f880eb08d627042ff83b9081610242b8856107821dec00480130b410bd607180ff05ee1e0a017c02d01de0c6438281d5005d0a7607180ff049500be18d802f01c603fc2f8862104960a7415c87bc853b11ac1dc85b30a761792125c2b90f7100be017860d067a092c07f883f0f06066c4e089030ec9092e2f8845d080e0ee2017c5f1063603ac19c86210c1a03fc01788150f6620644e085d708d617fc2f283b90b2210240be84c300da12d2017c2f50c1a03fc31085f1005e0a744e082f7049602bc14a819b13020c2428742f7907e066c17b402f85ea188430680ff067e184c2f8831b12ea0bdc4e08159052a02bc3ab8281005d05663c3846b0bfe0ee42b885610f9900be2eb831d089e00bc14a80af0ed61d843b4815902ce1db218ec9030ecd0bde4e083550ec90bd617a89c105ee0b9c2f888bd0ea90a763b18772849717c43aa87690a0211ac1dc40ef81de23820ffc1eb0851056618e831f062e0e0422780490a3207fc32286550d1a0e5c1cc8363053a092c0ac89e0853b18ec34e83ec83ff0c5c1c084cf036e1b241f384ff0372186414e82ae81df187c34c861f03fe03bc1ef884508d60ae43e286650b6216cc33588dd0e2b09c43ce466587be2114235889a81df187c1ef884508d600b438a80ef0f8a19943c747158c3e0f7c422846b03fe175c44d43df81fe0f7c48746f58ada13ca374c3730dab17d444640f981f2206407c844d102d1a0e2e9851d09b2141c0238a0309ea13dc20f82870d051b3640c88470f7a0d9c42946838a8e170c33fc5f506e519ae0d5887c8c5b1754449438581ba21c40db83848663038c2f441ff8c3e1a6430f885d009e0cc43c781ff033e19ac3d54223815e21aa0ffc02d0c5a11ac19c82b90f8a19fc3b88a450e5a0b9c1d981ff0346077420586e7019206a40308223027119fe0578a208663187c42e8821009e1a64235802d0092066c0ec80eb06720d543b8867f0d060cc41624683833618b2198c72d03fe) (ReplayFast.packedGroup 6 0x292c3bc40fb8c2e18e2074c01905ce199c3ef82d5018e068c0b684d713321b6a04fc01901d2027a022c27101c60d9422a80b50e0e1f9c1ff844701ba106c34f86a7008a21c431b823f054603c409f823302c103a625b80e90fca1ce400c87070fce26d44b785e50fda1fcc2d985d7089e1ebc06e8271084a1fac05a89a7133e1ac40e286370cee21ac07980f1047e199c4d28045027a0582074c01901d228f407d412381c6133c28a887303dd03ee3f5873901f6112434487ec81f703ec3d787eb0e7202d41fa829b136a0eac1d187ed007a0d8406e83ff083503ee00c833101d3290c2d984248187006404fc5e50b661094198409d88a602d406e86a112f9022e045806f07ee17ea00cc09f0fca14e406180190e7203ec04e870b115e048a04ec09f0fca14e406185e48033027c3f28689013e1f94053801901d20cc200cc0eb0186027c3f280190e120fd40d9821f019e033404e809b04d20b9c26584c302e2059410c814284d3087c3f5809f0fca24c42eb8a310f5d087e04f87e5014e03a652180e907a506ce04f87e5014e1f1c07789d90fd60f4c52140ef8cce1f7a061c09f0fca028623784750661027e04f87ef01861fc429680ef036617942eb80a0836706cc21083c1121106d61ef87ea8187030c077c09f0661030e05080a701dd02fe52a845d12de0e0a050c0a7013e1ebc19880e910d5027e05380a10fe2027c16181b50ef1027e1c680190142030c1be87eb0e721fc406780cd13a2027c04e809b0ef2087c17386670fbe031c05f83e30bea24844f682e3029e080419a421f81861fac39c80a10fe227443bc80a70fa1030e05087f1014e030c077c2b90ef20dfc074c0190cce1f7c16a80c701820faa063c6670765030e05087f102ce1fcc289846b053606cc39c838d0032029c3d78a550fda0c74509853b037217942d985af0772031c12e80c2818f09a40f940a1814e02843f5846b036603a444d85b10bae21f43d780c3876621aa050c41301420b0c15c8739019a1ebc51880ad85ce199c1d985350fbd02863bc843d0fda104c14d852d071a006405380a10f5e09343f983670e7211e444d821f131502863bc84130a5a0e3400c80a70e120aec06780cd001e026c05080ad132e13640d8856f01ca031a056c09b082614b41c680a70e120a54173866707661f7c2b780ef0c22039435980c707f21822050c1950f2a24e43fb818f0e1218441844019814e009401383c30fde0e3c00c87f10a5a13dc1b185b10f2a226c23c846b0e721fac05087790766084a050c2b90f5e0ecc51840198032009c1e187ef079e1f941c7801f004a1c241c282e707661f7c16a80c301921ce43f589d10ef202842a180ad0ac6002408a8904870b006401383c30fde0f3c3f280a707261fac1f3853b07090f9e23585e507a7175c39e43cf88ea0f3a1c9c39307a61eba1efc73913a20ae43bc43d385721de44e882bb0e710f3e29c8a18878718743fb838f804a009c1e08667014e0e3c39e43c18fe223c429684fa871f0ae41c2c77906ff066c14a436b88260cc21b1c52d130d0d7e26e887c8143083c45a80a086ab1c244db87190be6158c115826309a90a7629685d705020a7426c89110dd10cfe2f9867e867b225c2d984ef0bc90c763bc873911ae25bc3f283670fe50c6646681c6862b0d9c41d430b83461cca153c8a3056a11ac15342cd84f219ec33b829f059a06e43ee42f784e6067c17ac2eb05190946102825104550ade18381bf0402016a0dac2bb12a21eba0d9c0a703660b9c17a41b3856e0094053818f05ee06cc0da82e906160b5414a430b8fee029c0d18309929a1f1a17bc7f5031e029c15c894f0f5d0ade3fa84bd056e029c17ac18f05290ba630186070bde1ec2164c45d070d03be04d809d01dd0ade01282d5076603040d386da854311643ac429d8a5a136446c855f0ada1b544db42898a32272213fc531104904762058409023907960cd81e484a715b42cd424b860e0a24208423d8ace168a11bc3730de9088641e845d108d084610882cc810b04dc0428132843f063c4a74219890e12d2072c21f01c9083624284b483f709c413987ac83f3163c27184c683e317441c241e9878207a20f6c401083107a6008835e83cf0fcc131854482b30f6c0ac41c9889210b420b84b113a504fe09e813e82fb198c3c2415d89c621da0acc3d90f92209a0aac3f11416131c23084b482a709fc0fc412b8bde0042090c1c9031903be2f98a7c81cb0884129890480470f3c01140c793aa013e31784f4805b002c00186e4805300bc19c802d01d600a402780ef018e237c1b7846901ca219420489f914ee0b22063c02f11be00bc02780ef005211a42ad83f5137a029c17380c7052903be014802f01de013c2b5892712d61c444f940ef805e210c0278029005a188442a83f5018e048435440c790b623f40cf80c70f19039623485bd10c9013e470802f805200bc29f84bb0052013c27880e4809f013c07280ef025600a42378155005d03be318802901ca11bc1c4802f02a625ec077846f02ab14fc2f2415381ca00a42378389005e14fc02783f5126222fc23383a30b6216d42d98035009a07a40f881ed06d6166c2cc85470b1a15fc11e818d03ba230a072c0e5063200a4017853f009e11d42f2812b8b5e180a017c339005a03ac1628029005e175c521408d88de))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9417f82fd05de1db43d387db034604dc027c05d00c2018c29586d7009e289a09bc7250fe615bc13082510456200c4df885e824706fc15b8201024e08aa077c85900521fcc077876d10d204362b58a7481e30afc42f40ef90be00a43f982b50f8209c4160874d01db02bc14740e98bde17b441540d790c20b9c17e82ff05de10343d3876d0fb605cc0d180d70dae030426b40d780c21a0203fc0290fe501a618382b70269013e2fa85f31055012e24486e0802f037405a827101c61a7c3538871036e18dc11f82a312da0a4407980f1027e08cc49b801700fe012c03483810ca6013a063c9010e09030e35f863f03420282056c4a30ce619d436586af01d90286202840304fa0534274409f8c3a2112049c30f1179023e4c1886680e300bc05380af00e213c40478093061e0c143aa809d85ee0342049c6030b722264347408f8622180c30380858b7217bc2f684290ffe00241bd407180be1dac18886030c0e16e42f785ed0ffe239a02fc0190fe9013e0ed8180808b133c0e080d6803301143bc804f00321f1c1398085051900660228779009e021400c875b011e0aec4818738809f066c3f8852d0286028426c87f2803300644e087f6803301143bc80190e12023c15d85d705021ce402f80710bc602843f98161015a0e1c48889b70bea024c26c829d0b86141c198804f090a162c0fc4093822a1f940b087f113a21fac2358409085227b40f584b3028a04c2038c08f05761ce40228779003201c202fc08f05761ce402287790032017c038c0c30a2214b429185390fe21fcc3f2819b13a2133c02487eb051610ac3f68361089e0e044e7405f80e2023c2eb82bb008a1de400c87090bc602843f9809d02c202b41c387e5013e141c285805f0b7a13640e8826d0fe2024c3ff81b4815b24c4091409f808a1de42f180a10fe6162c04785d702c21c2403883b50032027c03e84b502ba299a04fc709013a0edc1408333021e0b94056818704120abc0e78437070d02760f384d4811f021402287790f5e0b1404783430185023e2968a4b0fe101c6071804500e20b14020834302da282a038c0450ef2006415d873900e2030c43f852d0a721fac31387f080e30aec384801900e216e41da80450ef2178c05087f3013e0b4416980ad011e055404e8130815b01dc036826d015a04c41e883cb0b3502b6086816502820cc4141842906ea1b6a04fc2bb0e12006403885af0b760edc04f8333021e1fe4099818702820aba04fc5b9076a00640478155027202764008330811f01143bc85e301421fcc2dc80190e12027404783f302e2166c3ff8330813b16bc2db807d02fe162c4b1850680e30c1c0318070810b01143bc80190e120b9c33380c701de0b5404e809f0bc602843f984df010a26dc03181e709aa01c609b82d9021e01c2042c7090bea045404284d4813f0aec39c81a300321c24061852d0a721fc43f289d10fd610942dc84090816135436d805d06a60d5204ec045058a03a418c4045915614ec15c8739013e1ebc2f080450fca06cc498846f0fda1fbc3f580b5146206bc333894f04ba1fdc0c7809d0c160d42022c8ab0a76027c15c87af0e7207543fb80450fe202b4533846b14621faa056c0ad05a901160ea821f0fda22ac29d809f05721ebc39c824b02be12dc23587eb008a21aa125c1d50fee22ac29d809f0e7202d43f5846b14cd0756455873905721ebc33381d50fe221ac057875b138224e43e382f70f29075610f87ed11561ce4333853b013e0ae43d7824b0fd611ac3f784a301ba0e341c3844301c60c7c3f98381086a1ac433b88fb03a9092e518873883ab07543e3421f915614ec0b0809e808b26940224219815e29e20e2c439070d06ce29c8465018506be0638a3082bf24243f7413d87de1aca072c51711fd035e3208677054502860ec80c30e1202840c7819503361e543f881430b6e035c17386670fbe0b5444584d506860b1206bc0c3035e02840cd87f1031e06543ca836306c2030c06b80e50fca048e237833081cb030c050818f03361fc40ca879506c60d8406b8143099a15bc0718443071a145c1c080e50fd611cc2bd873900920e5c34686c909fe16042ca859304c60fea072c0c30142063c0cd87f1032a1e541b1836106d6035e221847508f211ac3f287390fd6145c1c080490829028606180e5014211e423587390d521faa050c0c306861fbc05087e50186145c07281af070210b4071844300321c1c3f387e10e7211f40af87f112520a3414a81b30b4a09d405987f7027a127424986970aae07bc09186c50972161434986c301ad06ce146829504e602bc35c87c6827b1ce43f28517051a0a5413986a3015e1f1c2ae875b0f2a0c1c09e415f81421f9406180e5035e104c22187070fc2139c02483810a2e0a3414a85ab04ea09dc05986230d0e057c1cc839707d20da20afc0e30d1a06dc0af40e58142030c07281af8fda0586230845d0661039633387df018e0b540d187e501860064384816108f211ac39c87eb06ce27443d787f10ade18440d786db09ae044426080e50b35058633387df018e0b5417380c300320d0c09ec1a30fca1ce41b3824b0f5e1b6c0308a8506aa079c09c8137021e05fa050c0a10187027c15d82c30f5e1de406180e9027a1fc42f285b1148a050e0c7819510fa1e5209ec09f018603a415d87af0586) (ReplayFast.packedGroup 6 0x1adc0e0802b0e5200dc33e846f005a1b642e8803b006a1b9404680dd0d760a8c2678515033619bc35f8539017500e62ac82a2806f003400580030e5200a436d803705821b9201bc00d0016000c01486db006e1b9c015802d0db21ca435b80d700760d9c18e803900e2254201bc00b001a000c02780ee805b1ca401d803708ba18b2015c729001a000c005802b0dca0b0404d402b801a002c001802b0db201ac03a807311521adc394803b006a00b435d89d10cfa119429c88b8805b002c001800d0e5201cc01586d90baa1adc02780d7052e00ec01b89c3049a00b42f18650805b0034001800b0db21ca44e1867d009201ac03a8073115202d401486db009e005422980d7005a1b9c3a182e7061e25cc342402d801a000c0058729138619f4035807500e622a4027801501ae126409b818f032a00b43424137923a252c32b402d800600b439489c306f20d8a015c00d0016000c035807500e622a4027801508a6035c35b87290e2600ac1ff813d0cfa28c431a8271016a0b9c35d80170a66255414886e7031e06543778684809f06bc06b82970e5201d4039806b00760034001800b0d6e04dc16086e5064619f402786bb02ce1b6452a89d11151059e0068003001604dc01d8729064619f416086e50d6e035c1b381670279013e0068003001600ec39483230cfa0b0437286b701ae10f415383670db100e63918039009d01fe27e807e831713f40c5408b89fa022a038c071009d0a9e153804e866313f4366431b89fa0c6a18fc683009d0c7618f804e82cf059c02741f783ee013a18cc509009d0c264d8804e808f011c027430789a6013a126c24d009d0b961cd804e85b3137c02742d58a42013a169c997009d0b4627e86b28587177402742bb91b2013a15cc777009d0abe443804e854b13c402742a18fb2013a14ec4fd12550a2e501804e850719a4027427d92de013a13bc661009d09d6489804e84db228c02741cd839a013a0e5c1cb009d09a62c5804e84c71624027425189c2013a125c51d009d090e2ec804e8467174c027421f8a4e013a0fcc51f009d07b6292804e83b713f41c541d789fa075a0eac50b009d0746286804e839f141c02741c789fa13920dec4d9009d06d627e8388836713f42c641a189fa0e0a08dc51b009d03a6291804e805b0034001800b035e1bf4016811b013500b600681a10e5211e4016800b000611ac37c84610e3a06d4074870c827b003400580030df200a43848729057e1bf4074c1b301d1046e0058073076a068409e83c90e52132c0b9811b000600343698037058200b426180d7007612d42ea889310261be42e085b9068e0d2c05882df04e21b743e541b5834204f41e483cd0e5200ec01a8475074900e6394803b0072174c46d41a1827a0034001800b034200520d9c38d0e52035c14b803b03b20d9c1268724834315c430e872c827b1ca406b803b006a0034001800b027a14440d786fd03661c341f781a108f60e9c237802d06da1be431a8722835f0034001800b035e026a0d9c5110e5200ec01c85170a321c9439185d3145904f6394807500e601ac0da88a9037a04f438680290e121ca416080290e1206bc37e81b3009d06f6394806b00ea01cc0da88a900521c240d786fd076e035c01d80390ba6148c28685b70b7a16fc26c8723038e166c1e381bd0851071e03a800d0006002c130834506921bfc10482dd05ee1f2a0dac0290e1206bc37e8729001a00ec01c8035036a1c942e985230a1a13644b7872308860b0401689d113c61c341b083ef074d06d639480290e120edc03a84fd0b1a06d405a82c10ded06d60d786fd01ae1ca44a881b5137e1c8a09ec3b70a7204f20dac0d704e2098422f86fe83671ca406b8297007600340168a5506ce1c720d7c2bf0e510686394803b006a14e41d541818abe164a0bfc2670a62166a0b2c49503d90586176839082bf01244c94143816628a209bc00d0016000c04d40d78e0200a406b870881df187400a40e993a21c8a06bc2b50e51026e01486da8097026c025404f80521fcc09b804f10bd01fe121858c809f013c3c58029057e1fca027c0e910c203bc429872500fe0b9c06b82ff05de0bf4206876d0fb61e9c0b9804f019b04e4066806880ff01fc0a182b510d61f020a1c74d016a210405380ef10a611ac21285b30286226c152414380fe0ad452287c081d301fc077885302be210407481430b6616bc44b8603014e0c3c3d38295032a0afc3c5414381de214c0af884108d60afc3c5874d02c2207402482b50bca050c21687e30f82037409f87db01d2267452580a7067a21620b0c15f01de214c42082b508d617940a1842d07120afc3c580e90f8202345258858828703bc429884108d6212c1ea82a1080e050a0afc5410e9a03a4518415d864e0a0416e4129861e29ea027c1a30e4a013a092c0e30582071a066c0cd024a026c0878129019e1bac0128991069d049609282b681d30b9c30188950c0e03a43ed857d05d61e9a0a1c099073a0e0a09fc5f1060a180a078c27305de0a32077c0ef01e21e2c0cd813f0fb609cc0a1876d02ab0bb4146414380521fcc30e8861062205040748602828315c453a413f80521fcc09f830510d104fe30e889510c104de160885e81e300a407887f281df216407780290fe604dc430856b021a08e43b682ed0fb504de17380290fe6)) (q (ReplayFast.packedGroup 6 0x1c1430380290fea09cc188830f0ede04a43d443238b6e235203cc0790546265439b42f98eca26a4397400785f200a400387f485f314b419185ed0bde0dcc17c43238bda17bc1b985b70a6228fa003c5ed0bde0dcc2db84e7137213cc298832301d604342f685ef06e616e42db856b09f210a44dd8025000e06c2191c5ef0bda0dcc17c852d0e9e17b42f7837312890be62f785ed0b6e13cc27b85770af20ba600988308007000c502805d00e10b96242878085a7122c24685c2859b00a43ca4027804e20ca164c4070895096e0b6825a83f307e40de88f6856f07742cd414584b609540a2817b054f01ac03982690b310a8623b817904a901162e7804485370bfc503415f8a2e057a11bc3b5046d023e165808e850b14c42204277896e0fea00ac4c7002909be262801484b7130c00a4255899600520bdc17b002905a60b48014848312ac00a417982f20052110c459002908562318014840f12fc00a41f7898200520f1c3f9002907761fa801482e712bc00a4171895a00520b6c3f1002905660b6801482a305c400a414988da0052092c46100290476235801481ef05cc00a409188d20052013c149024a1dfc0ee874101220ad43da8271023a20440ac8823016a274441681bd04960a9c00a81e30d2a18dc1488a310c9a03dc0c7819505ce1d840a884f705a61e6c013899883c7024409282b5023a1dfc0ee87411022056441189d1105a0a9c00a845500920f641eb839506c20a8430e883682b30ad40ac88270122117413e415983ba1d04092877f023a204402487b504e21fec1d7870f07b60f641eb80e3089e037421a86b10d5a18dc33b869101e60a8c1ca8399016a02a405981bb0a3214a41b4411d8f6a07743a081250efe024411982a5104602d413b811d002a24d44a8882c823b07743a08453016a09c4092877f01c6209c0ac80dd0d620a4431b8677126d032e23a80148123078c08e80910c3a0052048c74103ee20cc071844308c211d441388110052024406587e683ef1d0441983dd07b2038c0a482b50f6a07dc2ea89b5057e14443bf81c10a0a1b3c32f829b0646226c408882d0336057a0fbc2bf0e82209c0da877f06ce296440841e390660776160814980521f9a092c029057e1f9a08ec11d106d02461ed83d907ae012428b83990d1a06dc364842f0b4e024208ec83307b60f7407180290fce04fc15a87cf0f6a17ac190861b0de619dc4bf80cb857e1dfa05ec2fb110102461ec83dd09fd01a615282c90bc900e613782730b8617d438240358052017a00ac01510a200d409282070f0e02f442a80e9054a09f42398749042a0a5c4a882c5015e09843b4803901de09a40484039824a00d442a82a504fa11cc3a48215040e1e1c00a885112a202bc3b480bd041e0a5c162840f04c200e45028139026601a40f58149023a10a201cc01510a2081c3c380a7033600e414a404186420b3200ac015017a00d409282e50b6a081c2b782af023606f40d382bb00b20a140238387085a032a00ac041024a02f42b7803502360aec19f80150fad010609280bd006a15bc15781a702360aec02c840b037a170c1198854802b005405e80350ade0abc0c780f0806b00d402080cb90aa211c09284130442175444d40418b9a00d4092820710aa032c07c82c10081032e42a842d024a081c3c380cb08e61d240fb8330819700d442a82070f0e226c01485d70fde0cc40ee4035840e1e1c00a8851006a20640d08855033609043de82710552034c06583670e920a3416082f90fdd032e0928413108e0884316403590a200d442a4007801e001c0654039824a02f400a82ff05de1da40f187d6806b133c10387870a2a049452186890b6617142eb8029108e066c3de87ef12a20b0413881c1014e1d2401a80dd06c200e2092c855024a02f4107825b107a1d2401487ef081e09843b480b5056e1f5c12a8069069d0ade4a6801484b720f400a82ff10aa00a43f782b507221ef2127c25b049e01aa12ac0bd061a048c0b385750ac62302103c029040d02f605e8215842a2152120c85503ef0ad40fb42158052140a05ec1f704e200543d182fd110a02f43c342078fde02f615f885480d31da4038805d034605bc181813900d202f4315854e83ef00a43f74015802a21520aac27302a9078e0d1862a83c301c416f417785f605da0dfc2ed052504ae18284bc8253065404ec0b90525005642b80290fde04a400a87a3013a0b043a489f30bde20d42bb8a75037e1da204ec85100521fbc09480150f4604fc04e4015861e0ba438f892d0c0600542be812a825300a43f785ed0252238c3d1876905f617fc2b2885105821d24057817683bb0b043a441bf805202bc3f782bf009e1e1a090c287040e04820d7c1e1042a078a066c00f0406068c120400380060332091c003024501a6001806882cf000c15b4059800601620abc00303b904f600181f6826f000c12a40ef800606fa06dc00301b5039e001880681af000c37540bb80060d6204dc00307790236001835c80fb000c34540758006193a039c0030b3901c6001852a80d7000c03e404f85f6084a01dc1cb03a900de18886ed11c500863d780210ead00d62378426805b02bc0ab402b815e003617f886a8017039c21f4003835e1ca40068003001600ac01b867d054a000c006800b00521b6c39482c101ae09c4001800d0016) (q (ReplayFast.packedGroup 6 0x9e41908325053e19bc339818f0cf218cc4c380e5049a06bc10842a38bd60c84192888f0c3509ee1b1824c83cf0984126415b8602093206cc1e7049900fe28a84a3089a03740e082a302b6036435886370cbe010c01f827b06890b76187824c85a302bc0bb42cb8fe2217401b876a808317ac02040ff81fe13243fa40ff85a202141268019062204fc15f82b511c60b2c06881fb0b7217b42f782eb05ba11bc07f42dd8efa1a9440d42d1805a1faa042c0851086021400d87ea810b0214188805e810b017c1c682d10596181c04288e285a3017c4de813f01a20b2c30388e30bda17bc168857100250b46139824d05d6030406488810d750b360f787c2804f169c013429d880e0884212417581220a7204ac17504d60252165c02f0c050ade07b819c8553114c00b897c849b09343d5861d055103d60e080f4849b0b3419c87a913be09343aa83110e06238a126c24d05ea1e9405782b712a21dca15bc2bf0f510ac600b82e085531ea415487a10baa04942f287a9059a1e8409282bf0ee6175444d80e90a7206843cc87a1059a1e9412680eb0f520ad452a89d10f3d0aa63d482cd05520afc3b942a9885a1ea41668339049a03ac0ec82a90f4a14b415a89df05621e6406581dd056e0c22158c1d9085a0e341b3826d023a0c1a154c7a9049a0aa43c882b1059627441b3879f046604a2165c2a90f220ac421687a9059a1e6406581dd028a1e640ec824d01d60ade0da801c856309343d480e90a720d9c3cc42a98f520ad416642998bde10241dc424d8e661ea416082cc847b032c18441ef8f1a00a415887f483a718743b841bf84e606fa046c40b0119067604881dd04a905a61538014822f045c16d4167837a07540e781d31191037e20280df086103ee39b872f06161b0206cc5ab053210c2018c0d9006100fe0ce803e81eb038c4ac409f8a720ada040c3230196093203ac07105b900f6421801b007901be03a859680a705a40bd806a807b00a43f54007800e27ca016c84300370afc3c182b50f7202040e0827105821d14071809f0036110c2f1803d08ca20ec06e82a30cea192c016876500a60a34037879f05d60bf43e989c1108901be07182b50f720afc3c18081013e006c01e8465107609c40e082c10e8a037415186730d96178c029828d05ce01bc2c0866f0d7e09842ca85550ade07bc41f406f8762187441f84bd1089014e0c7819503361e7c41f823d130e15bc1cf82d0807b006c2f1809f01020afc3c18815007a063c0ca819b0f3e20fc130823d1456261c2b784910b2a0f1c0d9806f04ed00f604f8081056a1ee413882bf0f060b043a2815f0666197418b83210c961f4c24b87650606270442289190f3e09840b3401b813e020415a87b904e20afc3c182c10e8a038c00d889b107e133c0cd803d102a06841b3815f06660aa441d865501a61b2421f83b107fa03ea01ec09f11da006e15f8783056a1ee404081c105821d142d8870b0bbe175441d80dd06ce205400e83f701ea0ea401e8053003613dc41f851506a903d616082bf01021c2c2ef82b50f721d143c185d510760d9c40a801d09460374071844d04e2070415186750d5e10c42d3866f0d7e0d841d080f506e218f441f40f5856a1ee404082c10e8a0afc3c185d510760d9c40a870b0bbe037422682710382038c15186750c9600b43b288b90c3a21141888742813f020415f8783056a1ee4160874501ea027c38585df0baa20ec1b388150117077400ec3a30756022c00e40f58196049418a409f81020afc3c182b50f720b043a2889b107e292c4a882e7015e1d9407b809f062e0c841a78a050fa609143cf848305fa155411c8844813f066c4bf83330ce6205429c81dd0759020613e82bf0f06020404f82c10e8a0ad43dc80e9124a1e7c165823301960c8c092824d107e292c07a88c50b6e024a0f2c1250bc9027e04f81e513761e7a0f2c081057e24943c14081857e0b043a287d30102211418285f10126270425e879f0f6e1d940ddc2fb1205020630e808082cf28140918167022a0d4a040c7d301d208cc15a82bf05821d1404085e481eb205428c804910760e1c06e81d103720d52061c30301ee0d3a040c0e904661ee413887830e2e1ff422180cb0646049440a824d1076012441f80dd033614644a880af015202cc3b289c1108a179c1aa81b90376074431284cd018619bc3238657128e03d40f280810689030e07186bf09d6030a1aac27101c6228441c4333866625fa14fc1c104f2057c44f829e862b0c5440a43538aea158c3ae43498a7a0ada028c05103e50c8e0658125070d0bd601789f2854f05ec0b482a685d3176c452429d881221920c0c2630301092e2b4859e825304742f2402f8be204a40c78007005e034412581ab057e1e5413982f48497001c01780190496001c18784bc849704a42f685ef05d20d4c19180070b6e0a7412584f3078e181c1a4859a86a7001c1a8c02f0031001e00380a180521fd2013c0270141005e01380168187009c061414d804e0532018c02700610d1601389aa8687009c1ab433d8aa6210a19ac16d04a90cc6002800f0361001e198831105ce001c094818f0be21c14421876f04e60272199c89f02bd0cc630383238bda17bc27389b8825317bc2f684e71372181c09485b70bfa28ba094c5ef13f223942f789f9000e0c8c3c688430be2) (ReplayFast.packedGroup 6 0xb40cd8369013e04741a882b5058221bc0368903054d01b607b826f0646053c106402d86a20d7c1b5802d0a72022c34481b4805b0dac15a806d013e0b040d082b7034e00b440d87b3102e18d452a801a805b069c15b82b500da027c160802d0f7e1eec05f89d1003500b60d382b706d60d7c036897501c6027c16082710382057c32a865710e21afc01682a1027e01e2016c27103420ad404f82c114aa2a0401641a7856e0d7c0368975056a027c16087750f0a02fc0d342b786d60d7c0368975056a0ce415b809f058210b41a5836d0f121dd43be8a6f01fe1d4c17d822286db0b0415a835f06d60adc216834b00da25d419c809f06da180440d87b305f618d407f82a686db10b415a809f0582145c024835b089e0e041b384cf13a2273c00d8361023a0a6421186290b7217fa1b5c27d024a0adc1b4801b047a027c05a80e3056a01b41af817d03920dac16282e705d618121b5c3690036027c1af806d12ea1aa2162c7c510420ac442e40c380e2030a15bc2c505fa027c1af806d12ea0da401482b700310da608e827c858b0b141afc2bf06a10b1616282b506a10b16036897505fa038c04f82c1058a0da429c836d003602fc1ba860106d60dc41ad86bd0d5a25cc26786a50d921eec1af85ab089e0e04307842e86eb254c3ba437190da18cc4b3881b02be1efa1b4c1e505820b1404f806d036a022c1b6801b025204741b4436d92ea0bf4354436b85fa18044b3835a80db0b0429681e50052006415a82bf010206d404582f506960bf4036434b849a1e3a040c23302520202036c02900320afc15a852d03ca027c1a587751462006c43580a7015e01b43a9434b8a5a07940da81d901160ad41a589730f65022e160808a8697065404f80fb056f1aa400d40fb813e0ad429681e5071a0b0414a80a7015e01b4153409f85820984014875100320ad415f87350e6201ec160809f0e8a047413e802900320afc07d874b01f21cfc29681e50e8e0e043988517113616c415a873504e209843a881e704220d2c2ca818f0b02291450a82e705fe0c5c1b5834e81f70b040148019056a1cd413882bf0e621a9416082610ea20bf4160809f0e8a00a400c82b504c21d4417782ff01f61cbc15b80bf00d9027e1608029003209843a8841306da027c3a5837105ce0bbc17f80d10e5e03dc001409f858200a400c836d03ce104c15a873504e209843a882bf0e620f842f3852d010208440f2809f0b2a1d1c39f83450b020ffc1c08517099a27a42d64371858200a400c82bf0e620ad4525873486db0b0413087510052006415f8731056a01ec39a436b81ee1cba045c0cb01150da62d9895704b712041bd83b502da096c528825486cb06540dd42c185820d421a9c01106a50d8e296821106960164279435f8a2e161a154c6fb0f0a1cc4154878e86bb0ce4173831b00421f1417d809286b72124485874a8563113c1ff82b086370b9c17f8020849b1f141268750854f1d7c18d872e849b213c1b38820841f0a9c12641b7836e0932042c20f010903fe10780fe86b3083c535424b84960932037c06f04990d5e3b1824c8007000c12640cd819a0932127c24f04990cc610783308247048c12642d985b209321a9c35f049909fe13f824c8127024c1264285850a09320a3c14704990d2e43e824c85870b0c12641a38346093208cc20f02310d16515824c830f083c0c34323940a093218ac6430499035e06b824c862726ec126424984920932187c98d04990c3647a824c8617230c126405d80ba093210dc21b0499087610e824c840b081412643098ad20932030c0610499080e101824c860f0c4c126425984b209320d8c20f0361019e10780668413083c104420b841e082a180c879049908a6114824c845708ac126406380c60932179c57d0499089e113824c845b08b412641a98352093212ec25d0499097e12f824c85e30c3412642b9862e030a155c21504dd0a9e01788b0840308041264225844a0932150c84f12ce212214fc72f01ba1d9a13cc6f10c3505064dd824d0be21cdc0a0872f05e209e439a874f057e25cc39841418282127a13cc74f00520ad439c426180521ce44dd824d0d560b9c18883050e5e1cdc3a782b5057e0d2c39a873104c20954525816d0e96127c4f942618e62047452d8195037d07fe0ff8138842315bc12641178656045a0dbc26106020d3a0d3c94f016a006a040c08104d903ae07582c6832f179c13c832105e623ec51d82ce830b26f4431414b83ba0a82096c2a70b3600540b88072802706f447788f70025037e4a9886280270aec1b982b904c6090c1c381d48023069c126400980260024008835a807f00fc3c780290fee00c44108689003900c642e891701d600a43fb838d08ae02fc42784a3006100fe01482b50fed007650e882108de243c42780eb0f1e203439580dd01f20a9442e81b50382065c28a84cf0a7200740ee803f01530d54096866e8087270c41040318a320124406872b056a1f1406e895101be0d5405980a9008600c2036c11d01ee09bc12a842b11760f1c25a806d029604cc098830d030906ae05a84970936191c36f894b083a063c1b082ab09f506460d5824c829b09e4190890081bf065c28c86450c8e19240db86bf0c66037c21881910b4e100c4fe814d09d907962ea81e4835f261c12640e58382145c02485cb0bd6)))) (q (q (ReplayFast.packedGroup 6 0x83c3e24043800600dc01682bf058203e400582b5000a019403c8365041e010a03cc03700ca000c01682bf058203e41c3852d00160ad40de828b06ca0d4a032c003005a0afc16080f9070e002c15a800500ca0c7404240658e8e1cfc13880e3038202b403c813f0087187412640378006002c00282c1006e010c52185af00ca01fc3a5808501260bec525407f8016000c02182a500ca0b0415a8017000a02bc03f8951109101fe06e82190cda03d2032c003008611bc15a8a430b5e16cc00587bf06ba066c437404385820ad4005800500861cd430e836506261f12021c00305820ad400b800b000a010c3a58849103602bc30e844d00920d944d1807f10b9010e138800b000a0b040218085028202f40494043815e254201bc00305820ad400b800b057e001439787570ed61e5c14f801b054e1d7c1c380e90466012428c8355037207442db861d0ee2024c09f82f70e09006e001800b0a7211bc15284cf038203d40da85150151005e34480be8007002c15a80050582006c040809f00061cbc00b86350ed5005e040800300ca001409581d28007019400282b50016006c040809f011e02d4001894f0606063c0ca831503ce01c4091834e8007006c002808f08a602d403282b50016020404f808b01c6003c00181c90c6a005c45b829106c2063c0ca813f04f62172001c00f000600dc2b58043109d00de007808f057e00dc405884e806f023c00282b50016006c040809f0c6a00da001c01b011e02d400282b50016020404f8003032a253a001c00b011e01941ab80031009023e00282c10185000e0f3806506060b0410881230005019616080050e0a023c03280c3810a028e160814111c5019600282b50036020404f8a310e0a0bac0f382ef056a0b04002800b00360204045809f0146023c03282bf064208ec18987d5101614b44e182110b360d144108277037a0f1c072408f85820ad4040808b05f2023c175831281470b9c17c892505e1027e19c80210eae0c4402b408b867209c40fd89770041020600282b50102015c002861d003600141608081010a114c395808b109e005c222408b80360b040028081010a047c1a0845300160afc40589c310420d940d540858c3a1d42040c2c114b6002c0408141009e024a040c01b027e1c1417689d880170afc005800f05ea1e3a036c31f04d900b62ea824680170afc0028235057e00b400582c1056a1cc43be877500da02bc43582fb05da01fe1ab80d080db0ce43a9808506250196135816f066e0d3a016c2bf001e1e3c1608731016a0ad43ba827105220a3c4ba82e7101d003e30e80048017002c00782bf056a1dd41608005138603e4499801b15060aa2005c38d057e0b043988339000a002c2098a430d1216bc016861d003a25d407f81bb0ea500b615f8005012608d2005c2bf056a1dd4160800500361a2439880b504e20aa451882e700160a42007c539057e0ad43ba827105821cc4002846f08ca006c05a82a914620b9c1488743001725d4407400586be001429c80cb001608f4002400b81161c2c2f24005805a0d440f382b506be0b04002852d05ea08441a9808103ca0d2c2cd81e300160194094800f0b6216d42d782e705de0bfc1b180d1054e04440f04065805a0b041a882b506be0014296808103ca0bd41a581e7042216542cd809f00360d1405a85b109b6226c03f81f7036e01164a68704801f00b4002852d042204a4464818f148a001401682110a5a0d4409488c9031e002c15a835f010203ec3d9400b800a14b4016835103ce08442cd81e305820ad41af808103ca0bd41a5877504e2002c09488c9031e0a3417782ff01a2030c3a9400b86be1df41a880050a5a0ad404081e50f0a0e0404f844f0eea0374016827105820bd41a585e701c6006c1a283ff099a1b42002c02d06be0d4415a80d30eea09c43be878900da04942ea80450036027c160827d0342133c06a843f0876026400580a3112205cc1208005001e297403285c301e604741738a30823b04740bd81e304a904760f3806b061608042a889e703fa17da079c35f06a20ad43ba801b005a027c07b82f1064604bc407805d101628c403882ef0e0901960f3818b038e15242a58229076e089c2cb808705e2019206ac351003600b4071835f013e0ff42dc82e101261a7c40585e70c71034e03681250baa027c0168351008a006c05a82b501c60d7c07987210f7e206c138804908aa09f40d081c1148e034c06a843f07fa16e4049880b0bce0a6c3b580f706460c5c199897f033219bc36f863f02ca0f141a140f3813e0d44022801b056a274431a87b280db027c1a88045003602d415a80e306be05f40e4806d0f121dd4158877c80db027c1a882b5008a006c05a806d13a2066c4a787b280db027c0168351056a011400d80e3016a0d7c0be81c907fe11241c387bf103609c41b380dd0092291c074823301e606e431b81d10626133416285e70c8101161608351056a0d7c1b4802d062602fc1a5811d01c6027c02287890eea1df43c285e7099e09c4227838101ba1b441fe825b084501161608351056a0d7c1b4802d062602fc1a5811d013e01b440d87b3102e18042f3827101ba0bbc17f804501a20a9c1fe81a302ad01b61608351056a0d7c1b4802d062602fc1a581e7013e0d6c0cd806d06720bbc17f831b01a20a9c15c833280db) (ReplayFast.packedGroup 6 0xac3a740198052017c024803700da009c15a80190f89009e0ad88630f8617c4013832702ba014c1a7821d0c0d01b601b806d03b20a5c04e406d8052017c03682bf00321e3a036c12710c500de09f8705006e01b2045c24910c501b603680b9129901b6014805f000e01b43c740278be20c32002c035013200140a58026800b02641598003000a0124045813f015a057a064c071036d02b617f8a4a8133012404c8043007e02b40f3834f064e030603e81e30096005204cc13f000a066c04c82ff025d02b6056800481330124001808b894a218a03cc5f3019901b615f886280cb03040644005800a01e2013c0490086009a002c003000a0282013c06d00c9001615e813500060b340f7874f04e2001404582ff01d90016138874f01a601242f380d5004e087c06d8005109a00ac0ab803f062e08fc337867901321c1416c8071024a03640b1409985de25340538104800b087c11080df0009009e3a781a1004e213406d802b0131009e09f8513099e09c42e585e70092113c06e838114261b440e1802b02ae0c5c11f81f10ce61af4365814309fe160c01340db8092036a04cc4070442026207cc00710c5037e0b6814481b70b9c1118042813300fc09d833504de095406d809881a3044c2f7814102550076001886300920072045c03f03390126001813f009204b4014805f01160344159807b02bd034609f808b0bf2037a065c0291159022e06580290036017a024c00302de03e417e813f02e600a402f88430c3a00fc0ce80d50116034402482ad02ea16a413982890e0a1b1c193865f02a2091419d417585fa1a92045c13f0566022c352416f800600a402f817301f201ec0af841305fa04fc0cf829505660cf207cc16f019501ce1a782df01f201ca0b9c16f0196000c1668271110604fa0b7c02901de017a0b5c489022903de07b82da819303243714105862e0d1c08282ce82cb0af445940df833e037c166414185e60502089c1130c05058e07d89a082bf000c3e141318e0a210c09889d882b304944f280be82af09640a7404b80ba049402580be820b041408a4151807e040c1a7414f807e010c1a74147943a218a0a0c30913cd048e1308750823f03e409140658292019408f413f8006216a09ec1e101f201aa09dc221007e134405f411f823e07ac05f413990d6013c1664135800e032a099c0030c2904c61758704825f240c068412d85a2034208bc5ef0bfd01d612b807480ef0efc03b8209022d03fe0b08704817b09444c2401b80060bd442d801b060a1c1413982dd017a03fa077c5f901fe03ba095c0ff0c0d006609f8018824f04fc050412580ba00c2091c03104360b6a08fc065085504460888014806304d4018411d826200c208ac1330061044e183803082230544018410f82c600c202ec05d00610186030803081930324018410d82de00c2081c303006103fe188803081830304018406380c600c207dc115006103e6087803081ef049c01840f5822600c2079c111006100b62e382a28023004401640ef80060612066c287019903ae08d818080d31c2c03440e584ba09fa070c00311dd036e2d9820714210006118800081ab000c40f40d380061c9a068c0030e9d032e0018862818b01ec3c64091876e08da004c17501220dbc0ee852f1292243400482370b7a2452061c921006102fe09c8030815b076404e40a983c6166a052c9250e09028e4d082e502d1027e15d8377037a09a4131805306e6102409681e300d605c41378149044210841c3809d0066036c09e80e105a6029204ec003058d024e4a987c2811f01ec3e1408d82e601aa010c00305ce0bf417f82ef006203ac010408184820aaa03ac2690b29001e04085ef006a238c01a8003011a0c4c003803110b601d4421408d806a000c0408007011a052c0a48298811b00d404085ef0c060c1447180310626000c003826110b61c140cf80af037d02060018081014100ee18c803b04860e1a042c2670691020604085610275020600189dd1342181c53a800706260b9c182803110b61c140cf8273010205e419a8149013a210a040c003000e216c30383050e0a09cc189819f14ea00c41738261015e0a4a020c2e706220104435407f849e06a4112407980061e3203ac0b902ed01b60ac803080cb03140184057806202340ab404385e200c2020c0af006100fe07b8030806f1c140cd81548063000c3b7402d82b627ec1018287067e01d412f82268043000c3a7870502d6068c1f28961028d0076014800306261fd200dc0031379005e19381b6801f05b4129400b8402089a002c2210591000e1a8801d0626003c018800b006e047c19c8003005a0b2c0cd801d05e20b0400282b5057e008400b884f01ba006c1c38821049a146402480e9046625441aa80a7037207540e882690b7a03bc0ff4031806e0b040518750803b001430e80370006104c19c80ff05820ad4016801700160afc002875100620072010c11f06721cd40108a6d0622187401f402d856a00dc002810d00ae000c0168037021a00140818003005a0afc16080f9070e00dc086852d0016038c15a80050946003c1268233037a01b414581d1039e011c3828353031216041ac85eb06420104379861a806f000c00582bf056a0014160803701f200b41c38043054e0c740e94043806e0b0400582b5000a010c39a861d06ca)) (q (ReplayFast.packedGroup 6 0x1f40f1805d00de08ac2a68300802307bc00882fd032a0a5401f80a7014a0a0406b803a802300fc021801900220302007c01301f20b1c3e1874f0026003c015803e801f1f0c3a7802b0f861d3c009800f05fa00545188842802b001400782fd00be038c004881f10121c9c00a884d07020374227801b0e0a0c840cb88fb10d6025c3378675016619e43578153086610d420184a70215006e133815100e221ac0f180a7021e009c070401983ce053a00ac221080e12041378057048201e404e80f6801f03540f1805f057a055c021807d001e0024133801a8023018400a801100ca006200dc10d00be0072007c00504ce0024021806101a60434116808b044e01740ed805503e5002600180090566006a004c7c3001e210c004804901de08e407f401b801e006c0f7833d004600240278312804703bc004401b8012025405c874f00821f0a007c03d00120254017804912ba01fc08b800e8013000c43180090266052a005c053069a002a004c13300121d3c057802305fe04e2004c0030c2a052c30a886300461d3c00d819505fa00243548842803707bc3c68009010a038400d8130803f0c9c00f4023812a008a00dc1130036027404c809a8037001407d8113077e00a4081801b00ee026c09b804d03e6075c0c3805a803703ec2fa83bf0052040c03c8121050e04f41328051030e0b8a007c5b10b6e16fc03681e8800b000c050801b0142218c012804705fa003c0f78195000a210c354874e804b02840198038803f00fc021801f061e23e44d080630062012c01280368067028401980478566003a01dc327020601ca019c863001e001419e803b10c6187405081ed001e00cc07881dd016a03ac051403b85020112012c22d004a03cc067401f85020c9c08180c2801f004c0038863008e007c033870500b2028403480a10026037c07080750f1a1f0c01d83870202098c4d0800f00f6079a034c01302950166177805880cf007c3c680a10f86004c06f80e100ea014c03d80668077014c10a803a80cf079c05480c8803f007c38282ef0f1a016400980a102961f0c03d803981be00e202cc005108627643a7401f8f86001442180a100260084163839102f2037c2fa810300ce03ec08a801f01fa039c0a281e303c1011e050886300d2011c17e87c3000a210c15e805880d3004c10f87c3000a210c011814b05fa0166518874e803b018400e4047843e00e600280f1017d008e0ee81e700c2166a009c0130c29007605880230459001601a801d005e001411980e901e20afc15a85e500d2011c14581d1019a02f200ec00501d208cc0998128800b004c0028033052e218c16680590c3a00740ca80f101c2102401c8918803b0a5c16681d90142041407880df013e007406c40598122028200ec07f05060cc402c4005800a004e00d80a0800b00d443180050c3a037c078814902f20024035801d0106004c1c380470b66032c0d8818303aa027c2c78254802701ac0a480df080e032c0d881830102004a041c3391155007606d801c80d700240a480df01e2036407b80d104aa09bc04081e30b1e05c41c3806b039a0752002c00510c500ee06f814504de078c04640278812040c07d816b091d00160488005031e024a002c7c30e9e00ac04887c3058e03c406f80ad011603dc01380d90e9e039413380050076072c134858f03e60154044808300ce082c0c6861d0b6a05140b481c501d9019e08180fb0061001607880df015a022c07b800504e2179c07180bb00ca03d408987050642187401f829d023a21340338087128e04442cc86710942160413c411382060462048c86301b6187400e400581220012004c0090009027e04f800480230044002410f82fe0012007c00f000904360c8800481c30384002401380260012082c1f9000900be01780048203059c00240f785d20012075c0eb000903c60de800481db0b5400240e584ea001206fc11b0009036e161800481b30abc00240d783be001206ac0e50009034e142800481a308bc00240cd883e0012065c3bb000902fe1a2800481731d0c00240b592d60012058c1af000902b627b8004813b06940024099835a001204ac52f0009022e1bb800480ff13cc002407989ba0012036c4db00090186108800480bf14c400240498ad6001201ec36f000900a629b8004804f001408d85da803b0014004811b0422079c04f85948033010c01b40158086043c08680d700e201ac10080f70455001600e861d002a001401e401580060124014805f002a05e40138019019201740f180950202095200cc015003200a402f82b30f8604fc05c8950804f1c1400c88fd004e03c44314027809200a402f802700860922013c0150e0a00a402f8161124500660658015800600a402f8019007e012401387c3002e0052025c043023e035a00ac0270f860b343a7802900be006401f8049008604fc4e8881f03ce07741a78015009601f2013c297055a009a01bc0bf022a018c03080f301f6268403c86e2804f0014014805f003200fc02480430f1a055c013870500e20cac02e812502b20b5c03f40278e9e02d44a680490052017c00c8043004e03e415a81470256180c2f7824a804f048c024802900be02d400c813f004e0afc4a880d10f1d009e024802900be0064021808a8033000c01380190e9e0b3405888fd05fe0a52013c0190006) (q (ReplayFast.packedGroup 3 0x5e4004881f10121c9c15e806103ce1e3444480010e0a06dc064815b06520cac0f1806f03660814146818f044d000600282ff0bce09c419283210cde19e4006821702aa053416780b701561ad40c98001020e04240168a15070212a2007c00f02ca03bc0478862801f001407788630f8609c40bc82bd00c2079c02180190f1a008418b897f0cde19e4146818f045a089c02e81f50192031a005c01301f2003c00882ff0e9e02bc00a813900261d3c0578061051e0a54139818f0e0a056c005401580220bfc3a780af027202bc00b8044802307bc0098011067a005417e8212802b004c03081e70086006400f832d065e) (ReplayFast.packedGroup 1 0xd4001800b0566004c00587c3000e218c00082bd01890006002800f000e218c17f87c304e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h26 h58 h60 h63 h64 h90 h92 h110 h120 h122 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4088,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,(R u57 Z2070 57),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u7 Z342 7),(R u121 Z1274 121),Z2274,Z3616⟩,⟨(R u92 Z592 92),Z1528,Z2616,Z3906⟩,⟨(R u1 Z814 1),Z1773,Z2806,Z3989⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4112,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1114,Z2158,(R u64 (R u63 Z3274 63) 64)⟩,⟨(R u65 Z424 65),(R Z1364 u28 28),Z2382,Z3708⟩,⟨Z653,(R u63 Z1566 63),Z2677,Z3927⟩,⟨(R u26 Z884 26),Z1857,(R u57 Z2923 57),Z4009⟩⟩,⟨⟨⟨Z157,Z4135,Z157,Z157⟩,(R u71 Z1174 71),Z2221,Z3388⟩,⟨Z473,(R u92 Z1439 92),Z2479,Z3778⟩,⟨(R u71 Z736 71),(R u64 Z1622 64),(R u37 Z2703 37),Z3949⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u121 Z2944 121),Z4045⟩⟩,⟨⟨⟨Z290,Z4160,Z290,Z290⟩,(R u120 Z1223 120),Z2255,Z3524⟩,⟨Z531,Z1497,(R u121 Z2529 121),Z3861⟩,⟨Z782,Z1712,(R u120 Z2781 120),Z3969⟩,⟨(R Z994 u28 28),(R u101 (R u71 Z1997 71) 101),(R u92 Z3088 92),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4097 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R u64 (R u63 Z3213 63) 64)⟩,⟨(R u71 Z365 71),(R u121 Z1280 121),(R u101 Z2317 101),Z3641⟩,⟨Z609,Z1535,Z2642,Z3910⟩,⟨(R u65 Z851 65),Z1814,(R u120 Z2833 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4117,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1125,(R (R Z2168 u110 110) u122 122),Z3322⟩,⟨(R u26 Z443 26),(R u92 Z1370 92),Z2404,Z3716⟩,⟨Z683,Z1581,Z2681,(R Z3934 u60 60)⟩,⟨Z902,Z1868,(R u57 Z2927 57),(R Z4014 u60 60)⟩⟩,⟨⟨⟨Z161,Z4141,Z161,Z161⟩,Z1194,Z2227,Z3436⟩,⟨Z484,(R u92 (R Z1446 u90 90) 92),(R Z2486 u128 128),Z3784⟩,⟨(R u71 Z745 71),(R u92 Z1643 92),(R u101 Z2732 101),Z3953⟩,⟨Z944,(R u101 Z1934 101),(R u63 (R u57 Z3011 57) 63),Z4051⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u120 Z1227 120),Z2260,Z3550⟩,⟨Z545,(R u26 Z1501 26),(R Z2562 u58 58),Z3876⟩,⟨Z794,Z1737,Z2788,Z3973⟩,⟨(R u92 Z1004 92),Z2022,(R u63 (R u57 Z3116 57) 63),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1077,(R u121 Z2109 121),(R u64 (R u63 Z3220 63) 64)⟩,⟨(R u71 Z369 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2330,Z3656⟩,⟨Z631,Z1542,Z2647,Z3918⟩,⟨Z865,Z1825,(R u120 Z2897 120),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4123,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1145 7),Z2193,Z3328⟩,⟨Z453,(R u92 Z1425 92),(R Z2432 u127 127),Z3724⟩,⟨(R Z700 u110 110),Z1590,(R u120 Z2686 120),Z3940⟩,⟨(R Z911 u90 90),(R u37 (R Z1888 u5 5) 37),(R u121 Z2936 121),Z4037⟩⟩,⟨⟨⟨Z186,Z4147,Z186,Z186⟩,Z1210,Z2234,Z3469⟩,⟨(R Z492 u90 90),Z1477,(R u57 Z2493 57),Z3806⟩,⟨Z758,(R u37 (R u1 Z1666 1) 37),(R u101 Z2746 101),Z3958⟩,⟨Z961,(R u101 Z1941 101),(R u57 Z3015 57),Z4055⟩⟩,⟨⟨(R u71 Z322 71),(R u57 (R u26 Z1239 26) 57),Z2264,Z3575⟩,⟨(R Z569 u28 28),Z1508,Z2583,Z3883⟩,⟨Z799,Z1754,(R u120 Z2793 120),Z3978⟩,⟨(R u92 Z1013 92),(R u120 Z2051 120),(R u121 Z3138 121),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4107,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1102,(R Z2140 u58 58),(R u63 Z3231 63)⟩,⟨(R u65 Z415 65),Z1353,Z2341,Z3666⟩,⟨Z644,(R u63 Z1557 63),Z2663,Z3922⟩,⟨(R u26 Z878 26),Z1843,(R (R u120 Z2910 120) u128 128),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4129,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),Z2201,Z3351⟩,⟨(R u26 Z459 26),(R u92 Z1429 92),(R u64 Z2438 64),Z3759⟩,⟨(R Z704 u110 110),Z1606,(R u120 Z2690 120),Z3945⟩,⟨Z917,(R u101 Z1895 101),(R u121 Z2940 121),Z4041⟩⟩,⟨⟨⟨Z261,Z4153,Z261,Z261⟩,Z1219,Z2250,Z3510⟩,⟨Z499,Z1493,(R u121 Z2516 121),Z3839⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z2760,Z3964⟩,⟨Z970,(R u37 (R u7 Z1971 7) 37),(R u121 Z3039 121),Z4059⟩⟩,⟨⟨(R u71 Z331 71),(R u57 Z1248 57),Z2268,Z3591⟩,⟨(R u92 Z584 92),(R u26 Z1513 26),(R Z2592 u122 122),Z3898⟩,⟨Z803,Z1760,Z2797,Z3984⟩,⟨Z1028,(R u120 Z2057 120),Z3158,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1054,(R u57 Z2076 57),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R u71 Z361 71),(R u121 Z1276 121),(R u37 Z2278 37),Z3619⟩,⟨Z594,Z1529,Z2618,Z3907⟩,⟨(R u65 Z840 65),Z1791,(R u63 Z2817 63),Z3990⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1121,(R (R Z2164 u110 110) u122 122),Z3317⟩,⟨(R u65 Z427 65),(R Z1365 u28 28),(R u63 Z2388 63),Z3712⟩,⟨Z663,(R u63 Z1571 63),(R u120 Z2678 120),Z3928⟩,⟨Z891,Z1865,(R u57 Z2924 57),Z4010⟩⟩,⟨⟨⟨Z158,(R Z4137 u60 60),Z158,Z158⟩,(R u71 Z1175 71),Z2223,Z3390⟩,⟨Z477,(R u92 Z1440 92),(R (R Z2482 u110 110) u128 128),Z3780⟩,⟨(R u71 Z739 71),(R Z1627 u28 28),(R u37 Z2716 37),Z3950⟩,⟨Z932,(R u37 Z1908 37),(R (R u121 Z2945 121) u122 122),(R Z4047 u60 60)⟩⟩,⟨⟨⟨Z293,(R Z4165 u60 60),Z293,Z293⟩,(R u120 Z1224 120),Z2256,Z3530⟩,⟨Z535,Z1498,(R u121 Z2532 121),Z3866⟩,⟨Z787,Z1724,(R u120 Z2783 120),Z3970⟩,⟨(R Z995 u28 28),(R u101 (R u71 Z1999 71) 101),(R u92 Z3098 92),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4098 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1073 u69 69),(R u121 Z2100 121),(R u64 (R u63 Z3215 63) 64)⟩,⟨(R u71 Z366 71),(R Z1282 u90 90),(R u101 Z2320 101),Z3651⟩,⟨(R Z621 u5 5),Z1536,Z2643,Z3914⟩,⟨(R u65 Z856 65),Z1817,(R u120 Z2839 120),Z3994⟩⟩,⟨⟨⟨Z88,Z4119,Z88,Z88⟩,Z1126,(R (R Z2169 u110 110) u122 122),Z3324⟩,⟨(R u26 Z446 26),(R u92 Z1372 92),Z2409,Z3718⟩,⟨Z690,Z1582,Z2682,Z3935⟩,⟨Z903,Z1869,(R u57 Z2928 57),Z4015⟩⟩,⟨⟨⟨Z164,Z4142,Z164,Z164⟩,Z1199,Z2228,Z3437⟩,⟨(R Z487 u90 90),Z1447,(R (R Z2487 u110 110) u128 128),Z3789⟩,⟨(R u71 Z746 71),(R u92 Z1644 92),(R u101 Z2738 101),Z3954⟩,⟨Z947,(R u101 Z1935 101),(R u63 (R u57 Z3012 57) 63),Z4052⟩⟩,⟨⟨(R u71 Z319 71),(R u120 Z1228 120),Z2261,Z3551⟩,⟨Z546,(R u26 Z1505 26),(R Z2563 u58 58),Z3877⟩,⟨Z796,Z1749,(R u120 Z2790 120),Z3974⟩,⟨(R u92 Z1007 92),Z2029,(R u63 (R u57 Z3118 57) 63),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1078,Z2117,(R u64 (R u63 Z3221 63) 64)⟩,⟨(R u71 Z370 71),(R (R (R u26 Z1313 26) u58 58) u154 154),Z2332,Z3658⟩,⟨Z632,Z1546,Z2650,Z3919⟩,⟨(R u26 Z866 26),Z1839,(R (R u120 Z2906 120) u128 128),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4126 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1146 7),Z2194,Z3335⟩,⟨(R u26 Z454 26),(R u92 Z1426 92),(R Z2433 u127 127),Z3746⟩,⟨(R Z701 u110 110),Z1591,Z2687,Z3941⟩,⟨(R Z912 u90 90),(R u101 Z1889 101),(R u121 Z2937 121),Z4038⟩⟩,⟨⟨⟨Z188,Z4148,Z188,Z188⟩,(R u120 Z1212 120),Z2236,Z3505⟩,⟨Z493,Z1483,(R u57 Z2497 57),Z3830⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),Z2748,Z3960⟩,⟨Z964,(R Z1957 u110 110),(R u121 Z3027 121),Z4056⟩⟩,⟨⟨(R u71 Z327 71),(R u57 (R u26 Z1242 26) 57),Z2265,Z3577⟩,⟨(R Z570 u28 28),Z1509,(R Z2588 u122 122),Z3886⟩,⟨Z800,Z1755,(R u120 Z2794 120),Z3980⟩,⟨Z1019,(R u120 Z2053 120),(R u121 Z3149 121),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4108,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1105,(R Z2141 u58 58),(R u63 Z3237 63)⟩,⟨(R u65 Z418 65),Z1358,Z2342,Z3670⟩,⟨(R Z647 u69 69),(R u63 Z1560 63),(R u120 Z2674 120),Z3923⟩,⟨(R u26 Z879 26),Z1844,(R (R u120 Z2911 120) u128 128),Z4006⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4132,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),Z2217,Z3382⟩,⟨(R u26 Z460 26),(R u92 Z1430 92),Z2444,Z3763⟩,⟨(R u7 Z707 7),Z1608,(R u120 Z2691 120),Z3946⟩,⟨Z919,(R u101 Z1896 101),(R u121 Z2941 121),Z4042⟩⟩,⟨⟨⟨Z284,(R Z4155 u60 60),Z284,Z284⟩,Z1220,Z2251,Z3512⟩,⟨Z500,Z1494,(R u121 Z2519 121),Z3840⟩,⟨Z776,(R u101 (R u65 Z1698 65) 101),Z2770,Z3965⟩,⟨Z973,(R u37 (R u7 Z1973 7) 37),(R u121 Z3040 121),Z4060⟩⟩,⟨⟨(R u71 Z332 71),(R u57 Z1250 57),Z2269,Z3596⟩,⟨(R u92 Z586 92),(R u26 Z1517 26),(R Z2593 u122 122),Z3899⟩,⟨Z804,Z1761,Z2798,Z3986⟩,⟨Z1030,Z2059,(R Z3183 u58 58),Z4081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1058,(R u57 Z2080 57),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u71 Z362 71),(R u121 Z1277 121),(R u101 Z2313 101),Z3620⟩,⟨Z599,Z1530,Z2619,Z3908⟩,⟨(R u65 Z843 65),Z1799,Z2819,Z3991⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4115,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1123,(R (R Z2166 u110 110) u122 122),Z3319⟩,⟨Z436,(R Z1366 u28 28),(R u63 Z2394 63),Z3713⟩,⟨Z679,(R u63 Z1572 63),(R u120 Z2679 120),Z3930⟩,⟨Z894,Z1866,(R u57 Z2925 57),Z4011⟩⟩,⟨⟨⟨Z159,Z4138,Z159,Z159⟩,Z1182,Z2224,Z3432⟩,⟨Z479,(R u92 (R Z1441 u90 90) 92),(R (R Z2484 u110 110) u128 128),Z3782⟩,⟨(R u71 Z740 71),(R u92 Z1637 92),Z2722,Z3951⟩,⟨Z935,(R u37 Z1910 37),Z2999,Z4048⟩⟩,⟨⟨(R Z295 u69 69),Z1225,Z2257,Z3534⟩,⟨Z538,Z1499,Z2537,Z3868⟩,⟨Z788,Z1726,Z2784,Z3971⟩,⟨(R Z996 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R Z3099 u122 122) u128 128),Z4067⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u69 69),(R u121 Z2102 121),(R u64 (R u63 Z3218 63) 64)⟩,⟨(R u71 Z367 71),(R (R (R (R u26 Z1310 26) u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3652⟩,⟨Z626,Z1540,Z2644,Z3916⟩,⟨Z859,Z1818,(R Z2858 u127 127),(R Z3996 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4120,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1128,Z2170,Z3325⟩,⟨(R u26 Z450 26),(R u92 Z1373 92),Z2412,Z3721⟩,⟨Z695,Z1584,(R u120 Z2684 120),Z3936⟩,⟨Z906,Z1870,(R (R u57 Z2929 57) u58 58),Z4034⟩⟩,⟨⟨⟨Z183,(R Z4144 u60 60),Z183,Z183⟩,(R Z1206 u56 56),Z2230,Z3439⟩,⟨(R Z489 u90 90),Z1469,Z2488,Z3791⟩,⟨(R u71 Z749 71),(R u92 Z1649 92),(R u101 Z2742 101),Z3955⟩,⟨Z956,(R u101 Z1937 101),(R u57 Z3013 57),Z4053⟩⟩,⟨⟨(R u71 Z320 71),Z1229,Z2262,Z3572⟩,⟨Z548,(R u26 Z1506 26),(R Z2565 u58 58),Z3881⟩,⟨Z797,Z1750,(R u120 Z2791 120),Z3975⟩,⟨(R u92 Z1010 92),(R Z2035 u56 56),(R u121 Z3136 121),Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4105,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1087,Z2126,(R u63 Z3225 63)⟩,⟨Z386,(R (R (R (R u26 Z1314 26) u28 28) u58 58) u154 154),Z2335,Z3660⟩,⟨Z635,(R Z1547 u90 90),Z2651,Z3920⟩,⟨(R u26 Z875 26),Z1840,(R (R u120 Z2907 120) u128 128),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4127 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),Z2195,Z3337⟩,⟨(R u26 Z456 26),(R u92 Z1427 92),(R Z2434 u127 127),Z3753⟩,⟨(R Z702 u110 110),(R Z1604 u127 127),Z2688,Z3943⟩,⟨(R Z914 u90 90),(R u101 Z1891 101),(R u121 Z2938 121),Z4039⟩⟩,⟨⟨⟨Z189,(R Z4150 u60 60),Z189,Z189⟩,Z1213,Z2238,Z3508⟩,⟨Z496,Z1485,(R u57 Z2499 57),Z3833⟩,⟨Z770,(R u37 (R u1 Z1677 1) 37),Z2753,Z3961⟩,⟨Z966,Z1958,(R u121 Z3028 121),Z4057⟩⟩,⟨⟨(R u71 Z328 71),(R u57 (R u26 Z1244 26) 57),Z2266,Z3578⟩,⟨(R Z571 u28 28),(R u26 Z1511 26),(R Z2589 u122 122),Z3895⟩,⟨Z801,Z1756,(R u120 Z2795 120),Z3982⟩,⟨Z1023,(R u120 Z2054 120),(R u121 Z3150 121),(R Z4076 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4109,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1106,(R Z2143 u58 58),(R u64 (R u63 Z3267 63) 64)⟩,⟨(R u65 Z421 65),(R Z1362 u28 28),Z2343,Z3689⟩,⟨(R Z651 u69 69),(R u63 Z1562 63),Z2675,Z3924⟩,⟨Z880,Z1847,(R u57 Z2920 57),Z4007⟩⟩,⟨⟨⟨Z141,Z4133,Z141,Z141⟩,(R u71 Z1171 71),Z2218,Z3384⟩,⟨Z467,(R u92 Z1437 92),Z2457,Z3775⟩,⟨(R u7 Z713 7),(R u64 Z1610 64),(R u120 Z2692 120),Z3947⟩,⟨Z921,(R u101 Z1898 101),(R u121 Z2942 121),Z4043⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,(R u120 Z1221 120),Z2252,Z3514⟩,⟨Z503,Z1495,(R u121 Z2523 121),Z3841⟩,⟨Z779,(R u101 (R u65 Z1703 65) 101),Z2771,Z3967⟩,⟨(R Z991 u28 28),(R u37 (R u7 Z1974 7) 37),(R u121 Z3041 121),(R Z4062 u60 60)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1251 57),Z2271,Z3613⟩,⟨(R u92 Z588 92),(R u26 Z1518 26),Z2594,Z3900⟩,⟨Z805,Z1762,Z2799,Z3987⟩,⟨(R Z1046 u5 5),Z2064,Z3193,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1060,(R u121 Z2093 121),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u71 Z364 71),(R u121 Z1279 121),(R u101 Z2316 101),Z3632⟩,⟨Z602,Z1534,Z2641,Z3909⟩,⟨(R u65 Z849 65),Z1813,(R u63 Z2824 63),Z3992⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4116,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1124,(R Z2167 u122 122),Z3321⟩,⟨Z440,(R u92 Z1369 92),(R u63 Z2401 63),Z3715⟩,⟨Z680,Z1580,(R u120 Z2680 120),(R Z3933 u60 60)⟩,⟨Z897,Z1867,(R u57 Z2926 57),Z4012⟩⟩,⟨⟨⟨Z160,Z4140,Z160,Z160⟩,Z1193,Z2225,Z3433⟩,⟨Z481,(R u92 (R Z1444 u90 90) 92),(R (R Z2485 u110 110) u128 128),Z3783⟩,⟨(R u71 Z742 71),(R u92 Z1638 92),(R u101 Z2729 101),Z3952⟩,⟨Z940,(R u101 Z1932 101),(R u63 (R u57 Z3010 57) 63),Z4050⟩⟩,⟨⟨(R Z296 u69 69),(R u120 Z1226 120),Z2259,Z3545⟩,⟨Z540,Z1500,Z2541,Z3875⟩,⟨Z791,Z1728,Z2786,Z3972⟩,⟨(R u92 Z998 92),Z2011,(R u63 (R u57 Z3106 57) 63),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u121 Z2106 121),(R u64 (R u63 Z3219 63) 64)⟩,⟨(R u71 Z368 71),(R (R (R (R u26 Z1311 26) u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3653⟩,⟨Z628,Z1541,Z2645,Z3917⟩,⟨Z864,Z1822,(R u120 Z2888 120),Z3997⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4121,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1135 7),Z2191,Z3327⟩,⟨(R u26 Z452 26),Z1393,Z2415,Z3722⟩,⟨Z699,Z1585,(R u120 Z2685 120),Z3939⟩,⟨Z909,(R u37 Z1873 37),(R u121 Z2935 121),Z4035⟩⟩,⟨⟨⟨Z185,Z4145,Z185,Z185⟩,Z1209,Z2232,Z3445⟩,⟨(R Z490 u90 90),Z1470,(R u57 Z2490 57),Z3792⟩,⟨(R u71 Z751 71),(R Z1656 u128 128),(R u101 Z2745 101),(R Z3957 u60 60)⟩,⟨Z958,(R u101 Z1938 101),(R u57 Z3014 57),Z4054⟩⟩,⟨⟨(R u71 Z321 71),Z1235,Z2263,Z3574⟩,⟨(R Z567 u28 28),(R u26 Z1507 26),Z2579,Z3882⟩,⟨Z798,Z1752,(R u120 Z2792 120),(R Z3977 u60 60)⟩,⟨(R u92 Z1011 92),(R u120 Z2049 120),(R u121 Z3137 121),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1098,(R Z2138 u58 58),(R u63 Z3226 63)⟩,⟨(R u1 Z392 1),Z1341,Z2340,Z3665⟩,⟨Z641,Z1553,Z2657,Z3921⟩,⟨Z877,Z1842,(R (R u120 Z2909 120) u128 128),Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4128,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2200,Z3339⟩,⟨(R u26 Z457 26),(R u92 Z1428 92),Z2435,Z3756⟩,⟨(R Z703 u110 110),(R Z1605 u127 127),Z2689,Z3944⟩,⟨(R Z916 u90 90),(R u101 Z1892 101),(R u121 Z2939 121),Z4040⟩⟩,⟨⟨⟨Z191,Z4151,Z191,Z191⟩,(R u120 Z1217 120),Z2241,Z3509⟩,⟨Z497,Z1487,(R u57 Z2503 57),Z3835⟩,⟨Z771,(R u37 (R u1 Z1678 1) 37),Z2758,Z3963⟩,⟨Z969,(R u37 (R u7 Z1962 7) 37),(R u121 Z3029 121),Z4058⟩⟩,⟨⟨(R u71 Z330 71),(R u57 (R u26 Z1245 26) 57),Z2267,Z3579⟩,⟨(R Z572 u28 28),(R u26 Z1512 26),(R Z2591 u122 122),Z3896⟩,⟨Z802,Z1758,Z2796,Z3983⟩,⟨Z1025,(R u120 Z2056 120),(R Z3155 u127 127),Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z4111 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1113,Z2145,(R u64 (R u63 Z3268 63) 64)⟩,⟨(R u65 Z422 65),(R Z1363 u28 28),Z2353,Z3707⟩,⟨Z652,(R u63 Z1563 63),Z2676,Z3926⟩,⟨(R u26 Z882 26),Z1855,(R u57 Z2922 57),Z4008⟩⟩,⟨⟨⟨Z155,Z4134,Z155,Z155⟩,(R u71 Z1172 71),Z2220,Z3385⟩,⟨Z470,(R u92 Z1438 92),Z2466,Z3776⟩,⟨(R u7 Z722 7),(R u64 Z1616 64),Z2693,Z3948⟩,⟨Z922,(R u101 Z1901 101),(R u121 Z2943 121),Z4044⟩⟩,⟨⟨⟨Z288,(R Z4159 u60 60),Z288,Z288⟩,Z1222,Z2254,Z3515⟩,⟨Z509,Z1496,(R u121 Z2525 121),Z3854⟩,⟨Z780,(R u101 (R u65 Z1704 65) 101),(R u120 Z2780 120),Z3968⟩,⟨(R Z992 u28 28),(R u101 (R u71 Z1988 71) 101),(R u92 Z3087 92),Z4063⟩⟩,⟨⟨(R u7 Z339 7),(R u57 Z1253 57),Z2273,Z3614⟩,⟨(R u92 Z589 92),(R u26 Z1519 26),Z2615,Z3902⟩,⟨Z809,Z1763,Z2804,Z3988⟩,⟨Z1050,(R u57 Z2067 57),(R (R (R Z3205 u110 110) u122 122) u128 128),Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
