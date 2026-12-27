import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 131951596797976) (lf 548869) (lf 548869)) (lf 7583670289) (lf 119311441764553) (lf 1974385)) (node (node (lf 115459056910484) (lf 138550948364346) (lf 115459056910484) (lf 115459056910484)) (lf 69823216705583) (lf 121510330736797) (lf 2072701)) (node (node (lf 2214846487) (lf 126458199326806) (lf 2214846487) (lf 2214846487)) (lf 117661570236615) (lf 15504023779) (lf 3187075)) (node (lf 10847144907794660253702) (lf 1712335) (lf 16846266603) (lf 3162443))) (node (node (node (lf 22541666230281) (lf 15436316774) (lf 22541666230281) (lf 22541666230281)) (lf 12819308711) (lf 123709622395033) (lf 1153054011597586640)) (node (node (lf 1252017190694215686) (lf 1695811) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 17114325179) (lf 52232909938719) (lf 140754468946140)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (lf 128106595147913) (lf 128108474179749) (lf 3260687)) (node (lf 10994736881380318609451) (lf 132506252353741) (lf 68727060930637) (lf 3244383))) (node (node (node (lf 253969) (lf 15435874344) (lf 253969) (lf 253969)) (lf 16711622809) (lf 16846135515) (lf 8523817079)) (node (node (lf 17593863929864) (lf 131954818023496) (lf 17593863929864) (lf 17593863929864)) (lf 140750441922744) (lf 53332690051105) (lf 1153061709118554334)) (node (lf 88521223381137) (lf 745539) (lf 131407143526567) (lf 3309861)) (node (lf 130303739125925) (lf 1794259) (lf 139104396091597) (lf 10200743943))) (node (node (node (lf 139273) (lf 131952938975276) (lf 139273) (lf 139273)) (lf 137451705688234) (lf 12839366271999406669900) (lf 8389615675)) (node (node (lf 120409073885339) (lf 16643981391) (lf 120409073885339) (lf 120409073885339)) (lf 97926090784102505085681668) (lf 123709622460577) (lf 141304224751841)) (node (lf 6644097059) (lf 7315497029) (lf 136905372803273) (lf 3244349)) (node (lf 12819226795) (lf 990909030104334484) (lf 69826438324271) (lf 16912449543)))) (node (node (node (node (lf 1409359877) (lf 1277992) (lf 1409359877) (lf 1409359877)) (lf 7583834129) (lf 136904298930391) (lf 7584194641)) (node (node (lf 151738241949700) (lf 12885549120) (lf 151738241949700) (lf 151738241949700)) (lf 11732696719070832476190) (lf 8265136760400524181660) (lf 68726792364093)) (node (node (lf 4228112411) (lf 139652339056726) (lf 4228112411) (lf 4228112411)) (lf 40136939708425) (lf 1876069) (lf 3260675)) (node (lf 2751782949) (lf 1712209) (lf 16040943787) (lf 3293515))) (node (node (node (lf 79791760605864921497911300) (lf 17046929534) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12752191654) (lf 9150593986187843240088) (lf 974899)) (node (node (lf 10671562903) (lf 15301640259) (lf 10671562903) (lf 10671562903)) (lf 17114325151) (lf 105785658223678075989245982) (lf 69827243663455)) (node (node (lf 53330676293663) (lf 138554572243056) (lf 53330676293663) (lf 53330676293663)) (lf 8560262142083443769540) (lf 1044961022799544484) (lf 3277077)) (node (lf 129205167055019) (lf 132506252353681) (lf 59930162339885) (lf 3178861))) (node (node (node (lf 385031) (lf 17046683688) (lf 385031) (lf 385031)) (lf 34638710399003) (lf 14967070875) (lf 8523800663)) (node (node (lf 7969822190145161576596) (lf 14227767375) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 140750441873568) (lf 53332622835744) (lf 1148555359906676926)) (node (lf 123708011454621) (lf 1695949) (lf 1044962122311188646) (lf 3244331)) (node (lf 129753983303820) (lf 46734814781461) (lf 139104127590573) (lf 12482723847))) (node (node (node (lf 663569) (lf 105565599039546) (lf 663569) (lf 663569)) (lf 68723839311931) (lf 139103322218715) (lf 8255266875)) (node (node (lf 88521223397525) (lf 17046683727) (lf 88521223397525) (lf 88521223397525)) (lf 125908377215173) (lf 8302034753247350751392) (lf 141304224555201)) (node (lf 24741763391523) (lf 15906513101) (lf 1117024664621449416) (lf 3211583)) (node (lf 16040583343) (lf 531476438915366982) (lf 132507192090855) (lf 94568200896536)))) (node (node (node (node (lf 4630814725) (lf 1278019) (lf 4630814725) (lf 4630814725)) (lf 3959840803) (lf 136903762043033) (lf 141303419363537)) (node (node (lf 1286293) (lf 123158187999296) (lf 1286293) (lf 1286293)) (lf 140200686117051) (lf 1826911) (lf 563017030879117372)) (node (node (lf 3468267126628559306774) (lf 136354475212896) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 40136872591368) (lf 59380406698020) (lf 3350935)) (node (lf 1400875) (lf 62128917192777) (lf 62129722712165) (lf 3244369))) (node (node (node (lf 1207006482650996740) (lf 548904) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 1581241) (lf 1794139) (lf 811091)) (node (node (lf 14429708439) (lf 16912449603) (lf 14429708439) (lf 14429708439)) (lf 35738356260897) (lf 140202833862815) (lf 572024230805094462)) (node (node (lf 53330676293649) (lf 139654889193596) (lf 53330676293649) (lf 53330676293649)) (lf 8560262142083443769480) (lf 61029808136231) (lf 3326231)) (node (lf 128655344124075) (lf 6107603027) (lf 132507057873125) (lf 3211631))) (node (node (node (lf 9961593105864873607174) (lf 109962706092076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4501284810151336230954) (lf 1810525) (lf 140754200363192)) (node (node (lf 50031738740763) (lf 15033172047) (lf 50031738740763) (lf 50031738740763)) (lf 811075) (lf 123710025212065) (lf 141304359002305)) (node (lf 7084274890716363292816) (lf 1925327) (lf 136904835916005) (lf 3178801)) (node (lf 385063) (lf 46734747664404) (lf 1957999) (lf 1695751))) (node (node (node (lf 14026940553) (lf 13893058618) (lf 14026940553) (lf 14026940553)) (lf 1423205656064114732) (lf 139103053766813) (lf 16980599003)) (node (node (lf 88521223348365) (lf 125358553464916) (lf 88521223348365) (lf 88521223348365)) (lf 125358554284229) (lf 9445746396616225063072) (lf 141303419248833)) (node (lf 55528088969221) (lf 15906611405) (lf 7315742763) (lf 3178821)) (node (lf 4362461225) (lf 119311441748167) (lf 132507192058031) (lf 109961363914776)))) (node (node (node (node (lf 581639) (lf 14228357204) (lf 581639) (lf 581639)) (lf 1507492) (lf 136903762026697) (lf 1153054011731837160)) (node (node (lf 14295441557) (lf 136352327729216) (lf 14295441557) (lf 14295441557)) (lf 140200686117039) (lf 69825498701911) (lf 139105067180253)) (node (node (lf 14966595743) (lf 131956697071716) (lf 14966595743) (lf 14966595743)) (lf 119310502125765) (lf 130307766132963) (lf 3178765)) (node (lf 32438747488291) (lf 101553901283135817486237712) (lf 68726792478765) (lf 3342675))) (node (node (node (lf 112711552966797) (lf 14227767336) (lf 112711552966797) (lf 112711552966797)) (lf 16711688377) (lf 6376087579) (lf 2056419)) (node (node (lf 18143619751945) (lf 116561655005256) (lf 18143619751945) (lf 18143619751945)) (lf 141300197744825) (lf 9371954918371161129118) (lf 141304358985967)) (node (lf 106113677910173) (lf 745549) (lf 531485236082032678) (lf 3178785)) (node (lf 7315234853) (lf 14698586323) (lf 139104127639725) (lf 3342703))) (node (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (lf 4501284809600976371738) (lf 53332555767885) (lf 2056315)) (node (node (lf 102815008792731) (lf 15435874383) (lf 102815008792731) (lf 102815008792731)) (lf 46734143692805) (lf 141302345474265) (lf 141304358904033)) (node (lf 8265006124671490523280) (lf 5436448837) (lf 136904835915977) (lf 3195187)) (node (lf 4228243495) (lf 121510599237781) (lf 69826572574823) (lf 15301640199))) (node (node (node (lf 1269909) (lf 125356808634426) (lf 1269909) (lf 1269909)) (lf 35738356244511) (lf 139103322218701) (lf 17114816699)) (node (node (lf 990878240020267148) (lf 138552693194836) (lf 990878240020267148) (lf 990878240020267148)) (lf 98530627489893313900199942) (lf 6778806307) (lf 9482770506746634698944)) (node (lf 1368103) (lf 663631) (lf 7181459499) (lf 3211591)) (node (lf 3020234769) (lf 972895731106496662) (lf 140203773452463) (lf 117657945423896))))) (node (node (node (node (node (lf 286727) (lf 136349643374616) (lf 286727) (lf 286727)) (lf 4362412049) (lf 136903762043093) (lf 62129856946257)) (node (node (lf 1220629) (lf 139650460008506) (lf 1220629) (lf 1220629)) (lf 69823216705567) (lf 139103053717661) (lf 68727732019293)) (node (node (lf 4228128799) (lf 131955757547606) (lf 4228128799) (lf 4228128799)) (lf 126457663258823) (lf 15772459235) (lf 3195139)) (node (lf 10847144907794593103878) (lf 1695943) (lf 15906726059) (lf 3195211))) (node (node (node (lf 40133852274697) (lf 16107405424) (lf 40133852274697) (lf 40133852274697)) (lf 12819308695) (lf 136904298930329) (lf 1007735)) (node (node (lf 1252047977422446598) (lf 14227767363) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 140200551866543) (lf 69825364451359) (lf 139105000063196)) (node (node (lf 1318945) (lf 138553901154406) (lf 1318945) (lf 1318945)) (lf 119311039013061) (lf 130307497435301) (lf 3293455)) (node (lf 102816082665643) (lf 132505178579089) (lf 68727060930605) (lf 3277151))) (node (node (node (lf 385041) (lf 16107044904) (lf 385041) (lf 385041)) (lf 136902151184537) (lf 14832853147) (lf 8121147495)) (node (node (lf 88520954929301) (lf 136352864600136) (lf 88520954929301) (lf 88520954929301)) (lf 1153027620231119008) (lf 53332555735073) (lf 1153061709118554302)) (node (lf 123705863938201) (lf 876611) (lf 127008828350631) (lf 3227943)) (node (lf 130303739076749) (lf 1744981) (lf 139104396091565) (lf 1277959))) (node (node (node (lf 5435957257) (lf 136350985551916) (lf 5435957257) (lf 5435957257)) (lf 137451705688218) (lf 12839492374438441861196) (lf 8523833451)) (node (node (lf 12550660251) (lf 16644694136) (lf 12550660251) (lf 12550660251)) (lf 97926681079912863791333380) (lf 141302345441441) (lf 141304224751809)) (node (lf 6644129827) (lf 7315628109) (lf 1117024664621465828) (lf 3277117)) (node (lf 16040452267) (lf 990910679573102740) (lf 69826438291503) (lf 17046683655)))) (node (node (node (node (lf 4630585349) (lf 11544002604) (lf 4630585349) (lf 4630585349)) (lf 11215908652483279650832) (lf 123709622509721) (lf 62129789829200)) (node (node (lf 10537345173) (lf 13893107776) (lf 10537345173) (lf 10537345173)) (lf 12953575611) (lf 9298167940976811344028) (lf 68727664902236)) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (lf 44535120453641) (lf 59930162520133) (lf 3285391)) (node (lf 2751782921) (lf 53331750395977) (lf 15772442795) (lf 3342667))) (node (node (node (lf 110511187435657) (lf 11543085096) (lf 110511187435657) (lf 110511187435657)) (lf 12752191638) (lf 9150562459341049888920) (lf 1007715)) (node (node (lf 14429659287) (lf 15435874371) (lf 14429659287) (lf 14429659287)) (lf 9371810785588751483038) (lf 123710025195735) (lf 69827243663423)) (node (node (lf 35736342700049) (lf 139654083887216) (lf 35736342700049) (lf 35736342700049)) (lf 7969930299079227113608) (lf 1062975421309026468) (lf 3211543)) (node (lf 102266259734699) (lf 8855446076609906966672) (lf 68726792233005) (lf 3195245))) (node (node (node (lf 385055) (lf 102266124582956) (lf 385055) (lf 385055)) (lf 33539064487979) (lf 14698569883) (lf 7986798679)) (node (node (lf 7969822186296669536392) (lf 14228774996) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 565315) (lf 53332488618016) (lf 141304359002361)) (node (lf 106113677861009) (lf 1794253) (lf 1071984270166769830) (lf 3260715)) (node (lf 129753983254668) (lf 51132995510293) (lf 139104127393965) (lf 12885426183))) (node (node (node (lf 10805715085) (lf 12482797626) (lf 10805715085) (lf 10805715085)) (lf 68723570860077) (lf 123709890977949) (lf 8255135803)) (node (node (lf 88521223397517) (lf 17047347326) (lf 88521223397517) (lf 88521223397517)) (lf 125908377247941) (lf 9445746397716005191840) (lf 141303956250849)) (node (lf 55528088969251) (lf 14832738501) (lf 1925227) (lf 3277119)) (node (lf 1071961176664260774) (lf 531476438915366934) (lf 140203907735787) (lf 102264782405656)))) (node (node (node (node (lf 73735) (lf 13423050824) (lf 73735) (lf 73735)) (lf 168229171781666) (lf 123709622493385) (lf 141303419347177)) (node (node (lf 14295474325) (lf 125357211287616) (lf 14295474325) (lf 14295474325)) (lf 12953575599) (lf 53332690034775) (lf 68726725247036)) (node (node (lf 10805829787) (lf 138553498501216) (lf 10805829787) (lf 10805829787)) (lf 43985364631560) (lf 55531914428452) (lf 3178761)) (node (lf 32438613270563) (lf 53331750363153) (lf 68727060930667) (lf 3260753))) (node (node (node (lf 95118293082253) (lf 13422362664) (lf 95118293082253) (lf 95118293082253)) (lf 1515673) (lf 6376104027) (lf 811059)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 4362592289) (lf 140202699612375) (lf 572024230804963390)) (node (lf 10625612834976808763408) (lf 8560262142083443753096) (lf 531485236082262086) (lf 3195163)) (node (lf 1417261) (lf 6107619411) (lf 139104396091627) (lf 3260783))) (node (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 4501284810151336230938) (lf 53332555817045) (lf 140754200232120)) (node (node (lf 155035032076315) (lf 15034081376) (lf 155035032076315) (lf 155035032076315)) (lf 1613893) (lf 123710025179297) (lf 141304358969585)) (node (lf 8264866511433774596240) (lf 1925339) (lf 128108608659657) (lf 3211569)) (node (lf 516143) (lf 50583239688212) (lf 62129856929895) (lf 14227767303))) (node (node (node (lf 14027071633) (lf 116560715481146) (lf 14027071633) (lf 14027071633)) (lf 1423205656265465900) (lf 123709890928845) (lf 16980598971)) (node (node (lf 720662262378037388) (lf 126458065109076) (lf 720662262378037388) (lf 720662262378037388)) (lf 125358554316997) (lf 1859683) (lf 9482770506747171700960)) (node (lf 10773096719422698307588) (lf 14832738445) (lf 7449960547) (lf 3195205)) (node (lf 7583686697) (lf 122610110881943) (lf 140203907735727) (lf 10201194520)))) (node (node (node (node (lf 1122313) (lf 14362574934) (lf 1122313) (lf 1122313)) (lf 1507476) (lf 119311307448473) (lf 1085498367919587536)) (node (node (lf 14295474325) (lf 138551351017536) (lf 14295474325) (lf 14295474325)) (lf 140200686117023) (lf 53332690001951) (lf 141304224653533)) (node (node (lf 12819095707) (lf 136354743648356) (lf 12819095707) (lf 12819095707)) (lf 128106595147973) (lf 128108474425509) (lf 3162383)) (node (lf 58827831861283) (lf 101553901350691461298487312) (lf 68727060930661) (lf 3178845))) (node (node (node (lf 112160656195725) (lf 14362001448) (lf 112160656195725) (lf 112160656195725)) (lf 16711622809) (lf 4501428942933745877018) (lf 2056403)) (node (node (lf 17593863946260) (lf 117661166649416) (lf 17593863946260) (lf 17593863946260)) (lf 141300197744801) (lf 9371954918370892693662) (lf 140204578824415)) (node (lf 123705863954589) (lf 876621) (lf 128108608643271) (lf 3293473)) (node (lf 7315365933) (lf 1745107) (lf 139104396091621) (lf 3252619))) (node (node (node (lf 113261375897744) (lf 123156845821996) (lf 113261375897744) (lf 113261375897744)) (lf 105015911211163) (lf 68725987057749) (lf 8523849851)) (node (node (lf 120407194837147) (lf 15436734566) (lf 120407194837147) (lf 120407194837147)) (lf 55530236715013) (lf 123709890961569) (lf 141304358904001)) (node (lf 2885984291) (lf 6241787981) (lf 136905372803301) (lf 3309875)) (node (lf 7449468967) (lf 990910679573217476) (lf 62129856897071) (lf 15435874311))) (node (node (node (lf 1728661) (lf 126456320278586) (lf 1728661) (lf 1728661)) (lf 69823350956091) (lf 123709890863261) (lf 16846250171)) (node (node (lf 990879889489035404) (lf 139652204838996) (lf 990879889489035404) (lf 990879889489035404)) (lf 98531217785703672605851654) (lf 7181492323) (lf 9482770504547611443392)) (node (lf 25841275035683) (lf 647239) (lf 4501501009324950700074) (lf 3227975)) (node (lf 7583670313) (lf 999917878962077846) (lf 8855513644349823500462) (lf 123155503644696))))) (node (node (node (node (node (lf 1161964990027055108) (lf 138548666662936) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 7583834153) (lf 119311441764505) (lf 7584211053)) (node (node (lf 46730922074117) (lf 12885450816) (lf 46730922074117) (lf 46730922074117)) (lf 11732417495893935505438) (lf 139103053652125) (lf 68727732019261)) (node (node (lf 6375612447) (lf 136353804124246) (lf 6375612447) (lf 6375612447)) (lf 126458200178887) (lf 15772475619) (lf 3227907)) (node (lf 15503581351) (lf 1827023) (lf 16040943843) (lf 3244363))) (node (node (node (lf 40134926016521) (lf 16644276344) (lf 40134926016521) (lf 40134926016521)) (lf 12819161239) (lf 136903761928345) (lf 974947)) (node (node (lf 1253527) (lf 14362001475) (lf 1253527) (lf 1253527)) (lf 140200551866527) (lf 69825364418591) (lf 140754468831452)) (node (node (lf 35736342749209) (lf 139653412798566) (lf 35736342749209) (lf 35736342749209)) (lf 128107668906181) (lf 1062977070778040516) (lf 3326223)) (node (lf 129204361732267) (lf 132506252353737) (lf 68726792429645) (lf 3318163))) (node (node (node (lf 647185) (lf 16643981352) (lf 647185) (lf 647185)) (lf 1531963) (lf 14967070931) (lf 8121147479)) (node (node (lf 119309428072601) (lf 138551887888456) (lf 119309428072601) (lf 119309428072601)) (lf 140750441922720) (lf 53332622934096) (lf 1153061709118423230)) (node (lf 106113677893777) (lf 876635) (lf 1071984270166999238) (lf 3309863)) (node (lf 95119165653132) (lf 51132995625029) (lf 132507057627309) (lf 327687))) (node (node (node (lf 270353) (lf 138550008840236) (lf 270353) (lf 270353)) (lf 137451504222362) (lf 12839492372788973043788) (lf 8523833435)) (node (node (lf 14698373275) (lf 16912449615) (lf 14698373275) (lf 14698373275)) (lf 117111747322053) (lf 141302345375905) (lf 141304224686305)) (node (lf 3615787041520735256611) (lf 14027432133) (lf 1080992019110461640) (lf 3309885)) (node (lf 12819226791) (lf 1761367) (lf 110620845065368920025317422) (lf 10470227992)))) (node (node (node (node (lf 2483200005) (lf 12483526714) (lf 2483200005) (lf 2483200005)) (lf 11216124825265393434640) (lf 136903762043081) (lf 132507192107241)) (node (node (lf 1253525) (lf 116561118134336) (lf 1253525) (lf 1253525)) (lf 106115691405487) (lf 9298154428528259072156) (lf 68727664902204)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 44535120437257) (lf 59930162274341) (lf 3293443)) (node (lf 2751766537) (lf 62128917192781) (lf 9224444023324234498218) (lf 3178833))) (node (node (node (lf 10201727113) (lf 12482723880) (lf 10201727113) (lf 10201727113)) (lf 12349390998) (lf 9150593986187843141784) (lf 1007699)) (node (node (lf 1302679) (lf 16107044931) (lf 1302679) (lf 1302679)) (lf 1581121) (lf 140202833862875) (lf 69826438225983)) (node (node (lf 53328528744465) (lf 138555109113976) (lf 53328528744465) (lf 53328528744465)) (lf 8560226109437932765320) (lf 1892455) (lf 3227927)) (node (lf 128654538801323) (lf 1728595) (lf 110016382146554406048989228) (lf 3309933))) (node (node (node (lf 647199) (lf 105564659515436) (lf 647199) (lf 647199)) (lf 67624059232299) (lf 16846119067) (lf 2039929)) (node (node (lf 7969822190145161576584) (lf 14362001487) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 581699) (lf 123710025212121) (lf 141304359002353)) (node (lf 123708011454617) (lf 1925325) (lf 1071983720075411622) (lf 3309867)) (node (lf 1433647) (lf 50583239802948) (lf 8855504637150434525356) (lf 548871))) (node (node (node (lf 14026940557) (lf 109963645616186) (lf 14026940557) (lf 14026940557)) (lf 68723839311917) (lf 139103053766869) (lf 17114833147)) (node (node (lf 121506840682651) (lf 117661971955796) (lf 121506840682651) (lf 121506840682651)) (lf 116561924391109) (lf 9445746397716005126304) (lf 141303956250817)) (node (lf 55528357404707) (lf 15906480325) (lf 7449976939) (lf 3309887)) (node (lf 3154485289) (lf 531472590289027094) (lf 132507192090799) (lf 105563317338136)))) (node (node (node (node (lf 188423) (lf 1278031) (lf 188423) (lf 188423)) (lf 12416491669) (lf 136904298930389) (lf 141303419347153)) (node (node (lf 1745045) (lf 126456722931776) (lf 1745045) (lf 1745045)) (lf 12953575583) (lf 69825498701915) (lf 141304224768237)) (node (node (lf 10805829783) (lf 139653010145376) (lf 10805829783) (lf 10805829783)) (lf 43985364615176) (lf 486444291670442020) (lf 3211529)) (node (lf 58826892337187) (lf 62128917192721) (lf 68726792478821) (lf 3293521))) (node (node (node (lf 112710479126669) (lf 647208) (lf 112710479126669) (lf 112710479126669)) (lf 2039993) (lf 6241869907) (lf 679987)) (node (node (lf 18143619768341) (lf 13422420040) (lf 18143619768341) (lf 18143619768341)) (lf 4362575905) (lf 140202699612319) (lf 572024230268092478)) (node (lf 10625756950164884619280) (lf 647245) (lf 531485236082262054) (lf 3277083)) (node (lf 7315234859) (lf 12470404365078758056002) (lf 132507057873069) (lf 3285391))) (node (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 4501284810151336165402) (lf 68725987057755) (lf 136904768684216)) (node (node (lf 155037179559963) (lf 15301640271) (lf 155037179559963) (lf 155037179559963)) (lf 55530505183301) (lf 141302345490593) (lf 141304358969569)) (node (lf 8265006124671624773784) (lf 128657491869900) (lf 136905372803303) (lf 3309873)) (node (lf 909359) (lf 121510599237843) (lf 69826572574827) (lf 14362001415))) (node (node (node (lf 936836693155217544) (lf 117660227125306) (lf 936836693155217544) (lf 936836693155217544)) (lf 1564735) (lf 139103322218709) (lf 17114816747)) (node (node (lf 990879889489084564) (lf 131955623329876) (lf 990879889489084564) (lf 990879889489084564)) (lf 1630279) (lf 6913040483) (lf 9482770506747171700928)) (node (lf 15369347237) (lf 8707854109071898083468) (lf 8255299691) (lf 3227973)) (node (lf 7583834159) (lf 999917878962176198) (lf 140203773485287) (lf 13892780056)))) (node (node (node (node (lf 22541666164741) (lf 15033663584) (lf 22541666164741) (lf 22541666164741)) (lf 12349374612) (lf 136903762026649) (lf 1153054011731837136)) (node (node (lf 1237015) (lf 139650862661696) (lf 1237015) (lf 1237015)) (lf 12819325103) (lf 69825498701855) (lf 1153060609606910172)) (node (node (lf 14966579355) (lf 138553766936676) (lf 14966579355) (lf 14966579355)) (lf 119311039013063) (lf 125909316706469) (lf 3211535)) (node (lf 10994520702001000833058) (lf 123709085556937) (lf 62129722662989) (lf 3277149))) (node (node (node (lf 112161729937549) (lf 15033172008) (lf 112161729937549) (lf 112161729937549)) (lf 12953526425) (lf 14967087323) (lf 1859795)) (node (node (lf 13745371906056) (lf 123158724870216) (lf 13745371906056) (lf 13745371906056)) (lf 141300197695649) (lf 1843297) (lf 140204578693311)) (node (lf 106113677910169) (lf 745551) (lf 128108608643239) (lf 3326241)) (node (lf 3984766960640735870988) (lf 14698602707) (lf 132507057823949) (lf 3187075))) (node (node (node (lf 1187857) (lf 125355869110316) (lf 1187857) (lf 1187857)) (lf 138001260044443) (lf 68725987057741) (lf 8389615723)) (node (node (lf 12550643867) (lf 16107044943) (lf 12550643867) (lf 12550643867)) (lf 55531042086981) (lf 141302345474257) (lf 141304358772929)) (node (lf 3422855203) (lf 7315529805) (lf 132506789388489) (lf 3178813)) (node (lf 7449600047) (lf 990910679573217428) (lf 69826572574767) (lf 16107044871))) (node (node (node (lf 1269911) (lf 131953878499386) (lf 1269911) (lf 1269911)) (lf 69823350956079) (lf 139103322218653) (lf 16846119099)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (lf 98531217821735768159698950) (lf 6913024035) (lf 9482761497348356702400)) (node (lf 56627600613411) (lf 778319) (lf 16040960235) (lf 3260743)) (node (lf 4362444817) (lf 999917328870719638) (lf 9372026984762365821102) (lf 125354526933016))))) (node (node (node (node (node (lf 872488965) (lf 139648178307096) (lf 872488965) (lf 872488965)) (lf 7583637521) (lf 123709622509769) (lf 7584211025)) (node (node (lf 151734215417860) (lf 109964048269376) (lf 151734215417860) (lf 151734215417860)) (lf 11732696719620923834398) (lf 9298167940976811344076) (lf 68727731888189)) (node (node (lf 2080595991) (lf 138552827412566) (lf 2080595991) (lf 2080595991)) (lf 1646665) (lf 128658297356515) (lf 3252619)) (node (lf 15436464295) (lf 1958095) (lf 16846282987) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 16912711804) (lf 40134926082057) (lf 40134926082057)) (lf 104465954029718) (lf 8265118743802991411352) (lf 974931)) (node (node (lf 14429659287) (lf 15033172035) (lf 14429659287) (lf 14429659287)) (lf 17114325167) (lf 105784551419033653416149022) (lf 2089087)) (node (node (lf 53328528793625) (lf 136355548954736) (lf 53328528793625) (lf 53328528793625)) (lf 128107668971721) (lf 1062977070778040484) (lf 3227925)) (node (lf 129205167038635) (lf 132505178546321) (lf 68726792429613) (lf 3342687))) (node (node (node (lf 253959) (lf 16912449576) (lf 253959) (lf 253959)) (lf 34638710399027) (lf 16846151899) (lf 8523800679)) (node (node (lf 6789122479188201341064) (lf 139651399532616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1153027620231119008) (lf 53332622934048) (lf 1153061708313116862)) (node (lf 123705863938193) (lf 12175328519692063703106) (lf 1071984270166999206) (lf 3195179)) (node (lf 129753983303844) (lf 51132995624981) (lf 139104127590605) (lf 11543085063))) (node (node (node (lf 5436088337) (lf 139649520484396) (lf 5436088337) (lf 5436088337)) (lf 35738222026797) (lf 123709890978005) (lf 8523833403)) (node (node (lf 981886983952629915) (lf 16913129596) (lf 981886983952629915) (lf 981886983952629915)) (lf 125907840344261) (lf 9445746397716005191888) (lf 141304224686273)) (node (lf 1351717) (lf 14832771277) (lf 1117020816129425608) (lf 3326269)) (node (lf 16040452263) (lf 52232641372183) (lf 110621361578709332567638062) (lf 10200875032)))) (node (node (node (node (lf 4630683653) (lf 12886179904) (lf 4630683653) (lf 4630683653)) (lf 11216124835161132335120) (lf 119311441666201) (lf 141303419363561)) (node (node (lf 14295441557) (lf 117660629778496) (lf 14295441557) (lf 14295441557)) (lf 106115691405471) (lf 9298167940976408625308) (lf 68727664771132)) (node (node (lf 6375858207) (lf 131956428636256) (lf 6375858207) (lf 6375858207)) (lf 43985364631620) (lf 59380406698052) (lf 3326211)) (node (lf 22542538801160) (lf 53331750395921) (lf 1941613) (lf 3211601))) (node (node (node (lf 13422952585) (lf 12885426216) (lf 13422952585) (lf 13422952585)) (lf 12752044182) (lf 9150593986187708924056) (lf 1007667)) (node (node (lf 1761431) (lf 16643981379) (lf 1761431) (lf 1761431)) (lf 4362592317) (lf 140202833862871) (lf 572024230805094494)) (node (node (lf 53330676293657) (lf 139654620758136) (lf 53330676293657) (lf 53330676293657)) (lf 8560262138234951729288) (lf 61029808365639) (lf 3277079)) (node (lf 128655344107691) (lf 5839167571) (lf 110016824881924623630434348) (lf 3342701))) (node (node (node (lf 647215) (lf 11543273516) (lf 647215) (lf 647215)) (lf 67624193450027) (lf 9224371956933029675162) (lf 140754200363224)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 680003) (lf 141302345490653) (lf 141304359002337)) (node (lf 123708011454609) (lf 1794255) (lf 132506789404901) (lf 3326251)) (node (lf 385067) (lf 50583239802900) (lf 9298240007368015970476) (lf 13422362631))) (node (node (node (lf 10805715081) (lf 12482895930) (lf 10805715081) (lf 10805715081)) (lf 1423172670715281452) (lf 121510733455517) (lf 16980599019)) (node (node (lf 121506572230797) (lf 123159530176596) (lf 121506572230797) (lf 121506572230797)) (lf 125358017413317) (lf 9445746397715736690848) (lf 141303956119745)) (node (lf 55528357437477) (lf 13758931085) (lf 7315742819) (lf 3350935)) (node (lf 4362461229) (lf 531476438915268630) (lf 140203907735783) (lf 10201096216)))) (node (node (node (node (lf 319495) (lf 1695900) (lf 319495) (lf 319495)) (lf 12349374612) (lf 123709622493337) (lf 9445818464107210014928)) (node (node (lf 10537345173) (lf 131954281152576) (lf 10537345173) (lf 10537345173)) (lf 17114341567) (lf 53332690034719) (lf 141304224768221)) (node (node (lf 12819112095) (lf 126459138850916) (lf 12819112095) (lf 12819112095)) (lf 114912455614661) (lf 59380406452260) (lf 3326217)) (node (lf 58827831877675) (lf 101553310987325458780586000) (lf 59930565189677) (lf 3342673))) (node (node (node (lf 112711552868493) (lf 1695784) (lf 112711552868493) (lf 112711552868493)) (lf 12953526425) (lf 6241869851) (lf 549504032302579762)) (node (node (lf 13745439023113) (lf 13893173320) (lf 13745439023113) (lf 13745439023113)) (lf 35738289143840) (lf 8265145767599913156766) (lf 572022031244836926)) (node (lf 10625756967207516225552) (lf 630851) (lf 531481387455791142) (lf 3326235)) (node (lf 4094009381) (lf 14430150867) (lf 139104127639781) (lf 3309935))) (node (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (lf 4501275802401721630746) (lf 68725718605909) (lf 1153058409375531192)) (node (node (lf 10671595675) (lf 15302516836) (lf 10671595675) (lf 10671595675)) (lf 55531042054213) (lf 123709890961617) (lf 141304358969537)) (node (lf 8265006124671624741008) (lf 1679437) (lf 132506789404873) (lf 3326257)) (node (lf 7449468971) (lf 121510599237829) (lf 62129856929839) (lf 15033171975))) (node (node (node (lf 1237141) (lf 123157785346106) (lf 1237141) (lf 1237141)) (lf 35738356244527) (lf 123709890928797) (lf 17114816731)) (node (node (lf 990879889489084556) (lf 136353669906516) (lf 990879889489084556) (lf 990879889489084556)) (lf 56630687899719) (lf 7181475939) (lf 9482770506747171569856)) (node (lf 15302230181) (lf 1695823) (lf 7449960491) (lf 3342661)) (node (lf 4362444841) (lf 999917878962176150) (lf 140203773485231) (lf 116558433779736)))) (node (node (node (node (lf 40133852209157) (lf 15302099044) (lf 40133852209157) (lf 40133852209157)) (lf 1343636) (lf 136904298930377) (lf 1153054011731804368)) (node (node (lf 47830836387863) (lf 13422362691) (lf 47830836387863) (lf 47830836387863)) (lf 12819325087) (lf 69825364451415) (lf 140754468946156)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 128107668906183) (lf 130307766132901) (lf 3244303)) (node (lf 10994736874783114616866) (lf 132505178579145) (lf 62129722662957) (lf 3211615))) (node (node (node (lf 139271) (lf 15301640232) (lf 139271) (lf 139271)) (lf 16711688377) (lf 14832853203) (lf 16779067602)) (node (node (lf 17593863946248) (lf 125357748158536) (lf 17593863946248) (lf 17593863946248)) (lf 106115624272032) (lf 53332690051153) (lf 140203773386943)) (node (lf 123708011454623) (lf 876623) (lf 131407277777063) (lf 3227941)) (node (lf 95119232770189) (lf 1761491) (lf 132507057823917) (lf 3219847))) (node (node (node (lf 2214731785) (lf 126455380754476) (lf 2214731785) (lf 2214731785)) (lf 104466155389082) (lf 68725718556749) (lf 8389615707)) (node (node (lf 14698127515) (lf 16107823216) (lf 14698127515) (lf 14698127515)) (lf 55531042021381) (lf 141302345474209) (lf 141304224751857)) (node (lf 3422871587) (lf 6241755205) (lf 136904835899593) (lf 3195197)) (node (lf 11745452199) (lf 972894631594852500) (lf 69826438324327) (lf 16643981319))) (node (node (node (lf 1728667) (lf 136351925076026) (lf 1728667) (lf 1728667)) (lf 69823350956063) (lf 139103053717709) (lf 9372081034554964132026)) (node (node (lf 2214846491) (lf 125358687682646) (lf 2214846491) (lf 2214846491)) (lf 127008023060679) (lf 7181459491) (lf 3162371)) (node (lf 56628003282983) (lf 909391) (lf 15906726115) (lf 3342663)) (node (lf 7583834157) (lf 123709622509781) (lf 9372022478413690945710) (lf 126454038577176))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd52499c2e907b5 0xf3249ac471090a 0x21e4439893785ae 0x4ec02d493990da) (w 0x96c0e4493b828e 0x72c0ba8566927b 0x1c6c3de8750927f 0x250e07082649283)) (q (w 0x1e124a2c6610d19 0x141a387050f76 0x87a4a4c2dd128f 0x11fc1aa494b8106) (w 0x8d4328494d88da 0x25461de83fc929f 0x1c1600287070e09 0x14438187bf0e39))) (q (q (w 0x1dc1164707800a 0x18fa4aac18712a7 0x29411649578a0e 0x256e1d484ec92b3) (w 0x7224aec12f056d 0x20c10d495f8362 0x16fc0ba852692c3 0x2596019807492c7)) (q (w 0x1c4602887110e49 0xcc0e547258efe 0x25a604d821e92cf 0xa438d87bd0e25) (w 0xeec1ee496b80a2 0xfd2047c08f12db 0x9b4443496f876e 0x11ec235835492e3)))) (q (q (q (w 0x25d611a865492e7 0x87a4bbc4830d45 0xeec31f4979812a 0x25f624c84c692f7) (w 0x8aa4bfc6730c7d 0x26410d498180fa 0x2616052822a9307 0x18fa4c3c1750431)) (q (w 0x25410d451d8a3a 0x262e1db83f89313 0x19424c6c5510ca1 0x19b434f498f8ab6) (w 0x264e24186a09323 0x1a7c35085b91299 0x265e2ad864e932b 0xf7a4ccc47707b9))) (q (q (w 0x1e0a4cdc3b705a6 0xd1c38e899d8f7e 0x100c329499f80a2 0x268e11a821a9343) (w 0x8744d2c07b0c7d 0x26a6046821c934f 0x8ac4d5c1e5030d 0x8d432949ad845a)) (q (w 0x26c611e882e935f 0x22423a5c7b50e95 0xeec04049b38d9e 0x26de31e83da936b) (w 0x1a7a3a3c7bf0e8d 0x23410d49b98b92 0x26f604a89b49377 0xf42399c7bf0e65))))) (q (q (q (q (w 0x109432a49bf875e 0x270e1dc83dc9383 0x98a4e2c5c30d3d 0xe0c19849c78522) (w 0xa4c11349c98702 0x272e08b805a844f 0x1b0a147c28f00b5 0x13d428949cd852e)) (q (w 0x26563368994939f 0xf7a4e8c6610d1d 0x169c34649d38776 0xfe24ebc65b13ab) (w 0x1ed43be43f985fe 0x27662f786c28efb 0x149a4edc66d0d39 0x14924eec1750b92))) (q (q (w 0x16ec0bb49df8a02 0x78402d49e18b86 0x2796212865693c7 0x8aa4f3c6cb0c9d) (w 0xa6c02d49e98516 0x1b3c4ca429b8532 0x207441388291016 0x27ae3388354932b)) (q (w 0x158432749ed8cde 0x27c6150822a93df 0x98c132811713c5 0x27ce24c86b293c7) (w 0x24c2147c28d051d 0xf724fac6730cf2 0xfda4fbc483076e 0x12bc36249f98c76)))) (q (q (q (w 0x16a4fec6cf13f7 0x9624ffc2a3054a 0x9b442d4a018af2 0x99c4404a039226) (w 0x281e36586a0940b 0xd1a504c29d04c1 0x3744da4a0b8f06 0x283e17f83fc941b)) (q (w 0x182a4c8c6d11321 0xba42924a118bb2 0x285622883e09427 0x98a504c1a31411) (w 0x16c50bc0d9053e 0x18bc3474a199412 0x287637289c49437 0x23ba50fc2330435))) (q (q (w 0x1aca510c8f50dca 0x942511c6290c5e 0x188c35a4a258cce 0x18d41e846b58d6e) (w 0xc44031830e8d6f 0x28a61d783ea944f 0x28ae08e84490971 0x28b62b685730a1d)) (q (w 0x5560aa805302b1 0x1a842d985c113d5 0x196c34641598d4a 0x28c63df8702945f) (w 0xd1a519c4f50a21 0xd52380c7010f02 0x29c1fb47818b82 0x28d61d3805a814f)))))) (q (q (q (q (q (w 0x1b0a51bc5b30f01 0xb941ed4a398532 0x28f633783549477 0x1b0a4ecc66d13b1) (w 0xa5c2a28a3f8c72 0x16c428185249483 0x29161dc83da9487 0x16a523c123056d)) (q (w 0x14142a240a98152 0x154c2944a498bd2 0xf82525c50105d2 0xbac1ed4a4d812a) (w 0x29462cd868c949f 0x294e39087b50ed5 0x194252ac0510512 0x27b252bc55b0dda))) (q (q (w 0x29660ac869f06d6 0x296e288862b0d19 0x140417f85530a91 0x297e1c8831294bb) (w 0x2986348862b0a21 0x6c2531c0270179 0xe40e54a6583be 0xd1c385878694cf)) (q (w 0x3ea3c3c79d0e17 0x79c2fe4a698072 0x29b637186a494d7 0x29be11d84230ca5) (w 0x194a538c0270181 0x8aa121c2430822 0xb5c1e944118156 0x29d616b89be94e7)))) (q (q (q (w 0x29de289863107a1 0x145a53cc12f0175 0x1b7c5354a7b85ae 0x18e432885450a92) (w 0x143a535c66f0cda 0x59c10c4a7d89ea 0x2a061d783cc94ff 0x8b23c2c785068d)) (q (w 0xe442654a83815e 0x2a1e16b8a76950b 0x268a544c2350431 0x1b8448a4a8b8106) (w 0x31e05280c6951b 0x26ea547c175043d 0x1dc10d4a91847a 0x5e4118822d1527))) (q (q (w 0x2a5e1d783ce952b 0x2a661b483670d49 0x1b8c54dc23f0ca1 0x2a7e02a895e953b) (w 0x86c550c0911051 0x8c4552c66d1547 0x2aa61188218954f 0x255411681e50455)) (q (w 0x2aae2ac895580ee 0x172c5334aad8ca2 0x1e343de871a955f 0x2ace1cc8ab180a2) (w 0x195255ac2411375 0x1034555c21b1556 0x2ae63368828956f 0x8ba55dc0910435))))) (q (q (q (q (w 0x72403e81df03c2 0x170401c80f912be 0x8140fb892b10ce 0x2ae449a8aa5042a) (w 0x23ac4f686730cde 0x19b44248aa7113a 0x2a94550821e954b 0x15643274aa18cda)) (q (w 0x3dc03c80fa954b 0x2ae61698310954f 0x14ca55ec09b0435 0x2b0617b8abf89ea) (w 0x142561c2350455 0x2541ee471d8e3a 0x2b1e04d8828958b 0x82c4a0c94100a1))) (q (q (w 0x2b2617b85368417 0x194a565c17d0a6d 0x163c2954acd8812 0xb5c53e4acf85a6) (w 0x2b4e0bc822c95a3 0x195a56ac62d079d 0xf3a32bc561083e 0x13f44a34ad788b6)) (q (w 0x9a44a24ad989f6 0x2b76037802c95b7 0x1a3a56fc1df045d 0x7944e54ae184d2) (w 0xc4a4e5c22d0456 0x10041ee4ae38726 0x10044fb4ae5876e 0x2ba62c786a295cf)))) (q (q (q (w 0x195432985610df1 0x1e2e3c583468df3 0xf841f183b70859 0x2bb62f7854495d7) (w 0xfb2577c2a10d85 0x1eec3ba4af1813a 0x1ef437f80048eeb 0xcc0a080fa8dff)) (q (w 0x2bd632d86b295e7 0x2bde1d9849307d1 0x6b257cc0dd01e9 0x140c2ff4afb8b12) (w 0x12441fb45ff8a02 0x14045764afd813a 0x2c0632d868e95ff 0x122e247834b0915))) (q (q (w 0x63a247c55d0a49 0xd4c2434b038036 0x2c1e1d783ec960b 0x1a3c584c62d0799) (w 0xe1c1c0861e9617 0xa9c154805a961b 0x2c464b98808961f 0x16a589c63b0d81)) (q (w 0xca258ac2950526 0xfaa58bc36b06ce 0x10f41fa4b19813a 0x15f41aa443f887e) (w 0x2c6e30f862106e2 0x2c7631883c90a25 0x12bc20389f90d89 0x2c7e00d833093f3))))))) (q (q (q (q (q (q (w 0x2c862f585b50c39 0x2c8e2ab85ef0c3d 0xb124b9c9731019 0x171430e4b258522) (w 0x2ca601980f2964f 0x98a4b2c3a712c9 0x2592595c4410886 0x163c3454b2d828a)) (q (w 0x17bc51f8aec965f 0x1c863da8720947f 0x722529ca5300a1 0x17d43614b3181de) (w 0x1c6c3de87389667 0x2c741e6473980a2 0x129424f899e966b 0xd9c1b8861c966f))) (q (q (w 0x2ce632d868a86cf 0x2cee33d81a704c1 0x2cf631e863b0b19 0x2cfe30c84dd0c35) (w 0x16a5a0c07d0191 0x2ac1fd4b4390e2 0xdc41b981c8968b 0x110421e86c4968f)) (q (w 0x10841d284e89693 0x1e0c3df87b09697 0xf323c1c3470bca 0xac4b24b4d85a6) (w 0x2d3e33d826092cb 0x8aa5a8c0d504ad 0x116c3454b53815e 0x2d5e2e8853496ab)))) (q (q (q (w 0x182c2ea8207133d 0x2d6e16b831096b3 0x125aec08301e9 0x26743cf47038e06) (w 0xa124cec4a7068e 0x19e4364428594a6 0x14518872a94a7 0x1c8639080509463)) (q (w 0x15125afc56d0d5d 0x13d429a4b6185fe 0xe145154b638bb2 0x2bee0f18afa9457) (w 0x12da25dc3850975 0xe1c2fe44b7870a 0x12e61c284b88bfb 0xeaa2fdc3870bf5))) (q (q (w 0x1bac32b43ab8702 0x294e1508a528caf 0x28a2ffc3870bfd 0xde41cd40a3802a) (w 0xe5e1bc83968737 0xbea17cc01905f1 0x6417e42fb8032 0xa6009802885fb)) (q (w 0x129a170c2cb05c1 0xdf425444a786fa 0x17961bf85e48953 0xe62171c2cb05c5) (w 0xdfc2f3439986f2 0xed616783b48bcf 0x2820c0c0170301 0x5c0c140a1802a))))) (q (q (q (q (w 0x25ce43889728307 0x25aa588c8371621 0xb4456c496b8026 0x1e0e1bf878295b3) (w 0x1258dcb0d1635 0x1c24002470f8e1e 0x1638680048e13 0x142386c71f00a1)) (q (w 0x1c8c028471b8e36 0x1c7e3ac821280a3 0xd1a109c75b0425 0x1e641da43478f12) (w 0x1c6e3de871a876b 0x1dca391c7bf0ebd 0x1efc3d547598f7e 0x1c0e3df87028eb7))) (q (q (w 0x1c7a3afc7bf1415 0x1eec3bd471f8f7e 0x1c9e3dd87268ee7 0x1cfa396c7bb0e59) (w 0x1eec3a1473f8f76 0x1dee3da87928e87 0x1c223c4c7b50f65 0x1e943ca47098f6a)) (q (w 0x1cee3d2873a8f27 0x142002c7a50009 0x1e941a340518f4a 0x1c5e3b78716868f) (w 0x1cda398c76f0e61 0x1dbc39e47378ede 0x1d3e3b7874e8e7b 0x1d9a3abc76f0ead)))) (q (q (q (w 0x1dbc38747678ede 0xbe616682f88e1f 0xbf217dc2cd05f5 0xdec17c42fd859a) (w 0xbee1bd82fa85f3 0xc0a17ec37b05f9 0xe0c18043038706 0xc161c183048603)) (q (w 0xd523b7c8171329 0x9923cac8cb034e 0x210a3ccc67d01ca 0x18da3d2c83f0b36) (w 0x19e44e347ab89f2 0x1ed633c82608f67 0x39413147bb8542 0xdb41f047bd8cfa))) (q (q (w 0xdbc1f047bf86e2 0x1efc5a381c9132b 0x13a41d286f4938f 0x140c31f4a0b89d6) (w 0x2d9e33e844e96cb 0x3741aa867b04c5 0xd525b4cb2b0902 0x14142c64b6b9676)) (q (w 0x1c443d34b6d8bea 0x41421984a700ca 0x196c57a82b70d1e 0x7d42c9899e96df) (w 0x23443eb870696e3 0x18ec1ee4b73914e 0x20d4418870696eb 0x2de62fa854496ef)))))) (q (q (q (q (q (w 0x193a5bdc51f02ed 0x99c4064b7d8aaa 0x1c9417e4b7f9016 0x5bc5194b8186f6) (w 0x1b8c37088909707 0x2e1e24884c6970b 0x19bc33885cb06a9 0x297a5c4c6a10d4a)) (q (w 0x59c4a54a5f804e 0x2e362aa86509717 0xe344cf4b8f8dbe 0x2e4e06f83549723) (w 0x15dc02887b70bc9 0x199c358825903ae 0x2e5e206864e972b 0x2d725ccc59f14f5))) (q (q (w 0x21c45c44b5d819e 0x9cc391871c9737 0x3525cec127025a 0x222c1aa44398872) (w 0x2e862e585b9173f 0x2e8e35086710d4a 0x2e8c5d2c23f0591 0x1b8c365889c974f)) (q (w 0x21543c088609753 0x2eb64658b889757 0x2ebe0c984fd02c9 0x2ec6010812d0181) (w 0x2ece24a849d133d 0x1a925dac8e31711 0x5e40c74bb78b86 0x2eee27a85369773)))) (q (q (q (w 0x2ef6386877305f5 0x1ac25dfc0910fc9 0x19525e0c6470bb2 0x2f162068bc38ab2) (w 0x14925e3c64913e5 0xc3c31f82d30d2a 0x18fa1f8c2f507e2 0x8d45358bc9877e)) (q (w 0x1fb2535c5510a02 0x1b8c36f8801040a 0x2f364aa821a9797 0x61a5e7c2350a5a) (w 0x163c3524bd18a5a 0x8145d387e897a7 0x2a843504bd583f6 0xe4c1c58bb297af))) (q (q (w 0x13d453f851297b3 0x156c3ff87fd05ae 0x2f545edc8010aaa 0x1944329840d0fe2) (w 0x29fc2884bd5846a 0x1ffc3fe84f517a6 0x12f421385590abe 0x29ea5eec6510ca6)) (q (w 0x2f4e5e98bdf94fe 0x2f86333827b1781 0x1a7428c851f134d 0x26343ff8be11542) (w 0x1fc43288bd30ffa 0x194c5ee87fb083e 0x107c3f88bdb046a 0x19443298bdd0ff6))))) (q (q (q (q (w 0x2dec10c4519846a 0x2f5428c8ba70d4a 0x1fac11a8bcb0ca2 0x269e22c878a8a33) (w 0xb4c2894bcb88a6 0x15240f385fc97a7 0xefc1fc4bd58a8a 0x2f7611a8aba97b7)) (q (w 0x199c5e34be3903a 0x26ae4d5822c97cb 0x154453583f10ca9 0x221c1c8888b0a02) (w 0x2e143718235178a 0x29ae16b831487e3 0x221c1c883f11126 0x2e143718235178a))) (q (q (w 0xfc4013888687e3 0xfc611a86e3178a 0x9d4549ca931585 0x1b8c1f8888f178e) (w 0xfc611a8b851752 0x2f1611a80af1359 0x1aba5f3c0af1585 0x2f144478be98932)) (q (w 0xfc444a86470bb2 0x8145c28ba90cce 0x21a21f8c6e30a32 0x1b8c1f88519840a) (w 0x2e1655d882287e3 0x8d410d808314e1 0x2e125e2c90f025e 0x1b7c1f88b85846a)))) (q (q (q (w 0x2fae55d881c87e3 0x17ea5f6c12f1039 0x5bc2884bef8afa 0x199c13d8bc697e3) (w 0x1a945bd8a8897e7 0x2e9c5bdc2350ca2 0x2fd61f88205174f 0x172c5fbc8df06a9)) (q (w 0x2fee5d58bf98b86 0x1a84337867103ee 0x1e325d3cba70d4a 0x2ffe1cc8bfd8e02) (w 0xfc61f88bf5174d 0x2e9e13e827f0e19 0x2a9a5fac2fb07d1 0x300e1aa8c018072))) (q (q (w 0x1512602c66f0ce2 0x2f2603c2f50ba2 0x27aa604c0150026 0x16e42e586a111be) (w 0x27411749eb8b86 0x23d2606c1791817 0x30464468c0f840a 0x2dea609c6e30dbe)) (q (w 0xfc61f88c13175a 0x2dee33785b70d45 0x2412602c8e31809 0x30143514c138c92) (w 0x87a602c5c3104a 0x7dc4314c1582ee 0x30161028927180a 0x209260bc03712bd)))))))) (q (q (q (q (q (q (q (w 0x149260cc2311576 0x226260dc2e70aa6 0x30166028c1d9832 0x307e11881770431) (w 0x123a0acc8e302b1 0xa0c359448f85ce 0xec422983ce9843 0x164427b85109847)) (q (w 0x132430386b4984b 0x176432386ae984f 0xfc61f88c049853 0x209a602c2751585) (w 0x2f744134c2b9576 0x30be0488826985b 0x273a5e1c41f1785 0x4bc5384c3185ae))) (q (q (w 0x30d617b83109867 0xfc61f88c2d1259 0x202261bc27b0d65 0x2444044c399576) (w 0x30e611a8c389877 0xd540e1866f0d45 0x3ec01c80df043e 0xd5261ec83701ea)) (q (w 0x30e44224c3f906e 0xb8a1f8c3f11883 0xb743af4c4388b2 0x311e6128517188b) (w 0x31260b581710e05 0x31246128c4514ed 0xf4416f8702988b 0xa042ee86b09897)))) (q (q (q (w 0x2c7431b4c4d8cce 0x3082627c16b09f2 0x28a628c667093a 0x2ec4629c7210e5e) (w 0x8446274c558176 0xdfc1be86ae98af 0x316e39c813698b3 0x317608181050d65)) (q (w 0x308262fc35f05c5 0x28a610c667021a 0x9cc12b4a319462 0x3186108816902b6) (w 0xec422984950875 0x31966118c4498c7 0x314a633cc570e05 0x2fcc634ca7903e2))) (q (q (w 0xf3a635c66718b2 0x26fa636c3b10866 0x1e8c2538a9706be 0x43405d4c6f8ebe) (w 0x308405d4c71824a 0x2e52639c66718ba 0x17243514c7581aa 0x31e6433891f18ef)) (q (w 0x31ee36886e71255 0x31ec44e86cd112d 0x7405180bc98fb 0x1dc439782e318ff) (w 0x3206604871b0e42 0x320e46886e511b9 0x32160928279056d 0x3541298275057d))))) (q (q (q (q (w 0x2d645af875e990f 0x116426184c10596 0x308c62c83cf07a2 0x1ccc1188c8696bf) (w 0x2d7c0fd82730c6a 0x1c6c3ae8c230e3a 0x31cc3338c59189a 0x26fa5afc6411812)) (q (w 0x319462a8a971886 0x302438d87710e3a 0x310e060801d14e2 0x315616782cb07a1) (w 0x12f46218b5f0df5 0x199c62c86a70c9a 0x31343008c5518e6 0xec431b4c658c82))) (q (q (w 0x311662a8c4509f2 0x316a643cc6d094d 0x199c62c8c09189a 0x317a644c64118e6) (w 0x1c0c54b89bf188a 0x1dc438e8c550146 0x3116390872f0e36 0x311462fc2110e05)) (q (w 0x2ec53880c1003a 0x313438e8c651912 0x31cc604866718b2 0x1aba622c64118aa) (w 0x1164260875f0ae6 0x315462c83cf0c6e 0x8c455d4c659846 0x1b9c645c8231913)))) (q (q (q (w 0x323e0c9820e991b 0xb7428885970ebd 0x225452e889314ee 0x594139817902fa) (w 0x318462a8c8f04ae 0x1c0c6468887111e 0x28c53180bd003a 0x319431883af01aa)) (q (w 0x1d743a88c2318aa 0x1cbc38e87330e36 0x199c62c8c090e42 0x2fd252ec64118e6) (w 0x1d7c64086af0bbe 0x116426082d905be 0x8441e783d10e06 0x1c343b98a5d0c6a))) (q (q (w 0x30243338c590e3a 0x19046118c5518e6 0x2fd60ea86b094bb 0x199c52e8c618502) (w 0x14bc17d4a5d8c82 0x12641f486370d5e 0x1c8439780a3075e 0x317c62c870d0ee6)) (q (w 0x31543338c590e3a 0x1cac39980d498bf 0x269a395cc230146 0x18d410883cf0e1e) (w 0x75c2f0872b04b2 0x317c14086b117ca 0x29c405d80c1003a 0x199c62c8c2314ba)))))) (q (q (q (q (q (w 0x190462a8c731812 0x1ba4373890e83af 0x224437288968e57 0x31140eb872b134f) (w 0x8403280c083af 0x31ba0ebc1d714bb 0x1bec38e8721097a 0x19343008c4d0baa)) (q (w 0x19043338c590d4e 0x31cc6048c6a988b 0xd7c2314c5f8406 0x129c1d789bf079e) (w 0x1c6c390879b0f46 0x1e742314c6598da 0xf3c1af84638e16 0x31ae62a83af137e))) (q (q (w 0x31be1e7835f07a1 0x1d7c637863518e9 0x31ac253879f0e66 0x317c63285e30bc2) (w 0x1ac41018c6d188a 0x75c156827b0d66 0x31646048c7318aa 0x9ca0ebc6410cce)) (q (w 0x1d7c2bc825703f6 0x315431b8c6f01aa 0x13122bcc7331846 0x962622c38d08b2) (w 0x1c0c0cd80d5050e 0x1ccc6048c2318aa 0x12a4622875f18fe 0x31546118579075e)))) (q (q (q (w 0x182c2b882548af3 0x7ec26185d304e6 0x740c780c10306 0x1c0c00880d50ebe) (w 0xf3c1e88c6f050e 0x31542bc86350422 0x1d1438d875d1846 0x1c7439980510eda)) (q (w 0x3024390872f0f46 0x15e6637875e8307 0x1c740c1862d0cd2 0x60e6048c2318aa) (w 0x1d7647486d11111 0x5ee0cc817b02c9 0x1d7463e81f30305 0x18dc108870498bf))) (q (q (w 0x31bc3af82e309ee 0x31ae6118c5507a2 0x1d7a63ac3af0145 0x31d46378c6b0cd2) (w 0x1c8438687710e5e 0x308c62a871b0e3a 0xde41be84c898d7 0x29e46048c6a98eb)) (q (w 0x31d4060801d14e2 0x317e62f81f1025e 0x31fe10887ab05c5 0x1e2c380870f0ee2) (w 0x28065008636991b 0x3246171818d1849 0x280410886ff0ee2 0x1bfe62a83d1191a))))) (q (q (q (q (w 0x1d9c387819304e5 0x9cc00287649927 0x324c3c581970336 0x1bfc31a825904a6) (w 0x1824288419798aa 0x1c3c3b882e302d6 0x19a41e8878b0e02 0x31f40cb862b0c5a)) (q (w 0x66c12c419798aa 0x1d7c37fc2110cd2 0xe643c8878f0e0a 0x11640cb8205192b) (w 0x41c00e84c9098e 0x2ec060810b021a 0x317c026812714e2 0x65e6118c551812))) (q (q (w 0x317e3af81f30e39 0x325e6048c2318aa 0x309464cc16b0e05 0x297c1714c9b9812) (w 0x1c745c087711936 0x325c0f98c090e36 0x7cc6404c9798aa 0x31f464b82df05b2)) (q (w 0x31bc1e886430c8a 0x132216cc1970c4e 0x1e343d183990952 0x7c464bc71b0e42) (w 0x32760978a711937 0x327e3f186cd0fb9 0x308c16c8205193a 0x65c3138c6f0c8a)))) (q (q (q (w 0x32860978c7485b3 0x1dd41714ca38eba 0xe642c787910a22 0x31c40c684c90d46) (w 0x2a840938a710182 0x172448c4ca5840a 0x32a600e80c0994f 0x1e2a652c127194a)) (q (w 0x7464987771922 0x94c12c8a710182 0x31f405d810b020e 0xb640238127194a) (w 0x189431383d118de 0x308c0cb86290c46 0xf4a0cbcca318aa 0x243a16cc35b06b2))) (q (q (w 0x24523bbc6cf0d9a 0x32463bb892b0dca 0x24524d9c9b31139 0x26ca649c6d10dd2) (w 0x65c6488c93040a 0x328e09580c0832f 0x845d88c931366 0x65e1f881d7032e)) (q (w 0x5d40e180fb103d 0x31e4366886083af 0x163c28881d783ae 0x1a8a4d9c6a3043e) (w 0xe6426541d783ae 0xb7416b879118f3 0x315c28b87050796 0x189431582d103ae))))))) (q (q (q (q (q (q (w 0x87c2c781671366 0x327c09781f70d46 0x20c0428aa1040a 0x26ce0b3821e83af) (w 0x86a0ebc20303ad 0x70c10f4c938462 0x21340e180fa993f 0x3ea652c80f043e)) (q (w 0x1b444148867193e 0x31f435181fb194a 0x75e0418aa103ae 0x2fa633cc670e39) (w 0x14da64fc0150026 0x31641088b9509fa 0x14dc2f24cab8cce 0x32ac38182d10686))) (q (q (w 0x2fc013818b05f2 0x1c7435880850146 0x1c8439780510f6e 0x316464f870d0ee6) (w 0x28c05f4cab8cce 0x1ccc06a8caa995b 0x12540f88c9f0e3a 0x2fcc3598203040a)) (q (w 0x3164628827b025e 0x131a655c6410cce 0x324c37d4caf88a6 0x1a9c25e864d0c02) (w 0x7b463388929963 0x1f2c0418ca50b76 0x9c0c74c67910a 0x8bc44381791967)))) (q (q (q (w 0x9641aa8275091e 0x84462b8c8f1126 0x1c7438d87030ea2 0x222c44287cb010a) (w 0x19bc338807d18c2 0x1bec63386a30c72 0x193410f81670d4e 0x324c40780f5019e)) (q (w 0x214320866718b2 0xe44f64c678106 0x213407d8cb58d46 0x3296407888b194a) (w 0x319c04181f91926 0x19046288cab1962 0x75e04184bd03ae 0x81464981fb1949))) (q (q (w 0x5d44854c678106 0x170c65a4ca590b6 0x243c40e885b01f6 0x37c51e4cab91a6) (w 0x3d401c81c30d46 0x208c46f886101f6 0x269a51eccab0dca 0x1cac10f8a3d03ee)) (q (w 0x65c04181d718ce 0x175c3c2419787e2 0x75e38187050e3a 0xf3c231cc6f08c5) (w 0x1fd460145d798da 0x170c351866f0ce2 0x20040fb87e90fca 0x32243f2472b840a))))) (q (q (q (q (w 0x1fd44f649a78fda 0x65c39589a693db 0x1cae0108ca2832f 0xb4c1ba80391019) (w 0xe7c247887914ee 0x18e4337867106aa 0x63442585c30d46 0x30443e887103ee)) (q (w 0x21dc0978a7110da 0x269e102887d0dca 0xe451ec1f71095 0x1a8c337867106aa) (w 0x20c10f887113c2 0x203407d820510fa 0x269e3f589a70106 0x49c4f0c10b0175))) (q (q (w 0x319e0b38aa89807 0x9d4651c231057d 0x2eca658c8691957 0x1acc1aa85d506ae) (w 0x196433786710d62 0x32de0b58510996b 0x21e41188a7f188d 0x21bc435858f0b92)) (q (w 0x32d253fc1fb1096 0x21bc43587c910e2 0x12740938c26996b 0x32d43518a7f0e3a) (w 0x21bc3e48cb103e6 0x308c5d886e710fa 0x21dc36888830c82 0x1fac4d388690dd2)))) (q (q (q (w 0x32c60418c9294ff 0x65c4d3886914fe 0x814426419787e2 0x2e8c42649a783f6) (w 0x7ec0978b5f14ff 0x316452e8c551886 0x19046268c730cce 0x2e8e5d189a696bf)) (q (w 0x129c2ea83af0af1 0x316435986b118da 0xb145d1457998aa 0x2d7c2bc827504f6) (w 0x297438887a70e3a 0x31646398c09189a 0x2e8a3d3c6410cce 0x1e9c04182051926))) (q (q (w 0x101c44747a797ae 0x21842dd885c96bf 0x310e1d284ec9747 0x329a514c6451451) (w 0x7b438e4ca78b86 0x114c5d88cb58ebe 0x7e43884cb99812 0xa042f287b91977)) (q (w 0x32e42eb86af0d66 0xb7431884f7079e 0x5bc53b8a330a22 0x3024639866718b2) (w 0x1e0265cc64118aa 0x2fda3c0c91911ae 0x2eaa65ec5bb0b8e 0x1e042c789eb1972)))))) (q (q (q (q (q (w 0x1a843378671197a 0xe842764cb98d4a 0x2e7c2e08896997f 0x2eac0fb8c931983) (w 0x1a844f5866f0ce2 0x27ae65c86a50106 0x2e7a3c0ccbd0f01 0x2f5a5d5c66f0ce2)) (q (w 0x1a723d3c7a713d6 0x7ec43e49eb8b76 0x1a945cd85c11096 0x1a84337867106aa) (w 0x65c1f887a710e2 0x17040fd88008f4f 0x1a845c487e913da 0x65c3d386a50fea))) (q (q (w 0x1b443668c10832f 0x30460b587048f4f 0x330e3868cb982e2 0x2892662c8cb06a9) (w 0x182c26586ad173a 0xd7c1c6819f098a 0x145c3c5863309f2 0x1d1c6338c250a22)) (q (w 0x10c4103871d0e22 0x1ba44778c51198a 0x23d46268205111a 0x6cc2e185cb0b72) (w 0x163c46488a30fa6 0x1d1e3d388fb0c82 0x1b9c3d3c1fb11e9 0x1d1c42b81f7111a)))) (q (q (q (w 0x16ec3d388568e8f 0x1d1e3a388f10b92 0x19c440c8c011989 0x215a3d3c6a30cde) (w 0x1e9e3d38a2583f6 0x299c07d82151575 0x7dc42b88190072 0x1e9c47a86e7111a)) (q (w 0x1a8c3378671198a 0x215a3a3c8730e8e 0x2e2451247a783ee 0x19c43504a259196) (w 0x17042d98cc51713 0x1d1c3528a2511ea 0x65e1f881970fee 0xd523a3c091043d))) (q (q (w 0x2ac41cb4a2591ce 0x2e760b387469563 0x1d1a605cc0b017d 0xa5c1154cc782ea) (w 0x8a2665c2311993 0x31ca666c231052e 0x29a44134ccf9962 0x330a534cc230106)) (q (w 0x1d7a661c1f3040e 0x311e6128c470b3a 0x81c0f9871d1986 0x334604e8cca9987) (w 0x49c6688cb10175 0x28942188cc299a7 0x330e47288b10fc2 0x330c5348cb9188d))))) (q (q (q (q (w 0x1bcc669870d0e3a 0x22c43f0864d097a 0x7cc44d860111ca 0x315c3824a69840e) (w 0x330e2bc8cb9810a 0x1c3438e87a31956 0x19043338ccf0e42 0x29a448986dd1262)) (q (w 0x22c43f081f3040e 0x29a644d888111ca 0x244a66accb11845 0x333a669c6dd19a6) (w 0x333e66989310c82 0xb7422c8a810951 0x244c66a875f188a 0x239445886a70dba))) (q (q (w 0x12f46614c45999e 0x1bcc32086671956 0x1c743d18c451262 0x7cc10387210e1a) (w 0x1f843268a690ad6 0x333c30088e51162 0x297a534c8811136 0x31bc1e88c811702)) (q (w 0x60c31386450c86 0x1b7448981f31762 0x226c47287e10d4e 0x1e8c65585788307) (w 0x297425e87210e3a 0x1bcc3208667189a 0x5d44a581831262 0x19346678a69123a)))) (q (q (q (w 0x180444088e50fc2 0x190c29941839136 0x23e410281828af3 0x60e1f88197100a) (w 0x65c0c181fb10c9 0x29a601c83748307 0x24c464e86db1135 0x189c320864518de)) (q (w 0x308c49488e50fc2 0x31ae00e8c6a988b 0x15b464eccab0d61 0x1e2c27b85111987) (w 0x23944588a7705ba 0x1c4438e8c490cce 0x333e47288b10fc2 0x5940bc807d045d))) (q (q (w 0xb743c54cd382d6 0x315c28986690cd6 0x1c3438284f902d6 0x30bc6494cd58e22) (w 0x226a66cc89b19af 0x31ac0604cdb9926 0x4bc53c81f114e2 0x32ac5fa4c6b9762)) (q (w 0x1b6c4988667199e 0x2ec46228c6b1136 0x24a447287e11846 0x9ec63286b2988b) (w 0x1cac0f886410cce 0x1bc436c889b1262 0x333e47287e11226 0x258c66ec1f710c9))))))))) (q (q (q (q (q (q (q (q (w 0x1b6c2a785011136 0x190432189311246 0x337c6358cd899bf 0x1f846678c45123a) (w 0x16ba622c92911ca 0x144c0cd8ccf85ba 0x5ac669851119b3 0xcc3d48705161e)) (q (w 0x7c4432871b0e1a 0x1b6c44d81f70406 0x18a431286411262 0x239c47288b10fc2) (w 0x7c466a4cd39252 0x15dc0cf4cdf8406 0x1c340fc827304aa 0x1c140ea87490ec2))) (q (q (w 0x199c6558c570d62 0x337c44d86db1262 0x239445887e119a6 0x9ce06788271252) (w 0x7dc10f817510c9 0x9cc48e8cdb19a7 0x21441380f501f6 0x9ce4028c450106)) (q (w 0x3252622c64118e5 0x131c264801d06b6 0x31c453880c1020e 0x49c6118c0314f2) (w 0x1b6436d89131136 0x22c43f08c451262 0x300e020892911ca 0x2c3c2f9818503d5)))) (q (q (q (w 0x96449889230322 0x18a431186410c86 0xf2428741eb91ce 0x67c2b884f71402) (w 0xf2c63c4a0184b2 0x2b7a64ac2dd05ae 0x163c05f81c7013a 0x144c2878167031a)) (q (w 0x280431982a7192a 0x315c38287490f22 0x219404288b10fc2 0x325422c83cc8e93) (w 0x2db2500c7910f0a 0xd542c78923034a 0x594288817d01be 0x934500870502d6))) (q (q (w 0x18ac31686690cd6 0x244c3a4862f0cb2 0x239445887e10db2 0x209c042892911ce) (w 0x282a126c865019e 0x9c48388c5080e 0x1acc05f8491094a 0x24c437b86671842)) (q (w 0xcc02d81eb049a 0xadc48e88650072 0x9e40928cd303ee 0x24a4473864d055a) (w 0x3ec07e80410096 0x20c41380f5019e 0x93640282731806 0x244c498864118a1))))) (q (q (q (q (w 0x93444d86f10db6 0x22040c1892904e6 0x60e1f8819711f2 0x19a43358c6f0f15) (w 0x814494424d8c5a 0x4bc6118c9a84e7 0x18e436084af1226 0x23142ab82ff0a8a)) (q (w 0x1cac30088e50fc2 0x2b7e49885ef120e 0x12bc4ad8b0f0d8d 0x29c4097891316db) (w 0x241c49185ef15be 0x19143218c6f1262 0x2b7e47386270c82 0x1c1427a82110c6d))) (q (q (w 0x241c1d783e905f6 0xe942768491095e 0x9346248a87118a 0x1c44386871d0efe) (w 0x300e47288b10fc2 0x12c402d8033154d 0x29ae0138a6a9937 0x336e1c483a5118a)) (q (w 0x7dc4138c9b10c9 0x26fc16f8c03039a 0x336c27684af120e 0x244c498872b11ce) (w 0x23944408adf18d6 0x30bc6694c038fc2 0x2446694c6b923a 0x9cc6018c6a9937)))) (q (q (q (w 0x65c47c88050306 0x2fcc0514c0387e2 0x1c84632872f14f2 0x199c13d86b30e56) (w 0x1f8456f8c0303e2 0x9cc402888111ca 0xfc40cb88f90306 0xe9c0f5805a95bf)) (q (w 0x239c32189231646 0x31ae17c85369807 0x1e44491877309ea 0x18041c483991646) (w 0x12bc2764ce1918a 0x13244898cdb19c7 0x29c453b82dd19c2 0x326c48e4ce1920e))) (q (q (w 0x6340c58c0319c2 0x209c462809f020e 0x29c405d80c11262 0x31c413c8125188a) (w 0x22043958adf01fa 0x23e40c18273100a 0x144a56fc3f1032e 0x334c48e816b192a)) (q (w 0x1c6c386878d0e0a 0x244c097820303e2 0x241c49185ef16da 0x1f8431286450c86) (w 0x180447388e51162 0x300e40280850106 0x247264dc12b0e19 0x300c66fccdf19a6)))))) (q (q (q (q (q (w 0x20c47288b10fc2 0x337a601c805010a 0x1f8460189310c82 0x21404188e51162) (w 0x2ff464a4c03900a 0x1c140b5851305ba 0x18b4334866b1402 0x22c43f087490c56)) (q (w 0x2892335c08511ca 0x336c2768b21095a 0x33c300866b1226 0x20c07d803901ea) (w 0x13b2335c865104e 0x1acc489849119b6 0x19ac498866718a2 0xcc48e805b03d6))) (q (q (w 0x3d407d8cd3019e 0x9e409281f710ca 0x300c025804101fa 0x9cc56f8083104e) (w 0x23e40c1888111ce 0x7ae1f88197100a 0xa5c335c2310585 0x280611882c88e93)) (q (w 0x226a335c2750cd5 0x60c0cb81eb1402 0x65e14b86c68307 0x7ae41580911879) (w 0x28a56fc80903fe 0x174c2994bfd937e 0x210c56f88469807 0x30f60ff882a95bf)))) (q (q (q (w 0x334e4178c891011 0x99c0f54adf95be 0x4bc13d82b71012 0x1b34417883d1092) (w 0x211c56f86e70dca 0x172c61e41eb8fce 0x1a843378671187e 0x8045d94adf8d4a)) (q (w 0x12442ea84ed107a 0x20ac33586b30d62 0x30fc1ab8a990b96 0x1a84352866f0ce2) (w 0x199c41887c5106a 0x20bc5eb8641189a 0x8060f5884715be 0x16cc335c671187d))) (q (q (w 0x1a943508a998b82 0x2a6654c86a495bf 0x211c1008adf1085 0xfc40c1882d03d6) (w 0x22a43ec899e83d7 0x213c4cf420191aa 0x267a1f8c8530f8e 0x149a56fcc0918aa)) (q (w 0x3232293c5010aa6 0x309428b86250c62 0x30f600e818d0a22 0x203a66dca710182) (w 0xb7c6464cdf8122 0x29ec28b86250c62 0x87c0b38511184a 0x1a2c22b845f19be))))) (q (q (q (q (w 0x222433088930b36 0x203c66387cb110a 0x32da670c26b109a 0x315466d4cb789f2) (w 0x13dc4a34cdb993e 0xf2c28782d119cb 0x32dc64f8cdb010a 0xde41bf860a99b7)) (q (w 0x115c22f8cdb19cf 0x336e330859b0d16 0x31140108ab116b1 0x313464f8a710182) (w 0x1b7448f8cb10c82 0x116c22b845f1216 0x22a446a86610d16 0x741714ce999b6))) (q (q (w 0x32c453880c107a6 0x22a446a87010ee2 0xec465883ce99d7 0x164c3448ceb19db) (w 0x33a666d8ce90b42 0x4045318c3d0179 0x31540f9820718b6 0x339c6588c3d9812)) (q (w 0x1a2c22d845708be 0x2d62675c6610b36 0x313462e8c5b00ce 0x242c36e891f0c82) (w 0x1a2c22d845708be 0x1f6445488d50cc2 0x4b40f9820099df 0x81c62d4cf1824e)))) (q (q (q (w 0x19046268c5d19e7 0x33c448586dd123e 0x1a2467687d911aa 0x33ac67785a10b26) (w 0xf32674c66119d2 0x1312675c2cf0596 0x202a676c37906fa 0x324c10c81750122)) (q (w 0x16843454cef8462 0x33bc6744cf188be 0x30f2670c26b19c2 0x166c66d868b08ae) (w 0x198467888891126 0x336e672850e987b 0x22143e58893196e 0x3114103820099cb))) (q (q (w 0x1b7448f8641189a 0x203a674c8931216 0x33de4268cf5998e 0x94a67cc0911039) (w 0x18d4051810b020e 0x1dc417183d1137e 0x31543c587010e62 0x33bc67b4cfb803a)) (q (w 0x94a674cce919ef 0x1c3c06782111956 0x22a43ec878b01ea 0x33dc44988d5103e) (w 0x115c6748083010a 0x1a3c2d1859308b6 0x33c46708a510d1a 0x334405d4ce18cc2))))))) (q (q (q (q (q (q (w 0x130c0eb860a99a3 0x30940b88cd1024e 0x223446488a30fa6 0x317a0ebccb71762) (w 0x11540eb8cd1024e 0x1bcc5d8868b08ba 0x19843268681097a 0x232445187d30c02)) (q (w 0x1c1a0ebc59b111a 0x1f4c060801d0042 0x311467988c91146 0x190462688c90fa6) (w 0x1e1e3c384608987 0x1b7447d8cb70985 0x22342cd81d711de 0x130e013831083af))) (q (q (w 0x75c668ccef11e1 0xafa0ebc26b111a 0xcc674c231162a 0x232c42b881919e7) (w 0x20640eb808301f6 0x33420ebc88d04d6 0x198434685a30b36 0x814670888d03ae)) (q (w 0x9ec35841d783d6 0x1b6448f4ce18c82 0xc4a67bc9191216 0x2e043c680270736) (w 0xf4413c871b1902 0x189c322864304a2 0x33f63958c090c52 0x329467fccf9043d)))) (q (q (q (w 0x340e66388609a03 0x20a2682c6d91046 0x34046828867198e 0x15b42ca8ce119ee) (w 0x23a2682c6610b32 0x234446e8ce10db2 0x229c4cf4d0786fe 0x22b44cf4d098fae)) (q (w 0x22cc4cf4d0b8fba 0xb341f64d0d8fc6 0x2672687c99f16de 0x343c00c87cd07da) (w 0x9ec15b86b3016a 0x342c36c8d0d0c82 0x80c56f83c71a12 0x115c6828c851a0e))) (q (q (w 0x1a34347845b06c6 0xfb6330826903e2 0x267627b8c490a21 0x744ce82e317f9) (w 0x2ec06087590e5a 0x316c38e870d14e2 0x2ff62f086b0933b 0x19044ce8c498502)) (q (w 0x22244ceca5d188a 0x3392682c7cb110a 0x20c04283cb151e 0x32344df4ce59112) (w 0x1acc00e84a7075e 0x4dc1408a710182 0x1cf4622864115be 0x29743af879f0f16))))) (q (q (q (q (w 0x339439ecd05026f 0x117c44886d9113a 0x1984345845b08ae 0x1f2c4428889112e) (w 0x12a2622c26b109a 0xe6426584c5024e 0x29cc3af878f0f3e 0x1e7e6118a971762)) (q (w 0x1db41438c8f04b1 0x14438186290eaa 0xe62143c71d19aa 0x2fc3af80270f1e) (w 0x131c265810d092e 0x1e7c0428287024e 0x1db61d883cc850f 0x4b4647c0690995))) (q (q (w 0x16c0e6828719ab 0x3d401980cf01ae 0x1a9c3cf808301f6 0x222432684bd0dee) (w 0xa1e44587cb110a 0x34161e783b1026d 0x127c4438b5f1415 0xf3421d82d70922)) (q (w 0x1c3c067878b0762 0x20c0428c5701ea 0x1b6444e86411a0a 0x16542d282871122) (w 0x31143448cc71126 0x1a04135884d101e 0x222444b86610c9a 0x224a143c7cb110a)))) (q (q (q (w 0x16544268a0b998e 0x42406a4b5f8b32 0x18dc0b1825704a2 0x2141e3870f0422) (w 0x2d7c3c58737026e 0x224436c889d0c82 0x116c1b18457101e 0x1f2c143868d0d1e)) (q (w 0xfb444b8889110a 0x33bc48541638cc2 0x1b6c4ce8914850f 0xd0c19f82ad121e) (w 0x33bc48c43ed9812 0x1b744ce892a96bf 0xab460483ed0de2 0x3ea1f6c343067e))) (q (q (w 0x207442d899d99e6 0x26744304c4591a6 0x1bc4682c8df1046 0x31160418c451a0f) (w 0x4dc48a43ed87da 0xab4468890f0db6 0x24aa688cc551812 0x1bc436e88dd026e)) (q (w 0xab46048c551a22 0x344e652821e9a23 0x229c3c28705196e 0x21468387d711a2) (w 0x117c1f68d110106 0x1a2c135845b08ae 0x247a1f6c6610d1a 0x28c5314d0799de)))))) (q (q (q (q (q (w 0x31243868c810e5a 0x2d7c36d8d0718a2 0xf4c54b8bb10c4e 0xcec19f8c09079e) (w 0x218454789189903 0x247c54788669a2b 0x345c3208c9c9a2f 0x33e268ccd150db6)) (q (w 0x20c6408b5f0de2 0x19842b685951a32 0x32061f6868904d6 0x354140819904b1) (w 0xb7c628870f133e 0x1cdc3d685ad0f3e 0x33b45d8878b068e 0x189c1d883611a22))) (q (q (w 0x30241e783d30c6a 0x20c682419999d6 0x20a44ce88668e6f 0x346e3208d0591d6) (w 0x1254631824915e9 0x12410742498cc2 0x1e2c3ab870f007e 0x346c62b8d050492)) (q (w 0x19842d287370db6 0x1a24675826b055a 0xd1c3d647378106 0x83a68ec5ad1a0b) (w 0x34860288d1f8eaa 0x59c0c7801703b6 0x2e465182b9042e 0x34741ae84cb025a)))) (q (q (q (w 0x345c68d8c510492 0x1cdc68c8d150db6 0x20c67582ad19da 0x1a246408199010a) (w 0x92633083ed04d6 0x3112143c6f1050d 0x1a2464081990492 0x6661f6866104d6)) (q (w 0x16642ca828716bd 0x1c3c68d8c568493 0x2374487878b0dba 0xa1e04187dd115a) (w 0x346c3c58c570e1d 0x1b6c3eb88d1114e 0xa1e04182870de2 0xdfc37888a71a39))) (q (q (w 0x2141438d191a2a 0x95a143cd110106 0x1c3c06782110326 0x4dc041808501ea) (w 0x1e2c36e892b0e6f 0x22b446e8823121e 0x1e2a5afc2ad0fba 0x229c40e89150e6e)) (q (w 0x1bc436d87d711a2 0x924156828716be 0x1a3c22d836308ae 0x19840b183ed0332) (w 0x5d43a3881882c7 0x165442b88f10333 0x9a4330868d0b32 0x9ec57a4249911a))))) (q (q (q (q (w 0x23bc36c88fb0c82 0x9243c584550866 0x1a34347871106c6 0x9a40f88c850406) (w 0x228c3e98661111a 0x2ec469042499192 0x314415688c90fa6 0x2672143c6411892)) (q (w 0x232c14383ed8106 0x33a2143c81910ae 0x6c01388b9165a 0xa0435984c10182) (w 0x232c3e98bb10e22 0x1cde1f68c511192 0x215c40c82870f16 0x1a2c135845d08aa))) (q (q (w 0x232c45186610d1a 0xa1e32088f51192 0x7545d985a519a1 0x15b446488a30fa6) (w 0x2cb41f68bb0965b 0x206464e8cab0d66 0x232c330826b10ae 0x2cb63308cc287db)) (q (w 0x32ea39bc8cb0e6d 0x1e2c39b885703da 0xd8c22a8819165a 0x314414383ed0d1e) (w 0x1b6c47788fb0c82 0x232447a82490de2 0x75c0b187d31146 0x1ff20b1c1eb0cc2)))) (q (q (q (w 0x166c0ebc7e9198e 0x19843f2868d0b46 0x267a124c7ed04d2 0x15b462e82878406) (w 0x190413d8ce1056e 0x92440086d9100e 0x116c1b184570ff6 0x19840f8868d0d1e)) (q (w 0x9a43f987c10fde 0x33bc3fe42498fda 0x1fd4048899c87db 0x1cde13587e50fd2) (w 0x267616f817114ed 0x20042cd85a307d9 0x1a3c22d87fb0de2 0x92433087370d1a))) (q (q (w 0x58e0f581630fee 0x2e4a124ccc710f1 0x24407d80f50072 0x212c2b583ed90e2) (w 0x21ac3e4899d128e 0x336a39bccb710de 0x32dc39b80850796 0x117c437886b0f92)) (q (w 0x1fac39bc68b08ae 0xf3c0078948965b 0x2d7e32e865f0a1e 0x2cb4315862d0d0e) (w 0x212c6638879196e 0x21ac3e4826d101a 0x7ac439886910de 0x1b6443b4b2d82c6)))))))) (q (q (q (q (q (q (q (w 0x28bc349888308b6 0x7ac28c887d165a 0x2032596c16310e6 0x9b45c9c84b198e) (w 0x62c0604c4590d2 0x2b7c0d0812502ca 0x35c0198b43039a 0x1c3c04880fb01ea)) (q (w 0xec4286878b0e9e 0xf4c4ce86350c62 0x21ac3e4872b079e 0x1b22624c84b10de) (w 0x220c2f58675161e 0x142c24886370c82 0xec41aa83cd0876 0x143c582130862))) (q (q (w 0x21ac3e488710e1e 0x4bc5c3421390de 0x19d458788770d92 0xbe25c3c8710db2) (w 0x1e143b9899f094a 0xcac20388749903 0x1acc17a8c81093e 0x21ec10182af0a6e)) (q (w 0x313c30d815f0aae 0x220c37b8641074a 0x2d0c0e685ed170e 0x144c06b893905ae) (w 0x5ac27c83ed163a 0x21ac3e4864d0426 0x21e42c7886910de 0x33c0198873010a)))) (q (q (q (w 0x3ec01c82f301ea 0x3ec019802d0106 0x169443e8c490106 0x311443c859b0b2a) (w 0x1a14344880d1096 0x21cc0f5868104da 0x2cb40b188690fd6 0x49413f82b68427)) (q (w 0x313e0f88b87933e 0x115c43b86d91106 0x21bc43587c908b6 0x32543cf4c9d8406) (w 0x1d7c43b878f025e 0x2c2c441865f0db2 0x21f464e8b010d1e 0x21ac2cd85950b4a))) (q (q (w 0x2e4a3cfc20310de 0x212a5c9c87d0b46 0x203464e8cc70b32 0x21a43f5887306c6) (w 0x32760fb8d1c992b 0x2c2c32e865f06c2 0x2e4c3008c950d1e 0x7ac109879f10f2)) (q (w 0x1fac439886f10d6 0x84e596816310d2 0x17540f9819d0af5 0x1d2c385819d89ee) (w 0x220c0fd826f0ec6 0x115c22f88770dba 0x21bc435845b0d0e 0x2d7a3cfccb7055a))))) (q (q (q (q (w 0x1e7c345862b0c5a 0x21bc43587c9196e 0x21e40fd8cee8f3f 0x116c59c479f8f3e) (w 0x1bc436d88771106 0x116c36e8876965b 0x1e7c51786931106 0x2aa23cfcb2d10fa)) (q (w 0x21e44258b2d82ea 0x2e4e2cd85a316bf 0x1c2c6118b5d18c5 0x21ac406826f0ec6) (w 0x169c2ca85a510de 0x6ec5af4b5d8d0a 0x32560ba894a96bf 0x21dc4418b5d16bd))) (q (q (w 0x2e4c43e86f10db6 0x1e7a5aec79f055a 0x116c580479f9726 0x1b6c43b888316bf) (w 0x2d743cf887d0de2 0x58c43981eb0426 0x203c6638c3c82c7 0x213422b8ce508b6)) (q (w 0x9a4345845f04d6 0x2e7a109c6610d1a 0xff23cfc4ad1802 0xc4c1de809d05ea) (w 0x221c5cf802714c6 0xe241d283a10856 0x19343cf84ed09d6 0x5d4281852a8f3f)))) (q (q (q (w 0xc5416982d71126 0xe241d28887004e 0x1e7e3cf85b51642 0x225c3cf873d1139) (w 0x203c4488ce50426 0x222444287cb109a 0x9ac22d845708be 0x58c346868b04d2)) (q (w 0x203a109c1eb0cc2 0x33d4449473d8e8e 0x8142d1884d0b36 0x2d4631a8b5096bb) (w 0x234468485951a01 0x2e4e22f845708b6 0x954600c2b30181 0x84438280d5003a))) (q (q (w 0x1c8439a8b510c6e 0x2d466048cfd0e1a 0x33c61ec21104ad 0x1f6407a870d0e0a) (w 0x20c0428a8f103e 0x15bc2b8859516a2 0x1a24330833f0686 0x32ae22f845708b6)) (q (w 0x19141d28ce31199 0x142c16b8637116a 0x17bc5b64cbb87a2 0xfa446c88cd16db) (w 0x32ec28586290a66 0xddc1bf837b07a2 0x2e7453b4cbb86fa 0x8021e2ccbb078a)))))) (q (q (q (q (q (w 0x237440a83c5198e 0xacc12a43c595be 0xc64f874f033e 0x144a001c99f0f16) (w 0xc1688b9d9366 0x267a65dc0f5019e 0x32ec661c7c31022 0x236265dca8f0402)) (q (w 0x59c1d289cf1646 0x2374187821f116a 0x80465d837906f6 0xf1404183cb151e) (w 0x115c5ae86611956 0x7c46428b9308be 0x30f21e2c6890406 0x2d44042870501aa))) (q (q (w 0x15bc2b885950e6a 0x213c1f8870d0e42 0x1a2433088530f8e 0x2d4622f845708b6) (w 0x80c0f88c85078a 0x1c121e2c68916ba 0x144c5c9c78509f2 0x87c44981670b2a)) (q (w 0x20c04283cb151e 0x203c448884d0f3e 0x222444287cb112e 0x84c5ae8163078a) (w 0x7ac22f845708b6 0xc3e68d0e878b 0x3d415b80cf016a 0x20c1e3864104f6)))) (q (q (q (w 0x19846618adf1a1a 0x80c22f845708b6 0x23a2001cc8503e2 0xa3cfc37f19c2) (w 0x7c46428b511956 0x1e7c5ae86890406 0x165450540038cc2 0x1e1465c81368f3f)) (q (w 0x2274320879f1a3a 0x22143e5880f109a 0x19841e280031112 0x115c22d821316ba) (w 0x22d2001c1eb08be 0x15e446c4137861e 0xdfc1bd84f30a02 0x2ec5388cfa878b))) (q (q (w 0x64c38745798182 0x3fc05e8255003a 0x1e2c2bc81010206 0x95c08482508af3) (w 0x21438282110326 0x32d2084c7850af2 0x22143e5810903f2 0x169c2cc81f71112)) (q (w 0x1a2422b845f0006 0xe0f582130cc2 0x18c4286817b0e09 0xf3c1e9899d0c6a) (w 0x13e40bd410999d6 0x214382821102d6 0x83a084cceb0212 0x33ac444878b0eae))))) (q (q (q (q (w 0x19140328cac82f7 0x2974042870518ae 0x4240bd80410042 0x222467587850e5a) (w 0x19d436041098f96 0x125444e817b8bd6 0x10ec2488c431122 0x3d401c80cf173e)) (q (w 0xb5c041888701f6 0x10c41d883cd079e 0x224c2ca85a50212 0x225c407884d198e) (w 0xc347826904d6 0x19840b1821316ba 0x33bc40f400383d6 0x298c0808a708213))) (q (q (w 0x84e27b850e8327 0x94a128c1d50f05 0x5d4295457981fe 0x58c50080028eaf) (w 0x23b45b688f28007 0x1904322864311f6 0x74600479f9196 0x29760cf82550e0a)) (q (w 0x144a3d5c2110f55 0x18cc044800f001a 0x1eac0cf8a5d04ae 0x10d421b88ef0f3e) (w 0x16542d3899f08aa 0xd8c13488a30cc2 0x1443a6870d0e4e 0x23ca12bc7d31192)))) (q (q (q (w 0x325c29386450a6a 0x3040c580271172 0x118446487d3025e 0x32140f887210f3a) (w 0x32543e988c90406 0xd142b6856f19c2 0xd8c42b85ad02ea 0x7c402887ad0b1e)) (q (w 0x32143e988c90406 0x95c0fb88f1111a 0x7c4330868d0d1e 0x9a447a8c850406) (w 0x7ac4468205111a 0x58c500800302c6 0x16542cc81d68007 0x9e42bc82b683af))) (q (q (w 0x7c43e0828684af 0x952143c7f30fde 0xadc108819f01fe 0xa1c13c825703ee) (w 0x1fcc3f7878b0e9e 0x1f9434681d703e2 0x1984347845f08ae 0x3fe3fb87ed04d2)) (q (w 0x75e080810d098d 0x58c0018a0101fd 0x3fe28c800383d6 0x35c5a185ed0c39) (w 0x3ec07a803307da 0x21e42ca8c490106 0xe241ae858f188a 0x4bc22d84cb0d16))))))) (q (q (q (q (w 0x9b4425880d0fd6 0x2c3c361425790d2 0x3ec2f586750066 0x58c438809107da) (w 0x21e2143c003101a 0x20344258cc70e6e 0xc0f587eb10e6 0xe9458e8938868b)) (q (w 0x17b40e3861d02ce 0xfb406b8b43034a 0x20c07d80f50066 0x16942c786891892) (w 0x331c43c83450b2a 0x21cc0b1825710ee 0x9b4425880d0fd6 0x3fc43e81eb10d2))) (q (q (w 0x32dc4a440ff8006 0x20c0428a8f10f2 0x197c34283cf079a 0x3fc31686870cba) (w 0x7ac434826d1096 0x21cc437886b0f92 0x2fc207fc0030fd6 0x280407f425789ee)) (q (w 0x165412440ff82c6 0xfb61018c4e868b 0xa1c43e8a510491 0x1f241a283ed1106) (w 0x1a34434886f10d6 0x1a3c406845f08ae 0x7ac43987eb01fe 0xc4348a3d0006)))) (q (q (q (w 0x21f41438a3c81ff 0x196c4418869040a 0x280400181eb01fe 0xd641cc400382c6) (w 0x4bc22d84cb079a 0x58e280896281ff 0x3422124c0911041 0x116c347428791a2)) (q (w 0x166422b878a868b 0x18fa230c7110b56 0x9a434645198782 0x13b419384ea8af3) (w 0x17b63308ae0864f 0x8e414b86d70585 0xfac05a84c68587 0xebc324849915ae))) (q (w 0x166c5aa40b588b6 0x1cde22d85ec8d0f 0x8723a7c5730c6d 0x2bc5ed479f846a) (w 0x297655d880a9293 0x115c3474ad782ea 0xe9420f84f096a3 0xb5d8dd6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,66498742336049359281397801),(2,1823994135250518020),(20,9740205152083120300036),(40,14942214005766452543494),(71,120960776315033),(80,152834129723415),(81,152837887868951),(83,999917878962176153),(84,927837191018832016),(90,4686035998007800537113),(99,828750302635262088),(127,55830111401494811508129553559924711440),(132,106113341882412),(155,900763911241384004),(170,1008911880453062808),(172,9445872512800632045688),(177,1085495069049135277),(189,1153061708514549982),(192,1324114368627277863),(193,66498742336049359281422377),(201,328785314866995220),(203,1153061708313116865),(204,125908309876820),(206,405637685338925512727152355381654233358370),(235,53332488216599),(245,8117522257818525302908),(256,564532698138107373520033136656),(261,193137990638931792108187680774),(265,59380809375812),(275,869295894897672342),(289,1153058408234492057),(292,15436259430),(294,123314971882583162079371284),(296,33854018603831622046941250),(299,486447590406463529),(313,1135039055814729769),(322,193137991266184144307630505990),(323,554629177676250378731163729936),(327,927847638929727632),(333,1148531167630712976),(353,140204444229792),(364,46734680629268),(368,11953868503918762827780),(369,11953940561512800755716),(380,179226167279687),(381,179227241021511),(382,179227241136199),(384,14362935495),(385,15436677319),(386,15436792007),(403,77379849651506592546889888),(418,563017030140862524),(419,14942340130748496445506),(435,1153054011731714253),(459,12396644407632368042000),(460,12396716465226405969936),(461,12396716473473078755344),(469,1080987069898653840),(474,1837518131762462803),(482,125909316083791),(502,172881056492390895521514969159671704920070),(504,425883413369146834369548369936),(508,8523368657784919367830),(520,118210252177561),(540,155037515104283),(543,995415928669397190),(560,170159296078386367733228142054230097788934),(561,20605184107796781495969785073182982164),(581,1135030266232471708),(583,8892393618949312979145),(595,12913153249393756520478),(596,12913288357382577635358),(603,1008928926708973726),(604,1144037465621479582),(605,1144037465621446814),(609,328801260268757017),(652,16779067611),(654,1126025815018479781),(659,1062976521022021796),(700,563017030878896187),(747,2515281263158860568163896319819796),(754,13503521126143666995246),(755,13503584177088541573166),(758,68725651284027),(765,1080995317913796782),(766,1144046262788374702),(767,1144045712361414830),(811,1121528813467541688),(821,1139548710139166760),(835,4612235519711112863829),(858,69826371108926),(859,46733808001044),(892,628949711471096375071395545272),(895,481919248948813850),(896,14352044320389790793794),(897,1769950939722072068),(898,1787965338231554052),(899,193138595101796557928003584004),(900,1805979736741036036),(901,14794766178158820032578),(902,14610172612439680614406),(903,1842008533760000004),(904,15089787958356128956422),(907,3350793),(909,14351918195407746891782),(910,14462598659850004201478),(911,216057927589922),(912,14794640053176776130566),(913,3219773),(914,12064521930267762491398),(915,3252501),(917,292756517445337105),(918,3252503),(920,3350807),(921,3219739),(923,563003285440045115),(924,10662569380665836568582),(925,3318049),(926,12886245440),(927,3252517),(929,3252519),(931,1343645),(932,140754602696864),(933,3285291),(935,4501537039771236974642),(939,1062975421309026477),(940,3219781),(941,3219821),(942,1157564200911495232),(943,14499618272979467206722),(947,3350845),(950,50583642480708),(951,7859015606219693621292),(953,3252551),(954,3252549),(955,1157565308946219104),(957,3285329),(958,3285319),(960,9335119983066211024996),(961,277332120402588647808542720046),(962,14610298737421724516418),(963,262472305979671137239970709570),(964,3285359),(965,15053020595190753755202),(969,3318097),(970,65894279507321682803384404),(972,14698373290),(975,16711450772),(978,1080989263283986472),(979,954857684640210985),(981,4501537034272000925731),(985,140200686084250),(986,140200484757674),(989,17114292394),(990,14698397883),(991,1067470223769706644),(1177,8449599696438547857609),(1178,1139539363417931933),(1179,454914145604223049),(1180,68916594038343302038306874),(1181,1013423177534283933),(1182,8707723493135684427916),(1183,74962108728774970177855628),(1184,11252865191024542220294),(1185,1126020315916615837),(1186,68726724984891),(1187,262470492037476332791580901380),(1188,127008090284233),(1189,1343509),(1190,1139539363417989326),(1191,17181909224),(1192,999919528229519510),(1193,12349390997),(1194,15436546197),(1195,1126028565139980498),(1196,12349391001),(1197,77380144799411771899379857),(1198,436884902144081945),(1199,8707917147369972801676),(1200,1507349),(1201,1085495068914892973),(1202,72845197002109746018459793),(1203,1062944630822379665),(1204,14295531677),(1205,193140408490553001469529890820),(1206,120960776315028),(1207,999917878962200774),(1208,7379562389336584855597),(1209,1053966022695403578),(1210,16712007896),(1211,1139548160517644445),(1212,1745060),(1213,16779067605),(1214,572010485164728352),(1215,139103389237435),(1216,12752191643),(1217,14295695513),(1218,12752191641),(1219,15369437357),(1220,1745080),(1221,972895731307823254),(1222,1153058409308528824),(1223,1153058409979617464),(1224,140204713017537),(1225,1153060609606721693),(1226,8117526774615312072845),(1227,1153058409979617496),(1228,8302007727800892760212),(1229,972895731307413573),(1230,454910294360227845),(1231,2150158270771006118235229424582662),(1232,1153058408234655928),(1233,2039956),(1234,16779067541),(1235,105564659916841),(1236,12349374617),(1237,126456656494742),(1238,15436546198),(1239,17181909208),(1240,101715093749800),(1241,1212453),(1242,117108324352148),(1243,1022438076189417668),(1244,1153060609606852781),(1245,1507481),(1246,14295449750),(1247,47834460618772),(1248,1121523864054464665),(1249,990912329042010260),(1250,1153060609606951085),(1251,7859258844033569865876),(1252,1044953874698936456),(1253,927842689113833616),(1254,1153061709118554305),(1255,56631627382820),(1256,68725651243067),(1257,118761551593620),(1258,563017030409093165),(1259,572025878931275821),(1260,9445881522748665946302),(1261,1153061709319864540),(1262,1139538264443338925),(1263,1062977070912282820),(1264,283744370790965268),(1265,9224299881193157116048),(1266,9445854489603344892057),(1267,1148557009912398040),(1268,106115422945430),(1269,9445872513900143747292),(1270,1139548708125474840),(1271,1153058409979510985),(1272,140200283406486),(1273,4686022498754461622334),(1274,138001259675772),(1275,9335025397028340605076),(1276,77380661308241986201305238),(1277,9445881521098324631742),(1278,9408979025751650787518),(1279,1148531167496462480),(1280,17181450400),(1281,9298167914030587977789),(1282,9297996750854388424749),(1283,1148557009979646172),(1284,137451504263341),(1285,864786246747848768),(1286,959369535504433300),(1287,8523395679382683590806),(1288,572019282331623504),(1289,8707908163813708046537),(1290,959382182505381981),(1291,137451504132253),(1292,9224299881193962446992),(1293,68725651243059),(1294,1139548160853287085),(1295,1253524),(1296,9482765981148183789652),(1297,69825297104947),(1298,1135035763589218428),(1299,40136872591377),(1300,544987237797502998),(1301,139653010940059),(1302,61030076817476),(1303,69827377856572),(1304,25994340245071138465562628),(1305,59380540940324),(1306,8892272009113312280734),(1307,1139543212782469326),(1308,9445881521099196866735),(1309,8117540287063797637321),(1310,837764093053452329),(1311,77380661380308928101400766),(1312,77380661366798129219289281),(1313,1085496718383685828),(1314,990912329042010308),(1315,88515048620092),(1316,1085496718383702214),(1317,1040457422299799716),(1318,120960574963908),(1319,8449599696438547857613),(1320,563017031214735420),(1321,140203706269883),(1322,311984466277949301900057903110),(1323,1121528813735911608),(1324,9445872508952005689541),(1325,563009333827698724),(1326,12349440044),(1327,4169401049959085973529),(1328,4612172462718655627300),(1329,328785314464317460),(1330,128655344099495),(1331,1062962223612461213),(1332,71334740861516989100040349),(1333,3726625152843020312601),(1334,1139547610761887937),(1335,140754200305817),(1336,328785314934104084),(1337,454914145604149268),(1338,454911396825079828),(1339,454910296172298260),(1340,436884899660742676),(1341,486444290798067748),(1342,59380540940356),(1343,9445872497404179644460),(1344,50583374045252),(1345,14429913254),(1346,508960090381426720),(1347,454910296507842580),(1348,2039972),(1349,2039829),(1350,9482770507296993689696),(1351,15369347220),(1352,1581209),(1353,16711663800),(1354,1581095),(1355,50583374045204),(1356,9445872514449899487272),(1357,140754200363201),(1358,139104932921537),(1359,8707917147369905463436),(1360,16980598910),(1361,17047158910),(1362,1153058409308422345),(1363,120957017759884),(1364,1581220),(1365,136903694819512),(1366,1153058407294894229),(1367,1139523417277759645),(1368,1947311891813782304172406491709446),(1369,2271830445472209030955562512285702),(1370,2039961),(1371,136903627710648),(1372,108306794856456),(1373,1507485),(1374,14295695517),(1375,531485236082286662),(1376,4353927053986092474441),(1377,16711663766),(1378,120960776315090),(1379,139652272136318),(1380,4353895526038982172710),(1381,4353895526037841059875),(1382,1153058408905760952),(1383,1031448570488528965),(1384,486445391383535689),(1385,12349259815),(1386,67626139820052),(1387,125906430763052),(1388,31133492715770148257054724),(1389,68726725025851),(1390,10805772425),(1391,17614096571487847502423012084151386128),(1392,563017029805154363),(1393,436889300727111688),(1394,990910129817329812),(1395,9335020892328396300436),(1396,139104999932013),(1397,614085967448973804700899147924),(1398,9408924972660920434886),(1399,1153061709118554299),(1400,680108420758126662),(1401,8117346601489669456017),(1402,572025880072405054),(1403,531478088451285062),(1404,990894733097410708),(1405,16040427691),(1406,972895731105652759),(1407,9408924972660920459462),(1408,69827377725500),(1409,75319298277412),(1410,9298217482222181187788),(1411,531472590490353686),(1412,67626139820100),(1413,563000536661000252),(1414,140753663492303),(1415,140201558532240),(1416,128657961754664),(1417,1153061708313116883),(1418,113262651236496),(1419,8560284664479895593158),(1420,680108421227929682),(1421,9445818460807668383952),(1422,454910297178931221),(1423,8560262142083443769353),(1424,9445881516151193338029),(1425,9445881516150924902601),(1426,1153061705292931232),(1427,9445818464105330745517),(1428,6383294111765882896529),(1429,121510733267131),(1430,15369511085),(1431,130300517498972),(1432,8707858593427722838171),(1433,9445881521098995851454),(1434,3726656680788855390229),(1435,21103644603738431038246131263311314950),(1436,69827377856604),(1437,129205368479917),(1438,1071986469458567338),(1439,8892402629997261234397),(1440,7969822190145295818900),(1441,837765198806908986),(1442,999917878962077849),(1443,121509793603754),(1444,1153061707172241598),(1445,72846082666534654119772313),(1446,108308070047826),(1447,129205368479914),(1448,563017029738209340),(1449,14429962424),(1450,563017030879158357),(1451,1076425189040603174),(1452,1416251145682946391727679633520972004805820422),(1453,454910296508121096),(1454,9187564039927376715936),(1455,572025878663045180),(1456,8781695141208057897161),(1457,4686004481607575838758),(1458,137454725931218),(1459,8191345281055680061594),(1460,8154420260562701607069),(1461,8043708269823541076141),(1463,172884213976832922463131432157302028091398),(1464,170159961016915193250353199508127104499718),(1465,67703387880465662587568132),(1466,1130524467246309524),(1467,13904122818233013352054788),(1468,9408897951063156211910),(1469,139103993372892),(1470,1153058409979633880),(1471,837764099160416317),(1472,30830781559934586322026502),(1473,486445391383207977),(1474,16712073328),(1475,1416241614785666216112250627356033355484364806),(1476,140754468700379),(1477,303125),(1478,1153058409979633848),(1479,1139547611097522360),(1480,153825244086824920865670534109678828388358),(1481,2150185511799247512471834858668036),(1482,1416257951995142192348054169828767023767879686),(1483,1153058409375523017),(1484,4169419070954866581540),(1485,9445872497403777884218),(1486,81370639253572),(1487,1053962173263904832),(1488,9335119974268373672000),(1489,9335119948974236925996),(1490,140754200043680),(1491,119688341966159519812812806),(1492,1157564209166270528),(1493,1139548708125802560),(1494,9445872497405522714708),(1495,31132016796082121906356259),(1496,436871705521192977),(1497,21103644608692609047026881621257224198),(1498,9445872512799222374520),(1499,1153060609002799277),(1500,91811972677640),(1501,531481387657117734),(1502,252563344724350988826827685894),(1503,10201767960),(1504,572024230469492798),(1505,1121523315909402808),(1506,616566683377942042966927679513),(1507,572024229395619902),(1508,16779067607),(1509,123314344747336099095494722),(1510,1884344),(1511,2039911),(1512,11678310503),(1513,108308674134052),(1514,76775645036654204836135110),(1515,140754468700286),(1516,21103644608692609157716357112402395142),(1518,2039965),(1519,828721711842762825),(1520,572019281995767867),(1521,16711942240),(1522,572010484828979259),(1523,16711868606),(1524,4686022498755334119511),(1525,15033892960),(1526,1008892082800304153),(1527,1080995318115123374),(1528,486444291670253609),(1529,572010484829003835),(1530,572024230804701231),(1531,1080992568060772464),(1532,9335119983066211524720),(1533,9335119983066211024940),(1534,4686022498755132506159),(1535,2271892346101135253292025345753104),(1537,4353940566984132149318),(1538,16711335999),(1539,1044962122310475847),(1540,1677885447),(1541,855775190813188104),(1542,12751003671),(1543,1080980464439140393),(1544,119989614136314952796913668),(1545,1117010363855863927),(1546,15302230164),(1547,71335257356829807248515217),(1548,16644579448),(1549,8707903660214080610505),(1550,16643981376),(1551,15302402220),(1552,572022027821768727),(1553,53332421550100),(1554,62129588445220),(1555,4685981954812741664800),(1556,572024230469492830),(1557,16912941180),(1558,16913473660),(1559,16912654460),(1560,463926292661215268),(1561,3578997148809330630676),(1562,463918595274473480),(1563,4686022498754260115515),(1564,2039848),(1565,1220648),(1566,4501275802401184702490),(1567,128657491853352),(1568,983080),(1571,973055026759360682935169073188),(1573,973051399391569989443606708230),(1574,572022031445876783),(1576,572022030372134943),(1577,25994783020972103023329286),(1578,5704802324),(1579,302093036623936559932040830997),(1580,69827176611919),(1581,237708063957665923211175526406),(1582,572024230804463647),(1583,18777495598732707710884507207105380358),(1584,572024230804676655),(1585,4686022487209186861082),(1586,20604981281222446606158029046830727174),(1587,1581093),(1588,16118633929256311688471316456104132614),(1589,98531808194118316653608998),(1590,52232909922324),(1591,46734747738132),(1592,427877700808679444),(1593,4686004451915929427988),(1594,6510207008),(1595,1139548160047939757),(1596,831929559901807477600748306448),(1597,1157564205408174192),(1598,1157564200911765568),(1599,53836208575439373411277148594419032068),(1600,1416241615616677107347849597960525432068636678),(1601,1157564199972110415),(1602,292766965087592473),(1603,105784551419031454325391380),(1604,1581213),(1605,16107708528),(1606,11145265872909527110849665386693454354492709453828),(1607,53332488224785),(1608,1157564200911765600),(1609,1581204),(1612,118780688316700323622207492),(1613,980472087565787576298069237766),(1614,18611402986109135047485748926822752297),(1615,2147688455),(1616,53331616079897),(1617,12953567392),(1618,1008897032951955500),(1619,1139541009463378020),(1620,184665178586120197),(1622,10256777032144664076296),(1623,436900847009046560),(1624,1581077),(1625,328785315336847385),(1627,59380406231075),(1630,9335119983066950090864),(1631,77380144799411771899748512),(1632,76473302901278406085574720),(1633,386269332112023689264839770128),(1634,1053962173800874068),(1635,15369347229),(1636,140200686059670),(1637,17114341526),(1638,17114341542),(1639,7383104138712895625479751568236588),(1641,524328),(1642,53332488167441),(1643,16913014908),(1644,4058904424797969170966508566596400090620133411),(1645,17946626689319117031976529001592176644),(1646,1135001672419385385),(1647,12886122560),(1651,7584186447),(1653,6174711875),(1654,6510313551),(1655,15369510956),(1656,563017031214604365),(1657,7600927848214912278669),(1659,9482653343878499565664),(1660,15033606240),(1663,15033729120),(1665,1080989815187308588),(1666,13466600604851732316226),(1667,1144020416680722476),(1669,4868055635485055811972414025482256),(1670,5152044032257279188555372718964752),(1673,1008887687103119404),(1678,2271899778577775274351287710793772),(1679,14905473649903042658320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2db628786310799 0x169c5f84bdb85ae 0xfa460386ae9803 0x166c56d4c078c92) (w 0x2fa63248be89887 0x185c27985d10a65 0xc4c16983890a4a 0x311617b864b0622)) (q (w 0x1b0a624cabb1019 0x197c3c545f78bee 0x87a627c68b0cba 0xe8c5934c958132) (w 0x325e04f8706964f 0x95a655c2330459 0x61405442578b2e 0x8dc58a82290456))) (q (q (w 0x2744d58ac28153 0x1c9639282f89357 0x2bf605d8afd098d 0x14d4299817f0e49) (w 0x32d63b987848e4b 0x15841814cb985f2 0x32ee375864f0aaa 0xbe2668c0dd04c5)) (q (w 0x79c3614ce18ef2 0x9a46244ce383ca 0x33a609482b699cb 0x1a8a67ac41b07bd) (w 0x27aa67dc3e10a46 0xdac1774cfd9542 0x1b2c3294d0187ba 0x296431c85249a13)))) (q (q (q (w 0x253a52cc5bb0d3e 0x21c44a64d0f8dbe 0x34461db863e929b 0x253268ac41f0c9d) (w 0x345e34f86a50cde 0x345c5cd85b91299 0x345e20a8652929b 0x1b7c68cc55b129d)) (q (w 0x8d43708d169a37 0x3486337869e9a2f 0x2a925cdcb9b1095 0x11b43504aa58832) (w 0xbdc2994d238ce2 0x349e0c680c09a4b 0x14425cbc561172d 0x34ae2c78d2982ce))) (q (q (w 0x1aba5c8c3951721 0x11b41ee4d2d8cca 0x34c6282863e9a5f 0x267a699c0970435) (w 0x198c5d94d358cca 0x34de2ec8bc10d6a 0x114469cc3b707b5 0x34f61d783e89a77)) (q (w 0xc269ac6631a69 0x149269fc71b0e32 0x8d46244d4185da 0x2e4433186b09893) (w 0x18ac2994d438c0e 0xe442644d459782 0x352632d86ae9a8f 0x194a6a5cc670a21))))) (q (q (q (q (w 0x158468a4d4d8dae 0x353e315868a9a2b 0x1a3a4e0c2411381 0x2bc4c54d5188a2) (w 0x19242ec8ac09aa7 0x191c2ec8abe9583 0x355e1c884c49aab 0x20b26acc59b145d)) (q (w 0x13d46a54d5b840a 0x35760bc85389a97 0x357e2ee85d5133d 0x25b26b0c4190ca9) (w 0x19743464d638126 0x7d45b8899f1acb 0x35962c98d6496e3 0x267a6b3c2d307c1))) (q (q (w 0x143a6b4c27d04fe 0x2c541604d6b9a9e 0x79c3634d6d828a 0x35c603b8ac29adf) (w 0x26226b9c0951925 0x116c5394d75846a 0x124c4cf496192c2 0xb5c1874d778936)) (q (w 0x35ee2a886549af3 0x35f613a8123057d 0x1a341b184550f09 0x197c3474d7f8d1e) (w 0x1b4c3284d8188aa 0x361622b899e9b07 0x26626c3c0850e05 0x5ac4a34d898136)))) (q (q (q (w 0x10f458d4d8b8b2a 0xb40378b5d09de 0x107c37583a50662 0x363622d84c696bb) (w 0xeec4cc4d8f825e 0x353611f8d4c9b23 0x2fa6c9c4511acd 0x1e8c2544d95824e)) (q (w 0x16643464d978e16 0x100c32a4d998cba 0x366e09180c08cab 0x113a6cec5f30d85) (w 0x48436140db81b6 0x1b026cfc5ef0d82 0x2bfa6d0c4af0db2 0xa5c1604aff8a9e))) (q (q (w 0x2c8c6cf8a349b47 0x369609c805a946b 0x151a49ac8711269 0x2d826d3c5e90a0a) (w 0x36926d4c5e90a0a 0x17043514145828a 0x153c0b14da5890a 0x277e2a789de82c7)) (q (w 0x13224ecc6cd13b1 0x17e451c4dab821e 0x25364a6884a9473 0x36b605584051315) (w 0x14425c9c4f71725 0x18c42874daf8c66 0x16543464db187a2 0x1b6c6d14db38cba)))))) (q (q (q (q (q (w 0x36de56a868a9b6b 0xe141c38b1307f9 0x19f45124b138706 0x238c51b4db98ce6) (w 0x14cc31586ae946f 0x36ee17b86490932 0x1b1240bc81706a9 0x94a6dec4ad0cee)) (q (w 0x1cd44cf80d50cd2 0xbcc1944dbf8e42 0xd241c083831b83 0xe1c1c286c09b87) (w 0x19244f988ee9b8b 0x2d8e3238b6293e7 0x36726e3c59b1671 0x7840d64d9d8532))) (q (q (w 0x372e1b682f29b93 0x98a6e6c26d13ad 0x24440f4dcf8ce6 0x20c16989be9ba3) (w 0x375657d86c89ba7 0x9f46ebc5e30d61 0x168c5174dd98c8e 0x377603b822a9bb7)) (q (w 0x377e1dd807707c1 0x20c6f0c1670439 0x340668083de9bc7 0x1b0c3608121096d) (w 0x379e235844e9bcb 0xb2416082990289 0x2bbe33c8aee9bd3 0x12645e3862d07d1)))) (q (q (q (w 0xb5416d89469bd7 0x37be1c983149bdb 0x2b226bfcdb31afd 0x37407c4ac989ea) (w 0xefc05783fc9be3 0x37d61a682ee9be7 0x35026fbc4850d49 0x15145ea834d0afa)) (q (w 0x16dc34f4bd58a02 0x126424a8cb89a83 0x37266e482649973 0x37e607283530f7a) (w 0x1a926fdc1ad04c9 0x23ac1aa4dfd8b72 0x38062dc869e9bff 0x9925d4cba90d41))) (q (q (w 0x1b7c4e24e03834e 0x1e2c17c8c029c0b 0x300e1d8870f0efe 0x3bc12c81910391) (w 0x312443f4e07819e 0x38261b7803a90ff 0xd526dcc67b1b71 0x21c41aa4e0b91c6)) (q (w 0x383e42a83549c1b 0x2eda5bcc50516f1 0x329c5d14e118dce 0x329e2db8cbc9747) (w 0x277a5fcc5b917f1 0x155c6d449df8b76 0x2e0600c8b80997b 0x123a6d4c2691859))))) (q (q (q (q (w 0x140460d448f8b7a 0x318e3328c629837 0x367268ac6eb1a29 0x19f46fc4d9d8db6) (w 0x2ebe1088bae9bf3 0x2d72709c65f16a1 0x1f145bb4b5d8ac2 0x330e40a8cc296ef)) (q (w 0x3432685c8dd1a15 0xdf465c4d0d91d2 0x2ece1be8bb29973 0x325a59bc37d166d) (w 0xdf46bb4c97802a 0x2e461bc8b909aef 0x37aa6afc37f1abd 0xdf45ec4deb8c92))) (q (q (w 0x37b61658dec97b3 0x175a640c37d1901 0xdf463245d786fa 0x2d666738b5898cb) (w 0x2dc2383cc550e0d 0xb2c6464b718412 0xe0c1c3854a991b 0x19d433b8e0c9c2b)) (q (w 0xb3465c4e178cf2 0x32061668c809973 0x350a2ebcc550bad 0x11b434e4d4386f2) (w 0x18f42924e199542 0x38760708b669c37 0x69c2da85e90b19 0x17142da8a249c3f)))) (q (q (q (w 0x388e671822e9c43 0x289209ac7390269 0x267a39cc5bd0b62 0x28bc34785a508aa) (w 0x1a4a712c65b1b66 0x2b12713c5a508ba 0xefc0534e298776 0x38ae2d9869e814f)) (q (w 0x98a5a7c583169d 0x722716c67d01c2 0x1443db4e2f834a 0x38ce01080be9c63) (w 0x7743574e35825a 0x16cc3524e378d66 0x38ee22d83d29c73 0x38d271ec17512d1))) (q (q (w 0xc0c1fe4e3f8146 0x187c1b4861887fb 0x390665c853286d3 0x2f5a721c0390391) (w 0xa3412f4bd788fa 0x1ed614887b49c8b 0x2672723c2bd0005 0x19c43514e49810a)) (q (w 0xd345824e4b8b92 0x3e4035803c960b 0x94571403d81ea 0x244436c8926804b) (w 0xdc43504ae3925e 0x1b2c3368e4d8d3e 0x394664b80ba9c9f 0x2f1a729c59b0a2d))))))) (q (q (q (q (q (q (w 0x8144874e558cb6 0x19cc4c94e57907a 0x249c2cd892c9cb3 0x34ac0e24e5b9236) (w 0x20c6db4d2b8392 0x5c416f8e529cbb 0x39862e281c89cbf 0x195632a8d610601)) (q (w 0x3586370847d0d41 0x1ba40a4847d09d9 0xd244b488169cc7 0x232c732c34f06a2) (w 0x1cac7284e6796aa 0x48c0a188cf0fea 0x234c19384e7080e 0x399c0b884510796))) (q (q (w 0x28cc2878cb70d16 0x399440b88cb1bb2 0xe041c283490ace 0x22841bb834f06a2) (w 0x196c46b84f50a5a 0x8fc10c4327906e 0x234c32d8e669ca3 0x205c0a484ec9cd3)) (q (w 0xe141a4868b08a2 0x39ae1a783510702 0x39b633686cd1b89 0x39be469895d0fe9) (w 0x23aa738c1fd133d 0x198432d8e0d14a6 0xd441c28349070e 0x8d45e64e73869e)))) (q (q (q (w 0xe1c2aa8544979b 0x1b4c6e286390706 0x2f3c46d4e7591d6 0x35d44654e759cea) (w 0xb44e44e7795a2 0x232a4e4c0570832 0x234c4e48e7996aa 0x22dc2b089c11a2a)) (q (w 0x163c73a865b1cee 0x234c04a8e789393 0x8d44a7821b0dd6 0x2a6e3768a9a9a2b) (w 0x272446d85551a29 0x2fe47108e750cb6 0x27262c788df069e 0x2a2268ac187045d))) (q (q (w 0x27264e4850902ee 0x2c343698a2f11d5 0x215454d888b04da 0x1e042df87390ab6) (w 0xd3c1a889c911ae 0x205a4e4c58f11be 0xd3c1a883491912 0x2c3636d81969537)) (q (w 0x222c1368e730d19 0x329c42a88e71536 0x163c46f834f0b7e 0x39d60fb88549537) (w 0x10843fa4e779116 0xf2c45b80c11b86 0x117c3c1821305ae 0x59c0c689691196))))) (q (q (q (q (w 0x2a6c46b858f1142 0xd3c5fc8e21106e 0xd7c1284e7991be 0x39e4288851709ee) (w 0xad435986b10866 0x228437b81f1055e 0xd441a488170d4e 0x222c320868b0d1a)) (q (w 0x2fe4710865b11ae 0x27244718a9b1cee 0x163c46f834f106e 0x237c1c083870c3e) (w 0x2f43958c969cf3 0x1084467801b0fea 0x22dc6e18407065a 0x234c4658ad10796))) (q (q (w 0x5c41698e6712d2 0x28cc6ec850f02ce 0x32dc3458e7909ea 0xe041a4865b102e) (w 0x22841c1837706a2 0x388444588d70b1e 0x20dc54d8e7717f2 0x3712196c8df069e)) (q (w 0x9a44698e170db2 0x39cc1a4868d1cce 0x370e4458a3302ce 0x39cc5298ce50d19) (w 0x385431c86c90442 0x23ac6e188db15da 0x39dc5fc8e21065a 0xe0c1a78385070e)))) (q (q (q (w 0x2a6c46b858f11be 0x235a196c8371116 0x144270acc671466 0x236c633854509e6) (w 0x2a6c46b832d1c2a 0xcb62c78383070e 0x1a2c27b84551bd9 0x319c65b85110a2e)) (q (w 0x22dc3e8837711a6 0x37b67398e6a9537 0x65a54dce731536 0x2a6a0cbc385070e) (w 0x352c46d4a9b8aae 0x20dc2c788e71536 0x235c46f832d0c26 0xfa46d688ce9537))) (q (q (w 0x9c1848bb30fea 0x5e40c781ed03f2 0x13cc31882d50a9a 0x234c12b8bf10a2e) (w 0x22843e88383070e 0x22dc3208a7b1196 0x398c40b425782de 0x2e0c46d855704ae)) (q (w 0x2a6c5fd819711d6 0xd441c083850692 0x238c41b858f069e 0x237c19686131392) (w 0xeec1f0425791ae 0x232c228809b1537 0xb4c53d868b102e 0x144428b88b70c56)))))) (q (q (q (q (q (w 0xd2451988db0aae 0x15326a5c34f06a2 0x37145898639044a 0x23ac46d88cf0d8e) (w 0xe1c32086430c8a 0x385a112c383070a 0xd246e286590af2 0x117c22b8cda9627)) (q (w 0x1a2c73288cb05ae 0x22dc58988eb0cb6 0x22843e883770aae 0x23aa589cd4b02ce) (w 0x2c4c46d8dc3064e 0x352c0b3816b02e2 0x163c1a78bf91c42 0x235c46f832d0c26))) (q (q (w 0x272441b82571116 0x20dc12b888b1cea 0x37b473488ea84af 0x239c0fb888b032e) (w 0x16fc653851f10aa 0x20dc196861304ae 0x65e46f834f0b1e 0x12645e38d7d098d)) (q (w 0xc9e6f988ce84af 0x65c1c386f10c39 0x37ca196c8df0702 0x324a28fc383070a) (w 0x1b9c35246138136 0xe1c58649c988a2 0x272454b4b13870a 0x232c05a8cb111ce)))) (q (q (q (w 0xd441a488170c26 0x2c4c4758197069e 0x234c28f88cf11be 0x222c54887f5065a) (w 0xcb61198d32816b 0xe1c35386f70c39 0xab40cb88df0702 0x147e25e80b50d02)) (q (w 0x233e1348a531c19 0x272622d82d71615 0x233a589c1bf01e5 0xd441c28349070e) (w 0xc9417748cf869e 0x14861f083dd0a42 0x25a2658c1310e21 0x114440b809b0a42))) (q (q (w 0xd241a288cb0d1e 0x18ec739834f06a2 0x352e04c8a1e99b7 0x9d41a28e6f1196) (w 0x233c7398cdb0d92 0xe1c25e851f11d6 0x187228fc0b5070a 0x237c1c083870db2)) (q (w 0x59c4b448cf832e 0x22dc69288da99b7 0x165446b855d0a9e 0x148245bc56f0ada) (w 0xd2404d89690776 0xd3c1a88349102e 0x1486739868f08a2 0x235e1c18385064d))))) (q (q (q (q (w 0x8cc5a5802f018d 0xfb43fa8143012e 0x15c1c288d7116e 0xd8c45087d106ee) (w 0x1a3c22888cf11d6 0x205c46f88d31ce6 0x1a3c29088cb08ae 0xd3c1a883490d1a)) (q (w 0x1b64475402f9ce6 0x20da02bc641044a 0x237c4698057005e 0x3cc26f80f8805f) (w 0xe041c381bf0c3a 0x20202bc19711be 0x97c31d81438446 0x2aec06e805704ca))) (q (q (w 0x3740a18cd080af 0x24402b821e844b 0x9a442a8e0d102e 0xd441a4802f04da) (w 0x147c46980b5069e 0xcb43fa402f91c6 0xd441a4812f102e 0x12641934057869e)) (q (w 0x1a8c2288057098e 0x65c1c183850ce6 0x2fcc193405791a6 0xe0c1c2805710e2) (w 0x239c73688eb11a6 0x15e01780b511be 0x1a7a05ac47d0d49 0x1b9430e43278ce6)))) (q (q (q (w 0xe040cb838711be 0xbe01788e700ae 0x186a02bc079043d 0x65c46f8381070e) (w 0x23450f402f805e 0xdde119821c832f 0xd2410d8091102d 0xfa21c0c34f06a2)) (q (w 0x13d4600438385ee 0xe0411a802e870b 0xe0609181ea805f 0xf321c3c4f902c9) (w 0x81401743ed88a2 0x98c03c8c92805f 0x222a28fc28b0ce6 0xd2440b802f1912))) (q (q (w 0x1a32017c34f06a2 0x5d40e343498b46 0xd461698516869f 0xb74287452182ce) (w 0x1a2c387862b189e 0x1a4a3e8ccb71cbe 0xbc41b47f58b42 0x143a08172805f)) (q (w 0xc261848532800b 0x194a3a0c70f0efd 0x1b8c34f477f8dc2 0x11b423f8816906f) (w 0x11bc51248558906 0x21c647c88270902 0x222e263835b0991 0x23dc41284831259)))))))) (q (q (q (q (q (q (q (w 0x22de36f88229143 0x2e8c43285bf1251 0xcbe169832e9197 0x3872467c66f1c01) (w 0x114435148d3877a 0x19bc3388e0a91af 0xaf415d822a91b7 0x141433d8e1e91bf)) (q (w 0x11b423f8e0a91c7 0x23ae51583f691cf 0x2d2e23885b91bfd 0x16a49dc02f1275) (w 0xbc147405b805e 0x28660178a18851f 0x272a4f1c02f13c5 0xbc14d49cb805e))) (q (q (w 0x27fe01789fe8537 0x2c52587c02f161d 0xbc5b54b15805e 0x2da60178b6896d7) (w 0x33ca1aac02f06a9 0xbc0544ba3805e 0x29660178a588153 0x28d20a2c02f0289)) (q (w 0xbc6b64a35805e 0xbe0178de8989f 0x33ce26584330951 0x28fc2f782210a95) (w 0x2104325883a8443 0x14942818354947f 0x19d45124d2587ae 0x35f633a83549adb)))) (q (q (q (w 0x244a6d6c07d04c5 0x24c26e1c6cb0daa 0x2fa546cdc3151a 0x16e461f4dc38216) (w 0x11c46624dc588e2 0x20a26f4c6a10b72 0x20626f6c91508fa 0x243270ac8ef08fa)) (q (w 0x264a70fc90b15a2 0x338c0c349939542 0x399618183f49cc7 0x27aa733c5f300b5) (w 0x16cc6604e698d9a 0x19e431f4cc1912e 0x2bb62ab8aec9cd7 0x39b62f785570c2d))) (q (q (w 0x24a2737cb211c15 0x39b2739c6cf0db2 0x11b47054e6d874a 0x290273ac6a11c9a) (w 0x1b6c17f85ef0aae 0x17d62fa89cc9cef 0x39e623f85c713b5 0x273273dc07d01e5)) (q (w 0xd5273ec6db0bde 0xe642624e7f85d6 0x17d633a85f49d03 0x3a0e23f846d1bfd) (w 0x3e408a806b02ad 0x11bc1aa4e8581ea 0x171c1aa4e878902 0xf0c42a88709d13))))) (q (q (q (q (w 0x3a36150822e9d17 0xd521afc35f061d 0x11fc1aa4e8f81c2 0x3a4e36686a09d23) (w 0x3a561ee831907c1 0x248274bc67516c9 0x240274cc9050c96 0x3a6674c86430c8a)) (q (w 0x3a6e23884851c15 0x267a74ec6d11b45 0x2bcc50c4e9f8ad6 0x20a45a5886695e7) (w 0x2d2e3508e4d0d3e 0x24da750c56d04a1 0x2d9473f49378c4e 0x2bce33c8af29d47))) (q (q (w 0xd124b2c14112c9 0x16e41aa4ea58c46 0x20aa754c85b1d4f 0x1b026e2c8091b8a) (w 0x382a755c6770966 0x3ab643185c50b6a 0x3abe4988649120d 0x3ac649586491205)) (q (w 0xc52759c5cb13d9 0x4f402d4eb58712 0x19e4668413d8296 0x3ae62d186929d6f) (w 0x2d32599c6751665 0xbf41884b4d88a2 0x103e20789489d77 0x24ba75ec0dd0101)))) (q (q (q (w 0x15546874c139826 0x20a4324881a9a1f 0x231c32488ba9d7f 0x23ec32488ec9d83) (w 0x27de04d89f69d87 0x202762c66f1a61 0x23ae1df80af11d6 0x2bc0408a2b1be5)) (q (w 0xa741174a2b877e 0x3740794ec7830a 0x2f562a88bd49d93 0x277a765c1770f3d) (w 0x4a42634ecd85da 0xb5c59a8a729d9f 0x1a8c2e186fa9da3 0x3b141aa4ed38d42))) (q (q (w 0xf56236847f07aa 0x1c32766c36b1d99 0xd6465a4ed583e2 0x1314331866505f6) (w 0x12645e38deb1502 0x6458387d4996b 0x37ac4524ed7802a 0xdec5de4ed9859a)) (q (w 0x3b6e24c8d3c977b 0x1d7a76ec27f19d1 0x3b7e263888b08a6 0x28a2770c09d1451) (w 0x77c0c34ee38932 0x3b9e11782611dcb 0x2e9a774c47101e9 0x131c05081310e5a)))))) (q (q (q (q (q (w 0x33b413f84991452 0x374594805a8143 0x13241018bfe9653 0x641f74eeb9116) (w 0xbdc4094eed802a 0x1bea778c8211ddf 0x3bce35186a10b76 0xb3c452849907d1)) (q (w 0xac426342cf859a 0x4d277bcaf51deb 0x3bda77cc2b70406 0xd5277bcb5f08b6) (w 0x243c77dc5b308e2 0x2944d64efd9c9a 0x30da780c2331dff 0x1aa429a4f038cce))) (q (q (w 0x177c5d94f058c56 0x3bda783c6b11bb2 0x36e44f14ef78932 0x3c2624a8cae9b73) (w 0x2062785c3890995 0x1a42644f0d90aa 0x120c5ba86a29e1f 0x32403789ca9e23)) (q (w 0x326055806f8196 0x32e119852d1dfd 0x274a77fc9cf107d 0x42c1f549d385d2) (w 0x3c5656b8a889e27 0x30a278bc3bb1a01 0xc0a78cc5350c56 0xefc75e4f1b8642)))) (q (q (q (w 0x3c7646b84c69d7b 0x374668863b0101 0x754101871c9e3f 0x13dc22c86b10ebe) (w 0xb5c2898ed10c56 0x144a790c49d092a 0x11643af4f2385be 0x198c3328cb50ef2)) (q (w 0x3b6c5e3837b05f6 0x21a65ac3e51db2 0x3b663c2800d0e4e 0x30fa787c0651e1d) (w 0x1a7c2388f258b66 0x3ba2793c6a11c9a 0xd8c28b4ee981c2 0xf32794c2dd1502))) (q (q (w 0x2f2c2628f2b86b2 0x3cb609887111a6a 0x5c43848729010d 0x21e7688a7302d6) (w 0x3cbe32d8cf11abd 0xf823a0c74105f5 0x18ec3388f319cfe 0x3d2799cef316f6)) (q (w 0x4a46584f3581b2 0x154c28089dc9963 0x3bac0948f2c93bb 0x198c33285e30bb2) (w 0x3bae35986b50c5a 0xb74682cd050b5d 0x3c8a796ca33139e 0x32c42634f2382e2))))) (q (q (q (q (w 0x16a4351878b08a2 0x17645198f2d0b1e 0x1aa47204cb18d02 0x7f479646a98cc6) (w 0x1ac45e08f070bbe 0x273c16b82dd0d52 0x832354c4f5092a 0x1a40288d430eaa)) (q (w 0x39065c985129a87 0x380c1aa4f2d8796 0x9043294f3781ba 0x3cee36f89969e73) (w 0x3cf66af8d350d61 0x144a78cc5d91e31 0xd746824f3f8c56 0x2194134884a9a0b))) (q (q (w 0x1ee41c787109e83 0xe3e5c885e50f06 0xd525c8c9cf1129 0x2dd47694f438b66) (w 0xdfc1be86b49e8b 0x323e0988c8e9e8f 0x350e26581d51a85 0x2d7a767c49d1d9d)) (q (w 0xbbc69c4f4984da 0x34be1dc8d2e9e97 0x35127a6c5c11e85 0x1a1431b4d458bb2) (w 0x34327a7ccb709f2 0x19ec7984d0d83e2 0x3432798c63b0cfa 0x3bd43594d0d8406)))) (q (q (q (w 0x1aca77ac665092a 0x1ac27a8c665092a 0x1c540144f539a86 0x3d5e2e586a29eab) (w 0x3bec34f4f59890a 0x3bee36f8da50d42 0x7d479e849d184d 0x11641c684ca984f)) (q (w 0x3d6e16e83d29e7b 0x28a4a0c9410419 0x1a827aec2cd1db6 0x277a45bc451116e) (w 0x2862766c9eb1d9a 0xa1a50cc63912ce 0xd8c2b6828788ae 0x39c66cc8e709ebf))) (q (q (w 0x2e7a7b0c6730d41 0x1a8a7b1c48508e2 0x76429a4f658b8e 0x357e2d08d5e9ecf) (w 0x1c445d987971d01 0x3da610287e69d03 0x39342218b4f06a9 0x19cc6e7869f0d42)) (q (w 0x110e13a827b0fd6 0xd525a7c1971ed1 0x39340e085b90f32 0x2efa7b5c6730d3e) (w 0x8d45494f6d832e 0x1fa27b7c2751527 0x65c10f817503ee 0x3bae3548eea9ee3))))))) (q (q (q (q (q (q (w 0x1fe47b9c2ff1455 0x1fc477587ff196a 0x144c31586b2996b 0x1ff465a82d71e42) (w 0x1fbc3f986811ee2 0x32d60cb87fb0f82 0x10bc05088eb0ff1 0x3bae40187fb0f82)) (q (w 0x3dcc33980af1dcd 0x1f0477580a10ff2 0x1fec13a827b0fd6 0x170474740a19006) (w 0x114435187e50b66 0x1fac3398dcf0142 0x200465a827504f6 0x1e0a050c197169e))) (q (q (w 0x3db40504cb58ada 0x1a92050c1970fce 0x27b42428eeb8b82 0x2843f286df1df6) (w 0x2860cb8b4f1002 0x234a34bc6970305 0x82461348d388e2 0x2ec004896a984f)) (q (w 0x2e9c39680a3017e 0x132c5428499072a 0x9fc09781f5098e 0x1cb424c8cac9df7) (w 0x327c10181f10e1a 0x28ca790c027025e 0xd0c45485e50b5e 0x361c3188aca8687)))) (q (q (q (w 0x1ac2565c3d3079a 0xcec1ac8acb071e 0x3c841cc82f9066e 0x1d8c3c682710cce) (w 0x1c6c38e84990ee6 0x131c265870d0e42 0x327c30086811d9e 0x7dc4ae8f0918ea)) (q (w 0x3c86097820303e2 0x198c769884f1795 0x1acc7b6c4510cb2 0x199c1384f718ece) (w 0x3dc63408f710d66 0x9c61983cb0629 0x31d47b884bf1867 0x3c8409781f712ba))) (q (q (w 0x31441384f718142 0x1e3c3c687230e36 0x180434084c90732 0x58c7324f7398ea) (w 0x399621788511176 0x157424789631c1d 0x18e431d86711cca 0x2ea732cef316f6)) (q (w 0x2e5410880a31b0e 0x12647848f0701aa 0x1cd4386872d0e3a 0x4bc63a849d0e42) (w 0x1c6c3d48343172b 0x31d424e80510f6e 0x180434086b1025e 0x9c4732812f193e))))) (q (q (q (q (w 0x1c8438887631eda 0x3dcc248849d0932 0x3c8422884591ee2 0x25740fb81f10406) (w 0x31d464f8681032e 0x2ff21a1c0a1025e 0x1e343af871b0cc6 0x1e2a5fec3990f1e)) (q (w 0x198c33282710ece 0x11c479b4f078cce 0x350c78386b09e43 0x369461f4f719d9e) (w 0x3dce33988d30ad6 0x99c0f7882d17b2 0x12641c5883b1ee2 0x1a0426384cb0922))) (q (q (w 0x3dc641887c5106a 0x1e0c7798cb1107d 0x1acc0ea86590cc6 0x20c43e288350d6a) (w 0x2fa658c45908a2 0xfdc4a0809d00c2 0x3b4c358863b03aa 0x20d4340882b1e0e)) (q (w 0x267a779c8310f8a 0x99c0f7882d1ee6 0x20ec77981fd1ee7 0x32c4248849d0932) (w 0x10bc7b8845108b2 0x20d43008197060e 0x3c2415b88310f8a 0x3bce050812f0686)))) (q (q (q (w 0x20fc2dd855d0c35 0x18c435885150ba2 0xd641ae83cd0c5a 0x132c647838917fa) (w 0x1f1441a86011d9e 0x3dc64198f091062 0x2fd67838bf51281 0x20d430086811ee6)) (q (w 0x21027b9c8310f8a 0x27431d86a9141e 0x399405f8ed3107e 0x3dcc0fe80611056) (w 0x124424e84991076 0x3dc422884591962 0xadc7848ef31066 0xd0c41a87c51062))) (q (q (w 0x2840978681032e 0x1cb465643438c02 0x754386896b0d53 0xf34042862d0d62) (w 0x33ac5fe835905b2 0x132c7678f091e8e 0x323c09784c70932 0x163c5c98514941f)) (q (w 0x32c676986a310ba 0x33ac3168f2b1e0d 0xe3c17c8aca9de7 0x33ac5fe833b06b2) (w 0x32b2565cf470e3a 0x1dcc3968acb004e 0x181c6a181d51daa 0x3d1c15b8ef30d62)))))) (q (q (q (q (q (w 0x3b3c6758c8f1e12 0x4bc26384990996 0x15ac3c0869e8c0f 0x2f64768867311a6) (w 0x7bc4818a0f10fa 0x181c0fb81ff04ce 0x131c26584910932 0x4bc15b868119d6)) (q (w 0x8144188c2691a7 0x21f2507cf4717f6 0x19bc50781ff04ce 0x1a847b086a50ce2) (w 0x3c24469845108b2 0x1bec09782b7193e 0x2ed44678e9a91a7 0x2841a188d2919f))) (q (q (w 0x3b4c33981ea8687 0x1a0430384511016 0x327c0cb834302aa 0x2022469c0a1025e) (w 0xd0c4698a0f83ee 0x234e10288448687 0x1e5c4a080270731 0x81477d4acb8e22)) (q (w 0x18d4318816497fb 0xcec1ac81a1079a 0x2ff44a08acb0316 0x28c53c80bf1b0e) (w 0x14438e872d0e9a 0x9f413f827b174e 0x12642658c7519d6 0x132c034812f098e)))) (q (q (q (w 0x327c1a181a1825e 0x18da19dc0a1025e 0x267c6c3857302be 0x1abc05f818f1eba) (w 0x114c22c84bf1596 0x12fe1e38c750e3a 0x2ff64278e4110b9 0x19cc43c886b1c81)) (q (w 0x21825fecbfd1da6 0x12645fe81751cca 0x12fc2648c330922 0x20c04283cb043e) (w 0x114c22c8451032e 0x1c447b68ba70e5a 0x9fc13e8c75040a 0xcec1a1827b193e))) (q (q (w 0x28a5fec0a1025e 0x30456584c90932 0x11641028bfd0176 0x9f463a8ba70e5a) (w 0xcec1a18c9f04fe 0x2e6a565c0a1025e 0x2b2a5cdc6a10ce6 0x19cc6584acb8406)) (q (w 0x20b25fec84f1096 0x39945fe8ed30ce6 0x30404283cb062a 0x3c3c03084910932) (w 0x31d4565894100d2 0x327c13e827f032e 0x114c22c80a1025e 0x11445cd86fb0c02))))) (q (q (q (q (w 0xcee1a1827b0676 0x14cc31a818102c9 0xc2c1e6819509fe 0x7dc4b5830d17b2) (w 0x29e405f80851b0e 0x1c7439687430146 0x33ac13e827f174e 0x1ab424c84cb18ea)) (q (w 0x327c0fe812f098e 0xcec0508343025e 0x1e0038d3e832b 0x1a8c0c8858f0379) (w 0x6f6416867304c2 0x9ec13a80850062 0x30400381bc8063 0x7dc38d87190062))) (q (q (w 0x4bc63a82af03fa 0x9f413f827b04ea 0xcec0ca845908a2 0xd0c050812f193e) (w 0x150c6f98902800f 0x8b44d6897f171e 0x8d4102807700f6 0x210c79e8c268063)) (q (w 0xc441588311c0a 0x3c2426384910932 0x268c339812f18ea 0x1f1410287dc8063) (w 0xc433987c71c0a 0x6560518a788063 0x12741be8c691871 0x312433386b30932)))) (q (q (q (w 0x1f0a018c0311516 0xc6647803117ba 0x21840e0894317f1 0x30ea0dec673116e) (w 0x1d1a185c9a3040a 0x1a8c18588b7037a 0x31245cd86730dbe 0x24440841bd88a2)) (q (w 0xcee4d18006861b 0x65c0f5809102a9 0x2fd21a1c2450d02 0xd0c19d44ff9e8e) (w 0x1c0188451037a 0x1e44d140318142 0x9d413d8c491b9e 0xc60038031037b))) (q (q (w 0x210c40486df1e4d 0xd0e6fc83548677 0x7fc33981f70675 0x312413382b68677) (w 0xc40de812f0676 0x3c82003c0070142 0x20743398ed31eb2 0xc7c18e861a8063)) (q (w 0x6f651588eb085e 0xebc25287ab16e5 0x329472481bd11fa 0x170c333883d043e) (w 0x31c4632433b90b6 0x80c0f8833b0106 0x20f43eb86811cae 0x199c35885d10d66))))))))) (q (q (q (q (q (q (q (q (w 0xc443b80a1032e 0x21dc13d800710b6 0xc6003885b0062 0x20f2050c46315a9) (w 0x1c018833b83ee 0x118e2428f648063 0x1e0038be30061 0xd9c2a1c1e312bd)) (q (w 0x3d4a38ccb4706e6 0x75474047439d9e 0x2a3c3fe8ed10b4a 0x3b3c6af856d0122) (w 0x1fa477a86b1191e 0x2d7c5aa87e504da 0x1f04402865b08b6 0x309a45bc7f30fde))) (q (q (w 0x2d5435985a1092a 0x211c41888350cb6 0x250e0978c9f040a 0x22c430384591e0d) (w 0x3c2c30e4acb8cb6 0x2d1e22d8b550b1e 0x15b45d9835d0995 0x80c0978c9f16aa)) (q (w 0x116c35986b103e2 0x2dcc5a388ac96e7 0x1274390876304e2 0x2b2c35886b30ba2) (w 0x25740978c9f1e8e 0x2dce12281f10406 0x181c13884591729 0x127439087631162)))) (q (q (q (w 0x327c7a38acb0d66 0x2d1c43e4271825e 0x1ac42e8827104d2 0x4bc64f8f471596) (w 0x257410181f116e6 0x12543a142719286 0x20d432d845b0d66 0x9c4303c8471062)) (q (w 0x2572138c12f193e 0x7dc423494384da 0x22dc13889431597 0x9c60cb80070dee) (w 0x201445bc2af16bd 0x2dce1018d34968f 0x116425f8a710731 0x157450c8962897f))) (q (q (w 0x219448e88cb02ea 0xf2c0ca48cb9252 0x126446584f70a26 0x12fc61984c9118a) (w 0x267c388872d0f2e 0x2dcc1018205174e 0x684440845908a6 0x9ec45888e5104e)) (q (w 0x4bc64f827d04fe 0x68622d8dc6832b 0x1a2a25fc5a50d15 0x12fc4cf872d8b2a) (w 0x232e22d865b1e12 0x1e120cac8b70329 0x16942ca80630d52 0x3bdc78484cb1196))))) (q (q (q (q (w 0x2d5461d8a8f107e 0x20c441a865b08b6 0x9fc0ca88471056 0x6560978c9f04fa) (w 0x6540fb8f49108d 0x65c0038271168e 0xdf46758742832b 0x2012138c6b3092a)) (q (w 0x2bc1fb46a99e92 0x2f743f24743877e 0x28660cb8195116f 0x32a25a3cabb0fc9) (w 0x68c2ff4b73810a 0x16fc4b1861b038e 0x2e5607881ca8bff 0x6522ffc1750bfd))) (q (q (w 0x1a9c15683c3046a 0x232c55d87c29737 0x12741be8bb103e2 0x86c18680830d66) (w 0x374461d812f0cb6 0x2e6c10d821915ae 0xab41e18a191286 0xf0c0ca8f6f0d4e)) (q (w 0x314a186c6a7055a 0x8446df48cb802a 0x30aa50cc7c516ee 0xab41e18007061a) (w 0xf0c0ca82350d4e 0x20920cac6a7055a 0x3b641e9430d8122 0x1ff428685950b4a)))) (q (q (q (w 0x1f9477a8091151e 0x1aa43f48b011672 0x6540cb87ef0fe6 0x232a1e9c45b0d02) (w 0x3bdc5d88a7918b2 0x20c13f827d0cb6 0x30ec10f46a9843e 0x6540b386a91737)) (q (w 0x20c69346a987a6 0x4bc5fac167043e 0x1aa44a1860717fb 0x6541e9812f193e) (w 0x15c6e743d38d02 0x59c0cb880500af 0x252c0978d268c0f 0x9d45fe86068d53))) (q (q (w 0x211a303c19507a6 0x9d40b3860700ae 0x20b202bc19507a6 0x9ec02b87eb0d52) (w 0x15e0ca8167032e 0x6540b38bbf043d 0x6545fe8607832e 0x9c656a82708d53)) (q (w 0x309c359849d09fd 0x18413884591e0e 0x9c60978f090182 0x9c227fc1b712b9) (w 0xadc7a384ff18aa 0x4bc64f8083025e 0xf4c02b86070d52 0x26cc0ca4057832a)))))) (q (q (q (q (q (w 0x1dc4d1405780ae 0x196c157868e832b 0x15c1e180071226 0x3cb2138c2ad0d4e) (w 0x2344138845f08ae 0x242c72488a70fae 0xf0c00389130ff6 0xab4353819700ae)) (q (w 0x232c15880ba84e3 0x14421e9ca970d1e 0x115c4cf84f70b2a 0x1cac53b82dd07a6) (w 0x1f5c468890b04e2 0x196c13f827d114e 0xf0c00389130ff6 0xab4353819700ae))) (q (q (w 0x366422f828684e3 0x280c42d8b010406 0xa1e489827f04fa 0xa1c1e9ccf9151d) (w 0xab41e1800704e2 0x33fa003c0570d4e 0x15c003827182ce 0x18ec1e08f36800f)) (q (w 0x3a146f880810072 0x15c5f1428781ba 0x6f459b88fc89ff 0x15b448781d50406) (w 0x1a9c2c785a50b36 0x242c2e888a70fae 0xab414341bd951e 0x11440de8b388c0f)))) (q (q (q (w 0x1a320deccf90c0e 0x32140f882031ebe 0x6f443b82691602 0x196c40e8af50d62) (w 0x13fc3fd80070786 0xc2003c19700ae 0x216c003891304e2 0x1a9c02b84ff0786)) (q (w 0x1c72003c1f7055a 0x1c41e40318256 0x2b243fe400780ae 0x2b344c787f10ff2) (w 0x2f0440086eb0cae 0x2c1a02bc65b02f2 0x2b343f887f905ee 0x253a0dec6eb0cae))) (q (q (w 0x3512138c6eb0aaa 0x1dfc20f87f105ee 0x1c3708acd0ff2 0x20044d581bc89ff) (w 0x13fe003852d09fe 0x181e4bf807b0435 0xaac08b83ed03d5 0x14f430381951586)) (q (w 0x253c35383c3030a 0xebc4c687fd05ae 0x1fc43708acd0ff2 0x45e402877f083e) (w 0x376a0cac3af0705 0x2b4c5dd438384da 0x382c51b8d2087db 0x195e0ac847908d2))))) (q (q (q (q (w 0x2b605680d70101 0x268a354cdd11345 0xe1448c48fd92aa 0x252e12489a29287) (w 0x7c415b81051df1 0x3cdc33d83549357 0x280e235847b1367 0xcc4f1867d1365)) (q (w 0x37c407a8ad38072 0x9245ddc0dd1406 0x840138ab08493 0x2ff60488bba9563) (w 0x8d45ee89bb0fc9 0x30ae196881e984f 0x30ce06e8a0301e9 0x143a629cabb1025))) (q (q (w 0x2eea634c2cb05a2 0x2eee40f885d1ba2 0x145c27c82df16ed 0x2e125bbc1670a22) (w 0x40409a4c8f8616 0x326e0928c9a8203 0x2b0c3ff809d0379 0x1c3758a6f046a)) (q (w 0x32a6003827104ea 0x6f404e80570459 0x1bac53782350ffe 0x4d202bcca9000e) (w 0x15c6474135820a 0x15e647800704e2 0x6f600386eb129d 0x2aec40d4ca98ab6)))) (q (q (q (w 0x2d6a658c235195b 0x204c40f8ef1004e 0x2b346588bdd19ff 0x1c64786eb046a) (w 0x92442f4cb180ae 0xe44d942499042 0x350e5018d3f9be2 0x32a66478ca91961)) (q (w 0x32a420f8cbb16b9 0x15c0598007191e 0x6f62aa81bc80af 0x1c7c0ae815f031d) (w 0x57610181f10e3a 0x15e64781bd00ad 0x20244158c3b1a85 0x11ac1e08e1c837b))) (q (q (w 0x30e238fc809037a 0x268a02bcc2d00ae 0x13fc3ff811712a6 0xab45378443046a) (w 0x1c02b86e10d02 0x110e23e8f60822f 0x16dc27fc469102d 0x16de34f86a11c9a)) (q (w 0x27b2537c5b909fd 0x28743528b5d88f2 0x11a41aa4c398b86 0x1a7c3508e4d0b66) (w 0x59c5dc4c3b8ce6 0x8d44d18a8912a6 0x172c3524bb9804e 0x19c440b4ca988f2))))))) (q (q (q (q (q (q (w 0x29bc34f4cb18cde 0x2dfc6548cb10d42 0x2ee65dc811694df 0x86c303853d12a5) (w 0x350e10288c09977 0xd526a2cea710a1 0x2ee46a14d5f8ce2 0x8d468788fc9773)) (q (w 0x350e2e0835491fb 0x2ee602b88fd1771 0x16da6dfc2051045 0x3a222dbc6730886) (w 0x35845bd86a50ce2 0x371e3708dbf08fa 0x371c6edc6e11a31 0x144c2b88cce9b8f))) (q (q (w 0x99403c8c14999f 0x1dfa720c5cd0b06 0x1c5dc841f046a 0x11a461f4bb980ae) (w 0xc9c65485b90d42 0x39347204e658ce6 0x39063398e650d3e 0x11f4732ca4703d5)) (q (w 0x2cc34083c31012 0x1b847208c4904f6 0xe0623e83809d0b 0x15c5dc8e85022d) (w 0x37f43354117800e 0x20ac23e8d611952 0x312408b82671012 0x1c02b86e11c82)))) (q (q (q (w 0x2a646b041179772 0x45c40486e108fa 0x45e5dc800700ae 0x15c08b8ddb191d) (w 0x13e40024057800e 0x29ec18a850f003e 0x494018400585ae 0x143c0428b92803f)) (q (w 0xfb2018c2d71b62 0x185a08bc2f715e2 0xebc08b43ed8b1e 0x19ae2bf8506822f) (w 0x208a54cc5c3064d 0x1ff2578c801065a 0x166c6154bb994a2 0x196c5788bb90d1a))) (q (q (w 0x26ee4dd8b469773 0x26ea5a3c2af1781 0x196c5a34bc18466 0x2ee65dc8af1168f) (w 0x2ee4139c273108d 0x3564102883e9773 0x115c5c34b47968e 0x2c041018db30b4a)) (q (w 0x3b9a5c3c65b0d1a 0x117c25f4c2b9b5a 0x323e5fe887c897f 0x208c6ec8b8704d2) (w 0x22b448c894310c2 0x2d1c42187dd11ba 0x2ee413980070cb6 0x2d1e11989869287))))) (q (q (q (q (w 0x2e1e431830d151d 0x2ee61018d851601 0x20ac5cdc1751735 0x32726b0c2050706) (w 0x1a34580836308ae 0x323c4304c9d8cb6 0x21f2647c26d04d2 0x1ac46c2cbfd04f6)) (q (w 0x32742cc856d10c2 0x22b44118c8f0d1a 0x196c6b0884311ba 0x250c1398509000e) (w 0x261611989849287 0x9b45c34c9d84ea 0x926124887a9ac3 0x36b63f3832d1011))) (q (q (w 0x218a6edc0391be1 0x303405f4dfd998e 0x390671681bc981b 0x2fa742c80904ea) (w 0x4340428e9b8052 0x7c104871118e2 0x17743c5875f0e2e 0x3a1435886b30baa)) (q (w 0x9a422b882d0062 0x20fc3d28a511672 0x20d441887c5000e 0x2e6c32d8cf10706) (w 0x2d3c10283831056 0x26ae4d586b28063 0x349a742cc8f1045 0x13dc10985110796)))) (q (q (q (w 0x12fc345845704a2 0x3a9e5fe88609a4f 0x9ec6b4887d0b32 0x3b5645688dd0fba) (w 0x115c76a8cb50d61 0x2c040f88a2f08be 0x22b44118c8f0406 0x1c32d80311086)) (q (w 0x282018c2731286 0x177463240a18c5a 0x2824a1c6b10d66 0x2ca2050c6630cca) (w 0x31b456f4b299e6a 0x1944a04c6d98e2 0xadc25281d51ce2 0x117c32d8af50d62))) (q (q (w 0x2dba647cb0108ae 0x1c25e8c8f03aa 0x18da5b7c65b0d62 0x31c44a1416182c2) (w 0x65c40149438d66 0x2c6058805a991f 0xbba65ac2050f89 0x16ec39c4ed586de)) (q (w 0x38862e18e208e73 0x392a41bc673106d 0x1b647364e4b88e2 0x3a4e3368e929cdb) (w 0x2ef2564c64b1591 0x192c0ca4bbd8032 0x3b6636d82c8832b 0x3b6a6e2c3711b89)))))) (q (q (q (q (q (w 0x188c7824edb8c92 0x195e37286569de3 0x3c625c9c2d11725 0xde46824ef38c8e) (w 0x30e63728c389a0b 0x320261dc6e51875 0x27c6ca4c818032 0x3bd632d8f069b2b)) (q (w 0x3b7a558c0131561 0xdfc1c74edf98ea 0x28632d80a0871f 0x300a738c26d1ce1) (w 0x33b47404c038c4e 0x28664188a189d03 0x368a52cc6e714b1 0xde45584da38472))) (q (q (w 0x7be0f78e709563 0x2862601c3af1805 0x19409a4a19906a 0xec421d4135856e) (w 0x1dfe204877e8877 0x3af245bc8b71005 0x3af61868e71815e 0x3bde41286a71826)) (q (w 0x190477cc30b11a5 0x1d0a77dc6010062 0x845de4f0589b2 0x3c1e58380bf004e) (w 0x3c2e41280911455 0x6f2283c58b0a0d 0x9d44048e2d03fe 0x3be43208007040a)))) (q (q (q (w 0x1a0405089429e33 0x3d1c00384bd1df6 0x250e5a786410412 0x1c7c0de84d51dd1) (w 0x20c0ff88090886 0x8143e288311286 0x190478c8efb000e 0x31544a141bd9df2)) (q (w 0x32324a1cb4f1812 0x2ddc58e82dd0946 0x5d441f851714f6 0x7fc30281671056) (w 0x20c04285d5043e 0x8244a186b10d66 0x20b413d8667189a 0x2d3c10288350f8a))) (q (q (w 0x6f60de8ef90c82 0x143a4a1c1071195 0x309c6474b4f8b4a 0x6400b8536984f) (w 0x204459b881a8033 0x9b454787e89dd3 0x120423789b29df3 0xd5278cc2871df7)) (q (w 0x2d2790cb3b1c5a 0x19cc35140b58b86 0x3b0c0de8eb09e4f 0x2f7440c4eb18d4e) (w 0x275613689d49d87 0xf42795c0571d85 0x314c16b86271516 0x3cac76186a9046a))))) (q (q (q (q (w 0xe842e28a689517 0x10cc1d983e894d3 0x314e11a8abc8767 0x3642795c0171591) (w 0x35a45e34d918136 0x13241c5839315ee 0x196c17b8dbb0bbe 0x2bde24c812f0c92)) (q (w 0x2bda545cd751515 0x120461f4af79e56 0x1bae3758d189b77 0x303c68cc1bd1709) (w 0x1bae3758d191072 0x2a2a68ccc0f1071 0x8d478a46eb8dd6 0x2f8c4ae826d1e2b))) (q (q (w 0x1bac5458c271ede 0x2a2e33e8e7e8dd7 0x1baa795c67d0c7d 0x16f429246eb9aea) (w 0x1bae3758c2c9e5b 0x376a0aec15d0c6d 0x38b47058c2d88f6 0xa7449d8c329bb7)) (q (w 0x1c6c3c6839a9e6b 0x20941868c328737 0xf8279bc8630246 0xb541884f499daa) (w 0xc3459d8dda9ea7 0x9b46edc863104a 0x9d40fb8dda9ebb 0x3cd61868f349ebf)))) (q (q (q (w 0xadc4318f5d104a 0x24b47af81f71e6e 0x3cde37588450dd6 0x37c275ecebd1049) (w 0x38b47054f5d8126 0x7c15b4f5f9676 0x37642d285950ebe 0x3d96709865b0d1a)) (q (w 0x3db6134827b056d 0x3db40918eb509d1 0x2bd4580849108a2 0x2cc3538c130856) (w 0xb5c1e1802704f6 0x1bac461892d04d2 0x9a415b4eb5984e 0x17847a9870a9ee3))) (q (q (w 0x1e8c3b9872105fa 0x2bd435884a70f42 0x20c1e845e18cb6 0x2c04067845101ea) (w 0x1784314862704a6 0x3dc409181250256 0x384c7b28eb507ca 0x1f7c45782d7104a)) (q (w 0x9a425e865b11c2 0x24b461388c3004e 0x3cdc43f827b1236 0xeec7a445e18dd6) (w 0x209423b809b01f6 0x178447b82b70246 0x21fc13d892d04d2 0x1bac42286eb1e6e)))))))) (q (q (q (q (q (q (q (w 0x120401c8f5c8bc3 0x11bc25d8e1c8c4f 0x3d7c705829f0772 0x23dc49388e30c4e) (w 0x1c1028921104a 0x1a9c4828c1315ee 0x218c46188e1115e 0x1784488865b13aa)) (q (w 0x1bac613892d1236 0x18a637588451d7a 0x24b43148f6d10fd 0x309c2f08911025e) (w 0x189c7af45e18dd6 0x17840fb8b868c4f 0x2a3a2f0c6eb108a 0x19ec5b24629812a))) (q (q (w 0x27561118a0c8dd7 0x2112506c95d1221 0xd8c3c34af783ee 0x2e1e5178b011b32) (w 0x2c041b184331d41 0x1b842134ea1945e 0x5dc65d8f6b12ea 0x2a244d18077135a)) (q (w 0x1b866ba80b3046a 0x25d624c812f1a8d 0x23f475880571a31 0x3ac402b88f491fb) (w 0x3b0402b88b8935b 0x25d44774cbb8d4e 0x3ac44d6805711da 0x26b668b88fc92eb)))) (q (q (q (w 0x345e47e8c531b7d 0x3ac641d8bf31079 0x268a68bc9ad1a2e 0x8d43298bb707b2) (w 0x314c0fb880b0dbe 0x23f44d68d171d62 0x178461386e110fe 0x371c6ba89748dc3)) (q (w 0x35d465d49759a36 0x35d441c497592ea 0x25d441d864900ae 0x1b862f08c270dc2) (w 0x25d645c81bd1181 0x17843bfc2350efd 0x8145e249ad8dc2 0x254680497592ea))) (q (q (w 0x25d45e2c403076e 0x26b661386e1135a 0x15c3238d0f1295 0x331424288189297) (w 0x3814629c4410cde 0x252c0fb8857176e 0x252e4d685e10dbe 0x252c65dc2351341)) (q (w 0x17844d686df0dc2 0x191c68788409297 0x26b60de80571086 0x1b844d68bc51071) (w 0x25d24a5c94b0bc2 0x309c2f086e10efe 0x1dfe4a585e11a36 0x8d46a98d7b0605))))) (q (q (q (q (w 0x252c3bf89758806 0x25d441c477f8dc2 0x252c2f0877f135a 0x160c13246e18dc2) (w 0x86c1ec86a08b07 0x1dfe32b892687b3 0x178447b81bd000e 0x1efc177494b8dc2)) (q (w 0x249a4d6c3e112eb 0x1b844228bc5840a 0x343e2f086e10cae 0x2284431809b1e89) (w 0x1a0415681f7104a 0x304c4a583c3108a 0x2cc21685e10d4e 0x252e61386e11a1e))) (q (q (w 0x2094450809b1e65 0x29c404188ea9a2f 0x10bc4228911025e 0x230c61380b30d4e) (w 0x346e3708d0f1296 0x1e447183031455 0x69c19382650df6 0x19cc76988e70b72)) (q (w 0x2b454f81569aa7 0x19bc34a8ed501f6 0x26c4678ed315d6 0x218c6a988251142) (w 0x2cc35382ad03ee 0x211468785e10d02 0xedc1e186e1184e 0x345a467c94b1a36)))) (q (q (q (w 0x346c46783c30d02 0x343c2f086a7055a 0x304428945e18dc2 0x23e475780568dc3) (w 0x7fc42148cf8d4e 0x254c0f28d709297 0x19246564a9f846a 0x1dc602405780ae)) (q (w 0x2f0c02b88ed13e6 0x268c4a98a9f030e 0x233c32d85e1046a 0x254c54f818680af) (w 0x8d44d18bc3030f 0x233e31e8ac48c93 0x1be2324c6490bc1 0x1064324c649046a))) (q (q (w 0x178435382ad00ae 0x1a9c156864880af 0x15e2f08057081a 0xf6c324c2e506a9) (w 0x15e47e80568df3 0x178402b8235156d 0x106411a8aaa80af 0x376a02bc5e100ae)) (q (w 0x23f641288631e6a 0x115c22f8db30f15 0x7c464287110d1e 0x23843ef88af0406) (w 0x9a402b8c270cb6 0x15c0fb88fd10fe 0x15c4968057108a 0x23f602b88f71236)))))) (q (q (q (q (q (w 0x3a924f9c0571ded 0x1c4f9887f04d2 0x23dc49688fd1222 0x15c57b48fd80ae) (w 0x23f402b88251bfa 0x15c6e6892c91fb 0x104c6c8882493e7 0x2a7e02b88fd0bc2)) (q (w 0x2092555c09513a5 0x9d413d887f0c4e 0x15c4f9886311fa 0x2a7c4888c2712ba) (w 0xc344ea4ab780ae 0x21fc41286271312 0x27cc4318ab704d2 0x246c47e8057125a))) (q (q (w 0x2da41f0462780ae 0x21fc412809b0776 0xba402b827504f6 0x257447e85e10c4e) (w 0x35846138a9f1222 0x189e3138057125a 0x3c2a47ec09507bd 0x10a4323892105fe)) (q (w 0x2cc3538657000e 0x249c31385e1184e 0x195e02b88f7037a 0x191c60989491241) (w 0x6f43bf49d58d4e 0x1dfe02b862711ee 0x17843bf89d5000d 0x195e32b805711ee)))) (q (q (q (w 0x11d431d8a3b11b5 0x233c4bd477f8826 0x195c3bf841308ea 0x1dfe2f080570c4e) (w 0x236e264888b0731 0x34bc70e84010975 0x3c9c37d8a370772 0x26c3398e59142e)) (q (w 0x241420089f68977 0xab425d887f17e6 0xf0c45085e10d4e 0x244431386810cae) (w 0x12ee02b88250efe 0x20122f0c9850fed 0x2446f8465793ae 0x1fa43f28f210072))) (q (q (w 0x1fac13a86570eff 0x9b43bf465784f6 0x9d43f588050cae 0x1ff232bcc9d04f6) (w 0x1fda32bc6571782 0x12ec3208197000e 0x11ec79087e88eff 0x114458087e504da)) (q (w 0x9d413d87eb100a 0x195e64e877f0cae 0x1dfc3f58c3b1001 0x26140de865704f6) (w 0x178613a85e104ea 0x12ec32089ab0fcd 0x201432d87f30f82 0x2446168f208caf))))) (q (q (q (q (w 0x27563f287e91143 0x11440798b2f1279 0x24ec02d8b290066 0x2444ea829d053e) (w 0x12f432b826d0fd2 0x201432d85e10efe 0x26ac5b7429f8fca 0x196c25d8641037a)) (q (w 0xa7c3f582690caf 0x1f042f0877f097a 0x2f0440287f30fde 0x17860fb87e6853f) (w 0x275661c89ab8fd2 0xa7c3bf81bd1002 0x16cc27f429f832e 0x275e34f8e4d0d42))) (q (q (w 0x20223b6c4570ed9 0x210c372882b016a 0x27ce0cb87f6816b 0x22844d5429f853e) (w 0x1dfc13a827b0fd6 0xb9c1aa48a18fca 0x20144508656942f 0x1fbc3e0877f097a)) (q (w 0x20043bf89d50fe6 0x2efc77c4657837a 0x2d7434f48a1900a 0x22842dd86e50d4a) (w 0xa7c3bf88010cae 0x1f343af4657837a 0x1f360cb86568eff 0x29ba4eaca8f1055)))) (q (q (q (w 0x1b942db86a508fa 0x372471645b78b76 0x3c9c65380e11477 0x340a54fc67317fa) (w 0x2dec54f887d04ce 0x16dc0de882308fa 0x16de25d8641000e 0x248c6388dd918c9)) (q (w 0x9ec33382690d66 0x19046048007097a 0x2444064a9f8976 0x20c3958a9f156f) (w 0xc40b18175043e 0x2a7e25d86410b6e 0x3d04502c26d1409 0x2a7e2db8a9f15ef))) (q (q (w 0x331c40982b514e1 0x17fa594ca8f0106 0x1a9c59483a50aba 0x19042db8031000e) (w 0x202a2ffca9f0976 0x582594c5ff0e8e 0x21641d78c9702be 0xad47388b73017e)) (q (w 0x8540c781d50406 0x1ac4594816715ae 0x213c4058a9f0c82 0x16dc432865b10a6) (w 0x58601384bb0bfe 0x383c070867d1475 0x58251dc5bd0b62 0x5862ff8851055e))))))) (q (q (q (q (q (w 0x196c35885d10c35 0x1c1d285ff10ca 0x16dc01881610aba 0x383a56bc4bb0c82) (w 0x334431c867b091e 0x2a7c56b82751c5a 0xc40b085ff1016 0x28ec25d86410b6e)) (q (w 0x19042db80311016 0x7dc2ff8a9f0976 0x2e6c136882a82c3 0x9a455b45ff908e) (w 0x28ee57b8a8f185e 0x5862db81610bfd 0x1e8c22f8a97190d 0x1cac638872118da))) (q (q (w 0x196c62c8007097a 0x37642ef84bb0c82 0x190432d86b115ea 0x1b945db45b78976) (w 0x2e4c37087848bff 0x87a370c76d145a 0x24478f4a9f837e 0x325c3448cb6956f)) (q (w 0x36e256bcc55152e 0x3e407a80390066 0x2b4c6194b2981ba 0x190400380911be2) (w 0x2c4a569c0dd0976 0x97c0d1821f1276 0x1c5018ad29627 0x380a501c4bb0c82)))) (q (q (q (w 0x80c6404ad38cf6 0x1c143c1817d0a6e 0x1a2c2ca878503aa 0x1b845b382d708a2) (w 0x1ac424883c11726 0x19f4131827515ea 0x20540de88170862 0x196c25f87c31022)) (q (w 0x19040b0881f1c92 0x97a597cad30976 0x50c10d4a9f953e 0x87c0df82650c76) (w 0x2b5c4654143953e 0x9fc13e82b10176 0x186a54fc72b1c92 0x208416b88130aae))) (q (q (w 0x1ac42db85d10dc2 0x12fc0a18083153e 0x1c1d08e490cb6 0x1f0c59784bb0c82) (w 0x20540b0881f1022 0x144c6c5850e8287 0x3ba22dbc76d1726 0x754101861d1e0a)) (q (w 0x2bd435884910ba2 0x11443458595055e 0x50c2db82d306ea 0x20540038b2f0742) (w 0x196c25f87c31022 0x19040b0881f1c92 0x101c27441438976 0x2bd46ec84911dd2))))) (q (q (q (q (w 0x15ac47182751042 0x12345b5805d00d6 0x12ec320803b102e 0xe94413865b0f86) (w 0x12442038742891b 0x80c2ca8af51dd2 0x3b1c4108a33055e 0x73425d87c30c82)) (q (w 0x16c0d181c702ce 0xde413848d006e 0x155c03a8f1b07f5 0x186c77484df09b2) (w 0x12442e881d506ce 0x16541578af50d62 0x1741ba84510d16 0x68c0d3805b102e))) (q (q (w 0x204c1d280370392 0x3942db82d305ae 0x39240a1807d01c6 0x205401880070786) (w 0x207c25f87c31022 0x280c413865b02c2 0x280c40484bb0c82 0x12441e08b66806f)) (q (w 0x1904131827515ea 0x12ec2c78b3908a2 0x16d42e288170cfa 0x16d42e2881701ca) (w 0xc45018827006e 0x305201bc4bb0c82 0x50e01b809102c2 0x349a246c67b0b05)))) (q (q (q (w 0x9b440544e99466 0xde01b8143104e 0x50e43081f71085 0x6f422186e517fa) (w 0xdc25d8641000e 0x208c37289d68887 0x6f401b86730886 0xde25d8641000e)) (q (w 0x110e19587430609 0x2cfc30e855709b2 0x2bd435884910ba2 0x70c019802d055e) (w 0xf0c059800301e6 0x21b41d282d315ee 0x20b472485b705ae 0x316443587c9097e))) (q (q (w 0x9a40b088790cb6 0x12ec32080070062 0x155c27184428b07 0x110e1d2861b0c3a) (w 0x12442e884e90b1e 0xb41578af50d62 0x59c2c18123028e 0xb4c16b886d043e)) (q (w 0x2cc4168e490b6e 0x31640188007037a 0x21e425f886b0f92 0x12ec320865b02c2) (w 0x13a601b82690122 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,66498742336049359281397801),(2,17946626676940320991343049831451140102),(3,1008876143438897217),(12,64878099054599),(15,118477608307068424572575750),(18,436889300727308305),(20,9740205152083120300036),(23,1153061705292906653),(24,9298239946887090839617),(27,6899654287453655113753),(30,8117486221324723634324),(40,14942214005766452543494),(43,136897721466945),(45,11678236816),(55,972878684850667668),(67,250091696365773243590698532870),(71,120960776315033),(80,38387933104198907553398804),(81,152837887868951),(83,122060287959193),(84,127006546272400),(86,115459392512148),(88,118209178165392),(90,1139534408299413544),(99,828750302635262088),(100,972895729361297556),(101,1253479),(109,75566055071195379098968221),(127,55830111401494811508129553559924711440),(128,237708063293524584814203764742),(132,106113341882412),(139,55614941597800630286196809),(154,1947346554134476421422183438548998),(155,900763911241384004),(158,106114550341785),(161,131952938975297),(162,106114550341789),(170,1008911880453062808),(172,9445872512800632045688),(174,166077403158234984580010463938927642345478),(176,8449180789645257449497),(177,132506655170733),(189,1153061708514549982),(192,1324114368627277863),(193,66498742336049359281422377),(195,136904634204309),(201,328785314866995220),(202,463922444504834121),(203,153),(204,125908309876820),(206,405637685338925512727152355381654233358370),(208,4686036006804833181781),(222,69826572361793),(235,53332488216599),(245,8117522257818525302908),(247,2535524053240387856300673566228486),(256,564532698138107373520033136656),(261,193137990638931792108187680774),(265,59380809375812),(272,77380661380308928101400761),(274,9224317895593277235348),(275,869295894897672342),(289,1153058408234492057),(292,1035951616198918188),(294,123314971882583162079371284),(296,33854018603831622046941250),(299,58337459770249212190228567),(312,136905372786913),(313,138554572243009),(322,193137991266184144307630505990),(323,554663635604321160312495734932),(327,106115691405456),(333,140200686117008),(335,1026937271796375576),(353,140204444229792),(359,963840147165290563),(364,46734680629268),(368,11953868503918762827780),(369,11953940561512800755716),(380,179226167279687),(381,179227241021511),(382,179227241136199),(384,14362935495),(385,15436677319),(386,15436792007),(388,35667370426252419343622153),(389,16711032897),(390,16644219000),(403,140754468831419),(406,1286297),(407,8560262138234951237701),(413,123151745294381),(417,128656552190124),(418,563017030140862524),(419,14942340130748496445506),(420,563017031214399533),(423,129757741424810),(424,108309143920676),(426,15705260236),(431,418878750978547782),(435,1153054011731714253),(436,1153054011731804365),(443,11007107220),(448,626465669778012985095439220769),(449,572025879736623149),(450,563006585048506409),(451,3726467505962992566307),(455,18445188629502782599727253331441336326),(459,12396644407632368042000),(460,12396716465226405969936),(461,2271867584580155762065474714730502),(469,1080987069898653840),(473,531475889428029510),(474,1837518131762462803),(482,125909316083791),(489,125909115183200),(490,1139537714150580437),(492,9445872513898533003448),(502,9445818464106941382765),(504,425883413369146834369548369936),(508,8523368657784919367830),(510,8486502191235264479382),(519,127008023060633),(520,118210252177561),(540,155037515104283),(541,4501428942933745901594),(543,995415928669397190),(545,4888650045273677805188061498450056),(560,170159296078386367733228142054230097788934),(561,1139548160047816861),(581,1135030266232471708),(582,130307900006554),(583,1085493419445952713),(595,12913153249393756520478),(596,12913288357382577635358),(603,1008928926708973726),(604,1144037465621479582),(605,8523808833),(607,563017030409297997),(609,328801260268757017),(628,5111555979840886647395658129448985),(639,9335106467319728668828),(643,126459139874987),(652,16779067611),(654,1126025815018479781),(655,16980123835),(656,108312969183333),(659,1062976521022021796),(673,72242025639121463094370444),(700,563017030878896187),(731,20771236167982662869043316256166428676),(747,37480611550194927575646228),(752,83567246155800),(754,13503521126143666995246),(755,13503584177088541573166),(758,68725651284027),(762,1153061708111864001),(763,9445881521098995515567),(765,1080995317913796782),(766,1144046262788374702),(767,1139543211977179309),(771,139103389049016),(777,14295769245),(787,138546988908609),(788,15369674925),(804,1053962173867958469),(810,1121523864859893944),(811,7822104104220903350296),(821,130307564798179),(835,4612235519711112863829),(843,5213205741666275139436277922758697),(852,16711975012),(858,69826371108926),(859,46733808001044),(885,129207985914043),(892,70730277996751719241498825),(895,481919248948813850),(896,14352044320389790793794),(897,1769950939722072068),(898,1787965338231554052),(899,1724197948860421944642633392504836),(900,1805979736741036036),(901,14794766178158820032578),(902,14610172612439680614406),(903,1842008533760000004),(904,15089787958356128956422),(907,3350793),(908,633898146602663648769634418861),(909,14351918195407746891782),(910,14462598659850004201478),(911,1013431974498762792),(912,14794640053176776130566),(913,3219773),(914,160631556160955848766570368327061680029702),(915,3252501),(917,292756517445337105),(918,563017030812082268),(920,3350807),(921,3219739),(923,563003285440045115),(924,1085497817693896828),(925,3318049),(926,12886245440),(927,3252517),(928,30830265051111517839212548),(929,14899937495),(931,1343645),(932,140754602696864),(933,3285291),(935,4501537039771236974642),(939,1062975421309026477),(940,3219781),(941,3219821),(942,1157564200911495232),(943,14499618272979467206722),(947,3350845),(951,7859015606219693621292),(953,3252551),(954,3252549),(955,1157565308946219104),(957,3285329),(958,3285319),(959,14499618272979467206663),(960,9335119983066211024996),(961,277332120402588647808542720046),(962,14610298737421724516418),(963,262472305979671137239970709570),(964,3285359),(965,15053020595190753755202),(969,3318097),(970,65894279507321682803384404),(972,14698373290),(975,16711450772),(978,1080989263283986472),(979,954857684640210985),(981,4501537034272000925731),(985,140200686084250),(986,140200686084266),(989,17114292394),(990,14698397883),(991,1067470223769706644),(998,954832945695694872),(1000,20771479613850100410051058537414860806),(1018,563012082002927676),(1035,128657491853468),(1051,1139547610761666747),(1066,139103926198485),(1080,1135035763789889620),(1087,12483231802),(1093,53332622811168),(1104,9298190421031528144920),(1115,10201530392),(1125,3173191286739758669840),(1127,124809335472341),(1129,136347495833665),(1131,139105000063069),(1133,101553901355202207348424720),(1135,141300197499030),(1137,1085496718316232877),(1139,9335169522662314254456),(1141,1144037465151692948),(1150,118761551708356),(1177,8449599696438547857609),(1178,9335106465118356217914),(1179,535983887169003593),(1180,68916594038343302038306874),(1181,123706736386205),(1182,8707723493135684427916),(1183,74962108728774970177855628),(1184,277322144550706302003439599622),(1185,3173191286739557343248),(1186,68726724984891),(1187,262470492037476332791580901380),(1188,127008090284233),(1189,131945757777960),(1190,9445872493555486244908),(1191,17181909224),(1192,999919528229519510),(1193,12349390997),(1194,15436546197),(1195,1126028565139980498),(1196,12349391001),(1197,77380144799411771899379857),(1198,436884902144081945),(1199,8707917147369972801676),(1200,6788964824610383765577),(1201,1085495068914892973),(1202,8892235962171398496401),(1203,1062944630822379665),(1204,14295531677),(1205,193140408490553001469529890820),(1206,120960776315028),(1207,999917878962200774),(1208,7379562389336584855597),(1209,1053966022695403578),(1210,71637267486846572931096724),(1211,1139548160517644445),(1212,1745060),(1213,16779067605),(1214,572010485164728352),(1215,139103389237435),(1216,12752191643),(1217,14295695513),(1218,1556633),(1219,15369437357),(1220,1745080),(1221,972895731307823254),(1222,1153058409308528824),(1223,1153058409979617464),(1224,140204713017537),(1225,1153060607123234942),(1226,8117526774615312072845),(1227,1153058409979617496),(1228,8302007727800892760212),(1229,972895731307413573),(1230,454910294360227845),(1231,2150158270771006118235229424582662),(1232,1153058408234655928),(1233,2039956),(1234,16779067541),(1235,105564659916841),(1236,12349374617),(1237,94568201068568),(1238,71637267518373420261245076),(1239,17181909208),(1240,101715093749800),(1241,981896881503576221),(1242,117108324352148),(1243,1022438076189417668),(1244,1153060609606852781),(1245,1507352),(1246,14295449750),(1247,47834460618772),(1248,136904768561305),(1249,990912329042010260),(1250,1153060609606951085),(1251,7859258844033569865876),(1252,4612140935321771122748),(1253,101165875511440),(1254,1153061709118554305),(1255,56631627382820),(1256,68725651243067),(1257,1031443076219478164),(1258,125904013852712),(1260,1148557009375518910),(1261,1153061709319864540),(1262,1139537714687320237),(1263,1139543212379906244),(1264,283744370790965268),(1265,1126002721985609872),(1266,9445854489603344892057),(1267,1148557009912398040),(1268,106115422945430),(1269,9445872513900143747292),(1270,1139548708125474840),(1271,1153058409979510985),(1272,140200283406486),(1273,14227767320),(1274,138001259675772),(1275,1139529467410686109),(1276,77380661308241986201305238),(1277,9445881521098324631742),(1278,9408979025751650787518),(1279,140200551866512),(1280,17181450400),(1282,1135009365041324077),(1283,1148557009979646172),(1284,137451504263341),(1285,864786246747848768),(1286,74961665497919724284510233),(1287,10469515309),(1288,572019282331623504),(1289,8707908163813708046537),(1290,959382182505381981),(1291,1053968221517455557),(1292,14955356569232882032724411217195696132),(1293,68725651243059),(1294,1139548160853287085),(1295,1253524),(1296,9482765981148183789652),(1297,69825297104947),(1298,1135035763589218428),(1299,40136872591377),(1300,544987237797502998),(1301,1144037465084444820),(1302,61030076817476),(1303,69827377856572),(1304,25994340245071138465562628),(1305,59380540940324),(1306,77380661420846272550084782),(1307,9335169526511678734456),(1308,9445881521098727104687),(1309,1135033012661526589),(1310,837764093053452329),(1311,126458199466024),(1312,77380661366798129219289281),(1313,1085496718383685828),(1314,990912329042010308),(1315,88515048620092),(1316,1085496718383702214),(1317,1040457422299799716),(1318,120960574963908),(1319,8449599696438547857613),(1320,563017031214735420),(1321,140203706269883),(1322,311984466277949301900057903110),(1323,1121528813735911608),(1324,1139543212447015105),(1325,563009333827698724),(1326,12349440044),(1327,4169401049959085973529),(1328,4612172462718655627300),(1329,328785314464317460),(1330,128655344099495),(1331,1062962223612461213),(1332,72846082657519208192385181),(1333,3726625152843020312601),(1334,1139547610761887937),(1335,77380587521249745423573053),(1336,328785314934104084),(1337,454914145604149268),(1338,454911396825079828),(1339,454910296172298260),(1340,436884899660742676),(1341,486444290798067748),(1342,59380540940356),(1343,9445872497404179644460),(1344,50583374045252),(1345,14429913254),(1346,508960090381426720),(1347,454910296507842580),(1348,2039972),(1349,9261319493223376789691),(1350,1157562001888608352),(1351,15369347220),(1352,1581209),(1353,2039998),(1354,1581095),(1355,50583374045204),(1356,1153060609002528941),(1357,120960574849172),(1358,139104932921537),(1360,16980598910),(1361,17047158910),(1362,1153058409308397769),(1363,120957017759884),(1364,1581220),(1365,125908578640073),(1366,1153058407294894229),(1367,1139523417277759645),(1368,237708971094752496350132379657),(1369,2271830445472209030955562512285702),(1370,2039961),(1371,104466155282582),(1372,108306794856456),(1373,1507485),(1374,14295695517),(1375,531485236082286662),(1376,4685981958111746515017),(1377,16711663766),(1378,120960776315090),(1379,139652272136318),(1380,463926292795432998),(1381,138546787131437),(1382,1153058408905760952),(1383,1031448570488528965),(1384,486445391383535689),(1385,129205167038618),(1386,67626139820052),(1387,11419107847712593163055726999555476815928237359108),(1388,31133492715770148257054724),(1389,68726725025851),(1390,10805772425),(1391,17614096571487847502423012084151386128),(1392,563017029805154363),(1393,9482743415871583944800),(1394,990910129817329812),(1395,9335020892328396300436),(1396,139104999932013),(1397,614085967448973804700899147924),(1398,9408924972110828871878),(1399,140754603065531),(1400,16107044888),(1401,77077138410093290701660308),(1402,572025880072405054),(1403,1135009372222005309),(1404,990894733097410708),(1405,16040427691),(1406,534855084482157975776111304724),(1407,1148550411634647238),(1408,69827377725500),(1409,75319298277412),(1410,1135036313747824852),(1411,531472590490353686),(1412,67626139820100),(1413,563000536661000252),(1414,1148550412104351937),(1415,17114325136),(1416,128657961754664),(1417,68009087958339149318275220),(1418,12953575568),(1419,8560284664479895593158),(1420,680108421227929682),(1421,9445818460807668383952),(1422,454910297178931221),(1423,8560262142083443769353),(1424,9445881516151193338029),(1425,9445881516150924902601),(1426,1153061705292931232),(1427,9445818464105129156753),(1428,8117409660680814100604),(1429,121510733267131),(1430,15369511085),(1432,8707858593427722838171),(1433,1153061708111863998),(1434,3726656680788855390229),(1435,2576128491667288936085706539925510),(1436,69827377856604),(1437,129205368479917),(1438,1071986469458567338),(1439,8892402629997261234397),(1440,7969822190145295818900),(1441,837765198806908986),(1442,999917878962077849),(1443,15369347225),(1444,1153061707172241598),(1445,9445877019149641695276),(1446,121509256011858),(1447,563005485335814212),(1448,563017029738209340),(1449,14429962424),(1450,563017030879158357),(1451,1076425189040603174),(1452,172882219932000291958871435740503964106758),(1453,454910296508121096),(1455,572025878663045180),(1456,8781695141208057897161),(1457,572019281996062758),(1458,137454725931218),(1461,981896881705017517),(1462,486444291267928132),(1464,20771479569277307081933198624437813254),(1465,382828510462550021),(1466,1130524467246309524),(1467,408552857687930219853536018448),(1468,1148547113166889158),(1469,139103993372892),(1470,1153058409979633880),(1471,837764099160416317),(1472,3763523139640452431888),(1473,486445391383207977),(1474,16712073328),(1475,2576175533691123951939647688900653),(1476,140754468700379),(1477,303125),(1478,1153058409979633848),(1479,1139547611097522360),(1480,8486367020564750008356),(1481,30529029805962833669701636),(1482,8707642415697202749589),(1483,1153058409979502793),(1484,4169419070954866581540),(1486,81370639253572),(1487,1053962173263904832),(1488,9335119974268373672000),(1489,869289846577012877),(1490,140754200043680),(1491,119688341966159519812812806),(1492,9335178538107838382144),(1493,1139548708125802560),(1494,9445872497405522714708),(1495,3800295016303744548899),(1496,436871705521192977),(1497,2576128492272046993798200480104454),(1498,9445872512799222374520),(1499,1153060609002799277),(1500,11602063187182798281337353502174014974101341585414),(1501,1026944422648774700),(1502,3763460089245669244944),(1503,10201767960),(1506,1117024657036812329),(1507,572024229395619902),(1508,16779067607),(1509,123314344747336099095494722),(1510,2040038),(1511,2039911),(1512,11678310503),(1513,108308674134052),(1514,628948804444721803117698023622),(1515,1153060607928541310),(1516,2576128492272047016320048250077190),(1517,486444291267928137),(1518,2039965),(1519,828721711842762825),(1520,572019281995767867),(1521,16711942240),(1522,572010484828979259),(1523,16711868606),(1524,572024230268117079),(1525,15033892960),(1526,1008892082800304153),(1527,1080995318115123374),(1528,486444291670253609),(1529,572010484829003835),(1530,22542471659545),(1531,1080992568060772464),(1532,1139541012483776624),(1533,9335119983066211024940),(1534,123707608899741),(1535,2271892346101135253292025345753104),(1536,563005485335552041),(1537,1260132316336918792846868206885571883733925892),(1539,574474002032999537933944545362),(1540,1677885447),(1541,855775190813188104),(1542,855705371824824328),(1543,1080980464439140393),(1546,15302230164),(1547,71335257356829807248515217),(1548,16644579448),(1549,1062976521022054601),(1550,16643981376),(1551,15302402220),(1552,572022027821768727),(1553,53332421550100),(1554,62129588445220),(1556,572024230469492830),(1557,137454390067387),(1559,16912654460),(1560,463926292661215268),(1561,8301877101418111017108),(1562,463918595274473480),(1563,4686022498754260115515),(1565,139104395993275),(1566,4501275802401184702490),(1567,128657491853352),(1568,983080),(1569,563012082606809147),(1570,5192893616968946859717265602453512),(1571,973055026759360682935169073188),(1572,16711630906),(1573,973051399391569989443606708230),(1574,572022031445876783),(1575,1153027619828277405),(1576,572022030372134943),(1577,1139548709266817108),(1578,5704802324),(1579,302093036623936559932040830997),(1580,69827176611919),(1581,237708063957665923211175526406),(1582,572024230804463647),(1583,18777495598732707710884507207105380358),(1584,572024230804676655),(1585,572010485097603098),(1586,2515256504055474295104290190131206),(1587,1581093),(1588,7248584771),(1589,98531808194118316653608998),(1590,17614197983535865760860709009420877840),(1591,46734747738132),(1592,427877700808679444),(1593,4686004451915929427988),(1594,6510207008),(1595,1139548160047939757),(1596,831929559901807477600748306448),(1597,1157564205408174192),(1598,1157564200911765568),(1599,53836208575439373411277148594419032068),(1601,1157564199972110415),(1602,292766965087592473),(1604,1581213),(1605,16107708528),(1606,1360506088001651258648640794274103314287214596),(1607,16643981336),(1608,1157564200911765600),(1609,1581204),(1610,14295531673),(1611,1764762774112797123438590556241924),(1612,118780688316700323622207492),(1613,119686534126683053747281926),(1615,2147688455),(1616,53331616079897),(1617,12953567392),(1618,1008897032951955500),(1619,1139541013222342768),(1620,1153060607928934573),(1621,11141324950),(1623,436900847009046560),(1624,139105066909852),(1625,328785315336847385),(1626,7583834119),(1627,59380406231075),(1628,38387305919409498479984711),(1629,140754200223957),(1630,1085496718316462281),(1631,77380144799411771899748512),(1632,9335119974268373172288),(1633,47152018080079915230937104),(1634,1053962173800874068),(1635,15369347229),(1636,140200686059670),(1637,17114341526),(1638,17114341542),(1639,60482389104336040779449173309338771492),(1640,137451705688221),(1641,524328),(1642,53332488167441),(1643,16913014908),(1644,4058904424797969170966508566596400090620133411),(1645,14295474213),(1646,1135001672419385385),(1647,12886122560),(1648,215510050996295),(1649,1153061709118038183),(1650,837770694149808189),(1651,7584186447),(1652,436884902144081951),(1653,6174711875),(1654,6510313551),(1655,15369510956),(1656,563017031214604365),(1657,866596112242180292797012377630),(1658,7859258841836089974932),(1659,9482653343878499565664),(1660,15033606240),(1661,626473226191728028211454714004),(1662,9445872508951536042110),(1663,569521334222393199176706236441),(1664,8412688192243150422164),(1666,307042983687591156904517713964),(1667,1144020416680722476),(1668,1148557009912266936),(1669,594245072691046850945888796688),(1670,628911625031406149846450905118),(1672,137454121836757),(1673,1008887687103119404),(1674,126456589303958),(1676,131955623100481),(1678,2271899778577775274351287710793772),(1679,14905473649903042658320),(1680,140754468831467),(1681,140754468692181),(1682,584377824689841339382474907852),(1684,90716957876322),(1685,779216203419525218),(1686,572022031244836955),(1687,1139531116745236628),(1688,137454725947602),(1689,12349317273),(1690,2576170576490284032236265043787782),(1691,172882219830605574496700169146098136514566),(1692,990910679707459780),(1693,972895731307806813),(1694,531476438915391558),(1695,8117549279966917795988),(1696,1153060609606901989),(1697,1139543212782600410),(1698,76473302829213116002795564),(1699,508960090515644448),(1700,572025880072536158),(1701,1745049),(1702,140204444418241),(1703,68726725304412),(1704,121504424476732),(1706,572019281996062790),(1707,508960090515800137),(1708,572025879736918076),(1709,102262165217338),(1710,752166016339730502),(1711,139105067155660),(1713,120960776315037),(1714,68727060914236),(1715,990909030103941189),(1716,21103644591356310488466182758950109190),(1717,563009333827960900),(1718,9408974522701309378684),(1719,9445881505702812704935),(1721,1745089),(1722,2040021),(1723,2150175607069896720337866078683142),(1724,454910296977907782),(1726,140204578652364),(1727,980486294547344605760859947068),(1728,68725987041340),(1729,1148554810352271544),(1730,594279227317616439314163966015),(1731,118780098020886115820675078),(1732,1013428677710069917),(1734,563003286044188704),(1735,4612122919273994133529),(1736,123709555384477),(1737,959382179283705925),(1738,436896994691325960),(1739,2555846082063747991168796903096350),(1740,68726657876013),(1741,88512363921416),(1742,1148555360107765935),(1743,9445881521099398504607),(1744,9408965510005838848215),(1745,140754603155649),(1746,1139548160853123229),(1747,1085496718383702182),(1748,1135043999657599035),(1749,436893148548169759),(1750,327704),(1751,59380406312996),(1752,486444290798026772),(1753,68726658211900),(1754,140203907358904),(1755,563009333223923732),(1757,8634071641874781937704),(1758,1153061707440677054),(1759,131951864848425),(1760,574473094970082798742581878982),(1761,283744370790965256),(1762,1139541012684046376),(1765,130307430449349),(1766,572025878931316781),(1767,139100973129882),(1768,15302041700),(1769,108311895269461),(1770,9408965499557256724651),(1771,4686022498754864070703),(1772,572024229798092847),(1773,9150598474942250942508),(1774,12752191637),(1775,120960574849175),(1776,12349243429),(1777,12348334101),(1778,77380661420844622813020374),(1779,75566165760667020611002522),(1780,5192923331761314468430139832377428),(1781,572010484829044798),(1782,1144053408405110880),(1783,436889300592893960),(1785,14899929286),(1786,129207918723269),(1787,1153060608667132061),(1788,14698373292),(1789,9224425981983596052634),(1791,1144042962843959422),(1792,1153060609606901933),(1794,1139548161390289069),(1795,4787195888250993032229929934610482),(1796,108312365498509),(1797,1117021365079736440),(1798,1053962173263855674),(1799,1053962173263740972),(1800,1139543211641413805),(1801,68725584339004),(1802,1139532215987470420),(1803,140204578537530),(1804,9445872506202085826686),(1805,1062977070777917636),(1807,69521647352004485703180361),(1808,1085497816955330684),(1809,9445881521095975493782),(1810,172884213632034432662837222096924932440070),(1811,563005485268705340),(1812,14765719765),(1813,1153060609606951147),(1814,120409275457693),(1815,1062978716421169292),(1816,13540261456164526620678),(1817,184665178586136593),(1818,436871705521209361),(1819,572024230804963375),(1820,1153060609002922204),(1821,563003285440069652),(1822,125908376985757),(1823,84023923518899137250795537),(1824,8301890619913372270632),(1825,1062962223612510365),(1826,869297544165146778),(1827,5213124025835954586834443059535913),(1828,454910294360268805),(1829,1139536614504374429),(1830,140754468946125),(1831,140204713124045),(1832,16711688356),(1833,563012082606833700),(1834,572025878663061566),(1835,131956428505153),(1836,1153060607123480733),(1837,9298276037813899034733),(1838,671105071203450965),(1839,4612194980716322562053),(1840,1085480221749362828),(1841,1153061709118488743),(1842,544757697216880307039271108668),(1843,1148550412170936464),(1844,9408979025752724644060),(1845,140202900865211),(1846,9408924974859943682249),(1847,5192928282917156301120313385918584),(1848,118210050629780),(1849,1157565307067269232),(1850,77380587633873826204000376),(1851,9408924972110090674369),(1852,9445881522747860492493),(1853,720662262176710796),(1854,1148555360108077249),(1855,1053968221517553861),(1856,1416249784221313715604778705854924835998793734),(1857,9372085528807870210174),(1858,8855450534023736598589),(1859,128657693253789),(1860,1139541013557977306),(1861,128657693253756),(1862,140200283259030),(1863,1053954475541373083),(1864,1139539363418030293),(1865,140204713058524),(1866,8117526774615044055188),(1867,140203505000658),(1868,136354878636151),(1869,653654102883317503302094159876),(1870,140204712665272),(1871,4766589109642071602924424840478726),(1872,314474553042920175137133707324),(1873,9224403481030506987717),(1874,563015380873420860),(1875,8855450568111617343532),(1876,76473302856242410617045036),(1877,1153061708313092311),(1878,9150670558376892497964),(1881,9335183035107242082328),(1883,140200484757661),(1884,563012082002788397),(1885,12027736550504518942728),(1887,139652339302519),(1889,16711843924),(1890,139103993389266),(1891,127006143799446),(1892,842261101785809036),(1893,136904499888276),(1894,633901773896662857417586540744),(1895,572010485164548127),(1896,454914145604149284),(1897,628950013739552857666486796461),(1898,125357748953229),(1899,117655663714311),(1900,1148550409084141728),(1901,572010484829167686),(1902,572010483352567839),(1903,118780872923781789446062112),(1904,680110070495371349),(1905,4686017983609291055126),(1906,15436439719),(1907,1126026363432034454),(1909,1153060609002799309),(1910,64877494984711),(1911,900805694293991495),(1912,572024779554152486),(1913,572019281996005414),(1914,38387933023129165653057580),(1917,995412628188012701),(1918,5192923331761314522482680135549024),(1919,1026877344453034020),(1920,1884313),(1921,572022030170857531),(1923,19608181959034339802322495421376831510),(1924,572010485097603104),(1926,1139539363417522260),(1927,6510329873),(1928,9335115469570643828884),(1929,4353854987594686259231),(1930,16711983148),(1931,1026939476592099476),(1932,554661519984136834711439999124),(1934,9335178530952758149152),(1936,918838790138994845),(1937,454917444138770437),(1938,9335137999113988702248),(1939,139104060407995),(1940,454911396825112612),(1941,124259512500411),(1942,8892375604550803497156),(1943,21104030014093995831937954097104289798),(1944,9261296970277437530260),(1945,5152358511949253123921745695735956),(1948,140754200232089),(1949,1139547611097506008),(1950,508960089911697440),(1951,67626743660580),(1953,1139543212782469324),(1955,8523472958),(1956,68916889244808477934780557),(1957,68916889258322026468835528),(1958,139104396091610),(1959,309520676859635331882669121571),(1960,572022030372397118),(1962,14462571634952765513732),(1963,1139548159443837101),(1964,1139548158436941981),(1965,454914145604182036),(1968,140754468700347),(1969,9335106465118758871104),(1971,4353927053985890951215),(1972,83570467545112),(1975,2039871)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cdc19083fb10e9 0x75402e807509b2 0x2d0c59f861d0922 0x6942c48af50d62) (w 0x15ac2da81c9055e 0x2cc001897301de 0xe942748af70786 0x39242db82d710da)) (q (w 0x316443587c9097e 0xdc0b088790cb6 0x1904003803104d2 0x16d471740758976) (w 0x3ac49d8a691c1a 0x16dc169807501da 0x1c03e80df01ae 0x1f2462c8af70062))) (q (q (w 0x13a432d84bf10d6 0x58443c882d1c92 0x12ec320803704d2 0xc86710861c80eb) (w 0x2a0424f82d71919 0x2bc48383af1e52 0xd542b58b3d0102 0x11ac23d81c3037e)) (q (w 0xf0c0f580f308a2 0x199c3f088e50c82 0x232a274c1671102 0xc4405f83e71842) (w 0x110a1f3c2d7004e 0x110e0e1803905e6 0x3e423584df0641 0xf9c46283a50886)))) (q (q (q (w 0x48c0a3802d0406 0x30bc10f81d509d2 0xc400383c30166 0x1ac42e888e515ee) (w 0x199c13d86b30922 0x211c72480371102 0x19040b08075123a 0x38840e5402d8976)) (q (w 0xc4003846b01de 0xb401b864115ee 0x2fa190c4bb00ea 0x8bc6d7809d031a) (w 0x6440ef81e104b2 0x24ec0e581c50b1e 0xc84001812301d6 0x1c1e180b3108e))) (q (q (w 0x247457b84bb0c82 0x2204333827b02c2 0xb4067803700ea 0xb743d785ae838b) (w 0x36bc2b585130e1e 0x381c1aa86330422 0x77e06f81b308f6 0x18cc1d08bd306e9)) (q (w 0x6440d28259144a 0xc075893b0392 0x211c7108e4903be 0x33c0e2816701be) (w 0x220413d8667005a 0x1d445887e1123a 0xf0c059803115ee 0x12ec3208007037a))))) (q (q (q (q (w 0x17fa016c03702c2 0x7c4632407588fa 0x36140508c210d66 0x1cac03a88dd10fa) (w 0x12f40de81b3016a 0x48c05d8c55193e 0xdc1e180b303d6 0x1c016847d0d02)) (q (w 0x383203ac4bb0c82 0x19c42e08bfb04ce 0x1b9435086a51c72 0x1d443040b588fa) (w 0xb405a887d04ce 0x12ec3208007006e 0x19bc6af4075837a 0x1d1c0e186a3019f))) (q (q (w 0x240a0e2c0f90072 0x1a9425284e307ee 0x361c1018bf90e3a 0x75403e807f01be) (w 0x7140f5884318ae 0x218424880750106 0x1f7433386b10d66 0x21f413d8267115a)) (q (w 0x11f405a891911ba 0xf0c059802d0d02 0x12ec3208007037a 0x29ba016c03702c2) (w 0x203413488270dca 0x6f401b802d1046 0xb625d8641000e 0x32a433786711c19)))) (q (q (q (w 0xde43e86e5143a 0x6f450e8bfd1045 0x19cc25d8641000e 0x1d461d814280eb) (w 0x12ec3208007037a 0x208c6588a1c80eb 0x48c0f5847d08f2 0x2cc01b827b056e)) (q (w 0xe0440540378d02 0x28f413d81f7056e 0x9ec73240b58d02 0x2d4404882d08fa) (w 0x1d401b86810166 0x190400381bd0786 0x1aca01bc02d0976 0x315432080a118ca))) (q (q (w 0x2adc41340759e8e 0xb8c35b8164816b 0x36cc2b785710e0e 0x62c3ba8b5115be) (w 0x2e9c5b98a71031a 0x12f40de80a11282 0x327c13e827f000e 0x28bc060806118aa)) (q (w 0xb4580845f0c82 0x196c62c41438976 0x2ec04e80b50286 0x12ec3208275006e) (w 0x2d403e8b1282c3 0x57205ac82710ca 0x9fc25d86411726 0x7165478bba82bb)))))) (q (q (q (q (q (w 0x5740e28ab71015 0x9d4122809d016e 0x2e4c289415d8106 0x14d478384a6838b) (w 0x16b42b7856d0d5e 0x2fc0c6818b038a 0x1c6c3d187a902ba 0x12f40de89410e42)) (q (w 0x21464f827d04fe 0xf2c22f84570cb6 0x2d45178b01078e 0xdc13a81610106) (w 0xb425d8641000e 0x80c720880882bb 0x196c62c815c83bf 0xdc0b08083016a))) (q (q (w 0x1904003827503be 0x28ba05ac2b30976 0x20d44188b0108c2 0x327c0fb81fd108e) (w 0x9f413f8037005a 0x239205ac0b50566 0x2be20aecc590cb6 0x15b456f8cc30106)) (q (w 0x114422b845f03aa 0x196c5808a2f0d62 0x48c032803702ba 0x190405a82b7024a) (w 0x30ca0b0c02d0976 0x7dc03a88650106 0x1f84413884703e2 0xdc00384bd02c2)))) (q (q (q (w 0xadc092812300ca 0xb425d8641016a 0x36cc5dc882c816b 0x5740418a8f10f2) (w 0x1f2413e827f0c82 0xb4580845f10d6 0x9ec25d80371102 0xc4164161816a)) (q (w 0x212c0b081430246 0x19040ae83c30166 0x12ec0168b0108a2 0xdc05a827b1102) (w 0x50c13f81ee8287 0x2204580845708be 0xb413d87c910d6 0x12ec320803702ba))) (q (q (w 0x28644164143816a 0x15b40018adf010a 0x114422b845f03aa 0x196c5808a2f0d62) (w 0xdc0ae83c30166 0x4940918065016a 0x12ec3208143056e 0x10e41294161805a)) (q (w 0x21438287330422 0x75403a8c9b003e 0x22c433386b10d66 0x1c25e87e11102) (w 0x19405a803702ba 0x19040a182b7024a 0x7e0b0802d0976 0xb64048eb71091))))) (q (q (q (q (w 0xde13a801f0406 0x295203ac45f0fe9 0x91400f8037193e 0x19e436c89fa816b) (w 0x219c42d886110b2 0x242c33c89fa8287 0x2a3c47f891f19ee 0x71410281438286)) (q (w 0x20c1e5802d031a 0x14340c5838682c3 0x1e920efc143041a 0x77c300820513aa) (w 0x9843aa87050322 0x196432e83470f0a 0x1a3c50d8ceb0d26 0x384c04181611616))) (q (q (w 0x2c2c16e814282c3 0x36340b0845f00ea 0x20c00f8a29017e 0x104085810f010a) (w 0x2d613a80b5008e 0x33ac32e83610e15 0x384c34786931616 0x29544d187de8287)) (q (w 0x2d40418245006e 0x376c4884037803e 0x5944a341619346 0x5820c8ce131436) (w 0x2d401b810f1b1a 0xb201bc2750106 0x2ea016c275003e 0xb43958a55002a)))) (q (q (q (w 0x278401b8245003e 0x115c21d402d806e 0x169434940378cbe 0x384c6d9899f08be) (w 0xb60e9802c816b 0x50e14481430ed5 0xa2452a877f0ed1 0x210c36c86c282c3)) (q (w 0x98457d8849107a 0x19e442441df8366 0x9d422d81de841b 0x179c18441df841a) (w 0x1edc3ba82e30302 0x1e1400481910e8a 0xb2c05f80bb068e 0x58458580470216))) (q (q (w 0x16ac2d381b9036a 0x1a3c34986230c56 0x9147098d9903be 0x7c0ff81fd03ee) (w 0x1a4a016c1d3005a 0x27ec48240478b56 0x2f74497416195c6 0x1f456141819052)) (q (w 0x11e22f8046836b 0x77e45287d5133d 0x9840d984af1ba9 0xb6159802c83fb) (w 0x3b9a106c5411cd5 0xb2129c5ef00fa 0x191469e402d855e 0x19e466888148513))))))) (q (q (q (q (q (q (w 0xb413a801f11d2 0x11ec01a8aa6805b 0x24ec02d8e0b05c7 0x582184c5f30bd6) (w 0x218c25e83e50692 0x16f4173837482c3 0x10ac42283851236 0xe8423d803509e2)) (q (w 0x248449d8e0b00b6 0x17bc2f985eb0962 0x249c36286c31b7a 0x5841a484bd15c6) (w 0x7c1e180b310c6 0xc2201ac66104d2 0x1b143618dbd0962 0x58625e8ae3124e))) (q (q (w 0x20c3958b51133d 0x396c2d08593151e 0x23843ef88af0d02 0x211434683098c02) (w 0x9a400f803502c2 0x244201ac87f0cc2 0x19841348035068a 0x17ea01ac82510fe)) (q (w 0x109c25b856106a6 0x26bc671811f0a7e 0x2b0c36286c3129e 0xd2190c2350452) (w 0x9e413b82751526 0x60201ac02d10fe 0x2dc201ac035003e 0x399a1a2ce1300ea)))) (q (q (q (w 0x1b6436286c30962 0x16c04e8e228703 0x1b1424884b11452 0xe04104887c870b) (w 0x9d400f8a5500ba 0xf1e016886f0f92 0x27ec36c8d5b10f9 0x42c0878a2910ea)) (q (w 0xf9e01a802d04ea 0xf1e1f381d3078d 0x50e22d801f0285 0x74c0a1810f1b19) (w 0x18c05f4143825e 0x7641178a55013a 0x190c27a853502f2 0x17bc51d887b10f2))) (q (q (w 0x1b1436486fd0ba2 0x132c6c78491021e 0x21dc097845b0286 0xab43e4886f078e) (w 0xb43408275003e 0x7ba031c0350c9a 0x180400189411062 0xb9c40943c780ba)) (q (w 0x2d40ca8375103e 0x204440d8821102e 0xf0c1e3814700d6 0xf1e1d48e1300ba) (w 0xdec1f3cd3d1199 0x117c2c783c70873 0x3b5c347868d08a2 0x12442f785eb1d32))))) (q (q (q (q (w 0x27ec36286c31b7a 0x193405986d90702 0xd3a1e3c66104d2 0x2d449d8cf703c6) (w 0x218442182030006 0xf0c456882303de 0x3a6a0f1ce13097a 0xb2c38988cb061e)) (q (w 0x182438d82cd0002 0x78c1048345040a 0x163c1f2801f0166 0xd3e102883483c7) (w 0x327c0f1843b91ba 0x1a3c346845108be 0x9a44fd84af0d92 0x20ea0f1c3c70cc2))) (q (q (w 0x1914221c903040a 0x2a3c0ba8b9488c3 0xc05a8919094f 0x7bc43088430406) (w 0xf0c46e88ad1046 0x20d456f44b19c26 0x137e0ba821f0106 0x29442c9820107e2)) (q (w 0x12c4104820503fe 0x1a34228845f0b1e 0x118476b8e130d1e 0x198413480b303c6) (w 0xc42141e3878e 0x11861e1868f08a2 0x168c1f8800309bd 0x359403a820108a2)))) (q (q (q (w 0x2944709868f0d1a 0x9a41e180b308c2 0x4ac09183c70cc2 0x2e54547407583c6) (w 0xc05a890b194a 0x23441e1883d0406 0x216c40e87d7114e 0x234445387d703de)) (q (w 0x114422d845f0b1e 0x2cc709868f0d1a 0x1d40f1c66104d2 0x9d4031827704f2) (w 0x247a031c035005a 0x80c00180b5094e 0x23a43f183c31092 0x163c34784511166))) (q (q (w 0x20a433082690d1a 0x117c0f788671106 0x1f8c0598e130d1e 0x198413488b311d2) (w 0x9e41e3c01f1106 0xd4031888304ee 0xff201ac02d003e 0x18e257863b13f2)) (q (w 0xfc649d847b12b5 0x17cc03180b1104a 0x249c57186c70bde 0x7c33a86771c16) (w 0x2b321fec4af097a 0x218a230c2350daa 0xff2184c5a30612 0x9d42308845040a)))))) (q (q (q (q (q (w 0x1aec30e43fd806a 0x19d470583a1094f 0x24ea26fc58f0cee 0x13a636384ed0be6) (w 0x9a432c84df0d19 0x171443144df90fe 0x13a229fc1f70c3a 0xe84412847b09be)) (q (w 0x19dc705892715c6 0x137e25e801f0cea 0x28fc4208117107d 0x20ec4198271131e) (w 0x206a08bc2351086 0x1dc07a457199fe 0xe8423d84e909a6 0x9c44c7857106aa))) (q (q (w 0x8d456186750cee 0x2e1436a89af083e 0x1f44d7841f022e 0x45e26f8ac30daa) (w 0x196442283090d19 0x9e41fe811704d2 0xb401a887f04ee 0x19dc1aa430984ea)) (q (w 0xc222b8c67509bf 0xb41fe81170616 0x244208bc03504ea 0x66c61e43098e6e) (w 0x2f8a06acd8701aa 0x21fc08b83090e6e 0x17147214117805a 0xe8423d84e88613)))) (q (q (q (w 0xff636c84af0617 0x20b2274ce17101a 0x8bc5328309147a 0xc2c2488a29013a) (w 0x385c2748875101a 0x18a274c6d90cea 0x12bc36385ef015e 0x163c34640638db2)) (q (w 0x196418586bb0c3a 0xe8427482690db2 0x129e36c84a68b07 0x129c247842b09cd) (w 0x11442c78db3103e 0x384c347868d1986 0xe842c188090406 0x18e41e180b306ae))) (q (q (w 0x18c36c864d0cb2 0x9e41aa84e904d2 0x19dc01684e904ee 0xd413a81170cea) (w 0x1a342c784b080c7 0xd5c3ee80b308f6 0x9e42b888231d0a 0xb4031887d04ee)) (q (w 0xd608b80350cb2 0x21bc43b82af0285 0x78a031c035005a 0xb4031827704f2) (w 0x356c01ac035022e 0x20c41a24063805a 0x81408bccb5106a 0xd4031826904f2))))) (q (q (q (q (w 0x8d400f8aa2806b 0x18c1e3892e80c7 0xd4441827704f2 0x77a016c01f005a) (w 0x43c5144035919a 0x19e444040638216 0x17ac1aa410f8cda 0x1a7c5958f428287)) (q (w 0x77e3668e931c9a 0x78e087890710ea 0x9d40ef8eb7104d 0x38320efc02d021e) (w 0x1b0c25985eb1c9a 0x43c44086cd0d8a 0xb413a81e303be 0x3d640fb886083bf))) (q (q (w 0x3adc41141e39086 0x9d40ef887d078f 0x129e102884683bf 0x81441e44b1805a) (w 0x81475b88088b27 0x77c6ad81df04ea 0x27ec2538e7283bf 0x9d401689071226)) (q (w 0x13e466781648b43 0x361c1088cb702d6 0x8bc48e81790176 0x24405788cb151e) (w 0x14438e88650f5a 0x9dc13a820303ee 0x22c447287e104f2 0x16b60168847120e)))) (q (q (q (w 0x17ee0aa848b03d5 0xf0c15680b30b5a 0x168409784bd005a 0xb40ef84a7048a) (w 0x28941fe88268b43 0x16b649486770cea 0x2bc7308a65045d 0x21942d685fb0072)) (q (w 0xf0c15680b303ee 0x19dc33a8a2504ea 0x16b601688471252 0x17ee413847b1225) (w 0x168425382450b59 0x129e0ef802d120e 0x5a60b4817d175d 0x50a2d0c4510d41))) (q (q (w 0x369474986c31692 0x162c59845ad8d9a 0x2441df863f0102 0x7dc4308bf90d46) (w 0x78c4218355015e 0xef406f844e83c7 0x16b40f184710966 0x39345a4848883c7)) (q (w 0x1b3441145ff93fa 0x2a841e185ff0c67 0x78c0aa81eb003e 0xb41e182ad0166) (w 0x7c55089fd048a 0x3a410f41e384ea 0x12cc1de844f16ee 0x31dc2dc8355107e)))))))) (q (q (q (q (q (q (q (w 0x7fc41582091eb2 0x2cc0f586a30b1e 0x81400f8aa10786 0x2fc042896a8bff) (w 0x3cf426388cb18da 0x2a141aa856b0412 0x17fc228848508e2 0x164c4048205106a)) (q (w 0x2a844fe802d040a 0xf3a2ffc275003e 0xacc2ff43cf8762 0x9e413b824503c6) (w 0x1a720efc4a703be 0x26bc4a784cd0c1a 0x1b3436186c50642 0x2a842d6881a83c7))) (q (q (w 0x1b3c5eb4321803e 0x77c1908442899b 0x24b20efc275094e 0xb4413802d17ba) (w 0x28a404e8d148643 0x1b0c24885ef094f 0xe0473980550d8a 0x93c1c345ff9252)) (q (w 0x2a3c0b3891d0f56 0x325c1088c2f043e 0x7dc5b98a5510ca 0x8bc42381790406) (w 0xebc13a801f013a 0xb445888e50fc2 0x93e0e9812f0c8a 0xcc449182f71189)))) (q (q (q (w 0x1b2430786110bde 0x124417a801b0d8a 0x93c5148b07017e 0x244c214812f00c6) (w 0x9d41e180b30bfe 0x24a4322864d07ca 0xc2466e401b805a 0x3b84117884714ca)) (q (w 0x24a4739830b0922 0x19d433b8a250cf2 0x1c7439980d48613 0x2fc2498061133e) (w 0x4bc1278a290176 0x1f8413a83091226 0x9dc32c88b111ca 0x28941ab810f04f2))) (q (q (w 0x6c33a802d0cee 0xc84258802d104e 0x2764731401b83be 0x2b0c11789270d9a) (w 0x3a6424883ea81ab 0x1b344ec81e30d8a 0xebc1f283c30166 0x249a087c01f1542)) (q (w 0x35404e810f1526 0x35600f8aa104ea 0x9d406a8a9311a5 0x1eac05b824c81ab) (w 0x2a3c0b38919031e 0x21843888091043e 0x2dcc0fb8203192e 0x5e41e3884310fa))))) (q (q (q (q (w 0x3b5c1d7809d045e 0x4bc46e88ad07ca 0x2a842d68645121e 0x14d205bc01f099a) (w 0x361c0c58f0709fa 0x1b2438e85d11086 0x29e405f849100c2 0x4bc0e980b71452)) (q (w 0x18c45688dd121e 0x9d455085ad1dae 0x354322801f099a 0x15f41aa40b787ca) (w 0x29d463b883e821f 0x26fc005896b08a2 0x3b7a0f1c0c1152e 0x59c41f8c251aee))) (q (q (w 0x78c041821f151e 0x20ac0e988310e3a 0x7fc63a8f3d040a 0x7c5508593025e) (w 0x8241f28ed700c6 0x35426680b70c8a 0x43c34f40b7803e 0x1a845a4810f9c9a)) (q (w 0x17cc25341e38d86 0x1b0c248882313b2 0x2a8413a86330d8a 0x814404424f803e) (w 0x35405b824f0643 0x98a00dc1df0036 0xabc00d40b7836a 0x2a8431981e28037)))) (q (q (q (w 0x83411740d5803e 0x172c72141b59856 0x1a7c2388a3683bf 0x1a7a106c6cd02b2) (w 0x7c01689311542 0x2f5c414424f8036 0x30403088ca8663 0x6c00f88e914f2)) (q (w 0xf1e13c8277025e 0x170c253c1f710cd 0x2124102892b0963 0xb4498824f0b5b) (w 0x2d2a127c01f0036 0x37b4351460d84ce 0xb44988aa10c23 0x129a319c01b003e))) (q (q (w 0xf1c44144a79676 0x6c13a8849094e 0x161430d43c7803e 0x18fc217831f063a) (w 0x20c51583bf11d6 0x1a8c2388dff078e 0x2a841e180b31b4a 0x7c484802d1262)) (q (w 0x6c31984bd0df6 0x7c414824f055a 0x242413a8be70036 0x247a127c01b003e) (w 0x2ec4465431f998e 0x16b412743c78176 0x6c00f802d1262 0x1a41ac8e9e849f)))))) (q (q (q (q (q (w 0x132c6ff81d30926 0x12142388a81098e 0x1844351812f08a2 0x2a8445988e90fc6) (w 0x20a4031802d1262 0x18e127801b003e 0x93e42482051255 0xb449885ad00c5)) (q (w 0x3dbc00d801f125e 0x11c70981ee8037 0xd5423d8cbe805b 0x24fa031c6c10bd6) (w 0x13b42778373080e 0x379a217c3a10c42 0xff46b644a7877a 0xd121fec9fb1b7a))) (q (q (w 0x19d403144ef990a 0xfc42358e0b0b5b 0x3342308c93b12b6 0x6c50646338542) (w 0x1b8633c86328d6f 0xc2c1d086bb0a7d 0x18040b086751c16 0x39bc43141619b7a)) (q (w 0x12b435f81f70a7e 0xa9c58786110752 0x2f1436c884502c2 0x2094422801f0d6e) (w 0x16342d8817682c3 0x6ae04881ab043e 0xc2e33a858306a9 0x17ac0a382e306a9)))) (q (q (q (w 0x3adc18586c30702 0x3544001430b9b7a 0x24ec330883b0a7f 0xa8415384af10ea) (w 0x18c33a8b108b1b 0x2c3c49d895b08d6 0x35f40314611854e 0x24ec1f8895b08d6)) (q (w 0xc2c153858d161e 0x210a031c3c30166 0x1f14418883509de 0xc2e4fd8679105a) (w 0xa2c6c47b0ae1 0x16362c686b7948e 0x2cc4fd86790616 0x2f22185c01b0786))) (q (q (w 0x37c25346bb8b0a 0x24ec17186bb06aa 0x12bc36082a7161e 0x19dc33a8c3e894f) (w 0x2c3c49d84a705c6 0x274443e44a7854e 0xa9c49d800308a2 0x129c10286bb8542)) (q (w 0x2cc03184430616 0x13bc41640638786 0x1f1441888350e3e 0x3a9a185c84303fe) (w 0x12bc185820503fa 0x32140f8807483fb 0xc2c10281fd10fa 0x19e42c64075895e))))) (q (q (q (q (w 0x7f600d83c30166 0x8140fe86bb00e9 0x1b6422184af0616 0x18e1e180b300c6) (w 0x2c840578e8d0361 0x3b9401d806d00aa 0x5d421781c70396 0x2d440f85bf02c6)) (q (w 0x208c36c880903e2 0x4ac01683451016 0x12bc15b8123024a 0x206c40887c3102a) (w 0x2572016c01b00c6 0xf4c485403b8036 0x4940f8885b016a 0x6c15b820303ee))) (q (q (w 0x20f43eb88d1114e 0x30fa016c03b005a 0xe1436182e30bd6 0x160c61f40639b7a) (w 0x36f475b80630cea 0x18e00d82b70246 0x1874590857f0355 0x1af435f83a906aa)) (q (w 0x184458782e3095a 0x48c03182a70542 0x210a031c01b056e 0x1b640314075822e) (w 0xadc092880900ea 0x21bc4cf40638036 0x33ac1b0865d0cc2 0x1144540868f0d26)))) (q (q (q (w 0xf9476b83c30006 0x208a03ac6451c26 0x19e43618eb70bde 0x3a9c41141178542) (w 0x1f477381170db2 0x1d433c82a104c6 0x18c10281f703e2 0x4ac09281230166)) (q (w 0x1d2031c01b056e 0x207441e81f10dc2 0x48c092812b00c6 0x58401d802d056e) (w 0x2892016c01b0166 0xc1f8846b0b5a 0xa9c1508b0f1276 0x8144948e7307fa))) (q (q (w 0x25744894063895e 0xf0c059806300eb 0xc242ff40638036 0x11ac5908a24822f) (w 0xb8c00183a90257 0x219408b82a1161e 0x39cc15b812303ee 0x211c1e182051252)) (q (w 0x18c483801b0166 0x209c4968075108e 0x185a016c01b005a 0x312a031c5bd0aba) (w 0x2f7401640759b0e 0x263c67f41179012 0x1b5440d823504e2 0x1b544d7841f1b7e))))))) (q (q (q (q (q (q (w 0xada0b0cbdd08c2 0x2f740b081ab97da 0xb6016801b022e 0x188208bc5611b05) (w 0x15dc0b24161864a 0x13fa0e3cad90a6a 0x1b3c35041cb88f2 0x2f5c5508e2b0396)) (q (w 0x72e00f802d0d9e 0x72c0fec3211045 0x7c01686cf17ae 0x114457480048397) (w 0x2a84542839103fe 0x2462002c12f003e 0x9c665387810b66 0x1b0431f83bf096d))) (q (q (w 0xd54154810f0afe 0x1a7c72681e308e2 0xb400f8aa10d42 0xc264ae8776821f) (w 0xc24102895d1079 0x72c016801b021e 0xb400d81aa805b 0x11647ad402d8396)) (q (w 0x6ae15081e2821f 0x1b0a0e5cb0f0701 0x78e02d8b0f0bf2 0x3512184c66b0c7d) (w 0xc7a185c8510b96 0x4940f88867016a 0x1f8c15b820303ee 0x212441488b311d2)))) (q (q (q (w 0x496016801f0036 0xec48a8c910661 0x2124102802d003e 0xb400f81251262) (w 0x19e43198824805b 0x2da01dc26910fe 0x21fc33c803b0542 0x27c201dc02d04d2)) (q (w 0x8d44d1887f00ee 0xb401d892d1b52 0x2de36689c48077 0xec550820d1789) (w 0x4964128845003e 0x2a8409286cb0355 0x21820d5c03b003e 0x8365fc8bfb0b66))) (q (q (w 0x21fc1338dc5040a 0x1a84238869f0356 0x7c550802d0d96 0x7f218fc03b024a) (w 0xb40928b7f1c0a 0xc7c00f803b1542 0x1ac07a403b8356 0xb5c07f412581f2)) (q (w 0x2d0c0a380028357 0x5ec2f982a912e6 0x1b642578da113f6 0x2b5c51d8878863f) (w 0x2dcc101886f0176 0xcc6016826903e2 0x3ca43608ad916ad 0x62c013849105f6))))) (q (q (q (q (w 0x28a458384a1031a 0x325c3bc871d017e 0xd163228b730e06 0x39b430e8b5710f5) (w 0x1a240af8939074a 0x32dc27c8f4f0b1e 0x20c5478879068a 0x21d41d786450662)) (q (w 0x7c443e86d9063e 0x2cc41682050406 0x21ac3e48af70786 0xb4319826910de) (w 0x57e01682b50076 0x29e41988c711195 0x363c097820310de 0xc7e016826903e2))) (q (q (w 0x1d7a198c1d71195 0x1c6c65b84970b2a 0x1e3c3c682dd0e0a 0x2c7407f83cd0f22) (w 0x8146c7818d004e 0x6aa1a2c1f108b6 0x1c6c1d78a810f1a 0xd1405f81d70662)) (q (w 0xc7c0418a8f10f2 0x116c1028b7303e2 0x57c1018877025e 0x1f24435886f105a) (w 0xb43198af704d2 0x60c171812a82bf 0x39cc0e581470752 0x2cc42382051252)))) (q (q (q (w 0x57c0168af70786 0x1bfc76f412b8c66 0xe643c8878f0e0a 0x75c63884590992) (w 0x80c1028943078e 0x29c400d81f116e6 0x31fa0d5c12f0176 0x1c6c3888771049a)) (q (w 0x26fc04f8c9718de 0x2ec0d583af0c8a 0x7c45b9820314e2 0x59c4b341ab825e) (w 0x143c0e281570b1e 0xf2c07e81eb1726 0x232c228845908a6 0xe1a07ec3c30662))) (q (q (w 0x84465b84f919b2 0x1c6c38e87a90e06 0x114c1e581c48397 0x8440b242e388b2) (w 0x1e4468287050336 0xd645c983990a22 0x131c26583cd092e 0x9c58e81cb05c6)) (q (w 0x16ba0c6c18d0316 0x32dc33487a91e52 0x325c3d5871b02d6 0x3f41d786451b2a) (w 0x2a3c48e818d017e 0x2dcc0f881ab0106 0x4bc42382050406 0xab4059812b1226)))))) (q (q (q (q (q (w 0xb457b81b30076 0x22043f088b111ca 0x30aa095c63302be 0xa8436c86c30bde) (w 0x294a0afc8091b7e 0x363c411849104a6 0x20240af881d040a 0x4ac41382a104c6)) (q (w 0x66e134880c82bf 0xb4095815f104e 0x8bc0ab8e7a8257 0x1640f08a6509d2) (w 0x257c0e4821500aa 0x81443e85c514ce 0xe467282ad0166 0x19d470b882d0336))) (q (q (w 0x4ac33c8af70076 0x55a0afc02d04d2 0x1f407c80f308f6 0x1640f08a65045e) (w 0x257c0e4821500aa 0x24a42e2803914ce 0x289433c82ad040a 0x211c55d86770cea)) (q (w 0x19e457b815f104e 0x4ae01680b30256 0x1ddc3508efd0d3d 0xa8431980d482bf) (w 0xc84095801f1542 0x4ac00f8aa10c66 0x21f4133886081ab 0x83413389348397)))) (q (q (q (w 0x3a4c34f84710b66 0x31b478e42538d9a 0x7c550856b0b72 0xd64559431f98ea) (w 0x132c1e680bf021a 0x2c74768818d098e 0x59c48c81f105c6 0x21410f8a8f0406)) (q (w 0x72c13381ab0106 0x22b446e87dd1086 0xec0af825310fa 0x133406a8aa10d02) (w 0xee00f812b005a 0x311c126815b04b1 0x1c5438b81070e06 0x36c4005802912d6))) (q (q (w 0x20fc35180050b1e 0xc7c1aa8e4b08e2 0x6c05d80c11846 0x20d400f8aa11eb2) (w 0x1679e87c51062 0x2ddc28884971725 0xb8c26384cb0c12 0x87c5478167107e)) (q (w 0x1f1441a8083010a 0x1d47aa401b9e7a 0xf4441f800b05ae 0xd5431a82111c96) (w 0x6c060831f000a 0x1f141048f3d03ea 0x20b44158f591062 0xec10281ff107a))))) (q (q (q (q (w 0x4ac26680d51542 0x1601682b5003e 0x16a00dc4b501b5 0x7f2014c95f0066) (w 0x7c0958aa1016e 0xb406a800516fe 0x361c3c780fe800b 0x1a2c65b8bdb0c5a)) (q (w 0x1445987e31b6e 0xee102845b003e 0x35dc1a28331017d 0xec2ca85a518da) (w 0x39241018d8f03e2 0x244547891f1092 0x2ff448a812f08b6 0x1f8c016826d10ce))) (q (q (w 0x7c00288b311d2 0x140fb88488077 0x11c44d94075803e 0x3d640488bfd050e) (w 0x24c44fa807510ce 0x7c15680b30076 0x1400f8829000a 0x7c00281808077)) (q (w 0x3244102884880eb 0x24c4550860d097a 0xb401d888304d2 0xc7a06ac01f000a) (w 0x3d642388dff05b2 0x3b4c228812f0996 0x99c43380750c9a 0x35448a8aa1055a)))) (q (q (q (w 0x20a442481f10406 0xec44182691262 0x36e00f8005005a 0xf3407e82dd1aed) (w 0x59c0c68b1d017e 0x20c547821f123e 0x2cc10181f101b6 0x180445988e90fc6)) (q (w 0x11c46ff856b0df6 0x21242638b731eb2 0x193476984511052 0x1834156826710ce) (w 0x220c13489311542 0x2454097802d0076 0x1d400f800501aa 0x7e1518dfa800b))) (q (q (w 0x39d2016c66d1cd1 0x3864692403b9c56 0x39e435385bb005a 0x35673f8f2c80eb) (w 0x3b2a06dc0051071 0x100418140fd812a 0x4ae2cd88f081ff 0x1a7a0afc3b906a9)) (q (w 0x179a0c0cf591bd2 0x370a0c6c37f1c62 0x8c411441ab8206 0x1e7c119842c8397) (w 0x147417741f5843a 0x255a0fec34b0cee 0x82625b844706a6 0x1b22126c677089d))))))))) (q (q (q (q (q (q (q (q (w 0x88c33a863f0b0a 0x353a129c9b506aa 0x394c28882d3142a 0x59c04d88430f4a) (w 0x34c212cc83f12d2 0x114457042878cea 0x18fc74a882d0cb2 0x36ea15acaed1cd6)) (q (w 0x163c01442d988de 0x5dc11280ad030a 0x3a54169854b0a2a 0x13cc31c82d907c2) (w 0x9642f78557056a 0x184c423882f107e 0xa1c4b481670136 0x55c06f812484b3))) (q (q (w 0x2fda00dc3550036 0x19dc5768b9f040a 0x3a54172801b0c72 0x964743828707c2) (w 0x2af4119809b0c26 0x10b46804259850e 0x1a8c3df801a856b 0xad412c866d0906)) (q (w 0x8cc04d8613050e 0x1a8a12ccabd046a 0xb6633684830612 0x117422a861b1a15) (w 0x1a3c102820303e2 0xc263308269190a 0x21ec18fc9cf10f1 0xcc65c888928643)))) (q (q (q (w 0x248a184c3210612 0x2102190c91d139e 0x273c3ff43459dfe 0xc841a283090ffa) (w 0xc242898ca48613 0x16142c5856b0f76 0x18fc00d84f30cd6 0x5dc0d982d302ce)) (q (w 0xc8c19282e50ae2 0x26c30983dd07c2 0xb644b48abd0466 0x824129401b84b2) (w 0x3b412c809b00a6 0x2af400d848108de 0xaa408a8d148037 0x6c0ab405980b2))) (q (q (w 0x2af4119861300b2 0x8d411982b504b2 0x26d200dc09b157a 0x8d404d8aeb01da) (w 0xa9c49d82230466 0x3b64af817680b3 0x3b54177834d06da 0x16615382a100b2)) (q (w 0x120c24081430df9 0x5da0a1c6c90d8a 0x2aec4b482531662 0x18fc2c5857f0136) (w 0x11bc1aa83bb0cea 0x11dc0a142098902 0x12dc104414388de 0x2d92104c46f08ee))))) (q (q (q (q (w 0x12041aa82090776 0x11bc6be420988de 0x47c4da42538902 0x8241548143023a) (w 0x26c4d1861304a6 0x15fc2c581c88287 0x26d431f817701de 0xd54057867516ca)) (q (w 0x26c4b48143076e 0x21a20a1c48108de 0x2bdc44d884d04d6 0x94e58786c88413) (w 0x37c25b83550b0a 0x3ec01985710c7e 0x26c00d80ad01ea 0x10b41728c150286))) (q (q (w 0x26c1f0823507ba 0x6e11983bb0286 0x5dc0ab80550051 0x50c309809b01f6) (w 0x7dc4a542598466 0x1efc12c821e8553 0x3b5417780ad069a 0x26c1f083dd0802)) (q (w 0x6c1db86e10286 0x9662098d908037 0x134c02d8d6f045d 0x1f40a3805909c6) (w 0x3b5405680f901f6 0x26c1dd83e11b12 0x6c4b482590286 0x2bc25681f48037)))) (q (q (q (w 0x7f406f89b5049a 0xf7474b82e91cfe 0x50c04d83bb07c2 0x57c67d401b8036) (w 0x25a404d846316f6 0x50e02a81b080b3 0x57e04d801b0435 0x224c426816f105d)) (q (w 0x334406e801e83eb 0x24044401f8cf2 0x3c62004c0bb017e 0x100c18041fd8126) (w 0x6b40f08262849b 0x6b631c8503035e 0x264a0d7caa11751 0x1074684425998fa))) (q (q (w 0x23ec0028806856b 0x65c3f642d98976 0x61e11a81868613 0x3912190c4830d49) (w 0x1fda192c1450346 0x3b740f743458cae 0xd0a0f7c45508ba 0x3a821a1c5c10b66)) (q (w 0x2bd43588a2f0c0a 0xe0632d84bb0c82 0xe021c2c67b0c7d 0x20621c3c27b04d2) (w 0x197439643c78122 0xf4e1038c5e87a3 0x203a1f8c67b1515 0x16cc7b143fd97ba)))))) (q (q (q (q (q (w 0xb8c5434403901e 0x23f220ece491da2 0x1d44cb442f8802 0x17bc57740758ab6) (w 0x176c0bf85388887 0x22545c18892888f 0x2e844264461905e 0x21744e7885e892f)) (q (w 0x129e33a85f68943 0x279225ac66d140d 0x17bc52044cd8ac2 0x239a274c6ed0aaa) (w 0xee0ac803b0cde 0x36640238e130f09 0x5661fe8898808f 0xcc2277cd4f0a21))) (q (q (w 0x364c28b433199b6 0x224c0fa85a709de 0x57c44e44ff8366 0x14e60d58af50a3b) (w 0x14e42b8c6410a39 0x114479882248a73 0x22745178b390412 0x26c44d8abb0036)) (q (w 0x115429c899e8aef 0x6c44e8b011766 0x2aec0dd81f903da 0x9c3e58889110a) (w 0x13fc2bb85ab0b32 0x6cc1dd87ed0136 0x14e6443889b032e 0x168c509855d112d)))) (q (q (q (w 0x2ce428e45778b1e 0x11bc5cf85030aee 0xba41f084510902 0x14e427f809b1136) (w 0x13fe44d809b0776 0x147628b8d931671 0xf741f0832302c1 0x155c2f4861882c3)) (q (w 0xa040968e808a73 0x10bc4478bc712fa 0x2e7c29c833105a6 0x584228848108de) (w 0x26c3e58885060e 0x58644b857118a2 0x9413a8bb315e9 0x5e40e882f5045e))) (q (q (w 0x10b40c780af1456 0x5844438d01004e 0x163c2cd85950b4a 0x6c44e86f70a3a) (w 0x5d433088931576 0xeec10f886902ce 0x15c427f884d03fa 0x221404d81970fda)) (q (w 0x226c25e864d0f96 0x12fc16b85b6804b 0x2ecc0938d8c82c3 0x1ac2198c45b1d02) (w 0x335419881d503a6 0x12fc1e8859b02c2 0x1fb466388931c92 0x2274320865b032e))))) (q (q (q (q (w 0x116c3e58889110a 0xcc644d8025111a 0x2e46118a971b2d 0x64205cc4c50996) (w 0x1c8c0b2821104de 0xe643c8878f0e0a 0x73c0e8818f0172 0x12e22d8cd50096)) (q (w 0x1c6c3c9812718f1 0x12c10787510eaa 0x16dc285850d19aa 0x22143f68a0b08b6) (w 0x223444d87cb1112 0xcc435381b3004a 0x259458789848097 0x221c198804b0173))) (q (q (w 0x21453b404b912e 0x2e416f87ed02cb 0x2e6012888d02e2 0x165405c85a50095) (w 0xcc444d88971416 0x166c505404b910e 0x21a025c89b0096 0x582043c45b0166)) (q (w 0x1fb44e48e490d0a 0x12c6638893010e 0x22343e58889110a 0x21a2025c89b004a) (w 0x2274043c6610dc2 0x116c0dd8b5f0d1e 0x12c4268025111a 0x21c5aa404b9136)))) (q (q (q (w 0x223422d8b39113a 0x96025889b004a 0x296a025c74107d1 0x3ea043c5a702de) (w 0xa844c240b99746 0x73e78087fe8323 0x2082198c895000a 0xcc4479842f82be)) (q (w 0xd5c5d944ff924a 0xd5410181d5145a 0x19bc13d86b10d66 0x3b4c43d86590ce2) (w 0x245c0bb82d31e32 0x120c10f8f3307c2 0x1a9c0cb88ab0fb6 0x23cc1dd80951082))) (q (q (w 0x248427f8641000e 0x14e644a84bd179a 0x3fe51580ff11d5 0x7ba29cc5391041) (w 0x240442f897d04da 0x22ac3ed8e7103fa 0x1ffc09784bd11b2 0x208443d809b112a)) (q (w 0x23cc29c8923070e 0x13fc3208007032e 0x2f3449088ab097a 0x26644104007912a) (w 0x1a9427180fa89ff 0x37341c382488a73 0x3b541b685391246 0x208423b83e105de))))))) (q (q (q (q (q (q (w 0x23cc45584ff0826 0x1c4868917000a 0x23cc1dd8095124a 0x1e44a81cf000a) (w 0x210454781f710bd 0x144798095000e 0x1e2178895039e 0x1e003833111e5)) (q (w 0x298a063c08d018d 0x8c45a941cf813a 0x324c11889548493 0x37746494007800e) (w 0x10be34086968663 0x302206c40d0ca5 0x11541c744ff9562 0x1ab42ea84c70992))) (q (q (w 0xd2613583488a73 0x15c62d3816f09dd 0x15de32f84550d15 0xf22c1c6cd13b5) (w 0xf722c2c34b01c2 0x7222c5c3b7080a 0x51419281a301d6 0x166677d80f48b1b)) (q (w 0x16b633986e30d41 0x37922dfc45b13a1 0x1b4436245db8d96 0xd222fbc66d052e) (w 0x143e643498cc2 0x17fe2488af48bf3 0x132a306c59b0c15 0x1840c74611825a)))) (q (q (q (w 0x18ce3b1826e80c3 0x185a31ac457079d 0x263400346578b62 0x15562aa80068cd3) (w 0xc0a2a7c54f000d 0x14b42b143038a5a 0xc1629683048ac7 0x1a280c501000d)) (q (w 0x14f400345058a0a 0x15062a080068a7b 0x1a29dc53b000d 0x151400345ef8bde) (w 0x15262a480068a8b 0x1a2a3c547000d 0x1534003454b8a96 0x155e2ab80068a9b))) (q (q (w 0x1a2a9c553000d 0x14b42b345598ab2 0x15462a880068acf 0x1a2b2c52d0ac9) (w 0x17c400345e98bd2 0xbfe17f80068be3 0x1a0c2c185000d 0x292c00343f987f2)) (q (w 0x1a1629689548cd7 0x1a34bcb23000d 0x149c00346bb96f2 0x1af660d80068a4f) (w 0x1a37fc949000d 0x301c00340a98152 0x1c4e57f80068e0f 0x1a38acd9f000d))))) (q (q (q (q (w 0x2a94003471793be 0x1c8e6d380068e3f 0x1a395ccbd000d 0x28d4003472d96c2) (w 0x58e0b180068e83 0x1a3a2ca39000d 0x884003475191c6 0x1d5673e80068443)) (q (w 0x1a3b4ce77000d 0x17d4003476b95da 0x1db659980068beb 0x1a3b8c52d1c3d) (w 0x3b14003440f881e 0x1dfe76380068eef 0x1a3c0cb8f000d 0x2774003479397aa))) (q (q (w 0xf561ea80068f3f 0x1a3d2cecd000d 0x292400347af96fa 0x78e0f180068f93) (w 0x12823e6c52d17dd 0xa1c00344a18a5a 0x13a62748006850f 0x11820c3c52d030d)) (q (w 0x2e3400344618a5a 0x1e22180068fab 0x3fa221c52d0a0d 0x190425d40ff8a5a) (w 0x14b620083f48a0f 0x1f6e24e8c5d098d 0x23d200ac0151461 0x116c349412b8256)))) (q (q (q (w 0x1f7e04a87be8fbb 0x162a3fac1b7031d 0x8fc55d458b8132 0x8ee11d86688fff) (w 0xb22410c2f51571 0xa4c09e4841846e 0x39aa09ec8410582 0x1be2221c7bb0886)) (q (w 0x6ec28b46f990aa 0x217e20083f88f77 0x32243dc5ef0d81 0x65c3fd40c9880a) (w 0x18fa44ac8ef000a 0x120c40e48a58a02 0x19c432448ab9226 0x144c27987770c7e))) (q (q (w 0x22ac1f082d3139e 0x87c0b38ca50776 0x244c44a833b012a 0x1a8c07f83d49157) (w 0x77a07fc5c3016e 0xd5407382ab03c2 0x19b4338866f0ce6 0x5e4117811b01fe)) (q (w 0x2bc4de818f1cae 0x5d41dd8d01085a 0xab4326821f02ce 0x9c489833b10b6) (w 0x23bc41e88ab117a 0x2540cb87fb000a 0x65c3fd800511de 0x3fe11e8e4681cf)))))) (q (q (q (q (q (w 0x20740738c891121 0x46e2a78a5881cf 0x24420efcaa902ee 0x3942155c0e70ffe) (w 0xaac40e43d582ee 0x1ffe0b78b988557 0x1a7c754846d1129 0x24540d984b51c9e)) (q (w 0x12ec54689131542 0x39c48882ab1122 0x22ac3ff885a9157 0x3ce421288bd121e) (w 0x143fd84bb151a 0x39c48882ab1122 0x109648588ef107a 0x11b42be8cbb0bb5))) (q (q (w 0x2a8425a869f10aa 0x2a342128913122a 0x244415588910976 0x3f4477442581ce) (w 0x2a842128e05000a 0xaac44884bb1226 0x22f207ec0e71222 0x13343c088ef1862)) (q (w 0x3f43fd8241056a 0x381441e885b02de 0x2a8448a890b084a 0x224425d8a8d1226) (w 0x3f607389110556 0x2a3407e80cb0475 0x244415588910976 0x264c40e40fd81ce)))) (q (q (q (w 0x3f43fd800511de 0x39c25d8911151a 0x39e15588911226 0x1b0a07ec2e911f9) (w 0xda41aa423b8bde 0xad625385f30557 0xa6a212cd9d0e81 0x52e76c82c10296)) (q (w 0x324a25ac0dd0f65 0xee46f244cd99f2 0x8a22edc63b076e 0xa4c5e8474197a2) (w 0x224419d885a8f03 0x7f60fe833b899a 0x49609289e301e9 0xc942e285b51d1d))) (q (q (w 0x16622c6c33b0b1a 0x1b6c0a5459981ba 0x1de4635414b847a 0x8c444847ff82fa) (w 0x1b6c017800510b7 0x1fec0028891103a 0xe4764402f91de 0xa3c79048ab8676)) (q (w 0x121a456c33b0066 0x22b407980fb01c2 0x1a042c68cf91156 0x1636448881d01ce) (w 0xafc14982950051 0x2c1459c858f0462 0x20f4340800308a2 0x163419d8891103a))))) (q (q (q (q (w 0x23bc3fd800501ce 0x34ac5328228852b 0x3c464942298676 0x514149822901e3) (w 0x33bc4858231103a 0x722114c33b0366 0x8a42da81a501e2 0x6cc677890b09ea)) (q (w 0x207414a81450676 0x1fec002858d1122 0xbe017891511de 0xbc078cbe31221) (w 0x1fec002858c805f 0x1b6c3a441a591de 0x144488295122a 0x29aa114c8ef0ff6))) (q (q (w 0x187445e890b0712 0xad42e285570a9e 0x1d14253867706aa 0x224441e86db0532) (w 0xa562f8833b000a 0x1ac20b0cb7302c1 0x142c2f28637048e 0xf245808b3907a2)) (q (w 0x361c2db87b10796 0x190433084bf18ae 0x61411882268533 0x242a113c0bb013a) (w 0x2dcc113829902c6 0x5140e68295122a 0x229c3eb82290246 0x1804073883d11a2)))) (q (q (q (w 0x1fec0028891103a 0x21dc017833b11de 0x402017c0f1034a 0xba080c2b703e2) (w 0x114405c402f832e 0x207467c868b028a 0x72c48581850b36 0x19841188297130e)) (q (w 0x2244017890f01ce 0x15ea05cc33b112a 0x18dc646824b0ba6 0x1a2c2878c0308ae) (w 0x397c5288771196e 0x1f5c284859b09ea 0x33c432188d1114e 0xbc48788ef107a))) (q (q (w 0x1fea0d2c0e70cc2 0x89e47780050466 0x2fac1138cef1121 0x244405c81a51216) (w 0x2e619d81b317c6 0x6f44488b2d0675 0x2454477802f121e 0x313c00141a58172)) (q (w 0x166c59c84510462 0x1bcc40e81a51216 0x91441e8be31222 0x6f444880e70d02) (w 0xbc48780b9122a 0x20720d2c0b311de 0x6943fd823d1a66 0x2e448a81bd1122)))))))) (q (q (q (q (q (q (w 0x2e6017890f11de 0xb240a2828d0581 0x21dc0de8891103a 0x1a0432686f30172) (w 0x23bc017890f0d4e 0x6f442d41a581ce 0x694017890f11de 0x12d448a41a581e2)) (q (w 0x207405c8877034a 0x1fec5a3833a844f 0x23bc1138891000a 0x229c3eb87d08453) (w 0x166c477883d11a2 0x242c073802f121e 0x22c579402f8452 0xcec0178451103a))) (q (q (w 0x2e443b81a5122a 0x89c44880050ff6 0x324c448402f91de 0x22e01780950b26) (w 0x2e640e81fd10ed 0x224401780e704d2 0x7f60d98d12834b 0x1a3c13486131121)) (q (w 0x114477d88770cc2 0x273c16983bb07c2 0x207404d80e702ce 0x26c10f802f0676) (w 0x26c0fe802f103a 0x7f6017833b103a 0x22c48781630675 0x33e450f422783fa)))) (q (q (q (w 0x245400d8bec8453 0x8bc13a8381056e 0xeec680842d015e 0x59c0d2818f02f2) (w 0xbc453821b043e 0x9c3268cf903fa 0x22f411387fb107a 0x6e07880e71122)) (q (w 0xf7a0d2c4cd0452 0x66c4e84229862e 0x1144003815f10ee 0x17bc2ed82211d2a) (w 0x243c0d28557005e 0x86c07381fd0116 0x2e2003ccf91122 0x1c48a8387032e))) (q (q (w 0x7f401788a71122 0x8a2003c4cd01ce 0x7940d840b9863a 0x382436481c913fe) (w 0xf741ef8e87087a 0x17bc67c802f0676 0x6960fe808b121e 0xc8c1f0843d04a5)) (q (w 0x152c31c8355034a 0xe7c05c876b0d76 0x17bc0178615074e 0x243c00381fd0aae) (w 0x87a05cccf90116 0x1dac0d2c4f31a52 0x3a54743881c8363 0x186c2c785b50362))))) (q (q (q (q (w 0x242c017833b0172 0x155c2f7822719f2 0xeec045890f03fa 0x243c36d801b005e) (w 0x33e450f80070116 0x153430785488037 0x144c18884f305ea 0x6c64986f6805f)) (q (w 0x33e40738681000e 0x2c02003c0f10c9a 0x290c6ff401b83de 0x156c23f846d07ae) (w 0x193a045cf3b19fa 0x14ca05cc71f049a 0xfa2073c37b06fe 0x2322078c37d06f6))) (q (q (w 0x18c407341b1800a 0x9c18941e587d2 0x7f61bd837903df 0x89e1bd83791af1) (w 0x1bbc47484bb1111 0x1312114c8e10daa 0xde4211800708b6 0x574474424b86fa)) (q (w 0x94e22d8cec849b 0x1934114c229000e 0xa5620f8006851b 0x3164262865911ad) (w 0xde4673858f02ba 0x6c43f9429986fa 0xc4617f8548856b 0x18ec33786710df1)))) (q (q (q (w 0xc762fc88c8862f 0x196433686af11d1 0x1a191c37d06fe 0x1ba4003433b8826) (w 0xf5e36a8006874f 0x1a0a4c149000d 0x10240034413882a 0x105636e80068813)) (q (w 0x1a20fc6ef000d 0x1b9400344a78d9e 0x108e2118006896b 0x1a23ac475000d) (w 0x13640034417882e 0x13663788006899b 0x1a23ec47d000d 0x11dc0034147828e))) (q (q (w 0x152e36c800688ef 0x1a1cec39d000d 0x11ec003447988f2 0x11ce239800688f7) (w 0x1a1d0c3a1000d 0x12bc00344cf899e 0x12b62568006895f 0x1a26ac4d5000d)) (q (w 0xe9400344d189a2 0x13962728006874b 0x1a1d4c3a9000d 0x135c00344e189c2) (w 0x137626e800689af 0x1a210c421000d 0x102c0034407880e 0x138e27180068817)))))) (q (q (w 0x1a1ffc3ff000d 0x53400344d389a6 0x136e26d8006829b 0x1a233c467000d) (w 0x11ac003446988d2 0x12ae255800688d7 0x1a09fc13f000d 0x53c003413b8276)) (q (w 0x13c62788006829f 0x1a273c4e7000d 0x13b400344eb89d6 0x122e25e848a800f) (w 0x25bc4bd096d 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,66498742336049359281397801),(2,5704785945),(3,9445732885816805687392),(4,1243039678790311958),(10,3173137236947160457220),(12,64878099054599),(13,2576175533992912603913595432312838),(15,1148546560390693021),(18,76169410892577610935042089),(20,71335257271254817191477405),(22,1148557009375502556),(23,5213176005411599956948791559749640),(24,9298239946887090839617),(26,529870376669163829950157144080),(27,563001636575420442),(29,9445872512800631988344),(30,8117486221324723634324),(35,119688268210715569393467437),(37,19608181976366106143532830172054077444),(40,14942214005766452543494),(43,136897721466945),(44,9335178527112722817181),(45,11678236816),(48,22542538801169),(49,77380144857962414540955849),(55,972878684850667668),(58,77380661434361470150025429),(67,563005482785415209),(69,633902076238834259811714637950),(71,120960776315033),(80,38387933104198907553398804),(81,152837887868951),(83,122060287959193),(84,106113140916326),(86,115459392512148),(88,118209178165392),(90,20771236167982662500072394989102039046),(91,1148557009979580589),(92,9445854489604150321254),(99,101165808427144),(100,968391030222299284),(101,1253479),(103,16980598988),(106,596757829656321447083443396813),(109,116552594948121),(115,64878099054671),(118,71335257460412598677971084),(120,64877025181775),(126,1031443076219551945),(127,636367678935053050150688596009),(128,15952318138319020976236164723610091526),(132,106113341882412),(135,454916894383251476),(139,1148554810352017592),(141,1139543212245393510),(146,9224362931587671867540),(149,8855464092652247294036),(154,1947346554134476421422183438548998),(155,900763911241384004),(157,88521357631584),(158,140750441873561),(159,106113677910112),(161,128655344099473),(162,106114550341789),(163,88521223315552),(164,106113677893728),(165,140203907358873),(166,106113677860960),(167,106113677795424),(170,1008911880453062808),(172,12885884992),(174,138546988892239),(175,17114505373),(176,170161456236138795050993318619106655805446),(177,132506520494182),(178,3726625146243467386885),(180,463903200232415267),(189,1153061708514549982),(192,77380587633854030900600916),(193,66498742336049359281422377),(194,11745419366),(195,16711327847),(198,311994743918519630106273644550),(200,17114292377),(201,328785314866995220),(202,463922444504834121),(203,153),(204,125908309876820),(205,837755300987019325),(206,405637685338925512727152355381654233358370),(208,4686036006804833181781),(210,124804502749285),(213,34636696854536),(214,1031449120781721754),(215,1139547609687375936),(216,116553534677017),(218,77078245448945237078007958),(222,69826572361793),(226,250091091644622531142235504644),(227,1315889624681984982749707780330470068308721668),(229,12953567398),(231,680083678659026964),(235,53332488216599),(239,1139543209829302374),(241,9445881521093827756134),(242,4353895523839958966342),(245,8117522257818525302908),(247,360328107062009881),(250,1026926279699988517),(254,43435608580121),(256,564532698138107373520033136656),(260,1135012671697289277),(261,193137990638931792108187680774),(262,1139541012483276844),(265,59380809375812),(272,77380661380308925886701670),(274,9224317895593277235348),(275,55531042103369),(276,1157493831764713551),(285,9445881521099398168678),(289,1153058408234492057),(292,14429987006),(293,9187455913947524931663),(294,139654889128015),(295,139654083887169),(296,33854018603831622046941250),(297,68725986992207),(299,58337459770249212190228567),(300,9335011854337782448192),(312,1139541012483276900),(313,138554572243009),(322,193137991266184144307630505990),(323,140203504844902),(324,544987237797503046),(326,1157562001821179983),(327,106115691405456),(330,136903761928288),(332,572022031446188111),(333,140200686117008),(335,1026937271796375576),(340,16106659885),(341,9445818464107075797210),(346,116558433738817),(353,140204444229792),(359,963840147165290563),(364,1144030863786180673),(368,11953868503918762827780),(369,2048763558447101680425225299214340),(380,179226167279687),(381,179227241021511),(382,179227241136199),(383,118210990497894),(384,14362935495),(385,13423403111),(386,14362927207),(388,12885426200),(389,9335119974268909715500),(390,16644219000),(392,8560307181928007909478),(395,1139548708931281097),(398,116556756017217),(399,8412553023771659157540),(400,1153060608667197597),(401,139105066205263),(402,7121285480700766822554),(403,140754468831419),(406,1286297),(407,8560262138234951237701),(408,12953567416),(413,119311307448416),(417,1139543212782215340),(418,954846692409614360),(419,14942340130748496445506),(420,68727060521005),(423,7583948865),(424,108309143920676),(426,15705260236),(431,418878750978547782),(435,1153054011731714253),(436,1153054011731804365),(443,11007107220),(448,38388006918186353922916412),(449,572025879736623149),(450,129207784587451),(451,4686036000755170156603),(455,18445188629502782599727253331441336326),(459,12396644407632368042000),(460,12396716465226405969936),(461,2271867584580155762065474714730502),(462,114912724066400),(464,132505178579040),(466,132505178546272),(467,141304224292960),(468,132505178087520),(469,1080987069898653840),(473,531475889428029510),(474,1837518131762462803),(482,125909316083791),(483,14228299860),(487,50583642480660),(488,68726658211932),(489,2292174755704676234238831446179846),(490,136904500060332),(491,141304358969440),(492,9445872513898533003448),(499,7895737939986469216326),(502,9445818464106941382765),(504,1130529414847176891),(508,7969961829224621981798),(510,16711680064),(511,119311441764448),(513,9335137999114189930560),(515,119311441666144),(516,136903762042976),(517,119311441272928),(518,1153058408234557624),(519,118210990121062),(520,118210252177561),(521,136903762026592),(522,141304358510688),(523,119311307055200),(526,2048763556028991764263686665084934),(527,141303955857504),(528,119310501748832),(529,136903761535072),(530,77380661420846270536753254),(535,636377654011996476981967519785),(540,963835197752254543),(541,16106774593),(543,995415928669397190),(545,1148543263399436391),(547,4353940564782893883433),(560,8412580048120551309357),(561,1139548160047816861),(563,121510733455456),(564,139103053766752),(565,121510732996704),(569,121510330736736),(570,139103053717600),(571,121510330343520),(572,139103053652064),(573,121509793472608),(574,139103053258848),(581,1135028616360591457),(582,130307900006554),(583,1085493419445952713),(587,9335119974268372779052),(592,8412489973376875855908),(595,141304359002208),(596,12913288357382577635358),(597,122610245099616),(598,140202699612256),(599,140202699579488),(600,76776124683528060407390249),(602,141304224686176),(603,1004422578033639521),(604,1144037465621479582),(605,8523808833),(607,563017030409297997),(609,328801260268757017),(614,141302077005920),(615,141302211256416),(616,122610378874976),(617,122610110439520),(618,141302210764896),(619,121510599204960),(620,141303418986592),(621,121510598811744),(622,141302076940384),(623,140204578783436),(624,119311038685280),(625,141301808111712),(626,141301271240800),(627,9445732885817342951520),(628,9408961006403526860902),(629,9445732885817342558304),(631,563009333827960868),(632,9445723876418527690848),(639,1947311891208212450101384301453332),(640,15369789542),(642,15772442726),(643,8523800641),(652,16779067611),(654,527425930801910036836127645732),(655,16980123835),(656,108312969183333),(659,1062975419631042662),(662,8191322759759008440518),(668,1416267480067752079216278738397420345096388614),(669,128108339978342),(670,128108339716198),(671,4300331398031409449139686190055465),(672,131406874599526),(673,72242025639121463094370444),(674,1071984269831225446),(675,1071984269830963302),(676,1044959371652808806),(677,141304358903904),(678,1071980969417031782),(679,132506789388390),(680,136904835899494),(681,128108474212454),(682,136905372803174),(683,132506789159014),(684,136904835670118),(689,1117024664621449319),(690,1080992018976014439),(691,1117020815994978407),(696,563005484932898857),(699,68726725288027),(700,563017030878896187),(705,1148557009375559900),(706,8117553783566478057620),(709,120960709206169),(716,7859155243649081778324),(720,140754468946013),(726,1139547609687924923),(731,20771236167982662869043316256166428676),(735,563003285440004155),(747,37480611550194927575646228),(752,83567246155800),(754,13503521126143666995246),(755,13503584177088541573166),(756,132507192090726),(758,68725651284027),(759,140203907735654),(760,132507191599206),(762,1153061708111552614),(763,140204712902849),(764,116556756066369),(765,1135028615890567264),(766,1144046262788374702),(767,1004372544281559102),(771,139103389049016),(774,563012083211083856),(776,436899746758729745),(777,14295769245),(787,138546988908609),(788,15369674925),(793,1801475039414403116),(794,68725584338964),(804,1053962173867958469),(810,1121523864859893944),(811,77380144857965714686648528),(820,1153058409173942374),(821,1031441426146426982),(834,12349251687),(835,4612235519711112863829),(843,9445881516149381341286),(852,16711975012),(858,69826371108926),(859,4462655055600683461754910040096809),(861,1148547113166618726),(862,1062975419899781222),(880,17114292381),(885,129207985914043),(892,76473192148755271688798409),(895,118761685852262),(896,14352044320389790793794),(897,1769950939722072068),(898,1787965338231554052),(899,574472487223247164059731812434),(900,1805979736741036036),(901,14794766178158820032578),(902,14610172612439680614406),(903,1842008533760000004),(904,15089787958356128956422),(905,1148550411500175462),(906,9445881521099397914726),(907,1139543212245418086),(908,633898146602663648769634418861),(909,14351918195407746891782),(910,14462598659850004201478),(912,14794640053176776130566),(913,1085496718383169638),(914,160631556160955848766570368327061680029702),(915,3252501),(917,1085496717242605670),(918,8781695138458540515430),(920,3350807),(921,3219739),(923,563003285440045115),(924,1085497817693896828),(925,3318049),(926,12886245440),(927,3252517),(928,104465954095207),(929,14899937495),(931,1343645),(933,3285291),(935,4501537039771236974642),(936,1085496715363328102),(938,1148555360107765862),(939,1062975421309026477),(940,3219781),(941,3219821),(942,1157564200911495232),(943,14499618272979467206722),(947,3350845),(948,9408924963313058062438),(949,9408924969360372056166),(950,1153061708111528038),(951,7859015606219693621292),(953,3252551),(954,3252549),(955,139103993217126),(957,3285329),(958,3285319),(959,102816082477158),(960,106115691241575),(961,277332120402588647808542720046),(962,14610298737421724516418),(963,262472305979671137239970709570),(964,3285359),(965,15053020595190753755202),(969,628948804444712786571789123686),(970,65894279507321682803384404),(972,14698373290),(975,1139536613296414822),(978,633901773896662856316933963878),(979,954857684640210985),(981,4501537034272000925731),(983,1153058409979510886),(985,140200686084250),(986,140200686084266),(989,454900949853773860),(990,14698397883),(991,1067470223769706644),(996,1085496718383431782),(998,1080995318114664551),(1002,1153058409979248742),(1005,4686022498754461663263),(1006,563009333559468092),(1007,130306423800013),(1018,274744319032999944),(1023,970580657911887446313049333795),(1035,128657491853468),(1040,109414628007944),(1051,1139547610761666747),(1056,140750441676953),(1066,139103926198485),(1071,7933059333877948137574),(1080,1135035763789889620),(1085,9445881521099398430822),(1087,12483231802),(1093,53332622811168),(1104,9298190421031528144920),(1106,137454323122278),(1115,10201530392),(1125,3173191286739758669840),(1127,124809335472341),(1133,101553901355202207348424720),(1135,141300197499030),(1150,118761551708356),(1177,8449599696438547857609),(1179,535983887169003593),(1182,8707723493135684427916),(1186,68726724984891),(1187,262470492037476332791580901380),(1190,9445872493555486244908),(1191,17181909224),(1192,999919528229519510),(1193,12349390997),(1196,12349391001),(1198,436884902144081945),(1199,8707917147369972801676),(1200,6788964824610383765577),(1201,1085495068914892973),(1204,14295531677),(1206,120960776315028),(1207,999917878962200774),(1208,7379562389336584855597),(1210,71637267486846572931096724),(1211,1139548160517644445),(1212,1745060),(1213,16779067605),(1214,572010485164728352),(1215,139103389237435),(1216,12752191643),(1217,14295695513),(1219,15369437357),(1220,1745080),(1221,972895731307823254),(1223,1153058409979617464),(1224,140204713017537),(1225,1153060607123234942),(1226,8117526774615312072845),(1227,1153058409979617496),(1229,972895731307413573),(1230,454910294360227845),(1231,2150158270771006118235229424582662),(1232,1153058408234655928),(1233,2039956),(1234,16779067541),(1235,105564659916841),(1236,12349374617),(1237,94568201068568),(1238,71637267518373420261245076),(1239,17181909208),(1240,101715093749800),(1241,981896881503576221),(1242,117108324352148),(1243,1022438076189417668),(1244,1153060609606852781),(1245,1507352),(1246,14295449750),(1247,47834460618772),(1248,136904768561305),(1249,990912329042010260),(1251,7859258844033569865876),(1252,4612140935321771122748),(1253,101165875511440),(1254,1153061709118554305),(1255,56631627382820),(1256,68725651243067),(1257,1031443076219478164),(1265,1126002721985609872),(1267,1148557009912398040),(1268,106115422945430),(1269,9445872513900143747292),(1270,1139548708125474840),(1271,1153058409979510985),(1273,14227767320),(1275,1139529467410686109),(1280,17181450400),(1282,1135009365041324077),(1284,137451504263341),(1287,10469515309),(1288,572019282331623504),(1289,8707908163813708046537),(1291,1053968221517455557),(1295,1253524),(1296,9482765981148183789652),(1297,69825297104947),(1298,1135035763589218428),(1299,40136872591377),(1300,544987237797502998),(1302,61030076817476),(1303,69827377856572),(1305,59380540940324),(1313,1085496718383685828),(1314,990912329042010308),(1315,88515048620092),(1318,120960574963908),(1319,8449599696438547857613),(1320,563017031214735420),(1321,140203706269883),(1322,311984466277949301900057903110),(1323,1121528813735911608),(1325,563009333827698724),(1326,12349440044),(1327,4169401049959085973529),(1328,4612172462718655627300),(1329,328785314464317460),(1330,128655344099495),(1334,1139547610761887937),(1336,328785314934104084),(1337,454914145604149268),(1338,454911396825079828),(1339,454910296172298260),(1341,486444290798067748),(1342,59380540940356),(1343,9445872497404179644460),(1344,50583374045252),(1345,14429913254),(1347,454910296507842580),(1348,2039972),(1351,15369347220),(1352,1581209),(1354,1581095),(1355,50583374045204),(1356,1153060609002528941),(1357,120960574849172),(1358,139104932921537),(1360,16980598910),(1363,120957017759884),(1364,1581220),(1365,125908578640073),(1366,1153058407294894229),(1367,1139523417277759645),(1370,2039961),(1373,1507485),(1374,14295695517),(1375,531485236082286662),(1376,4685981958111746515017),(1377,16711663766),(1378,120960776315090),(1379,139652272136318),(1380,463926292795432998),(1381,138546787131437),(1383,1031448570488528965),(1384,486445391383535689),(1385,129205167038618),(1386,67626139820052),(1389,68726725025851),(1390,10805772425),(1391,17614096571487847502423012084151386128),(1392,563017029805154363),(1393,9482743415871583944800),(1394,990910129817329812),(1395,9335020892328396300436),(1396,139104999932013),(1399,140754603065531),(1400,16107044888),(1402,572025880072405054),(1406,534855084482157975776111304724),(1408,69827377725500),(1409,75319298277412),(1411,531472590490353686),(1412,67626139820100),(1413,563000536661000252),(1414,1148550412104351937),(1415,17114325136),(1418,12953575568),(1419,8560284664479895593158),(1420,680108421227929682),(1421,9445818460807668383952),(1422,454910297178931221),(1423,8560262142083443769353),(1426,1153061705292931232),(1427,9445818464105129156753),(1428,8117409660680814100604),(1434,3726656680788855390229),(1435,2576128491667288936085706539925510),(1436,69827377856604),(1437,129205368479917),(1440,7969822190145295818900),(1442,999917878962077849),(1446,121509256011858),(1447,563005485335814212),(1449,14429962424),(1450,563017030879158357),(1452,172882219932000291958871435740503964106758),(1453,454910296508121096),(1457,572019281996062758),(1461,981896881705017517),(1462,486444291267928132),(1465,382828510462550021),(1466,1130524467246309524),(1472,3763523139640452431888),(1473,486445391383207977),(1475,2576175533691123951939647688900653),(1476,140754468700379),(1477,303125),(1481,30529029805962833669701636),(1483,1153058409979502793),(1486,81370639253572),(1487,1053962173263904832),(1490,140754200043680),(1491,119688341966159519812812806),(1493,1139548708125802560),(1494,9445872497405522714708),(1495,3800295016303744548899),(1496,436871705521192977),(1497,2576128492272046993798200480104454),(1498,9445872512799222374520),(1499,1153060609002799277),(1502,3763460089245669244944),(1503,10201767960),(1507,572024229395619902),(1508,16779067607),(1509,123314344747336099095494722),(1511,2039911),(1512,11678310503),(1516,2576128492272047016320048250077190),(1517,486444291267928137),(1518,2039965),(1519,828721711842762825),(1520,572019281995767867),(1522,572010484828979259),(1524,572024230268117079),(1528,486444291670253609),(1529,572010484829003835),(1530,22542471659545),(1531,1080992568060772464),(1535,2271892346101135253292025345753104),(1536,563005485335552041),(1540,1677885447),(1541,855775190813188104),(1542,855705371824824328),(1543,1080980464439140393),(1546,15302230164),(1547,71335257356829807248515217),(1548,16644579448),(1550,16643981376),(1551,15302402220),(1552,572022027821768727),(1553,53332421550100),(1554,62129588445220),(1556,572024230469492830),(1559,16912654460),(1560,463926292661215268),(1562,463918595274473480),(1563,4686022498754260115515),(1567,128657491853352),(1568,983080),(1569,563012082606809147),(1570,5192893616968946859717265602453512),(1571,973055026759360682935169073188),(1572,16711630906),(1574,572022031445876783),(1575,1153027619828277405),(1576,572022030372134943),(1577,1139548709266817108),(1579,302093036623936559932040830997),(1580,69827176611919),(1581,237708063957665923211175526406),(1582,572024230804463647),(1584,572024230804676655),(1585,572010485097603098),(1587,1581093),(1588,7248584771),(1589,98531808194118316653608998),(1593,4686004451915929427988),(1595,1139548160047939757),(1597,1157564205408174192),(1598,1157564200911765568),(1599,53836208575439373411277148594419032068),(1601,1157564199972110415),(1602,292766965087592473),(1604,1581213),(1605,16107708528),(1607,16643981336),(1609,1581204),(1610,14295531673),(1611,1764762774112797123438590556241924),(1612,118780688316700323622207492),(1615,2147688455),(1616,53331616079897),(1617,12953567392),(1621,11141324950),(1623,436900847009046560),(1625,328785315336847385),(1627,59380406231075),(1628,38387305919409498479984711),(1632,9335119974268373172288),(1633,47152018080079915230937104),(1634,1053962173800874068),(1635,15369347229),(1636,140200686059670),(1637,17114341526),(1638,17114341542),(1640,137451705688221),(1641,524328),(1642,53332488167441),(1643,16913014908),(1647,12886122560),(1648,215510050996295),(1651,7584186447),(1652,436884902144081951),(1653,6174711875),(1654,6510313551),(1655,15369510956),(1656,563017031214604365),(1657,866596112242180292797012377630),(1658,7859258841836089974932),(1662,9445872508951536042110),(1664,8412688192243150422164),(1667,1144020416680722476),(1670,628911625031406149846450905118),(1672,137454121836757),(1676,131955623100481),(1678,2271899778577775274351287710793772),(1679,14905473649903042658320),(1680,140754468831467),(1681,140754468692181),(1686,572022031244836955),(1687,1139531116745236628),(1690,2576170576490284032236265043787782),(1691,172882219830605574496700169146098136514566),(1692,990910679707459780),(1693,972895731307806813),(1694,531476438915391558),(1695,8117549279966917795988),(1696,1153060609606901989),(1697,1139543212782600410),(1699,508960090515644448),(1700,572025880072536158),(1701,1745049),(1702,140204444418241),(1706,572019281996062790),(1707,508960090515800137),(1708,572025879736918076),(1710,752166016339730502),(1711,139105067155660),(1713,120960776315037),(1715,990909030103941189),(1716,21103644591356310488466182758950109190),(1717,563009333827960900),(1721,1745089),(1722,2040021),(1723,2150175607069896720337866078683142),(1724,454910296977907782),(1727,980486294547344605760859947068),(1728,68725987041340),(1729,1148554810352271544),(1731,118780098020886115820675078),(1740,68726657876013),(1741,88512363921416),(1745,140754603155649),(1749,436893148548169759),(1750,327704),(1751,59380406312996),(1752,486444290798026772),(1753,68726658211900),(1754,140203907358904),(1759,131951864848425),(1760,574473094970082798742581878982),(1765,130307430449349),(1766,572025878931316781),(1767,139100973129882),(1768,15302041700),(1769,108311895269461),(1771,4686022498754864070703),(1772,572024229798092847),(1774,12752191637),(1775,120960574849175),(1776,12349243429),(1777,12348334101),(1781,572010484829044798),(1783,436889300592893960),(1785,14899929286),(1786,129207918723269),(1787,1153060608667132061),(1788,14698373292),(1791,1144042962843959422),(1792,1153060609606901933),(1797,1117021365079736440),(1799,1053962173263740972),(1800,1139543211641413805),(1801,68725584339004),(1802,1139532215987470420),(1805,1062977070777917636),(1810,172884213632034432662837222096924932440070),(1811,563005485268705340),(1812,14765719765),(1813,1153060609606951147),(1814,120409275457693),(1817,184665178586136593),(1818,436871705521209361),(1819,572024230804963375),(1821,563003285440069652),(1822,125908376985757),(1823,84023923518899137250795537),(1828,454910294360268805),(1830,140754468946125),(1832,16711688356),(1833,563012082606833700),(1834,572025878663061566),(1836,1153060607123480733),(1837,9298276037813899034733),(1838,671105071203450965),(1840,1085480221749362828),(1843,1148550412170936464),(1848,118210050629780),(1855,1053968221517553861),(1856,1416249784221313715604778705854924835998793734),(1857,9372085528807870210174),(1860,1139541013557977306),(1861,128657693253756),(1864,1139539363418030293),(1870,140204712665272),(1873,9224403481030506987717),(1874,563015380873420860),(1877,1153061708313092311),(1878,9150670558376892497964),(1881,9335183035107242082328),(1884,563012082002788397),(1885,12027736550504518942728),(1887,139652339302519),(1889,16711843924),(1893,136904499888276),(1895,572010485164548127),(1898,125357748953229),(1901,572010484829167686),(1902,572010483352567839),(1905,4686017983609291055126),(1909,1153060609002799309),(1910,64877494984711),(1911,900805694293991495),(1912,572024779554152486),(1913,572019281996005414),(1914,38387933023129165653057580),(1917,995412628188012701),(1921,572022030170857531),(1924,572010485097603104),(1926,1139539363417522260),(1927,6510329873),(1928,9335115469570643828884),(1929,4353854987594686259231),(1930,16711983148),(1931,1026939476592099476),(1937,454917444138770437),(1938,9335137999113988702248),(1939,139104060407995),(1941,124259512500411),(1943,21104030014093995831937954097104289798),(1944,9261296970277437530260),(1948,140754200232089),(1950,508960089911697440),(1951,67626743660580),(1956,68916889244808477934780557),(1957,68916889258322026468835528),(1958,139104396091610),(1960,572022030372397118),(1963,1139548159443837101),(1964,1139548158436941981),(1968,140754468700347),(1969,9335106465118758871104),(1971,4353927053985890951215),(1972,83570467545112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x55225cc4bd0971 0x12f41d54155897a 0x13b625e86fc8757 0x109a2c6c4bd0df5) (w 0x12f42164427897a 0x121e25e8486885b 0x55a244c4bd0911 0x12f40a94157897a)) (q (w 0x10a625e842882a7 0x1bca2c9c4bd0ded 0x11d470a44bd897a 0xc628380308ba7) (w 0x18a18bc33b062d 0x1b7c03a4063873e 0xe7e36b8da280eb 0x4f22edc33b0df1))) (q (q (w 0x1d4045413d846e 0x22e1a580d480eb 0x161202cc48300b1 0x17c430f40d588de) (w 0xc8c351458580b6 0x1b9c46e8ce70b1e 0x183e156875d0c82 0x183c30ac45119d9)) (q (w 0x11d4350460f874e 0x1b3e67388dc8c9f 0x1a7c2c786d58b66 0xd5236cc60f0cde) (w 0x1a8472686dd88d2 0x2a8432083228dcb 0x183c36c86e50dd3 0x1bbe30a86a08db3)))) (q (q (q (w 0x183e30786d90dd2 0x19c41aa84791dd5 0x23842ac8a9c8db3 0x10640d8460f8c1e) (w 0x23a44e089e70fe6 0x222447084bb0ab2 0x32843f941b18c1e 0xa2220cc41b0676)) (q (w 0xd22acc37d06f6 0x142ac87f3081e 0xcd4027804d008a 0x22240d8833f067a) (w 0x25446441b18c1e 0x1922378c1b10dd3 0x34bc1dd83df0eee 0x22240d888c90832))) (q (q (w 0xc720d8c6f10c1e 0x153c3e484199cfe 0x2382307c43b0e2e 0x25462c87930c82) (w 0x1a9c08d86671926 0x181c437411b8362 0x1fca08dc5010236 0x46c378c23d03de)) (q (w 0x22d441a837b06f2 0x46e30788890362 0x3162307c6e30cd1 0x199c30788e10c82) (w 0x181e280860710de 0x1c5c20c83bf0eed 0x46c180834f11ba 0xcd419e804d0402))))) (q (q (q (q (w 0x6c419f8045009e 0x222437886068237 0x22d41bd83790236 0xcd419e804d0402) (w 0x6c419f8045009e 0x19c428c411b906a 0x11410085010236 0xcf419a804f009a)) (q (w 0xc8c34f411b867e 0x10663208ce70b1e 0xa663208299074e 0x20d414c82051111) (w 0x114467684b48533 0x21bc2c78f270d3e 0x316431586670a22 0x23740b386410646))) (q (q (w 0xb0214cc11b0532 0x181e500814f162a 0xde42098d791191 0x48c164460f86f6) (w 0x8fc329860f0992 0x238425d88890dc6 0x22d41be83790532 0x1ba214cc11b0362)) (q (w 0xdec1bc830f05ae 0x87c08d81b1116a 0x1e94367411b8532 0x23a4336869f0b1e) (w 0x232411382010236 0xcf402681b1116a 0xcfc022804f066a 0x1b3421d875c8363)))) (q (q (q (w 0x46c47481b10533 0x46c14c88e88363 0x11b436a83548533 0x393434f86a10b1e) (w 0x23a433681b10532 0x143f9411b8236 0x104c4d741b19112 0x10ee25780348533)) (q (w 0x192c1be837b03c9 0x183e466811b03cb 0x39a334cd3d1191 0x39c08d46cf89ea) (w 0x232236ac62b0c46 0x268446a86e9844e 0x1b7c5cb88b5131e 0x1b7e47082350c1e))) (q (q (w 0x1bc636f820511b9 0x182c474858f1321 0xdf41bf83791852 0x297c45a46f38236) (w 0x1b8c121840d0fe6 0x237411a86f11112 0x183c1bd88e10dbe 0x1b543794243906a)) (q (w 0xc8c37746df9112 0x1b9c08d82430c86 0xc8e44486df11ba 0x814100802d11b9) (w 0x131427a88e908a2 0xdfc1bc80e70d5e 0x13c026804506fa 0x1b5419f833d066a)))))) (q (q (q (q (q (w 0x90c191811b0c86 0x15f4360402d906a 0x2a844c884af0dca 0xb41d3860f11d2) (w 0xe9c71586e48487 0x19bc36c4323805a 0xc8e01683a70646 0x1b5611f84090ca5)) (q (w 0x183c36a841911c1 0xe9c19188dd0486 0xffc5624243805a 0x6f446483b708ea) (w 0x90c444802d0c1e 0x7a43e6869e8647 0x129c25786c50d82 0x180419188e90cda))) (q (q (w 0x7a608d802d0c1e 0xb4191c4790db9 0x102c1ff82b48833 0x90c444802d0c1e) (w 0x80418e8cfc856b 0x13402288c9044e 0xcfc19e8335009e 0xe9445a82431112)) (q (w 0x237464182b509ce 0x54236ac02d03d2 0xedc4fb83dd0132 0xc0c1fd81150daa) (w 0x13ac2738073074a 0xad4121860f0236 0xb40f48c8311ba 0xdec1bc830e822b)))) (q (q (q (w 0xc5c2d9869c8237 0x46c45a41518bb6 0xedc69c82d302a2 0x7a464188dd056a) (w 0xb430781150956 0x45425788e9063a 0xb412188890c1e 0x546257817a822b)) (q (w 0x45420c866f1c55 0xb40f488dd1906 0x45617f852c805b 0x23f408dc2d30235) (w 0xffc1db82ff116a 0xdfc1bc860c83d3 0xad601688e50487 0xc0c15a80fd0401))) (q (q (w 0x134022896f03d2 0xcfc19e8335009e 0x3f646e83ff076e 0x7a62a985011425) (w 0x237218ec33b1555 0xfee01688e50486 0x235220cc29911c1 0xb4c47e44ab87f6)) (q (w 0x14b61f4830f075a 0xdec1bc831d116a 0x2384466864506fa 0x3f607e84ab0532) (w 0x22d418980271069 0x176e20b833b0fe6 0x3f61bd837901fa 0x176e1bd83790bb5))))) (q (q (q (q (w 0xdf41bd83790a59 0x139a306c5db0a5b 0x932307c3a108e6 0x3d2c233835502f6) (w 0x134022860d006a 0xcfc19e8335009e 0x176c07e802d0c1e 0x3aac1aa460d916a)) (q (w 0x23a401a817b0bde 0x238430686410c8a 0x13c02680450f5e 0x183c19f833d066a) (w 0x2c6a306c0fd0bb6 0x155c1d284e708ce 0x183607e85db0c1a 0x183427a864301cd))) (q (q (w 0x26bc47040e791aa 0x2382073c5db01ce 0xc7445a460d932e 0x1b562338354863b) (w 0xee436cc4671589 0x1b7e320815c8dbb 0xb40bd86e591d2 0x176c07380fd0c1a)) (q (w 0x39c36e835481cf 0x39e07e85db0c1e 0x1904322843b11d1 0xcd4027804d008a) (w 0x57207ec33f067a 0x794389443b805a 0x23a425788cd0602 0x39c18380fd0876)))) (q (q (q (w 0x10f422283da83cb 0x11cc4db848e87b7 0x157452183db06aa 0x18321edc33b05d2) (w 0x22d40f288e10826 0x182a0f2c0e707b6 0xde41e2830f159e 0x214a1e2c37f06f6)) (q (w 0x20d41e2817503f6 0x222431388e887b7 0x10641ed831c888b 0x23520f2c1e511ba) (w 0xb447281e50486 0x27466588e88487 0xdf41bd83ef02ba 0x1b3c34b415d805a))) (q (q (w 0x23541d2843b11d2 0x237407380fd03ca 0x14b445a41e58486 0x233407380fd03ca) (w 0x10ec47441e58bb6 0x39c07e81e5095e 0xf5c22240e78832 0x79601688e1083e)) (q (w 0x90e01680e70dbe 0x152c46e834f1111 0x90e073824311d2 0xc7647486410875) (w 0x39c0f28243082a 0xb4c174813681cf 0x233209bc37b06f2 0xf841d683b707d2))))))) (q (q (q (q (q (q (w 0x131422888150136 0x39c1be837b06f2 0x3c209bc13703cb 0x26c46683dd075a) (w 0x1dac40a872d0632 0x22d422885ef0aae 0x352418784c511d2 0xdfc1bd83790d9e)) (q (w 0xb447280e706fa 0x794169813711aa 0x1cac21f864881e3 0x3c41fd424385fe) (w 0x233a078c13711aa 0x237436784010486 0x3c409b88d5056a 0x3c431e840111fa))) (q (q (w 0x106c30a808e81e3 0x574444408f81ce 0x233404787f31942 0xc3a047c0e701e2) (w 0x23c45a81e505a6 0x330a047c37b06f2 0x23c32088e902be 0xcd4027804d008a)) (q (w 0x2382047c33f067a 0x3ce2047c08f1aea 0x23940fe87f30496 0x39e04788c9005a) (w 0x232411f82410361 0x23c37440f1811e 0x3c60788650826f 0x3c42b0855f0955)))) (q (q (q (w 0x232401688e5051a 0x94c46440f1811e 0x57601688e5011e 0x20d407880e71169) (w 0xb4472864d0452 0x2382073c08f1192 0x932078c0e7078a 0x20d20f2c02d0a96)) (q (w 0x3c40ba885303f6 0x89c10081e511ba 0xcd4027804d008a 0x23c464833f067a) (w 0x102c05340f182ba 0x105444480050fe6 0x191407e88e9006a 0x1140ae80f10c82))) (q (q (w 0xcf419a804f009a 0x238404788c9067e 0x2d140d840a781ce 0x232420380fd082a) (w 0xbfc32088e9011e 0xcd419e8645006a 0xcfc022804f009a 0x94c07388e10c86)) (q (w 0xb4472808f1192 0x32aa078c0a7116a 0xdec055840f1aba 0xa2446640fd86fe) (w 0x23841be837b01fa 0x232400287f301ce 0x29c45a8889011e 0x105412640a781e2))))) (q (q (q (q (w 0xb4078815d014e 0xdf40478668814f 0x103c466864506f6 0x2382078c0e711c2) (w 0x23c46480e70ab2 0x386c1de8a1681fb 0x101c257858f07ea 0x1aec46e82530c16)) (q (w 0x23941bf83790ed2 0x144448553005a 0xd417f808f1192 0xcf407887f301fa) (w 0x114027804d066a 0x238401686e5067e 0x163c3ab40f181ce 0x7ec67382d310a6))) (q (q (w 0x3f61bd8379061e 0x46e078811b1169 0xf0431f86770639 0x290c29285bd06aa) (w 0x3f446e854f0236 0x140407888b5106a 0xca2078c0e711c2 0xdf421c82ff080e)) (q (w 0xe942ab808f1192 0x3aac15540fd82ba 0x23a401a85ef0e56 0x13402286410c8a) (w 0xcfc19e8335009e 0x155c05380e711c2 0x29c1b68620806b 0x116078808f05e6)))) (q (q (q (w 0x23c022855705e1 0x35e445a404581e2 0xdec1bc8557009b 0x3c446a808f1192) (w 0xb5c1f6850e809f 0xd447488b50bde 0x23c46486250c82 0x235405380e711c2)) (q (w 0x235201ac04f01e2 0x22d2027c0f1026e 0x11401a804f01fa 0x239412983a4806b) (w 0xd404788c9005a 0x23241bd8379009a 0xfec07888d5011e 0x1d0a01ac0f111aa))) (q (q (w 0x102c5a24045880e 0xc0c41a81fd0fe6 0x11601a8045116a 0xb402284af0499) (w 0x39c47080350c86 0xdf404788c907ce 0x238401a864306f6 0x2132016c15d01ce)) (q (w 0x18fa01ac7e9000a 0xb22022c44b089a 0x854342404d989e 0x19bc744404f9926) (w 0x11fc526408f8ce2 0x19bc73f80cf014f 0xd12073c6710c76 0x223a078c0050466)))))) (q (q (q (q (q (w 0x3f604180f1137e 0x3f445c8a710fed 0x55426a84e307ee 0x1a9407f842f0246) (w 0x86404186730c76 0x39c048808d00ee 0xdac17382d31542 0x18e406785c70a56)) (q (w 0x3f4073883881fb 0x39c078882e81ff 0x2a8410c80ff01fa 0x3f615e81ea81e3) (w 0x86435280f1047a 0xdac07386730d02 0x33c31c85c70a56 0x2a2444c40f1843e))) (q (q (w 0x2a8407884bb1552 0x3fe0bc81ca81e3 0xaf415d8ddd0435 0x2a441b586a503d6) (w 0x18e4340852506aa 0x39c338866f0ce6 0x13c2a7411b811e 0x8c43428c92826f)) (q (w 0x1a120aec55302ab 0x7ec42841b18462 0x6c664981b10aa6 0x5d40d8815d1181) (w 0x154a0aec0f1026e 0x3c40ae8833009e 0x2a540c7404f8236 0x6c6078816702bb)))) (q (q (q (w 0x200209bc13701e1 0x6c401381371522 0x46e027811b03f6 0x2a443f4802702b9) (w 0x3c40ba81670236 0x3f46fb404f809e 0x2a444048abb090a 0x19cc340804f187e)) (q (w 0x23c07386710cde 0x3f617b8eda809f 0x1c3208dc02d14a9 0xb43c24137805a) (w 0x6c6016871a82bb 0x1c72028c02d00a1 0xb439041e5805a 0x806016871083fb))) (q (q (w 0x1d7a113c02d0f15 0xb43854229805a 0x93601687008497 0x2b7a129c02d068d) (w 0xb46234289805a 0xaae0168786851b 0x267a15ac02d1a39 0xb45d342bd805a)) (q (w 0xbce0168c5a85cf 0x325a18cc02d0e49 0xb469b431d805a 0xcd60168bca8653) (w 0x389219ec02d1afd 0xb4105433f805a 0xa1601682848417 0x34d21a3c02d1725))))) (q (q (q (q (w 0xb4465434f805a 0xdee0168ef486f3 0x28209ac02d0269 0xb46b440a1805a) (w 0x71601681c486fb 0x2e1a1bfc02d0735 0xb405a439b805a 0xf060168946816b)) (q (w 0xb8a1e2c02d0b6d 0xb40e342e3805a 0xf6e016841c838f 0xf4a1f3c02d17fd) (w 0xb402343d3805a 0x5860168160808f 0x6a080c02d0201 0x17e43d3401b805a))) (q (q (w 0x3c40ba8aa101ce 0xb42fc8838805b 0x223a016caa101ce 0x12442ef8df3166e) (w 0x22143e586b30d62 0x2746c38a6287db 0x9d4141822f03ca 0x63c0bc817d07da)) (q (w 0x221c01381ed03f2 0x190444287cb0606 0xfbe0fd889687db 0x32c3f683ed091e) (w 0x18e40ba884d06ae 0xd5407881670cb2 0x21a433786711542 0x39c44688990ce6)))) (q (q (q (w 0xb4417802d009e 0x20842a440e7809e 0x225c0bc854f0e2e 0x18e401381fb031e) (w 0x1af444380f102ce 0x23c337867106aa 0x3c40ba884d0612 0xb402780e7105e)) (q (w 0x15c02783fc805b 0xb6016864d1542 0x4da027c05f05e5 0x108c79c40578e0a) (w 0x23e0fb883880bf 0x23d4073c5a31671 0x1a7c03688f90c3a 0xa3c15c80f311f6))) (q (q (w 0x23c44681450f66 0x2a3c42b821b08a2 0x162466881e1091a 0x19ec04880dd04ca) (w 0x233c68840f1998a 0x78610182bc828b 0x2bd415b8433020a 0xae63ba815c820b)) (q (w 0x3e208ac3b70229 0x195a184c03d132a 0x2ad416c43ed8bd2 0x37fc238882887ef) (w 0x1a8434f8e4d0b66 0x24ac0028c7d1542 0x1066258897687f7 0x44c0ab805501d9)))))))) (q (q (q (q (q (q (q (w 0x37fc1b780f901f6 0x19cc337867107c2 0x106431d802d0d2a 0x96463d84b5043e) (w 0x2cc241809b1326 0x3b61fd88fb1256 0x18fa12cc35d0b5d 0x119c499436f89e6)) (q (w 0x101c37f44198772 0x53c09f8584880f 0x524500441d89b2 0xac58a8410885f) (w 0x2ac11b814d019a 0x2ae2f8861a8057 0x33633d867d1989 0x3c9c6fc80f10911))) (q (q (w 0x11ec23589b281e3 0x19f40708124846f 0x10462e986a0824b 0x10e61b1856d0569) (w 0x24421dc1251a7d 0x2c9c33b8cc4888b 0x1b1c58786c102f6 0x2f4454184268897)) (q (w 0xa4c58a89af029e 0x129c208448d847e 0x39342dc8cc48823 0x6d2255c8f90d3e) (w 0x98c03f807d0cf2 0x6d657786bf0cf2 0x12ae47c86730955 0x12c640c82370889)))) (q (q (q (w 0x6d408e84490972 0x12ac21e8bac823b 0x244079444991f2 0x4e625c848b0272) (w 0xdcc09c84d10589 0x33433e86810f66 0x1124145811d04c6 0x4fc0a7805a819b)) (q (w 0x4e62228818823b 0x114422240cd819a 0x1fdc09784c71032 0x484115888d0466) (w 0x4e209fc491023e 0x4fc0da84b9087a 0x141c57a40cd819a 0x33606684b0827f))) (q (q (w 0x19e406682a10d89 0x33540f88bb2819b 0x20e411b812f098e 0x114434583d10b4a) (w 0x196c3e988a3088a 0x664478829f1032 0x2062066c0cd11f6 0x12ac0c0c6710302)) (q (w 0xb02066c0cd11f2 0x6d614581998462 0x10fa066c0cd111a 0x8c4026423785fe) (w 0xdce2bc888c809b 0x10fe0668adb10e5 0x2234224c04d1031 0xdbc288443f887e))))) (q (q (q (q (w 0x16e40c08cc48957 0x60621f88f90b96 0x10fe34f8c530d49 0x150c0e441818302) (w 0xa4c60b8b148963 0xdca268c34d0582 0x3344398661009a 0x60640c818111f2)) (q (w 0xb021b9c4af07e9 0x33a2296c14f0536 0x331c478454384f2 0x20642a182bd1b66) (w 0x228c1d2820308aa 0x198434781f10fa6 0x399c30e455984d2 0x9ec0a3813b11f6))) (q (q (w 0x48c15e82b708aa 0x1fdc0018c850406 0x9a40f887d31146 0x32c2afc45110e6) (w 0x163c66388f10b2a 0x1a3c1b18c0f0ab2 0x20e40c082690cc2 0x3344398ec311ee)) (q (w 0x9c6cd45599032 0xcb404187f70006 0xde22b0c8b9151e 0xbdc1bc4579863a) (w 0x48c1c480bf0626 0x157c6428203004e 0x165406587f70006 0xd8c40c856111e2)))) (q (q (q (w 0x303c0f8868f08a2 0x9a433081810b1e 0x156445c80cd10e6 0xc4e41c8ec311ee) (w 0x1566451838711f5 0x1512293c1750a4d 0x4640ab45618602 0x11442af80030742)) (q (w 0xcb46628b270d1e 0x9a433086770cea 0x23c42ca85a51032 0x15642f7844b1072) (w 0x3344398ec311ee 0x163c44683130256 0x121c55341198302 0x1cc014844b86a6))) (q (q (w 0xa9c0368b270752 0x1c5411d81e30c3a 0x4ac2ac85ef0232 0x6042c780cd10e6) (w 0x223440c83130d02 0xa62248819198e 0x163c014843f11f1 0xd4c24440298302)) (q (w 0xa460f406d8b9a 0x334047888c819b 0x2512066c02910ae 0x9b4349411984d6) (w 0x5e4279854c8303 0x21e136808683c7 0x2062014c0290f4d 0x20e4014888d1912)))))) (q (q (q (q (q (w 0xc4e256887a8053 0x36d221fc3a91629 0x9046c144498462 0xd9430b44878ab6) (w 0x134c36345598a4a 0x134e14b81e70586 0x1a822afc02d1a81 0xb4350458588d2)) (q (w 0x16ce0a3805a8b13 0x13ba2dbc4750d39 0x180c0c645c79bc2 0xc3c08681db145a) (w 0x2b242998ad1144e 0x13d416b8195160e 0x136416445cd85ee 0x176e2cd8db08593))) (q (q (w 0x2b141f0833b05dd 0xcb440345e9812a 0x3b6300884901da 0xcb623b84131ac5) (w 0x1f52198c2310661 0x13c05e46038dda 0x914001404f8176 0x203c1018808817b)) (q (w 0x183e24c8f0e8c1b 0x1312107c7f5041d 0x16ec351406780ce 0x185e01689ea8c2b) (w 0xfa4315852f17d1 0x131a297c4990c62 0x1694740406780ce 0xf4459c80670b36)))) (q (q (q (w 0xbec3b9815c8c4b 0x9440745738ae6 0x24e04987e4804b 0x1aac31b852f0ae5) (w 0x1de433182288a5f 0xbee29782fb17d2 0x2cc4c18987053d 0x15ce0fc82f28a5f)) (q (w 0x13c619d83a509e1 0x1c27583a50855 0x189e77d843a8857 0x195e23c846917ed) (w 0xf0c550802d053d 0xedc1b94669800a 0x14c4e5437387fe 0x294119806e80a7))) (q (q (w 0x1a1625386a080df 0x262a34bc045089d 0x474163469d87fe 0x19dc25b42c789b2) (w 0x1aae14b89cd0d8e 0x1aee1d784990e0d 0x291235ec1970fd1 0xdc403646bf88da)) (q (w 0x882036c5ad106e 0x2e63ea85550172 0x2c52110c23f14b9 0x57c405455580ba) (w 0x88611080348d8b 0x215a367cd7510c5 0x1af405986cf0442 0x47c25c422190c6))))) (q (q (q (q (w 0x11dc72a88648d7b 0x3cfc5e346cf8906 0xdee445837a8dbf 0x21340978bc712ba) (w 0x12643f486e58462 0x1b3c6b1833b0836 0x11da374cabd109e 0x25bc6b1811f0972)) (q (w 0x10041db82ff07f2 0x57c43386e910b2 0x1282374c09b01aa 0x1bbe36788591336) (w 0xf8c378c2d3139d 0x219a377c85d0dde 0x274c37786f382be 0x1ba6374809b02ce))) (q (q (w 0x216437984990dc9 0xcec20d84010fd2 0x1b9655e884f0dd2 0x1ba6372809b1e2d) (w 0xeec1ef83f11d45 0xfc6374809b01aa 0x1f40a3877f00b5 0x273c18480fb01b2)) (q (w 0xf841698ed50dbe 0x217442c81670d9e 0x1b9404d83bb0de6 0xaf45ec86108d9f) (w 0x16543ed84950bc6 0x219432d8af50d62 0xb541f084510906 0x1f1c4e78a3305a6)))) (q (q (q (w 0xb561108641109e 0xc221c2c5050709 0xe14707848101ba 0x1fa40af886705aa) (w 0x1b3c1db840507fe 0x26c06a816710ba 0xb561f886e510a2 0xc2424086eb1c1d)) (q (w 0x35416a83bb01ba 0x1af44b742d58136 0xf7423782ff07f2 0x152c11d43098802) (w 0xd60cb803487e3 0x106c10e89d302ed 0x8a210ec2330132 0x79421983630bbe))) (q (q (w 0x28bc58086b10d66 0xe1c0f88c850406 0x1f1c425820904f6 0x196c320884d109e) (w 0x1016110886510ce 0x115442c843917d1 0xcec2008205067e 0x28bc580845112da)) (q (w 0x196c42787c70406 0x11dc19d896c8837 0x274c16984a08903 0xedc200830907be) (w 0x183c1be43098136 0x18c0bb460f8bbe 0xe3c430856b1c1e 0x132422a860f0a72))))))) (q (q (q (q (q (q (w 0x12644be85d11116 0x164c184885917d2 0x9fc20d82b10902 0x101416a80d504fa) (w 0x25a443381670cb6 0x213c3e3815f0136 0x215c10e87e90c9a 0x21341108865006a)) (q (w 0x1ad210ec80b1056 0x5fc13e8dd91de2 0x25a440542218bc6 0xd44bc88568563) (w 0x11d419d8e288613 0x106e0168176871f 0x120610689771015 0x1204236861502ed))) (q (q (w 0x20ac4d388610836 0xd442b821d0612 0x305402c880a843b 0x16601a8857012a) (w 0x21840bc84a1005d 0x8140c786a505a6 0x26c0b387bf07c2 0x1fa4013880b0562)) (q (w 0x11fc42e882b1a96 0xb433786711c1e 0x215c42680590c76 0xbe10e8851006a) (w 0x16601a8d4b10ad 0xac601a86c510ad 0x9c10181ab0235 0xac4433411b83a6)))) (q (q (q (w 0x202c16a89688563 0x5e41598c0a85ab 0x25a40b38309831e 0x215c16a80271016) (w 0x215c20282d504ea 0x213415886a7006a 0x214402c87e9005e 0xfc2017c82b043a)) (q (w 0x1a410540358cf2 0xffc2b4856080b3 0x1294797420b8676 0x1acc358805d093e) (w 0x87632d8275162a 0x2972158c4d90581 0x182a017c02f0462 0x2d3c1e2405980b2))) (q (q (w 0x197c0ae42d58c62 0x17bc36443f18cba 0x1b0c09084b6880b 0x8c2988b808243) (w 0x28b45ec8315061e 0x1694113402383b6 0x1a92187c3d10d16 0x11f4342441b874e)) (q (w 0xc5c0168f488903 0x1414f44a18c76 0xf8e04c83e2896f 0xb84007800b0181) (w 0xb862ba874e8017 0x54220cc33b0831 0xffc1ee41518a96 0x19bc3504531876e))))) (q (q (q (q (w 0x8a29cc3a708ea 0x138c07d402385a6 0x19cc01688788ac3 0x19c432483e08aeb) (w 0x16ca307c63b0cde 0x17bc30c45b38276 0x17ac090817a8c23 0x5ee0ee8f668243)) (q (w 0x7761e683b10781 0x792318c4530799 0x34b2094c1290262 0xffc4b74131892a) (w 0x1a163d587048cbb 0xf9a35ec4130ca5 0x38dc74046c599aa 0x1b4c4f746c980ce))) (q (q (w 0x56e0ad81728d9f 0xf320b9c11f1991 0x1b7e16b8e4905aa 0x1e92372c085068d) (w 0x1df463546e9805a 0x5439784fd02fa 0x38dc31240a38146 0x190422d830f092a)) (q (w 0x38dc03381e489fb 0x190425286b28c4b 0x18b417d83e8894b 0x2fa409886b50c5e) (w 0x126c78942fb8932 0x126c08184c887d3 0x289423e88168207 0x18bc23c85fa8c5f)))) (q (q (q (w 0x26bc26d8ba48bf7 0x8fc4c444db883e 0x2aec24584da8c5f 0x26e226dc23f0c5e) (w 0x14476462f805a 0x258c01746eb8ff2 0x1bce00287fc8ddf 0x382a293c527005d)) (q (w 0x17ea37bc46908f2 0x11cc1aa46f988d6 0x109636d84248df7 0x13ec5d98cb9088d) (w 0xe3424c849d0632 0x111e2ec8391072a 0x14cc11483e919c1 0x18ac3168663069e))) (q (q (w 0x3bcc35a86af02fe 0xe541c68131088e 0x160a1a7c5d90722 0x190c55f438d88fe) (w 0xe5623a86a28723 0x201c1a284830fc9 0x162430a858c87d3 0x193415683e9005a)) (q (w 0x1afa1f4c8070976 0x16e41aa850f05a6 0x11d41ca8f570b1e 0x13ee63b802e888f) (w 0x26aa299cbb7005d 0x200425a85b70b86 0x3c422c1c3451ed2 0x1a9404d80390ac2)))))) (q (q (q (q (q (w 0xd144f687e508ea 0x27b43ef89ab0b06 0x15861a285830c76 0x196c6ec827d0701) (w 0x141c09a86b28703 0x1fac049843a8b07 0x1f942c186bf84f6 0x1fbc34784510702)) (q (w 0xbc32d83450f82 0x160e2b088050bc2 0x24c3f284770875 0x20141a282690fd6) (w 0x160c2f0802f0ac2 0xacc26086b28877 0x1afc15b42b38a0e 0x114400d802f0566))) (q (q (w 0x1f043f7868f0fca 0xace32d843b068a 0x1fac04986270fc9 0xacc1368269005e) (w 0x120c59442b3868a 0x201401783450fca 0x13061a280950566 0x3ec730814302ad)) (q (w 0x19bc4f68039015a 0x2b62e186a30c76 0x16341908eb30d41 0x1f94241809b015a) (w 0x1a9c156802f0982 0x10ec25d864d068a 0x1632056c2b3100a 0x26c06a89771e9a)))) (q (q (q (w 0x1fac3f286731cb2 0xab405681b304ce 0xd1425d864d0d4e 0x2b615988050876) (w 0x6cc15983431009 0x1a9c156843b0b1a 0x1f9206ac4bb0c9a 0x2014339834512ee)) (q (w 0x39643f241438566 0x20141a2814301aa 0x21547ab40d58566 0x98c0d380e516d6) (w 0xacc402867304c2 0x50e1a280d5005e 0x48c3f280930b31 0xbc0a18275056e))) (q (q (w 0x24e056834501aa 0x201421d86a707d1 0x3d2407d40d58566 0x1fe409183b715ce) (w 0x120c04d8be5056e 0x1fac13d80d50fca 0xacc40280ad0126 0x2002049c3450876)) (q (w 0x7dc102802f016e 0x1f9c04988070cda 0xb7458484be815b 0x3567b487ec816f) (w 0x1fb432282490ff1 0x3520a1c7e7040a 0x19044038143052e 0x50e0ba802e81ab))))) (q (q (q (q (w 0x5d62c785a30a56 0x1904403815f0fc9 0x9262ab872c834f 0xace2a584af10f5) (w 0x9a44dd82250fd5 0x1fdc22d863d0d1e 0x188c0d387e50122 0x18e415987550fda)) (q (w 0x19143fc80d51002 0x8963218641100e 0xace2a584af0d8d 0x3a9449b88a10ff9) (w 0xba190c68108b6 0x2c3c1aa81f7164e 0x5442a582b31d56 0x9243f887e70642))) (q (q (w 0x190440385ef044a 0x19143fc80d51002 0x69e0d387f70c86 0x20040d384490fd9) (w 0x69e320880701aa 0xc1c37489370ff9 0x1b3432185a10786 0x89632088070cda)) (q (w 0x155c3958d430c21 0x9262f786cd1d56 0xa1c1aa85c10719 0x1fc411287f7076e) (w 0x20143668eab0492 0x35440085ef034e 0x190c32288070ff2 0x16f42ac40d58c82)))) (q (q (q (w 0xe942ab841c834f 0x201c21d87ec844b 0x181a124c4a7074e 0x92421d87ed0462) (w 0x201c24087e48493 0x1fb2124c2491542 0x1fb2143c0ad0a3e 0x1a7a190c0ad1ae6)) (q (w 0x77c2e184d113da 0x1b9c0aa8231036a 0x8aa0dac0ad0fda 0xaf402e8077162a) (w 0x43c4038c4d18a2 0x8c40418e9d1846 0x1f043f787eb1926 0x1ff461280ad0fda))) (q (q (w 0x6d440080d50492 0x35614383210fee 0x8ac11687811149 0x324c118807700f6) (w 0x2b43f680d5005a 0x2b605687ed18ce 0x1fb206ac1871d95 0x2b445b410f8126)) (q (w 0x1b9c38c8e10836b 0x1e6424441df8b96 0x20dc2d685cb0382 0x1e5a036ce5100da) (w 0x14468f41c18402 0x80c1b182bc845b 0xa1e3468d810d1e 0x1322190ceef1035))))))))) (q (q (q (q (q (q (q (q (w 0x1574310434399e6 0x8f41644345874a 0x4e4017438d829a 0x4dc00786848273) (w 0x308c3188067050a 0x1abc2ee8f510fb6 0xec424a86650c82 0x31fc06941bd837a)) (q (w 0x1d64399800f0e0a 0x18c46ab8067026e 0x318c3ed86251846 0xce432086af0bba) (w 0xa161d884950cca 0x1e2417c85e70721 0x12a43d087a30ee6 0xba020c0430082))) (q (q (w 0x18bc01740438346 0x1a9433786568347 0x6e434642f98d3e 0x6e60138cb30fea) (w 0x1419ccc8b112d 0x61408e43e991ea 0x11a4154820c883b 0x225c33482f90d42)) (q (w 0x24aa106c4a71522 0x2a4444b820d0bf2 0x8361f4880111ea 0xba17cc3e915e1) (w 0x7c409443e9951e 0x384c1f382290996 0xf4405b89c90406 0x2cd471d412988b6)))) (q (q (q (w 0x378c71d443b88b6 0x39742e344498876 0x12a62e4802e8903 0xba260c5c3005d) (w 0x16d401744d18b8a 0x156649e802e8a0f 0xba2b0c5cb005d 0x72401740398072)) (q (w 0x160e4af802e8393 0xba0bbc1b302ed 0x70c01745998b72 0x16860d985ce8387) (w 0xba0dfc1bf005d 0x282401740338066 0x16b659d802e8b47 0xba2dac9c7005d))) (q (q (w 0x1e5401745b9976a 0x170e4c3802e8b83 0xba2e2c1b31bf1 0x3d6401745c79cc2) (w 0x172e71e802e8b93 0xba2e7cad3005d 0x3bec01745dd8c52 0x7d60d981f48bc3)) (q (w 0xf2104c1b30411 0xc94017403d8366 0x6b60d981ac864b 0xba00fc1b3003d) (w 0x1e7c01745e7955e 0x58e0b1802e8c23 0xba311c751005d 0x6cc1ea46279c02))))) (q (q (q (q (w 0x18a654c802e87ab 0xba297c52f005d 0x12c4017462f9a7e 0x195e7ab802e8963) (w 0xba078c1b301e1 0x331c0174445888a 0x111e223802e8d0b 0xba06ac1b301a9)) (q (w 0xf0c17c402f83be 0x77e0bb89a88367 0xfda346c269101d 0xcb441443f78786) (w 0xfdc32684bb11f6 0x337c10d432d8c9a 0x18ba196c41f065a 0x127c3834125824a))) (q (q (w 0xcb611a832c87ef 0x1af4329842305b1 0x10744a9441f8c9a 0x8d41968ba5030e) (w 0x15842cc8d5e830f 0x189a20eca6d0d42 0x61c10d46278cde 0x107c1fe4187846a)) (q (w 0x61e0c3832d046a 0xf5c11f852d0585 0x1bcc44942c3830e 0x1fe453a87f0865b) (w 0x1afe00283fc883f 0x1afc10d8083083d 0x108c10c8143065a 0x194c0148409052a)))) (q (q (q (w 0xb0c0c383d70d7a 0x86610a8f16830f 0x3c320c3c235030d 0x16641aa42c38b32) (w 0x59616f81648813 0x167417184f903b9 0x309428b8a770a26 0xb8e19688f085bf)) (q (w 0x26ec6ba80051d85 0x2d52196c6d707fa 0x37442cd845b15aa 0x237c0f5441f8106) (w 0x170c20f807713d2 0x136c55a89a3030e 0x1b8c6ba86ed05f2 0xb641fe8d751d86))) (q (q (w 0x35d43268ab5065a 0x2343f241eb846a 0x7ac01480051346 0xb664d180911aea) (w 0xff2196c1b51009 0x123416042d985b2 0xa2160ca010c06 0x20c6ba81eb14e6)) (q (w 0xe7c463441f9346 0x8fc0f5840d083e 0x8fc556439f85b2 0x268c0c38427081b) (w 0x8fc32980b31aea 0x30ba20fc1eb05b2 0xe7c228845b035e 0x7ac01482d9055a)))))) (q (q (q (q (q (w 0x107c0c389a31aea 0x7ac6d182d8835f 0xe7c2e1891e873f 0x6be16c823f035e) (w 0x30ba1cfcf150d51 0x268c228845b083a 0x35d40f582d90052 0x268c0418a73030e)) (q (w 0xe7c6ba81eb0052 0xb6411f82c0883f 0xb060598d7503d6 0xa44d181a1185d) (w 0x23040f5839f1aea 0x6bc0c3841f0582 0x1a6429e863e8343 0x15403585831506))) (q (q (w 0x189c329842702a6 0x2aec03680b3083a 0x268c03d81871aea 0x8fc32881a10aca) (w 0x142416081eb05b2 0x8fc03b8053073e 0xb645d282d91346 0x10344d1405383d6)) (q (w 0x2efc0f582d900a6 0x14e4d1808d1346 0x1ae0a184a90a55 0x1562036c2d70789) (w 0x1de2e785ad01de 0x163c2c1834d0895 0x116c135868b0066 0x20a430988fb0b7e)))) (q (q (q (w 0xa4c58a828b1106 0x1b1a03dc931057e 0x23614b86ab02e6 0x45a077c6750241) (w 0x17cc3a041178472 0x8e4180808d09d2 0x194a046c117052e 0x45e11c8b0d07e6)) (q (w 0x2f42077c35301dd 0x180c36981170be6 0xb1a08bcccd047e 0x333408b808d09a6) (w 0x1b4c11f8d4d1586 0xa54367408d852e 0x1414c8028822f 0x2341fe87f10243))) (q (q (w 0x3d320a9c6d300be 0xa420985b70dba 0xff43368249000a 0x5ce369805f011a) (w 0x2341fe81211009 0x4860b986d300be 0xb8c01485a715a1 0x8d44c787d50d7a)) (q (w 0x14c02f81530242 0x22e202fc08d0da6 0x17a090c7f1000a 0x16fc3fb405f822e) (w 0x1447c4117900a 0x3540294153900a 0x1b4c35380750172 0x1b4c0da80050052))))) (q (q (q (q (w 0x2e203ac08d07fa 0x17a05cc6d3179e 0x1d405c81530fba 0x3562c7808d07fa) (w 0x7a0b9c26d00a5 0x156c3f286190bd6 0x1a4c62485a705c6 0x1402980d5022e)) (q (w 0x2e40a9817308b6 0x2341fe805f00ea 0x1b4c05c80290da6 0x121c0ef8052803f) (w 0x20a200fc01f0482 0x1d6498805f81da 0x12ec42481f700a5 0xfc200fc01f0c9a))) (q (q (w 0x14a046c33d1c4e 0x295c1fe40b987aa 0x2e41fe40d5803e 0x7e11a80d5003e) (w 0x20a205cc3e70991 0x1444e84d9085e 0x12c42a640d591f6 0xc04279862f14ca)) (q (w 0xd341b680390b8e 0xcec4e785130696 0x59c56282d30bd2 0x25a41dd891f1536) (w 0x184c44e81f70b96 0x212423b809b0a62 0x20a206ac82901aa 0x7dc076c89d1912)))) (q (q (q (w 0x100446341179092 0x5ce1db8a7115fa 0x9a44148e711105 0x5cc0418c93113a) (w 0xaec5a941739092 0x20a4118804d00f6 0x5cc47d8005113a 0x360426384931212)) (q (w 0x17c498865f08aa 0x434264404d81aa 0x29c405d83e70686 0x17e12587a31762) (w 0x132c263804107cd 0x2b941ef84510486 0x24bc30088c70802 0x24241db88b3003e))) (q (q (w 0xb6c4e78eba8083 0x1040138089001a 0x1c9c3b9805f0106 0x180406a804d02ba) (w 0x3642488fb1166 0x27c6498d0d1139 0x9c1f340419092 0x26c0208e35017e)) (q (w 0x212445984c91052 0x17e68688488083 0x126c02f8d731139 0x13447d800d0082) (w 0x1772006c60101aa 0x3448f8041822e 0x1b7c362400d91f6 0x1984137405f88b6))))))) (q (q (q (q (q (q (w 0x17c15a86930d16 0xfec498845b0996 0x89c3b3800d000a 0x212445987e3009a) (w 0x3630080d5022e 0x24c422d83d11a0d 0x45c00283fb113a 0x2a6a026c60101aa)) (q (w 0xf441698451158e 0x10448f85950426 0x1a8a03dc04d11f6 0x15ac2608e831542) (w 0x43403d8930821b 0x13608b804d11f6 0x23ec0208d6b123d 0xd64345862d079a))) (q (q (w 0x35422e84cb06ba 0x25e2006c04d001a 0x3403a404182ce 0x13614582c4801b) (w 0x3406a812f01d9 0xda407784de801b 0x1b6c2ab8769084a 0x3a4429940758bde)) (q (w 0x130434f866f0ce2 0x3567b1880e80f7 0x14cc06a802f06a9 0x334334866f0ce2) (w 0x130434f81a300f6 0xf940eb8378805f 0x9c21680bf03e2 0x33542658399060e)))) (q (q (q (w 0x1144122826f025e 0x1a3203dc7e500a6 0x262403d880d0462 0x9342cd87670f1a) (w 0xf44347868b061e 0x11cc22883571022 0x1a2a03dc34d1d16 0x8541ef40cd8b4e)) (q (w 0x17bc52940ef8776 0x124424a88290886 0x94097819b098e 0x1ec1188053104a) (w 0x208c4bc83bb01de 0x1a3c345859b1312 0x2cc284847f06d6 0xd347458473019a))) (q (q (w 0x75c5de407b88a2 0x3366bb8d3d07d6 0xe4c65981d10459 0x4361368eb881df) (w 0x14c00f81fb1045 0x65c3f241179012 0x43622d810c82e7 0xaf20c3c1fb1011)) (q (w 0x16442ce83290356 0x5fc50882070316 0x17645b1834f0262 0x94c3d6418b8c86) (w 0xd845d781c70b5e 0x5f40b583b114ee 0x1eac62b8cb70422 0x2aa20d0c4f51e46))))) (q (q (q (q (w 0x6ae01781a382ee 0x6be1378767044d 0x203c00280cb0fc9 0x64441440cb82aa) (w 0x646119852f02ab 0x32ba063c233018d 0x140b941c78926 0x122421e85f683d7)) (q (w 0x17d42fd42118786 0x1b44340821108d2 0x1b443508e4d0196 0x2c5407f42118cda) (w 0x79402ec05d00c2 0x114c0de40ff8f86 0x6f414680fe837b 0x313440887c318ce))) (q (q (w 0x45c412864118a2 0xb44d28c9281ff 0x3fc40f81bd8a02 0x202406582111052) (w 0x3934234881681ff 0x8b601685890abe 0x20c2038a871025 0x207c63380cb1926)) (q (w 0x203407f83a7045a 0x12a11cc1eb101e 0x20c53a899d0bae 0x32c40887c31926) (w 0xebc3d58c25075e 0x202463382391036 0x3fc1d3822d103e 0x45c41286410d02)))) (q (q (q (w 0x203c10888290cce 0x6aa07fc80d03d6 0x208c37380cb037a 0x3fe0f5880f01fe) (w 0x1425b81550fc9 0x203a0aac0ff0786 0x3fe07f81550a3e 0x6f40aac1eb101d)) (q (w 0x58a07fc0cb01fe 0x13aa0d5c0cb03ee 0x102c2578275148e 0x18720f5c54b0566) (w 0x19dc40b84d10742 0x152c2f7823b0eda 0x7ac1b388168423 0x28a440d8eab02a2))) (q (q (w 0x7c410181350202 0x4a42a5821104ea 0x143f288110f86 0xf0c25b88290bde) (w 0x6ac40f80870196 0x209c08b88251046 0x6443f2410181fe 0x21c080819b000a)) (q (w 0x6ac40f80ff104e 0x204a080c823101e 0x52c03a87e50dbe 0x116c06588110f86) (w 0x1f9203ac0ff104e 0xb5c36f8449047a 0x209c22d88110f86 0x103c40d412981fe)))))) (q (q (q (q (q (w 0x32c22d823d04ae 0x4d607f88270cb6 0x48c2658f0900bd 0x20443e187e50006) (w 0x209405b83c30916 0x209c22d83d1022e 0x9bc122813501fe 0x2c043ed84fd0ece)) (q (w 0x1d4414865b0c82 0xab441188110f86 0x204c07f882708b6 0x45c41281010252) (w 0x3fc413845b0ae2 0x2034148821080bf 0x32c32d86611052 0x187203ac0ff104e))) (q (q (w 0x1f92094c5d1087e 0xb1411e812302c2 0x20443e180750562 0x1d626c80ff104e) (w 0x4d60b785a714f5 0x1d607f882700ea 0x1d440982250589 0x280203ac4d90196)) (q (w 0x196c0b0414b89b2 0x1f9414d88131052 0x48c0a6814f044a 0x1f0c02f80750296) (w 0x3fc41380cb1022 0x186202fc1011046 0x4642df858f09b2 0x1744145880d04d6)))) (q (q (q (w 0x20a432d86410d62 0x3fc4138275052e 0x58c2a78117104a 0x17c40f83310196) (w 0x17e40488230202 0x85c03ac1671ca5 0x17a065c0830796 0x4745924101830e)) (q (w 0x166c2404119882a 0x116c11885c3103e 0x17c3da80430232 0x46608080ff104e) (w 0x2d5408ec59b0211 0x209c02f86610202 0x40408e414f81fe 0x47607f882700be))) (q (q (w 0x21020a8c10119dd 0x14b20b0c415029a 0xf0c40480030462 0x11440a78161082a) (w 0x2034330811d0d16 0x209c08b88250232 0x466414815501fe 0xb5c3058069072d)) (q (w 0x1dec12582130baa 0x1a2c13784570ec6 0x33c42cd8d590d0e 0x204412281090cb6) (w 0x464018880f104e 0x40407f805f0c02 0xc40a8880e80d3 0x3fc02f86010232))))) (q (q (q (q (w 0x48c27f8b588203 0x1f0c3f2800318e6 0x313467883c31022 0x2034404814f0c82) (w 0x32c22b845100d2 0x196c2cd868b0462 0xc44078101103e 0x45c41286010232)) (q (w 0x42607f882700be 0xac15f821d1035 0x204c084814d0842 0x207c2cd823117be) (w 0x1a4406814f0202 0x4640188641101e 0x17c30088110f86 0x3fc4138117104a))) (q (q (w 0xc61db885e8057 0x17e01589891031 0x330a034cd8103c1 0x2b6c1b185431b02) (w 0x187207fc6610d1e 0x8442a58b0f0752 0x207c6d9820301fe 0x163c0f881630bde)) (q (w 0x20441c3882915b6 0x2f1c18b839481ff 0xac40c81151036 0x209432086b30922) (w 0x19046264101822e 0x20246df880e8213 0x476507880e8233 0x10cc3db85e50d5d)))) (q (q (q (w 0x2c0413f837d00a2 0x53632d86410702 0x4bc6c0811b0171 0x19e420280350922) (w 0x296c2d2814d1052 0x80c406821f02ce 0x20443e18db301fe 0x207c08b88250c02)) (q (w 0x1f94157827502c6 0xac40c80950466 0x474407805f104e 0x16d440b40358232) (w 0x88c4de825b01ca 0x2e601588190776 0x18fc2ab85410c35 0x32cc1d1825d1026))) (q (q (w 0x1dfc0bc805b0b6a 0x59c03e80e3045e 0x20641dd87bf043e 0x165415e40e38056) (w 0x1ac428e849f03aa 0x3afc41484a5027e 0x2bc32c86791036 0xd5c07189b504c6)) (q (w 0x58c40f88110f86 0xeec08b88250406 0xac40c821f02ce 0x38c3de881681c7) (w 0x206404a86230172 0x2e611987e50056 0x2e4406819b01fd 0x46402f880f006a)))))))) (q (q (q (q (q (q (w 0xd64048827023a 0x1a043118e8b1e4d 0x8c54d40b98982 0x1f940b38e8b1966) (w 0x1f0c119821f0eee 0x58c40f80951022 0x314435986b10d02 0x2fcc40d83b70c82)) (q (w 0x9ec33381011026 0x203c40686cd1052 0x45c412805f0982 0x206405c802f096a) (w 0x46401a811d0056 0xb0c7b040239012 0xd7a01ac02b064e 0x17e1d982ab06b6))) (q (q (w 0xfa205cc379017d 0x25440c40e3823a 0x38e07180e58056 0x1ac409f84330871) (w 0xc8207fca2f0cb6 0x111c6aa83ff0676 0x8c27a88290b1a 0x206408b80e3103e)) (q (w 0x19cc20888230056 0x110a01ac02b006a 0x198440681018776 0x8c580868f1052) (w 0x466015881901c6 0x38c40f80411465 0x10601588190046 0x5ec08582871011)))) (q (q (q (w 0x1f0c097895d0012 0xac01184f50c86 0x104341808d0e4e 0x203c08b88251b66) (w 0x204408c80e3103e 0xac64a88188013 0xeec6b389ce811b 0x1f9404c808d02ce)) (q (w 0x8c08c84510012 0xac40c80e3103e 0xac6a588188013 0x12542218828811b) (w 0x2343f2812f098e 0x38c01184550776 0x240cd802b1032 0x3b3c0f2410b901e))) (q (q (w 0x1694344822919aa 0x28cc32d8dd90b2a 0x87c22181671052 0x20443e180e50776) (w 0x206401180e3103e 0x203c004819b0056 0x2eca004c1730216 0x1b346df410b8442)) (q (w 0x19bc34f810b1052 0x3a2c2638cd50ad6 0xd8416983e108a2 0x59c51989cf0b1e) (w 0x20443e18809043e 0x206401180e3103e 0x1f9409788270056 0xeec4078009143e))))) (q (q (q (q (w 0x206404a802b1032 0x2f8441140098056 0x3c9c352880d096a 0x1dbc2e9880f0046) (w 0x1a04004802b1032 0xd45f0880c8217 0x1dbc08584c11046 0x8c01588190d02)) (q (w 0x8ba01ac009101e 0xdcc13a881b1632 0x67c17a817904aa 0x1d341c885350f56) (w 0x6342198435086e 0x32140f882ab00a2 0x66c33082030d1e 0x1f0c4048101101a))) (q (q (w 0x8c27a86431022 0x203c004802b1032 0x16542cd8117104a 0x38c40f80410b4a) (w 0x1464148035104e 0x40601583bb1031 0x1a3413d81051601 0x165432188110f86)) (q (w 0x38c40f80410b4a 0x144011865b1bb2 0x203c01a88270fca 0x2344048117104a) (w 0x206c1ff8742820b 0x80c3598491166e 0x2432188110f86 0x207c02085a50b2a)))) (q (q (q (w 0x8c32d8dd901c6 0xd441387e500a2 0x202408b8825101e 0x42e0158819011a) (w 0x206440b807b1589 0xac40c86d90056 0x7bc306837e80f7 0xcec40d88131dde)) (q (w 0x9fc2d6807b07fe 0x414406810b04ea 0x196c6ec88090202 0x169404687e500a2) (w 0x8c3e180410b36 0xac40c80e3103e 0x203c01a88270012 0x33d2004c80f141e))) (q (q (w 0x8e17480990776 0x2600480e51925 0x392015c16b0781 0xd61188c931576) (w 0x93a020cbdd0011 0x360cb8807001a 0x22017c629005d 0x3407640518292)) (q (w 0xf340b882d4801b 0x2203dc45b0876 0xbdc02f408d8136 0x26e23b800880bf) (w 0x1a7a071c02d09f5 0x11e42348bab092e 0xc4c00640e594fe 0x20e40af800881db)))))) (q (q (q (q (q (w 0x416118882e8203 0x4143f380050201 0x42e3a380088203 0x41400dc26d0035) (w 0x41600687c51062 0xcc0df828f04bd 0x49208bc32501e6 0x20bc00288390bc2)) (q (w 0x85400480dd022e 0x9a44ae4105820a 0x20b4649882f04f6 0x4160068215020a) (w 0x20bc00289791071 0x1f9c08081050462 0xb4c03a4101908e 0x226203aca9b043e))) (q (q (w 0x9441741058976 0xfba08cc899022f 0x1bac447411b83ee 0x4960908886823b) (w 0x144206dc0db105d 0x2c0a09fc4f70b2e 0x12d4690414982f2 0x53e14082bc829b)) (q (w 0x1a920a8c47d0011 0x3d340a68323096a 0x19c425a8584829b 0x159c2f8414d829a) (w 0x55600f86210c3a 0x180426c810515c5 0x54c44d415f803e 0x5862398a4e82a7)))) (q (q (q (w 0x220b9c46f0011 0x5dc10f417b8df2 0x2ae055805a82ef 0xd520c3c4710011) (w 0x1ce4494418d8b62 0x8f40ef419184e2 0x8c426c86068337 0x6ae0e08398833f)) (q (w 0x1a2a07dc0fb0011 0xa120dfc45f0b56 0x12bc00641c188a6 0x2fc1c48b1e83bf) (w 0xfe4248809d0992 0xedc2ab811505fe 0x18f40b041e18802 0x157452183550116))) (q (q (w 0x58620c833b05d2 0xd520f5c54b0019 0x1114235847b00ee 0x114409c40778012) (w 0x196c03b858f0d16 0x152c006814d11f2 0x3fa03bc2f90052 0x1904451829f0a12)) (q (w 0x1a0437a860104f6 0x199c134868f0d4e 0x1934156802910e6 0x2cc35b883881ff) (w 0x9a4347845101fe 0x3fe439827b0cce 0x4e64ae82051441 0x11943518357019d))))) (q (q (q (q (w 0x36bc17040cf88a2 0x2ecc0b383b50ada 0x19c41aa83570bce 0x29f20f7c6410cde) (w 0x8a412c85e506b2 0x172423883550ad6 0x1f4c47881ef0d46 0x23e417c84c11146)) (q (w 0x2f6445c41ef8f72 0x7bc2a7855d0bbe 0x33c26583890c36 0x8040f2879b0f52) (w 0x80c2e881f10362 0x1ac45f28c511ea2 0x2884260812f186e 0xa445187d305f2))) (q (q (w 0x23e413d86670c82 0x814439800904ce 0x21cc13d80290272 0x24a067c83911f2) (w 0x12ec12280cf032e 0x1a1423180f0819f 0x19cc0a685bb0012 0x3c6067887311f2)) (q (w 0x24406e847d0079 0x24339868508c6 0xab435380f10b1a 0x21cc01484bb0c9a) (w 0x3caa01ec8f9019e 0xd7428b40f1877a 0x9c05c413986b2 0x2fd409c83990173)))) (q (w 0x3b3c26581b10f1a 0x4bc351845112fa 0x80c17c8a210982 0x1f4c10281f703e2) (w 0xf414f88f10ce6 0x33c43988f90052 0x7b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,66498742336049359281397801),(2,5704785945),(3,9445732885816805687392),(4,156),(5,97926090784102505085403161),(6,2080894),(10,3173137236947160457220),(12,64878099054599),(13,38388006895668355785924614),(15,2040049),(17,125908377215129),(18,9298023770805032714281),(20,17181605972),(21,2150185509078647855442416420044804),(22,16980599013),(23,140754468872236),(24,968391031363125350),(25,86321394720812),(26,193),(27,563001636575420442),(28,112710479093804),(29,9445872512800631988344),(30,7821991512580884537385),(32,249),(33,102816082649132),(34,15168397467),(35,14610384303065060048941),(37,19608181976366106143532830172054077444),(38,140750441898144),(39,237703832053142423362898919430),(40,12953329760),(41,2039852),(43,19948973277235043740205060),(44,2292184664664640061592714541776902),(45,11678236816),(46,106105623838737),(47,2393586807652607659465507487686722),(48,22542538801169),(49,9445818464106740031689),(51,53332622934033),(52,170158797698995300256861058696333647659014),(53,1139536614974324780),(54,2535551290036872350518069281472516),(55,14496768148),(58,8117526740525082615909),(59,7822261721962262462508),(61,309515538777341531767246757894),(67,563005483120959529),(69,72846414752968926645887181),(70,1745045),(71,116553870221357),(73,83571407069208),(77,14832803936),(80,4686026990258655608852),(81,2393579374873551648483663711232004),(83,1139527817807634628),(84,106113140916326),(85,72846488539933672048033894),(86,139098422452248),(88,118209178165392),(90,2535551290036503357078804080230406),(91,563005484933226573),(92,212947751350578494225288208400),(94,66498742218951368842371113),(99,10738671752),(100,968391030222299284),(101,55615199897253658896277525),(102,88307766506801197909340758244191817310093902952398854),(106,1139539363417817152),(109,116561117773849),(113,139103590645804),(114,9445872482004574404652),(115,572025879736844333),(118,77380476912861037133086816),(119,152462618913085260222508364629831865016326),(120,124259512541371),(125,120957017686156),(126,4685936918815998386249),(127,524942796393649328015591088172),(128,1135008821124276264),(129,436896997979971615),(130,136352327786616),(132,572023680713318447),(133,164),(134,4612194978517299503149),(135,105563317854232),(138,999917329072070758),(139,1135012667334598720),(140,1135043458424905792),(141,131954280603689),(142,963886881375977558),(144,954873082366459969),(146,954873085051469896),(148,77380144848935422935294048),(149,8855464092652247294036),(152,572022031244861531),(154,4612140928723895820329),(155,1783450743219552262),(156,55530773651492),(157,88521357631584),(158,17181450393),(159,58830650449956),(161,15369281580),(162,1126020867618955477),(163,88521223315552),(164,91818415169572),(165,132504104468576),(166,16980516960),(167,21103644591355705656607979870540136454),(168,16980353120),(169,1135023667216056444),(170,77380144848954665530359983),(171,7084274890716094791777),(172,12885884992),(173,10773096721072167100420),(174,1783483732595408962),(175,141303418388576),(176,1085493418573504608),(177,132506519912492),(178,454910294024724485),(180,463903200232415267),(185,14832853205),(186,8449626707035289428077),(187,15302033453),(189,128657692524640),(192,563009333223759917),(193,66498742336049359281422377),(194,11745419366),(195,16980353243),(197,21103948884453163779499441867626586118),(198,1085497817693896908),(200,8744788135108085153892),(201,328785314866995220),(202,463922444504834121),(203,153),(204,17181450430),(205,125357278830637),(206,405637685338925512727152355381654233358370),(207,16174817376),(208,1382812279712340875494679378108629907793010694),(209,15302402093),(210,124804502749285),(211,77380144857964065217855693),(213,277323052352001761485994983430),(214,1031449120714473517),(215,262470491963644319402769727532),(216,1751925545827958790),(217,16107044949),(218,16979787800),(220,37783433197298661401608217),(222,139103590424678),(223,563017029335490605),(224,314473344153930992212609875974),(225,130303202009132),(226,30528697701513611872092164),(227,436899197473169440),(228,129753781731372),(229,12953567398),(231,680083678659026964),(235,53332488216599),(238,2150163224646783453100124716187652),(239,122609975935072),(240,596752086557575833826491629593),(241,1071965569811243047),(242,1765436344710070278),(244,1062975420436652134),(245,141303418437728),(250,1026926272452075557),(254,1805968741356404742),(260,1135012671696379949),(261,5030631864863970247971744441483360),(262,1139542661348065376),(263,6166129837423971557860726553051144),(265,59380809375812),(268,8412688192242479210661),(275,1837526928123854914),(276,1769972933713297474),(283,8154447287659701805158),(292,139098422247448),(293,1806001730732261442),(296,33854018603831622046941250),(313,138554572243009),(324,2150158272886626212480041504374800),(326,118781131196211020866011172),(340,16106659885),(346,277331515939669833294700625964),(348,1463728159052103746),(350,262470491963644309505084358662),(356,1085473625417711712),(359,963840147165290563),(367,2292162378420161783149918089691140),(369,1026937276159164516),(371,14610393299268996825094),(377,29016581061176261829853190),(380,16107864176),(381,2576158206762257105676513871200322),(382,179227241136199),(383,118210990497894),(384,14362935495),(385,13423403111),(386,14362927207),(388,57426374792173786969088008),(389,9335119974268909715500),(390,16644219000),(391,123315045836205289259089986),(392,8560307181928007909478),(396,19608344257929180757610945773991755782),(398,215421515808933400127878594564),(399,8412553023771659157540),(401,139103926198368),(403,140754468831419),(406,10201563160),(407,8560262138234951237701),(410,15053020599040051159106),(412,16107044928),(413,119311307448416),(415,21104029984379202763163859773554819078),(418,9445818463007228371040),(419,3726688208735562678276),(420,68727060521005),(424,108309143920676),(426,15705260236),(439,16778936419),(443,11007107220),(444,387334858734755856),(445,314473948026531464624103325728),(447,277327586008310771481005129734),(449,572025879736623149),(450,129206710657126),(451,4686036000755170156603),(454,132504104411232),(455,139102516748384),(456,544996034964398150),(458,1139548160517644384),(460,12396716465226405969936),(461,314474552452529779288702418989),(462,114912724066400),(464,132505178579040),(466,132505178546272),(467,141304224292960),(468,132505178087520),(469,1080978823225409633),(480,32039854976030798694629380),(482,2535551290036872328000071144620036),(483,14228299860),(487,50583642480660),(488,68726658211932),(489,279806488733471972926366662662),(491,141304358969440),(492,9445872513898533003448),(493,250093207523047748132936032262),(497,990910679573102745),(499,277330608654923735874344075280),(500,15369142316),(502,77380144844453266335596646),(507,574472487223247164059530485842),(511,119311441764448),(513,9335137999114189930560),(516,1139541012484030508),(521,136903762026592),(522,141304358510688),(523,119311307055200),(525,1139540462862344288),(528,119310501748832),(532,9150562459341049495649),(533,42540326499453215983260148579295232096),(534,9150562459340244189281),(546,120958829699116),(560,8412580048120551309357),(563,121510733455456),(564,139103053766752),(565,121510732996704),(569,121510330736736),(570,139103053717600),(573,121509793472608),(583,1085493419445952713),(587,9335119974268372779052),(592,76473819347059323438211168),(594,4686022500403057770527),(595,141304359002208),(597,1126015362812125220),(598,140202699612256),(600,8818606645400568954924),(603,1026937271796539457),(604,1144036915529629793),(605,8523808833),(606,9482770506747171700833),(607,563017030409297997),(608,139104396091436),(609,328801260268757017),(614,141302077005920),(615,141302211256416),(616,132507057627180),(618,141302210764896),(619,121510599204960),(620,141303418986592),(622,141302076940384),(624,119311038685280),(625,141301808111712),(626,141301271240800),(627,9445732885817342951520),(630,9482761497348356440161),(631,563009333827960868),(632,77380144776888824685133920),(640,15369789542),(642,15772442726),(643,132507057872940),(652,16779067611),(654,527425930801910036836127645732),(656,108312969183333),(659,1062975419630534700),(664,990910129816895584),(668,1139539912636768352),(669,128108339978342),(671,4300331398031409449139686190055465),(673,436884902009856031),(674,1071984269831225446),(675,1071984269830963302),(676,1044959371652808806),(677,141304358903904),(679,132506789388390),(680,136904835899494),(681,128108474212454),(682,12953575441),(683,132506789159014),(688,139104127393836),(689,1117024664621449319),(691,1117020815994978407),(697,237703832053209986154140778502),(698,139105066057786),(699,68726725288027),(700,163421989087109483268703125508),(705,8707917147369972531244),(709,120960709206169),(710,9482770504547611181153),(713,9482770506747171307617),(716,139104127639596),(720,9298240007368015970349),(721,137451504263212),(726,129205368479788),(729,95668317429856),(732,9445872512799221940268),(736,65894279507321682668453932),(738,14698373165),(742,311996557012078651416225849350),(743,129205166882860),(749,4612194980716322783252),(750,15369674796),(756,8412706206641659936864),(758,68725651284027),(759,140203907735654),(760,132507191599206),(764,116556756066369),(766,1144046262788374702),(767,1004372544281559102),(771,140750441873504),(775,9335183025764078002324),(776,1139536613295833132),(778,1139548160853319900),(779,1153060609002873052),(786,7951019038278024659525579240095750),(787,140754468823084),(792,436899197338927172),(793,1801475039414403116),(794,68725584338964),(804,1053962173867958469),(807,1153060609606721632),(810,1121523864859893944),(811,1139548159443836972),(814,999917329072046176),(821,1031441426146426982),(834,15369216044),(835,4612235519711112863829),(843,9224389972431117967570),(846,968391031161798752),(858,69826371108926),(861,574472487223247164059933139029),(868,11602029752403040810052932383283328903455107694598),(874,1053963823135424608),(879,2535551292152824576236997109293062),(880,17114292381),(882,250093812170479058620862603270),(885,963886878691082305),(887,1085495068914892844),(888,108308808376356),(891,9335169522662313492576),(893,1053963823471042656),(895,118761685852262),(897,1769950939722072068),(898,1787965338231554052),(900,1805979736741036036),(903,1842008533760000004),(907,1139543212245418086),(913,1085496718383169638),(915,3252501),(917,1085496717242605670),(918,8781695138458540515430),(920,3350807),(923,563003285440045115),(925,3318049),(926,12886245440),(927,3252517),(929,14899937495),(933,3285291),(940,3219781),(941,3219821),(947,3350845),(953,3252551),(954,3252549),(957,3285329),(959,102816082477158),(961,277332120402588647808542720046),(981,4501537034272000925731),(989,454900949853773860),(991,1067470223769706644),(996,1085496718383431782),(1005,4686022498754461663263),(1006,563009333559468092),(1007,130306423800013),(1023,970580657911887446313049333795),(1080,1135035763789889620),(1087,12483231802),(1093,53332622811168),(1104,9298190421031528144920),(1106,137454323122278),(1133,101553901355202207348424720),(1190,9445872493555486244908),(1191,17181909224),(1192,999919528229519510),(1196,12349391001),(1198,436884902144081945),(1200,6788964824610383765577),(1206,120960776315028),(1208,7379562389336584855597),(1210,71637267486846572931096724),(1212,1745060),(1213,16779067605),(1214,572010485164728352),(1215,139103389237435),(1216,12752191643),(1220,1745080),(1236,12349374617),(1238,71637267518373420261245076),(1239,17181909208),(1240,101715093749800),(1242,117108324352148),(1246,14295449750),(1249,990912329042010260),(1253,101165875511440),(1255,56631627382820),(1256,68725651243067),(1265,1126002721985609872),(1273,14227767320),(1282,1135009365041324077),(1295,1253524),(1297,69825297104947),(1302,61030076817476),(1305,59380540940324),(1313,1085496718383685828),(1318,120960574963908),(1320,563017031214735420),(1328,4612172462718655627300),(1336,328785314934104084),(1337,454914145604149268),(1339,454910296172298260),(1341,486444290798067748),(1343,9445872497404179644460),(1344,50583374045252),(1355,50583374045204),(1357,120960574849172),(1360,16980598910),(1376,4685981958111746515017),(1378,120960776315090),(1381,138546787131437),(1389,68726725025851),(1390,10805772425),(1392,563017029805154363),(1396,139104999932013),(1406,534855084482157975776111304724),(1408,69827377725500),(1413,563000536661000252),(1418,12953575568),(1419,8560284664479895593158),(1422,454910297178931221),(1435,2576128491667288936085706539925510),(1436,69827377856604),(1440,7969822190145295818900),(1446,121509256011858),(1449,14429962424),(1450,563017030879158357),(1453,454910296508121096),(1457,572019281996062758),(1462,486444291267928132),(1465,382828510462550021),(1466,1130524467246309524),(1472,3763523139640452431888),(1473,486445391383207977),(1476,140754468700379),(1477,303125),(1486,81370639253572),(1487,1053962173263904832),(1493,1139548708125802560),(1497,2576128492272046993798200480104454),(1507,572024229395619902),(1508,16779067607),(1517,486444291267928137),(1519,828721711842762825),(1522,572010484828979259),(1524,572024230268117079),(1528,486444291670253609),(1529,572010484829003835),(1530,22542471659545),(1531,1080992568060772464),(1536,563005485335552041),(1540,1677885447),(1542,855705371824824328),(1548,16644579448),(1550,16643981376),(1552,572022027821768727),(1554,62129588445220),(1556,572024230469492830),(1560,463926292661215268),(1562,463918595274473480),(1567,128657491853352),(1568,983080),(1569,563012082606809147),(1570,5192893616968946859717265602453512),(1574,572022031445876783),(1576,572022030372134943),(1579,302093036623936559932040830997),(1582,572024230804463647),(1584,572024230804676655),(1588,7248584771),(1593,4686004451915929427988),(1598,1157564200911765568),(1602,292766965087592473),(1607,16643981336),(1609,1581204),(1612,118780688316700323622207492),(1615,2147688455),(1617,12953567392),(1625,328785315336847385),(1627,59380406231075),(1628,38387305919409498479984711),(1632,9335119974268373172288),(1641,524328),(1642,53332488167441),(1643,16913014908),(1647,12886122560),(1653,6174711875),(1664,8412688192243150422164),(1676,131955623100481),(1681,140754468692181),(1693,972895731307806813),(1694,531476438915391558),(1699,508960090515644448),(1701,1745049),(1717,563009333827960900),(1721,1745089),(1723,2150175607069896720337866078683142),(1728,68725987041340),(1731,118780098020886115820675078),(1740,68726657876013),(1749,436893148548169759),(1750,327704),(1753,68726658211900),(1760,574473094970082798742581878982),(1765,130307430449349),(1766,572025878931316781),(1767,139100973129882),(1768,15302041700),(1769,108311895269461),(1771,4686022498754864070703),(1774,12752191637),(1775,120960574849175),(1781,572010484829044798),(1783,436889300592893960),(1785,14899929286),(1786,129207918723269),(1797,1117021365079736440),(1801,68725584339004),(1811,563005485268705340),(1812,14765719765),(1814,120409275457693),(1817,184665178586136593),(1818,436871705521209361),(1819,572024230804963375),(1823,84023923518899137250795537),(1828,454910294360268805),(1830,140754468946125),(1834,572025878663061566),(1837,9298276037813899034733),(1855,1053968221517553861),(1856,1416249784221313715604778705854924835998793734),(1873,9224403481030506987717),(1878,9150670558376892497964),(1898,125357748953229),(1902,572010483352567839),(1905,4686017983609291055126),(1910,64877494984711),(1912,572024779554152486),(1921,572022030170857531),(1924,572010485097603104),(1938,9335137999113988702248),(1939,139104060407995),(1943,21104030014093995831937954097104289798),(1944,9261296970277437530260),(1950,508960089911697440),(1958,139104396091610),(1960,572022030372397118),(1968,140754468700347)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x42a048c0910011 0xf441c40cf82ce 0x164c03b80fe807b 0x1a9c01486f50c02) (w 0xf434084bb0c9a 0xf641c81f7055a 0x389c15e82031071 0x9e413b8db31b02)) (q (w 0x342a588a30fa6 0x9a44788029007a 0x152c0978269056e 0x1de014803d001a) (w 0x2403b86e110e5 0x3203bc03d001a 0x42e01e80ff8542 0x38b42e0847b0889))) (q (q (w 0x19e408582610012 0xab4276803d001a 0x42e32686810052 0xbe40858c4310e5) (w 0xa203bc8f100ee 0x23e468c810b8d9a 0x1de01e800d00ee 0x1de03b805311ed)) (q (w 0x16540f8854300d1 0x1a656d82690b4a 0x7fc03bc07713e5 0xf4085800c83df) (w 0xf404388f8807b 0x23c40f782f91072 0x1fc131403d80ee 0xf4342800880ef)))) (q (q (q (w 0x1904781403d811e 0x22e1a6808a80ff 0x3182047c3a71711 0x32085c6670c82) (w 0x11fc32b41ef894e 0x200c00f88008403 0x856256800c8423 0x83210bc5b30011)) (q (w 0x105c1f1420d829a 0x88601e888c843b 0xf2112c5f90079 0x14240c8422d896e) (w 0x8e600f8eac8323 0xea047c469011d 0x153c1f6403b803e 0x1fe03f84ba8477))) (q (q (w 0x17a211fc65b0d61 0xec431842418776 0x2de22f80b68487 0x1732126c01f0855) (w 0x104c105424f8c96 0x6600c83188417 0x772027cc09009d 0x3bb402541dd99d6)) (q (w 0x94e3ed86248097 0x3212ac66507ed 0x19d400642578cf2 0x96e33b800c84b3) (w 0x3212ec6cb0019 0x1ae400642718d9a 0xa162f7800c84ef 0x32143c5eb0019))))) (q (q (q (q (w 0xa5c006428f8be6 0xa4e259800c8523 0x3214ac2a70019 0xa8c0064297854a) (w 0xa6e1eb800c8533 0x3214fc4150019 0x1b0c00642a18d8e 0x36360800c8547)) (q (w 0x12e2152c6a70bf9 0x1a9c33f42a78d4e 0xabe35384bc8557 0x22158c6a70b19) (w 0x37c00440dd81ba 0x3ae075800881bf 0x2206bc0d70011 0x38400440d981b2))) (q (q (w 0xace242800881c3 0x2201cc0390011 0x120c0044097812e 0x5060a080088577) (w 0x22074c0e90011 0x11ac00440338066 0xb0e23d80088583 0x220a3c1470011)) (q (w 0x3d4004413b8276 0x3e607c800881eb 0x2207bc0f70011 0xa3c02d400981e6) (w 0xb1e283861c81e7 0x223a16ac2c3173d 0xb6624881df032a 0x18fa16dc0ff04c5)))) (q (q (q (w 0x3742e7407780ee 0x47e08f82a685c3 0x270a189c0ff0545 0x51c055417382e6) (w 0xcc07d40ab8276 0x12c42a343178122 0x51c01c805b030a 0x18e45d5866f0276)) (q (w 0x54479386a30006 0x7ec05980411132 0x13740724319841a 0xe740fd8bab0d46) (w 0x774219804a8643 0x315c58e888f038a 0xb4c18d8a7707ea 0x138c1ab803906ea))) (q (q (w 0x18ec32c8bab09aa 0x3c9c35188690006 0x22143e580e502a2 0xc646128e490166) (w 0x88410688870642 0x2f2218cc0411132 0x61c1598b9f0a0a 0x2a84447831b8d46)) (q (w 0x226432086430c8a 0x2a8418d43218082 0xebc0f980cc864b 0xb7c16e8325111e) (w 0x2a84351845119aa 0x30941908e49110a 0x352066c7cb07b6 0xac434f8a7f0cde)))))) (q (q (q (q (q (w 0x3363008041019a 0x1744098814f0d61 0x155c35d888f0e5a 0xf6c44381fb112e) (w 0x7e444287cb18a2 0x10444c8641027e 0x2dc22b83468263 0x226c60085a71672)) (q (w 0x39240fd8897029a 0xcc07b414f8f96 0x225c0a6889a81ef 0x76c516878285bf) (w 0xc408f811483b7 0x222c33183e68063 0x9641aa41158992 0x16044bd411f84b6))) (q (q (w 0x7ac00643218afe 0x47c0768354864b 0x1984348432983d6 0xdc416083548663) (w 0xdc436a433d8afa 0xd1e1b883548687 0x2472190c3210685 0xcf419243439706)) (q (w 0x4121a7c441087a 0x7c1a78105833e 0x41600f810486a7 0x163c228833110fd) (w 0x8e40cf889904da 0x53400f892d06a6 0x16042be81050626 0x7c0af83531c16)))) (q (q (q (w 0x77c006410586e2 0x77e0ef865c8473 0x23e2189c14d108d 0xcc6462891d17b6) (w 0x163c2288b6d0051 0xd4c16b802886a7 0x321a9c32103d6 0x47c19e8355087a)) (q (w 0x34a1acc1eb06e2 0x1cd4348810704d6 0xf04384865f006e 0x5b4192849107d6) (w 0x22ec1d787cf113e 0xb7400781eb0472 0x29840cf8970801f 0x2a5c2c78331001e))) (q (q (w 0x191422888b91502 0x47c19e82391176 0x15ac082835303d6 0xc841b883590a0e) (w 0x67c449400f829a 0x20fc1aa850703ee 0xde0f5837101da 0xdc0ca84910649)) (q (w 0x22fc0f5823911fe 0x3c08f832111e2 0xd52007c33d06e2 0xdc400785b1069e) (w 0x10f4220800c801f 0x34e1b8818c806f 0xd0a076c2950545 0x60442341058302))))) (q (q (q (q (w 0x155c0cf8461020a 0x34c007858f08a2 0x187c1a38507029a 0xdc00783a503d6) (w 0xf201bc33d03d6 0x34e049803d800a 0x534112819f1135 0x114459c8467006e)) (q (w 0x2ce2082c0370b1e 0x41e01b858f08a2 0x67c44d809b0459 0xdc08281070322) (w 0x370201bc14d0c02 0x37407a4105962e 0x5b676a80fa820f 0x76a0c0cd4b0459))) (q (q (w 0x32cc4e7849f06ae 0x241c16982ef040a 0xeec29883e102ce 0x1ac4046809b043e) (w 0x8b413d866700fe 0x60440283071162 0x12ec3208847123a 0x18ac252837e80ff)) (q (w 0xbbc289831506ae 0x63618384bb05a6 0xd5431085670709 0x133426b8473006e) (w 0x7c40c683e108ce 0xffc10289071252 0x193410f8d0102ce 0x22041dd83070fc2)))) (q (q (q (w 0x8b448e802700fe 0x211c0c088050406 0x9d4184407f8976 0x9c10f807f02ce) (w 0x211c0c08805011a 0x80c1bc407f845a 0xeec680842d07ca 0x234326827d04fe)) (q (w 0x1fc09780bf045a 0x6044028847004e 0x1aca0c6c3070976 0xf9405c849d06f6) (w 0x7c41dd8d01085a 0x4bc0c6820312ba 0x20140fb808d00fe 0x8b432683070302))) (q (q (w 0x12ec32088471162 0x78437883de80ff 0x4545e3418d8802 0x12ec3208f510932) (w 0xb4c69d8afc822b 0x2fd40c689cf0106 0x241c20083b703c2 0x80c1028929022a)) (q (w 0x45609788c51162 0x643c686ad11b5 0x9f425d86410362 0x78427a820304fe) (w 0x4bc46287e11252 0x62c37f4191920e 0x1f8448384010322 0x64625d88c51162))))))) (q (q (q (q (q (q (w 0x222c10282030355 0x9fc0c884990992 0x1f84097811504fa 0x144c2b785ae822b) (w 0x25b20c8c00b0a2e 0xcec0cac08d0136 0x231442381150357 0x59c3784115900a)) (q (w 0x6c604a821f07be 0x1fc48e81150459 0x8b203fc22d1a96 0x7dc2604115871e) (w 0x25f42ba84510d46 0x4bc102891917e6 0x20fc0c08093022a 0x100415d8e2883b7))) (q (q (w 0x76e11681db11fe 0x1a8c0f0c4c10561 0x10041db81b08547 0x132c66a83988363) (w 0x3c9c3ac84510f1e 0x273c2c783610016 0x25410f81671466 0xb3c41d88750316)) (q (w 0x4bc64f83c30c82 0x8b40d880930976 0x62e0ed8181060e 0x10040a282370061) (w 0xd54282897a8063 0x12aa0a2c47f08da 0x13047a6816f0772 0x1a8435182b10b1e)))) (q (q (q (w 0x62c018883b028a 0x76c116864d055a 0xa8c35040318976 0x9ec4ae82bb04ce) (w 0x8b432682ad0062 0xc60c080930976 0x19c41aa8649014d 0x8b4018863b0cde)) (q (w 0x29e04a860e8063 0xb4c12584f70a29 0x87c1f0879d02ce 0x10c41dc808d08ca) (w 0x1a8c158858f1e9a 0x222c22880a70d42 0xf9424c897d059e 0x1934156812f0062))) (q (q (w 0x24c11683c30c82 0x12ec03f81db0302 0x373a018c07f022a 0xf9405c40a781ba) (w 0x4bc10c8203085a 0x20b4102887d029a 0x87c04980a710da 0x19340468a1f0436)) (q (w 0x9f413a822d0976 0x32ca053c27b04fe 0x1fa08ac027181a 0x1022053c031014e) (w 0x19cc10083271a46 0x19bc2cc8394828b 0x28b41ab87828303 0x7c43588355063e))))) (q (q (q (q (w 0x1964337867102ce 0x180426086a3043e 0x2a6c4a682d30562 0x23415d864d055a) (w 0x3d444358879045a 0x9420c5c4bb0c82 0x351c35a866305ee 0x12645e38deb1116)) (q (w 0x4bc25d86411ea2 0x6de0db87ba8363 0xb4c0db818b1059 0x6c443a83b707c2) (w 0x21ac50f809312ba 0x8b404682bb10f2 0x1a8c33785828127 0x44c0ab805512ea))) (q (q (w 0xeec76a80fb01f2 0xab44ae82671536 0x2cc116808d0576 0x44e4d686a280ab) (w 0xac20abc08d1359 0x18ec1dc86a11e9a 0x12ec32682ad02ae 0x5b20abc22d0576)) (q (w 0x2dd410d83e1018a 0x43c0ab86a30c76 0xaec156809300aa 0x3ea049c22d011a) (w 0x2dd425080c589c6 0x55e15d83950d4a 0x3120c5c63b1359 0x3161f083dd1daa)))) (q (q (q (w 0x55c0c5864f0776 0x43a0abc08d0576 0x2f9402a88bb0b16 0xab40ab809310da) (w 0x26b202ac22d0576 0xaec02a8f270776 0xc4053822d011a 0x7840a2403180fe)) (q (w 0x10c13040559e4e 0x151411c830080ff 0x36142800c8127 0x98a053c7db0d91) (w 0x9c401740d981b2 0x16640c38354828b 0x55e34f86a11c9a 0x70c0c5c0df01f1))) (q (q (w 0x2a840ab869b043e 0x15842cc83550062 0x2341714157923a 0x287c17141b1812e) (w 0x6c40ab86a30576 0x24740188aa1055a 0x95c14c807e82af 0x95c14b80d880ff)) (q (w 0xab40cb82e281b3 0x16a0edcd4b036f 0x51c48c815582aa 0x3e407d820501ae) (w 0x3b543df8365018a 0x65454d82410676 0x6c41dd883f0136 0x2e2062c1b7055a)))))) (q (q (q (q (q (w 0x80c13481e1990a 0x26d406e887903e2 0x22fc21683e5015e 0x8de3fe812f107e) (w 0x11442b586491535 0x1a3c6c08363056a 0x37c43c826915b6 0x6dc0ab88a901ba)) (q (w 0x40a120c2ad0362 0x74c22e81fd0732 0x40e3bd895d0d1e 0x98c12b82e71ca9) (w 0x1c9c081826910f2 0x38d400e80890e52 0x27411180bf0176 0x100447f8241137a))) (q (q (w 0x55c3ec8237060e 0x6c410d883f0786 0x4bc02981b7055a 0x760ed87fd018a) (w 0x19241708ae110f1 0x2b141ef8d0108a2 0x55c300801d02e6 0x6dc15681b10776)) (q (w 0x20fc1028918803b 0x31606e82da8113 0x196432d866110f2 0x760ab8089003a) (w 0x226209829b135d 0x7415681b102ed 0x40e1488198803b 0x2601980dd0011)))) (q (q (q (w 0x374400e8c931125 0x13c62e80ba803b 0x2a6c19d816c809f 0x2ee04681950136) (w 0x196c22a8495014d 0xbe373802e82af 0x5b62bf857d0e59 0x6ba0b9c0ff0b59)) (q (w 0xf4416e865f0cc2 0x16a0cccd6b0d16 0x1a8206cc07f01b2 0x6be55081ef02a2) (w 0xcc42b5859d03b9 0x1f841e1845102f6 0x6c6462801d05ae 0x200a0dbc1ef0c9d))) (q (q (w 0x74e0ac800500a6 0x87c54d8e5b0a41 0x88404d808d00a6 0x5520edc01d03a6) (w 0x138409d8147135a 0x2ec1dd833b02ab 0x57c04d808d12da 0x6bc0e981db0442)) (q (w 0x664349415f832e 0x392461283c083a7 0x74c22b8cb7016e 0xc5c06c41d38b36) (w 0x59c39e41db8006 0x1fb444287cb03a6 0x26c046807483df 0x7444b81ef0442))))) (q (q (q (q (w 0x13445cf41ef832e 0x85414782c70c3a 0x4ec0a384e700b6 0x7ac27883a50676) (w 0xe9430e41fd8136 0x223c54082d7110e 0xd5412c82870472 0x114416082c3006e)) (q (w 0x614117422383d6 0xa541504237852a 0x29ec2d2806c8483 0x1f2c16b8a77010a) (w 0x12a042c7ed110a 0x9463228a33196e 0x98611183c303b5 0x187c2c78a330aad))) (q (q (w 0x51c02d828f0c3a 0x221c1d282610276 0x1b2042c1eb010a 0x22143e586df08be) (w 0x21604281710fda 0x13441aa825b01d9 0x16c147861d058e 0xe940ed813b028e)) (q (w 0xf0c1118085110e 0xeec0aa408583d6 0x2344b681fd0176 0x7ac04282210136) (w 0x65c00e889b03de 0xd52042c1af02be 0x1fac16082c302e6 0x9240a9859b15b6)))) (q (q (q (w 0x3ea076c0050786 0x51c07680f700f2 0x2b6c3f580d90066 0x1412481530b36) (w 0xe9416340798786 0x1bac54082d70242 0xd5412c82870472 0xf0c22882c10586)) (q (w 0x1403c880103d6 0x9e410180b480f3 0x1fc3f58269056e 0x4ec0a3805b039a) (w 0x54c03c81db0246 0x1412487ef0f82 0x1f411b40798786 0x59c02d80f9139e))) (q (q (w 0x4ec0a382d31daa 0x2ec54d821f0676 0x88404d808d12da 0x65c0af808500f2) (w 0x9244024079803a 0x21655081b680ff 0x51c4d680f30c39 0xeec19d84e10276)) (q (w 0x26c046896d0176 0x2340bb40b583d6 0x155c30f40ed8442 0x4d444383a501e7) (w 0x169c1108b83050a 0x78c5f840f783d6 0x23429883011966 0x5bc4438b83050a)))))))) (q (q (q (q (q (q (q (w 0x46c07b809b0b4e 0x118407940f98fda 0x4ec0a3805b051e 0x26c07c83a509e2) (w 0x169c08d81eb01ee 0x3ce0cb801d00f2 0x7dc07981af1135 0x1d4421407980f2)) (q (w 0x7404280b5108e 0x1f9c06d809b011a 0x90203ac079032e 0x155c2a34079851e) (w 0x2d62cc8c3e810b 0x143a079cd4b0441 0x3de2cd85db0dca 0x382a07cc053191d))) (q (q (w 0xa7c081412184b2 0xb4c10e407580ea 0x169c0b7809b0a2e 0xc22881988207) (w 0xb1209ac59b14a2 0x244004413b80a2 0x10408c400981b2 0x243f540d980ea)) (q (w 0x260438737032e 0x59c063814912b1 0x8cc043c9a90466 0x1d400e800902a6) (w 0x266d680d90442 0x5044e580c3143d 0x95c06240c38466 0x1cdc06187eb018b)))) (q (q (q (w 0x65c0a940c38442 0x36400480750186 0x246a587ec8013 0x31e6a580088187) (w 0x1f0406280690fd5 0x1d400e80c70fde 0x352c40240698186 0x1f9a034c00900d2)) (q (w 0x2403480c39a96 0xf9409781e08013 0x86421681f10406 0x86c02980b3060e) (w 0xdbc289406984d2 0xf8416982e5023e 0x230c2f680c788a2 0x59c1dd805300d2))) (q (q (w 0x31443f801d00ea 0x14110808d043e 0xae4005406983ee 0x145c288845d09ee) (w 0x2a6a005c57709de 0x75c228868906a2 0xf9413a80b9056e 0x80c216809d045e)) (q (w 0x86405f817903a2 0x2cc18380271966 0x86c00e864d025e 0x21d20a0c21f02ce) (w 0x33540c683e70926 0x21f443684cb098e 0x16542cd82690d12 0x14097800b0b4a))))) (q (q (q (q (w 0xf9c6d582bc8293 0xadc1018d8103e2 0x166c2ca85a50292 0x4bc64f80050016) (w 0xcdc1a081c48017 0x50400580010596 0xeec10f8167018a 0x740348c9f011a)) (q (w 0x141108075025e 0x2a6a000c00901b2 0x145c12c82d310e2 0x2e04683bb0956) (w 0xcc54d8df50b05 0xa540eb805b08a2 0x26f411780b901ae 0x5e4216809d07ca))) (q (q (w 0x32cc10c80bf03e2 0x4bc0598307004e 0x3140b38053011a 0x1d6c0c8405b80ea) (w 0xe643c8878f0eea 0x142658139040a 0x16c46280c7025e 0x2c2c7821b0776)) (q (w 0x23410f816700ea 0x54c101801d000a 0x226c0fb889b0166 0x2622000c0010012) (w 0x406d800b8202 0x603a80090166 0x31f435084030d3d 0x249a004caa1112e)))) (q (q (q (w 0x6d202dc25d04e2 0xd52034c001032e 0x87c2cc81c30316 0x80415d808d0d46) (w 0x2a6c290821e8173 0x31e55080b8818b 0x8140ac40d98002 0x26bc11a83d88273)) (q (w 0x249a0a0caa100b6 0x14110805b0076 0x88409c814102b2 0x1a40008159000a) (w 0x1a7c0c384968077 0xac066405b8d42 0x1f2c06a869b0ad6 0x35dc128402b910a))) (q (q (w 0x81c5fa8c2507b6 0xac351858f03e6 0x16c7248f3d038e 0xae1d787cb110a) (w 0x1a6c54b8b8b0199 0xac09181db08a2 0x2a84110805b0166 0x370403983aa8057)) (q (w 0x180455081db0cae 0x1c4197407380ea 0xacc0828a810756 0xc14443807308a2) (w 0x223c0158563049e 0x1f2c300864d0852 0xec03a82210166 0xae00e800100d2)))))) (q (q (q (q (q (w 0x125c1de80cf0955 0x1c6550831b0b1e 0x2fd400e86091465 0x87a039c4510996) (w 0xef40b3844f01d2 0x163c24b8a330526 0x33655081db0d46 0xf6c51986050031)) (q (w 0x190c00e84f50f96 0x1cc0678127025a 0xac1f28071019a 0x1a401d80b30442) (w 0xae000801d00ea 0x1a8c2c7808d0189 0x4550802b0576 0x31c110402b803a))) (q (q (w 0x4034802b000a 0xee0a288968057 0xec00280b90441 0x1a40008aa10056) (w 0x2e0c21e800c8057 0x1a7c350858f1982 0x7dc63e88971542 0x400e802b03f6)) (q (w 0xae2b080b4801b 0x348c34f8e4d1e49 0x1a406c80da8077 0x7fc4174071801a) (w 0x210c138803a80e7 0x1a406d807100e6 0x60008aa1001a 0x2ba2006c2dd16d9)))) (q (q (q (w 0xb5c03d403b81aa 0x1c612d812080d3 0x324c14882311bb9 0x16a400640018002) (w 0x5f4778400d88b2 0x19941f383c1098a 0x12642f1801880e7 0x1cc3ed80a71d02)) (q (w 0x12ec0d181588033 0x65c08740738002 0x1d6196819b0002 0x5a462881ed00ad) (w 0x3c9c228801880af 0x20bc0fc805710d2 0x16a42cb81651862 0x7427a8a330b1e))) (q (q (w 0x221403980010c82 0x144200cc1f50f96 0x13cc31c85050076 0x7433381308077) (w 0x35435140578002 0x19cc078872b1982 0x27c0ea82bc816b 0x223c771825505f6)) (q (w 0x21a44bf83ad016a 0x221c2ab803b00ae 0x341ed81f9027e 0x190400e8019105e) (w 0x1d40fa87cb110a 0x4018889b00e6 0x462006c03501da 0x1cc32680011b9a))))) (q (q (q (q (w 0xd40068681003a 0x666a5810e801b 0x44a01dc0c31071 0x35cc44b4057812a) (w 0x3417c80010062 0x46e6801c80eb 0x1d405ac339013f 0x67c16f400d801a)) (q (w 0x1d6000800d0062 0x2fdc352863b0fbd 0x14e41d3808f0d42 0x1d417c892908ea) (w 0x34000803105be 0x108404b806e80eb 0x40c110406f801a 0x20bc037888714f6))) (q (q (w 0x4087809f03ea 0x7403a85a7001a 0x36a037c00d033e 0x740068005029e) (w 0x1be03783c30002 0x87c0b383bb0a39 0x405cc221011a 0x1bc00e80750b4e)) (q (w 0x64a006c00d033e 0xbf45c087791b0e 0x3405a807480df 0x1d60f382a4801b) (w 0x2d6396816d0622 0x20ba061c1fb0019 0x30c0d180010062 0x30c04f882e8187)))) (q (q (q (w 0x2d541578028813f 0x31632d86810c9a 0xafa063c231013d 0x9ac41680510516) (w 0x27c063865b14a2 0x167c03980c3018a 0x40068601003a 0x340fd809f1ae6)) (q (w 0x211c017882e801b 0x210c000822d001a 0x4116882e80e7 0xaf42aa81ca813f) (w 0xe4429b85e302f2 0x55c053849d1972 0x13d45aa85950b4a 0x432d8641003a))) (q (q (w 0x30e3e2883108b6 0x2d4c6f982750bfd 0x29c24c883b05fe 0x30c5aa85950b4a) (w 0x65c08089611066 0x116c04f88310f8a 0x1a046208641003a 0x27e00080730cb6)) (q (w 0x97a061c3131085 0x10c3bf829d00fa 0x31625d815880fb 0x4519818916c5) (w 0x11d471440c7803a 0x35cc00080311136 0x82c03a8548819b 0xcec1ff83010002))))))) (q (q (q (q (q (q (w 0x18e431e805680eb 0x221c2b48ac100ea 0x3341ff833b111e 0x74326800d0302) (w 0x226c23a82df0c02 0x15e6b980010062 0x18fa03ac0dd13c5 0x13cc1a5834d0556)) (q (w 0x273c28982ef00fa 0x2ec0b382d3042e 0x2341dd821f1536 0x7404d8681001a) (w 0x65419d800100ae 0x15e0008d73018a 0x18d41e082290ffd 0xac20d407d952e))) (q (q (w 0x189c191402b811e 0x3360cf88428177 0x2314047830b0835 0x23c1d380ba811f) (w 0x544015408f918a 0x56a015c00d108e 0x84c2ea857b0022 0x1cfc12584f7184a)) (q (w 0x3400087610ec6 0x8aa008c01d18d2 0x16404e8f2f0aaa 0x346048c73009e) (w 0x31a432d8057045a 0x743208c4d0b36 0x8c406587e70002 0x115c22f801104de)))) (q (q (q (w 0x2944006859b1672 0x8b4015865b003a 0x2d02008c00100ae 0x2f7c41980f50842) (w 0x114400889b1012e 0x402b822d1672 0xac00e859b00a2 0x85c0834011819a)) (q (w 0x8b4008882e8057 0x13a008c00100ae 0x29ca027c6410142 0x3404781b118ae) (w 0x740088e490c82 0x4333815108a2 0x31cc1e783d280b3 0x742ce80010c82))) (q (q (w 0x127c614804a811f 0xf043a183c9120e 0x16740478c5703ba 0x1f8400e8e490c82) (w 0x442047c0010cce 0x31742518c2101a2 0x81c11381e50506 0x2db4381870f05ba)) (q (w 0x164183808f196e 0x313430384cf099a 0x22042b582310cce 0x11440a8817b0fc2) (w 0x14432080570306 0x4008807f1c92 0xa2c6514059803a 0x544458407f80a2))))) (q (q (q (q (w 0x15c03f818300b2 0x21a02cc0510022 0xe9c09e407f847a 0x164028807e810f) (w 0x52c49440598022 0x15c106805900a2 0x674125405980b2 0x34000801d0e96)) (q (w 0x2a203fc00d0c66 0x23e04b80fb0066 0x11440638051001a 0x402c859b1672) (w 0x1fc05e801d0022 0x31a465b845108ae 0x8b42cd8a511672 0x4425f805100ae))) (q (q (w 0x164000865b003a 0x9d4094823e812f 0xbe401b84d90276 0x14432080570006) (w 0x25c02c80010022 0x8f416482f880b3 0x14404b8059013b 0x1364026405980ae)) (q (w 0x15c17c804d80a2 0xc6202cc059012e 0x24410f8167139e 0xdd416982f1060e) (w 0x19043518bab0072 0x15c116810f02a2 0x7402c80110002 0xc740374039801a)))) (q (q (q (w 0x9c1038b5b017e 0xccc29d851880df 0x31c03788870656 0x125c34a8dcb196e) (w 0x139456e80390b1e 0x60c072812309c6 0xb7c44d810902a2 0x39243e58885001a)) (q (w 0x21a400e8011021e 0x1640008057045a 0x30401085788073 0x3dc1e58c73009e) (w 0x5ac0cc812308ae 0x2944084859b026a 0x199c724800d03a6 0x21a43e58039016e))) (q (q (w 0x74008810f0c82 0x15c1168059110a 0x155c055404f8002 0x31cc144406f874a) (w 0x1eac62b80610762 0x199c00e864102fa 0x28c71940978002 0x288c251849f026e)) (q (w 0x384c1d88637048e 0x143404b83c10e0a 0x165403784f5078a 0xbe443486670b1e) (w 0x221c10b81cd009e 0xe405b812300da 0x1f2c08786411c92 0x8b400e8011110a)))))) (q (q (q (q (q (w 0x1be02c800100ae 0x2160c285f10109 0x31cc0608021026d 0x13d428783cb0e0a) (w 0x2ce465b81a5010a 0x734036888700de 0x2dc7248123042e 0x21a444287cb19be)) (q (w 0x74008810f0c82 0x8b402782f90072 0x1b602c800100ae 0xbd469e8061166d) (w 0x1c8c3e4888f02f2 0x221432085570e56 0x19405f40618f96 0x127c09b80a30042))) (q (q (w 0x18dc1238a230946 0x25c58e83c10e0a 0x1434085806100fa 0xd541e288870a16) (w 0x1a2c1e88b010dbe 0xc22882c30582 0x2dc02782f900da 0x221443486670072)) (q (w 0x1904724822d0f96 0x43c00e801100ae 0xaa010c00100b2 0x54433985a30122) (w 0x16402b822d1136 0xae00680210002 0x2ce465b845700fd 0x2dc32d8a510b36)))) (q (q (q (w 0x97a01cc01d0002 0x10c0e480eb053a 0x10e00682170042 0xd54070867d13c5) (w 0x51c02184d10a0e 0xac01c82f9001a 0x444428021048a 0x15c02c8001045a)) (q (w 0xae04881068023 0xb0c16082e106a9 0x44010800d0056 0x15c41c8011832e) (w 0x1440a880028043 0x136409540398442 0xc22880291672 0x144000803911f2))) (q (q (w 0x8402b80110442 0xe9c0a88f608053 0x11441e381068073 0x23e4026812b1672) (w 0x14400080290072 0xa602b80110442 0x15c00880870441 0x114404740398052)) (q (w 0x2740958b39018e 0x401c88f9071a 0x441108051001a 0x46014802100ae) (w 0xe9c31386f70b71 0x5640068053125a 0x440008057045a 0xcc58a89808043))))) (q (q (q (q (w 0x8c418680fb01ea 0x564006845100a2 0x440008057045a 0x67c72d868a8053) (w 0x1a0402b822d02b2 0xa400880010cb6 0x4600680530042 0x125478480670265)) (q (w 0x1d8c3b2824b0e76 0x116c00083c3045a 0x1a1c04f40218022 0x196c1e18011003a) (w 0x17474040298002 0x8b4006826f0216 0x1f6c010868f0786 0x1654034807b0a1a))) (q (q (w 0x196c3438b390b4a 0x19040148ceb0f82 0x4008845b003a 0x1d9c085826e8043) (w 0x29c66a830f1766 0x8b4006806902ae 0x196c34786870786 0x33ac59c85a50b2a)) (q (w 0x116c00e80010c82 0x8a2019c0290022 0x83c28687530486 0x5c01f8049031e) (w 0x8b401080330026 0x196c34786870786 0x33ac59c85a50b2a 0x116c00e80010052)))) (q (q (q (w 0x4640cb8c190022 0x41e1822d0022 0x4e00680530d02 0x41e1822d1839) (w 0xa3200bc00d00a6 0x2b440240219932 0xa600b8013032e 0x3144010820703c9)) (q (w 0xa40e08e49189a 0x5c320801d0022 0x19cc02d40218002 0x226c158802110d2) (w 0x3401a88850f96 0x193400983c3045a 0x400b80110c02 0x41e1822d19a6))) (q (q (w 0x3401781b28043 0x4c66b402f8042 0xe62ef83348067 0x352017c02f0065) (w 0x37ba019cf2705c2 0x12c18e82d7004e 0x126477187ab1c6e 0x21a43338e49075e)) (q (w 0xa4320801d0066 0x1304442801100e6 0x226c00b802105f2 0xf0c116800d0026) (w 0xa9a01fc001005e 0x2046f9867101ae 0x24435180af077e 0x130417f872b01aa))))))))) (q (q (q (q (q (q (q (w 0x226c008802105f2 0xfc447800d0026 0x41e1822d005e 0x57451686b08087) (w 0x2e041c587730502 0x2d6c6f7831505fa 0x221c16b80270486 0x3144333803f0086)) (q (w 0x2214014803310d2 0x3444d82f90982 0x84039802f045a 0x7400883c30026) (w 0xfe00080170c82 0x12645f4803904a5 0x68472487030e1e 0x21a433387cb007e))) (q (q (w 0xbe426080290066 0x84039800d1136 0x190400e80110026 0x8b40178885002e) (w 0x375a01cc0010786 0x5471a81e50502 0xfc0d087030072 0xcc434866718a2)) (q (w 0x4403980291c92 0x1f2c4428641003a 0x4116889b0982 0x8401782f90026) (w 0x4e00680170786 0xc3c15e87311c7d 0x1a2c2d287db07a2 0x432080110cb6)))) (q (q (q (w 0xc444d4015803a 0xd407940178002 0x45c00840218026 0x2c0084029806a) (w 0x8401a80130442 0x80c76e833e8043 0x440978c9f03e2 0x52017c001003a)) (q (w 0x25f4263849503e2 0x4bc64f802f0d12 0x8400c80010022 0x5c00080130442) (w 0x2e200ac029006a 0x5c000801d0026 0xc5200ac015006a 0x221c0138c5101de))) (q (q (w 0x20bc08782d302ce 0x65c54d821f0c1e 0x180426086a3011a 0x29fc3e588690562) (w 0x1a0415d803100aa 0x43268641002a 0xd41108011001a 0x2345ce400d8026)) (q (w 0xb2c00e80130442 0xd4062800d05a2 0x362ee80018002 0x225a008c1f70049) (w 0x1a5a009c8690692 0x96c10a84670772 0x22c08f897a802b 0x5e00085010a9e))))) (q (q (q (q (w 0x200cc0230001 0x1bbc000401d85d2 0x8e28180008043 0x2012c51b0001) (w 0x148c00040298a4a 0xc61758000805f 0x2019c5bd0001 0x14a400040398aba)) (q (w 0x10e2d88000807f 0x2024c48f0001 0x3114000404b8c2e 0x13e38b8000809b) (w 0x2028c3e90001 0x228400040539cfe 0x15e031800080ab 0x202ccea30001))) (q (q (w 0x3cc4000405b835a 0x1862a8800080bb 0x2031c54f0001 0x154c00040678cd6) (w 0x1b60b1800080d3 0x2037c5010001 0x149c00040739486 0x1f611d800080f7)) (q (w 0x203fc6150001 0xb40004081834e 0x21e0f48000805b 0x2047c0e30001) (w 0xd14000409782ea 0x27e0a18000813b 0x2050c6110001 0x6f4000406b80d6)))) (q (q (q (w 0x29e0b080008147 0x2045c08b0001 0x161c1524001914a 0x1bc2a48545030a) (w 0x113405289bc8153 0x11046ef89bc814b 0xeec1aa8001008a 0x18c045801d00e6)) (q (w 0x44005401d80de 0xd52008c0c50017 0x8243e4839b0862 0x26c298805d0602) (w 0x22c03683c3011a 0xeec000806300de 0x76036801d0022 0x29418087c906a9))) (q (q (w 0x26400c82330192 0x22c1dd801d0002 0x168200cc06f00c6 0xeec00087df0b02) (w 0x760438067013e 0x4c1c3838310f9 0x26c02e897a8027 0x44009806f011a)) (q (w 0x4e6a58019001a 0x41f0825900a5 0x1bea00cc09b0776 0x5400c404584b2) (w 0x254037800d0016 0x7ec006400b8026 0x5c0058845124e 0x1b2005cd4b0026)))))) (q (q (q (q (q (w 0x2c44d82731596 0x2a413b400b9ae6 0xeec32a863f0a8a 0x7c0308235129e) (w 0x20c2005c06f0016 0x6ac009c89f0986 0x200cc2cb059a 0x2c00fc02d0776)) (q (w 0x35cc008801880a7 0x7c02987ef001a 0x5c00e80128023 0x2c3f782cb059a) (w 0xdda008c01f0022 0x4e0088099013e 0x2c44281f70075 0x4c00880b30786))) (q (q (w 0x2d2005c01f1ae6 0xa2008c06f00d2 0xbb2009c2f900c6 0x1ac050808f06d6) (w 0x1ea00bc00b00de 0xa2008c06d0022 0x7ac049401985a6 0x47a00ec06f050a)) (q (w 0x1bc14281eb0102 0x1f4194401d803a 0x7ac00e83a500ae 0x20ba00ec28500c6) (w 0x64540401f844a 0x223c0158451006e 0xb0c1c283548033 0x6401585c5077e)))) (q (q (q (w 0xbe2014c06300de 0xac014845101ce 0x142014c00b044a 0x3174179403b8122) (w 0x14e320811500ca 0x46202bc0db0fcd 0x186005803501a6 0x2c0422880290005)) (q (w 0x196005822102a6 0x85c03280290411 0x8840378021010a 0xd4005801f02a6) (w 0x374c08e402980d2 0x27c0088051007e 0x1a4005822100de 0xd400f80290236))) (q (q (w 0x59c02940118016 0xb4c13a81d9007e 0xbd42e884c3047e 0x6e40bc85490a8e) (w 0x190403780630042 0x46c01d40218cb6 0x4409280210053 0x43c3e58061003e)) (q (w 0x2c069803502a6 0x25c0094011832e 0x1f742c78b0b05a6 0x46422d800500aa) (w 0x2c0a9822100de 0x95c03b4013806a 0xec1a4886901fe 0x7417c820500de))))) (q (q (q (q (w 0xd402b801302a6 0x460cb800b0022 0xb40278b4d00fd 0x4c08d80168027) (w 0x41d6819700ae 0x2c0518221005a 0x7b42b940018022 0x22640028c8e8023)) (q (w 0x400588f7006a 0x18e402440018082 0x2e0168bc8800b 0x2c02009c08d1535) (w 0x73a00bcb390376 0x26c015401d8106 0x86233844e803f 0x7634e801d0a61))) (q (q (w 0xfe34081170189 0x20c400d404f806a 0x4bc64f800d03ee 0x6e01a810f009e) (w 0x13e01682bb00fd 0x14601a801b1136 0x14400d804f1595 0xb4c009401b801a)) (q (w 0x114400e888f186a 0x20bc013800d002e 0xc0c0a6889b110e 0x4087801b014e) (w 0x51c03a4013806a 0x76046805d003e 0x20c4419805f1075 0x14c40fb801f8002)))) (q (q (q (w 0x26c1e18647011a 0x41368d991602 0x4c00d80a7001a 0x30c0fb800c809f) (w 0x180400d8013009e 0x4c069803e8027 0x35403f401b806a 0x47201fc035005a)) (q (w 0x1cc1698a810016 0xd401182210072 0x13e07e80008017 0x4940278bc90239) (w 0x1fc01184510016 0x6c0a9802d007e 0xd400980d30442 0x1402d82648017))) (q (q (w 0x2f2400c40058092 0x19ec13281a9042e 0x3740028b9f0046 0x1601a80390b8a) (w 0x36641e0812316e5 0x8240b4853f1c26 0x6fc0a6800510d2 0x2c16f803b0cb6)) (q (w 0x15c3e5810f0c02 0x34c4428221018a 0x1601a80010026 0xac10b829d00a5) (w 0x6601a87cb018a 0x11c0918b730e09 0x59c00c82090006 0x22143e5814d043e))))))) (q (q (q (q (q (w 0x5f40bf801708a2 0xec00281250372 0xb7c110810f0cb6 0x31406986010016) (w 0x401a801300ae 0x29c40c980108007 0x1409280030106 0x1f2c087800b0076)) (q (w 0xd400980d300ae 0xeec01783e08007 0x23415d821f0d46 0x46c4174005805a) (w 0xc01d82a9006a 0x2e006803c8007 0x225c63e82bb0095 0x22640018117006a))) (q (q (w 0xf82008c0350082 0x541dd863f008a 0x1344bc8095004a 0x20bc013888f03d6) (w 0x221c001830303be 0x401a87ed014e 0xd541dc8a4c8027 0x4c00780330086)) (q (w 0xbdc41784c305a6 0xc0c44381df111e 0x1fb40018011014e 0x3e0008035112e) (w 0xd402080090231 0x7ac04e40098006 0x1c14782168023 0xd5412d8215064a)))) (q (q (q (w 0x4401b80330086 0x4600181eb074a 0x4e14382590649 0x5601a82c105a9) (w 0xe84058895106a9 0x54003824d0752 0xb6403c82170026 0x88400881250606)) (q (w 0xc00481eb001e 0x1e0008035112e 0x1c3008029105d 0x40410d4007806a) (w 0x14006808d03ee 0x2b2c0034009800e 0x7c4e8882c801f 0x36640fb80010c86))) (q (q (w 0x6ac04685310786 0x2404d801d140a 0x3c0038005001a 0xea000c005001a) (w 0x1c01e87e703ee 0x3e2000c001000b 0x2e00080070016 0xf4108810d0441)) (q (w 0x1c00580010012 0xf40da400b806a 0x54a003c0070012 0xd400480070016) (w 0x85406f8020800f 0x1c001825b0772 0xc403880588013 0xeec000800307c2))))) (q (w 0x254003809b0012 0x1400380030112 0x32e 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h58 h64 h73 h84 h90 h91 h94 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u88 := (R u24 Z1182 24)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3956,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u24 Z1198 24),Z2251,Z2859⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4063,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1568,Z2373,Z3158⟩,⟨⟨(R u7 Z710 7),Z4142,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1813 u67 67) u97 97),(R u121 Z2516 121),Z3318⟩,⟨(R Z942 u27 27),(R u101 (R u71 Z1988 71) 101),(R u101 Z2734 101),Z3661⟩⟩,⟨⟨⟨Z158,(R Z3975 u14 14),Z158,Z158⟩,(R u91 Z1372 91),Z2267,(R Z2911 u88 88)⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z4082,(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,(R u91 Z1592 91),Z2395,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨(R u71 Z751 71),Z4159,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1854,Z2583,Z3386⟩,⟨(R Z1047 u5 5),Z2051,Z2767,Z3753⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z3994 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u90 Z1436 90),(R u101 Z2310 101),(R u57 Z3000 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4110,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R Z1654 u88 88) u94 94),Z2439,(R Z3258 u123 123)⟩,⟨Z795,(R u37 Z1882 37),Z2633,Z3495⟩,⟨Z1109,(R u121 (R u73 Z2109 73) 121),Z2793,Z3895⟩⟩,⟨⟨⟨(R u24 (R u7 Z340 7) 24),Z4013,(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,(R (R Z1495 u89 89) u94 94),(R Z2351 u14 14),(R u57 Z3112 57)⟩,⟨⟨Z635,Z4126,Z635,Z635⟩,Z1734,Z2479,Z3302⟩,⟨(R u1 Z827 1),(R u37 Z1911 37),Z2690,Z3601⟩,⟨(R u71 Z1169 71),(R Z2168 u122 122),Z2821,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z3960 u14 14) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u24 Z1202 24),Z2255,(R u24 Z2875 24)⟩,⟨⟨(R (R (R Z465 u9 9) u14 14) u26 26),Z4068,(R (R (R Z465 u9 9) u14 14) u26 26),(R (R (R Z465 u9 9) u14 14) u26 26)⟩,(R Z1579 u27 27),Z2377,Z3178⟩,⟨⟨(R u7 Z719 7),Z4146,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1822,Z2541,Z3323⟩,⟨(R u24 Z971 24),Z2011,(R u101 Z2742 101),Z3668⟩⟩,⟨⟨⟨Z164,(R Z3979 u14 14),Z164,Z164⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2272,(R u57 Z2922 57)⟩,⟨⟨(R u91 Z525 91),Z4091,(R u91 Z525 91),(R u91 Z525 91)⟩,(R u91 Z1598 91),Z2408,Z3225⟩,⟨⟨Z768,Z4163,Z768,Z768⟩,Z1865,(R Z2591 u122 122),Z3417⟩,⟨Z1064,Z2057,Z2772,Z3810⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z3998 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1450,(R u101 Z2317 101),(R u57 Z3011 57)⟩,⟨⟨Z595,Z4114,Z595,Z595⟩,(R (R Z1658 u88 88) u94 94),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3263 u123 123)⟩,⟨Z800,(R u101 Z1889 101),(R Z2644 u123 123),Z3521⟩,⟨(R (R Z1126 u88 88) u94 94),Z2126,Z2797,Z3907⟩⟩,⟨⟨⟨(R u24 (R u7 Z344 7) 24),Z4050,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,Z1504,Z2358,(R u57 Z3123 57)⟩,⟨⟨Z679,Z4130,Z679,Z679⟩,Z1752,Z2483,Z3306⟩,⟨Z865,(R u101 Z1934 101),(R Z2699 u84 84),Z3608⟩,⟨(R u71 Z1175 71),(R (R Z2191 u44 44) u171 171),Z2833,Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z3966 u14 14),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1253 57),Z2259,Z2893⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4072,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1583,Z2382,(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R Z728 u143 143),Z4150,(R Z728 u143 143),(R Z728 u143 143)⟩,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3328⟩,⟨Z1023,Z2028,Z2754,Z3691⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3985 u84 84),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u91 (R u90 Z1421 90) 91),Z2276,(R u57 Z2926 57)⟩,⟨⟨(R u91 Z538 91),Z4099,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1609,Z2418,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,Z1869,Z2613,Z3430⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2070 57),Z2780,Z3820⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4005,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1469 u157 157),Z2329,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z615,Z4118,Z615,Z615⟩,(R u37 (R u1 Z1678 1) 37),Z2465,Z3294⟩,⟨Z805,(R u101 Z1896 101),Z2675,Z3545⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2806,Z3918⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4055,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1525 u14 14) u26 26),Z2365,(R u121 Z3137 121)⟩,⟨⟨Z689,Z4134,Z689,Z689⟩,(R (R Z1762 u66 66) u97 97),Z2487,Z3310⟩,⟨Z880,(R u101 Z1939 101),(R u37 Z2710 37),Z3632⟩,⟨(R u24 Z1187 24),Z2198,Z2839,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3971 u14 14),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2263,(R Z2907 u88 88)⟩,⟨⟨(R u90 Z482 90),Z4076,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1588,Z2388,Z3192⟩,⟨⟨(R u71 Z740 71),Z4154,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1846,Z2568,Z3372⟩,⟨Z1034,Z2034,Z2762,Z3706⟩⟩,⟨⟨⟨Z293,(R Z3990 u84 84),Z293,Z293⟩,(R u91 Z1427 91),(R u37 Z2291 37),(R u121 Z2939 121)⟩,⟨⟨Z557,Z4105,Z557,Z557⟩,Z1639,Z2432,Z3239⟩,⟨Z787,(R u37 Z1875 37),(R (R Z2619 u52 52) u179 179),Z3469⟩,⟨(R u24 Z1089 24),(R u121 Z2096 121),Z2788,Z3825⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4009,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1473 u157 157),Z2340,Z3105⟩,⟨⟨Z628,Z4122,Z628,Z628⟩,Z1727,Z2473,Z3298⟩,⟨Z810,(R u37 Z1906 37),Z2681,Z3555⟩,⟨(R u7 Z1146 7),Z2156,Z2811,Z3927⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z4059,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1556,Z2369,(R u121 Z3144 121)⟩,⟨⟨(R Z703 u94 94),Z4138,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1787,(R u57 Z2497 57),Z3314⟩,⟨Z917,(R u37 (R u7 Z1962 7) 37),(R u37 Z2719 37),Z3644⟩,⟨(R u24 Z1194 24),(R Z2220 u123 123),Z2850,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3957,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u24 Z1199 24),Z2252,Z2862⟩,⟨⟨Z440,Z4064,Z440,Z440⟩,Z1569,Z2374,Z3166⟩,⟨⟨(R u7 Z713 7),Z4143,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R Z1814 u67 67) u97 97),(R u121 Z2519 121),Z3319⟩,⟨(R Z943 u27 27),(R u101 (R u71 Z1997 71) 101),(R u101 Z2736 101),Z3663⟩⟩,⟨⟨⟨Z159,(R Z3976 u14 14),Z159,Z159⟩,(R u91 Z1373 91),Z2268,(R u57 Z2919 57)⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4085,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,Z1594,Z2398,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z758,Z4160,Z758,Z758⟩,Z1855,Z2586,Z3388⟩,⟨Z1051,Z2053,Z2768,Z3754⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3995 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1439,(R u101 Z2311 101),(R u57 Z3001 57)⟩,⟨⟨Z573,Z4111,Z573,Z573⟩,(R Z1655 u94 94),Z2450,(R Z3259 u123 123)⟩,⟨Z797,(R u37 Z1883 37),Z2636,Z3501⟩,⟨Z1121,Z2117,Z2794,(R Z3897 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4014,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1496 u89 89) u94 94),(R Z2353 u14 14),(R u57 Z3116 57)⟩,⟨⟨(R u73 Z637 73),Z4127,(R u73 Z637 73),(R u73 Z637 73)⟩,Z1735,Z2480,Z3303⟩,⟨(R u1 Z830 1),(R u37 Z1913 37),(R Z2695 u84 84),Z3602⟩,⟨(R u71 Z1171 71),(R Z2169 u122 122),Z2824,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3961 u14 14),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u24 Z1203 24),Z2256,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u73 Z467 73),Z4069,(R u73 Z467 73),(R u73 Z467 73)⟩,(R u91 Z1580 91),Z2378,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z722 7),Z4147,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1825,Z2547,Z3324⟩,⟨(R u24 Z976 24),Z2022,(R u101 Z2745 101),Z3670⟩⟩,⟨⟨⟨Z185,(R Z3980 u84 84),Z185,Z185⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2273,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z529 91),Z4093,(R u91 Z529 91),(R u91 Z529 91)⟩,Z1603,Z2409,Z3226⟩,⟨⟨Z775,Z4164,Z775,Z775⟩,Z1866,(R Z2592 u122 122),Z3424⟩,⟨(R (R Z1070 u69 69) u81 81),Z2061,Z2773,Z3811⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4001,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1452,(R u101 Z2320 101),(R u57 Z3013 57)⟩,⟨⟨Z596,Z4115,Z596,Z596⟩,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3291⟩,⟨Z801,(R u101 Z1891 101),(R Z2645 u123 123),Z3522⟩,⟨(R (R Z1128 u88 88) u94 94),Z2135,Z2799,Z3909⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4051,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1509,Z2359,(R u57 Z3124 57)⟩,⟨⟨Z680,Z4131,Z680,Z680⟩,Z1755,Z2484,Z3307⟩,⟨Z868,(R u101 Z1936 101),Z2700,Z3610⟩,⟨(R Z1177 u88 88),(R (R Z2193 u44 44) u171 171),Z2834,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3968 u14 14),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1256 u9 9) u26 26) u27 27),Z2260,Z2896⟩,⟨⟨(R u73 Z473 73),Z4073,(R u73 Z473 73),(R u73 Z473 73)⟩,(R u91 Z1584 91),Z2383,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨⟨(R u71 Z733 71),Z4151,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3351⟩,⟨Z1028,Z2029,Z2755,Z3692⟩⟩,⟨⟨⟨Z287,(R Z3987 u84 84),Z287,Z287⟩,(R u91 (R u90 Z1423 90) 91),(R u37 Z2278 37),(R u57 Z2927 57)⟩,⟨⟨Z546,Z4101,Z546,Z546⟩,(R u24 Z1614 24),Z2420,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z779 u14 14),Z1870,(R (R Z2615 u52 52) u179 179),Z3443⟩,⟨Z1076,(R u57 Z2076 57),Z2781,Z3822⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1470 u157 157),Z2330,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R (R Z620 u5 5) u9 9) u14 14),Z4119,(R (R (R Z620 u5 5) u9 9) u14 14),(R (R (R Z620 u5 5) u9 9) u14 14)⟩,Z1712,Z2468,Z3295⟩,⟨Z806,(R u101 Z1901 101),Z2676,Z3546⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2807,Z3921⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4056,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1526 u14 14) u26 26),Z2366,(R u121 Z3138 121)⟩,⟨⟨(R Z699 u94 94),Z4135,(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R Z1763 u66 66) u97 97),Z2488,Z3311⟩,⟨(R Z885 u26 26),(R u101 Z1940 101),(R u37 Z2712 37),Z3633⟩,⟨(R u24 Z1189 24),Z2203,Z2841,Z3949⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3972 u14 14),Z141,Z141⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2264,(R Z2908 u88 88)⟩,⟨⟨(R u90 Z485 90),Z4077,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1589,Z2389,Z3198⟩,⟨⟨(R u71 Z745 71),Z4155,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1847,Z2571,Z3382⟩,⟨Z1041,Z2035,Z2764,Z3742⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3991 u84 84),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u91 Z1430 91),(R Z2299 u173 173),(R u121 Z2940 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4106,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1642,Z2433,Z3251⟩,⟨Z788,(R u37 Z1876 37),Z2623,Z3473⟩,⟨(R u24 Z1091 24),(R u121 (R u73 Z2100 73) 121),Z2790,Z3854⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4010,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1487,Z2341,(R u57 Z3106 57)⟩,⟨⟨Z629,Z4123,Z629,Z629⟩,Z1728,Z2474,Z3299⟩,⟨(R u1 Z817 1),(R u37 Z1907 37),Z2684,Z3560⟩,⟨(R u7 Z1148 7),(R Z2164 u122 122),Z2813,Z3929⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z4060,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1557,Z2370,(R u121 Z3149 121)⟩,⟨⟨(R Z704 u94 94),Z4139,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1788,(R u57 Z2499 57),Z3315⟩,⟨Z918,(R u37 (R u7 Z1971 7) 37),(R Z2722 u181 181),Z3645⟩,⟨(R u24 Z1195 24),(R Z2221 u123 123),Z2855,Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3958,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u24 Z1200 24),Z2253,(R u24 Z2863 24)⟩,⟨⟨Z455,Z4065,Z455,Z455⟩,(R Z1574 u27 27),Z2375,Z3167⟩,⟨⟨(R u7 Z714 7),Z4144,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1817 u67 67) u97 97),(R u121 Z2525 121),Z3321⟩,⟨(R u91 Z961 91),(R u101 (R u71 Z1999 71) 101),(R u101 Z2738 101),Z3665⟩⟩,⟨⟨⟨Z160,(R Z3977 u14 14),Z160,Z160⟩,(R u91 Z1384 91),Z2269,(R u57 Z2920 57)⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z4087,(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,Z1595,Z2401,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z764,Z4161,Z764,Z764⟩,Z1858,(R Z2588 u122 122),Z3390⟩,⟨Z1053,Z2054,Z2770,Z3756⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3996 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1447,(R u101 Z2313 101),(R u57 Z3002 57)⟩,⟨⟨Z591,Z4112,Z591,Z591⟩,(R (R Z1656 u88 88) u94 94),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3260 u123 123)⟩,⟨Z798,(R u37 Z1885 37),(R Z2641 u123 123),Z3505⟩,⟨(R (R Z1123 u88 88) u94 94),Z2122,Z2795,(R Z3899 u84 84)⟩⟩,⟨⟨⟨(R u24 (R u7 Z342 7) 24),Z4015,(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,(R (R Z1498 u89 89) u94 94),(R Z2354 u14 14),(R u57 Z3117 57)⟩,⟨⟨(R u73 Z644 73),Z4128,(R u73 Z644 73),(R u73 Z644 73)⟩,Z1749,Z2481,Z3304⟩,⟨(R Z833 u145 145),(R u101 Z1932 101),(R Z2696 u84 84),Z3603⟩,⟨(R u71 Z1172 71),Z2170,Z2829,(R Z3939 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z3964 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u24 Z1205 24),Z2257,Z2886⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4070,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1581,Z2380,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1831,Z2560,Z3325⟩,⟨(R u24 Z982 24),Z2025,Z2748,Z3689⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),(R Z3983 u84 84),(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2274,(R u57 Z2924 57)⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z4095,(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,Z1606,Z2411,Z3231⟩,⟨⟨Z776,Z4165,Z776,Z776⟩,Z1867,Z2594,Z3425⟩,⟨(R (R Z1072 u69 69) u81 81),Z2064,Z2776,Z3816⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4002,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1456,(R u101 Z2322 101),Z3052⟩,⟨⟨Z597,Z4116,Z597,Z597⟩,(R u37 (R u1 Z1672 1) 37),Z2462,Z3292⟩,⟨Z803,(R u101 Z1892 101),(R Z2646 u123 123),Z3524⟩,⟨Z1129,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2802,Z3911⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4053,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1515,Z2361,(R u121 Z3132 121)⟩,⟨⟨Z682,Z4132,Z682,Z682⟩,(R (R Z1760 u66 66) u97 97),Z2485,Z3308⟩,⟨Z871,(R u101 Z1937 101),(R u37 Z2703 37),Z3611⟩,⟨(R u24 Z1183 24),(R (R Z2194 u44 44) u171 171),Z2836,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3969 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 Z1328 90),Z2261,Z2899⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4074,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R u91 Z1585 91),Z2385,Z3186⟩,⟨⟨(R u71 Z736 71),Z4152,(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2566 u58 58) u178 178),Z3352⟩,⟨Z1030,Z2031,Z2758,Z3694⟩⟩,⟨⟨⟨Z288,(R Z3988 u84 84),Z288,Z288⟩,(R u91 (R u90 Z1424 90) 91),(R u37 Z2281 37),(R u57 Z2928 57)⟩,⟨⟨Z547,Z4103,Z547,Z547⟩,(R u24 Z1620 24),Z2424,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z780 u14 14),(R u37 Z1873 37),(R (R Z2616 u52 52) u179 179),Z3446⟩,⟨(R u24 Z1080 24),(R Z2086 u9 9),Z2783,Z3823⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1471 u157 157),Z2332,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R (R Z621 u5 5) u9 9) u14 14),Z4120,(R (R (R Z621 u5 5) u9 9) u14 14),(R (R (R Z621 u5 5) u9 9) u14 14)⟩,Z1724,Z2471,Z3296⟩,⟨Z807,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2678,Z3550⟩,⟨(R u24 (R u7 Z1139 7) 24),Z2144,Z2808,Z3923⟩⟩,⟨⟨⟨(R Z386 u88 88),Z4057,(R Z386 u88 88),(R Z386 u88 88)⟩,Z1553,Z2367,(R u121 Z3142 121)⟩,⟨⟨(R Z701 u94 94),Z4136,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1765,(R u57 Z2490 57),Z3312⟩,⟨(R u90 Z908 90),Z1957,(R u37 Z2714 37),Z3635⟩,⟨(R u24 Z1191 24),(R Z2217 u123 123),Z2843,Z3950⟩⟩⟩,⟨⟨⟨⟨Z155,(R Z3973 u14 14),Z155,Z155⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2265,(R Z2909 u88 88)⟩,⟨⟨Z493,Z4078,Z493,Z493⟩,(R u91 Z1590 91),Z2392,(R Z3205 u122 122)⟩,⟨⟨(R u71 Z746 71),Z4156,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1849,Z2577,Z3384⟩,⟨(R Z1044 u5 5),Z2048,Z2765,Z3746⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z3992 u84 84),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u90 Z1432 90),(R u101 Z2304 101),(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4107,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1651,Z2435,Z3253⟩,⟨Z790,(R u37 Z1879 37),Z2624,Z3475⟩,⟨(R Z1101 u150 150),(R u121 Z2102 121),Z2791,Z3866⟩⟩,⟨⟨⟨Z334,Z4011,Z334,Z334⟩,Z1493,Z2343,(R u57 Z3110 57)⟩,⟨⟨(R u73 Z631 73),Z4124,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1729,Z2475,Z3300⟩,⟨(R u1 Z819 1),(R u37 Z1908 37),Z2685,Z3598⟩,⟨(R u7 Z1149 7),(R Z2166 u122 122),Z2815,Z3931⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z4061,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1562,Z2371,(R u121 Z3150 121)⟩,⟨⟨Z705,Z4140,Z705,Z705⟩,Z1791,(R u57 Z2503 57),Z3316⟩,⟨Z921,(R u37 (R u7 Z1973 7) 37),(R u101 Z2729 101),Z3647⟩,⟨(R u24 Z1196 24),(R Z2222 u123 123),Z2856,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3959,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u24 Z1201 24),Z2254,(R u24 Z2869 24)⟩,⟨⟨(R (R (R Z461 u9 9) u14 14) u26 26),Z4067,(R (R (R Z461 u9 9) u14 14) u26 26),(R (R (R Z461 u9 9) u14 14) u26 26)⟩,(R Z1578 u27 27),Z2376,Z3168⟩,⟨⟨(R u7 Z716 7),Z4145,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1818,(R (R Z2537 u81 81) u97 97),Z3322⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 (R u71 Z2000 71) 101),(R u101 Z2740 101),Z3666⟩⟩,⟨⟨⟨Z161,(R Z3978 u14 14),Z161,Z161⟩,(R u91 (R Z1388 u89 89) 91),Z2271,(R u57 Z2921 57)⟩,⟨⟨(R u73 Z523 73),Z4089,(R u73 Z523 73),(R u73 Z523 73)⟩,(R u91 Z1597 91),Z2404,Z3211⟩,⟨⟨Z765,Z4162,Z765,Z765⟩,Z1861,(R Z2589 u122 122),Z3415⟩,⟨Z1058,Z2056,Z2771,Z3757⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z3997 u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1448,(R u101 Z2316 101),(R u57 Z3010 57)⟩,⟨⟨Z593,Z4113,Z593,Z593⟩,(R Z1657 u88 88),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3262 u123 123)⟩,⟨Z799,(R u37 (R Z1888 u5 5) 37),(R Z2642 u123 123),Z3519⟩,⟨(R (R Z1124 u88 88) u94 94),Z2124,Z2796,Z3901⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4016,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1502,Z2356,(R u57 Z3118 57)⟩,⟨⟨(R Z649 u69 69),Z4129,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1750,Z2482,Z3305⟩,⟨Z864,(R u101 Z1933 101),(R Z2697 u84 84),Z3604⟩,⟨(R u71 Z1174 71),Z2188,Z2830,(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z3965 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u24 Z1206 24),Z2258,Z2890⟩,⟨⟨(R u73 Z470 73),Z4071,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1582,Z2381,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z725 7),Z4149,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3327⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2026,Z2753,Z3690⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R Z3984 u84 84),(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2275,(R u57 Z2925 57)⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4097,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,(R u24 Z1608 24),Z2414,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨Z777,Z4166,Z777,Z777⟩,Z1868,Z2606,Z3427⟩,⟨(R (R Z1074 u69 69) u81 81),(R u57 Z2067 57),Z2777,Z3817⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4003,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1462,Z2325,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,(R u37 (R u1 Z1677 1) 37),Z2464,Z3293⟩,⟨Z804,(R u101 Z1895 101),Z2674,Z3525⟩,⟨(R u24 (R u7 Z1132 7) 24),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2803,Z3915⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4054,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1521 u14 14) u26 26),Z2362,(R u121 Z3136 121)⟩,⟨⟨Z687,Z4133,Z687,Z687⟩,(R (R Z1761 u66 66) u97 97),Z2486,Z3309⟩,⟨Z877,(R u101 Z1938 101),(R u37 Z2706 37),Z3613⟩,⟨(R u24 Z1184 24),(R (R Z2195 u44 44) u171 171),Z2837,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3970 u14 14),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2262,Z2906⟩,⟨⟨(R u90 Z478 90),Z4075,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u91 Z1586 91),Z2386,Z3187⟩,⟨⟨(R u71 Z739 71),Z4153,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1845,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3359⟩,⟨Z1032,Z2033,Z2760,Z3696⟩⟩,⟨⟨⟨Z289,(R Z3989 u84 84),Z289,Z289⟩,(R u91 Z1426 91),(R u37 Z2285 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z548,Z4104,Z548,Z548⟩,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2430,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z782 u14 14),(R u37 Z1874 37),(R (R Z2618 u52 52) u179 179),Z3449⟩,⟨(R u24 Z1087 24),(R u121 Z2093 121),Z2784,Z3824⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4008,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1472 u157 157),Z2335,(R Z3103 u123 123)⟩,⟨⟨(R u73 Z626 73),Z4121,(R u73 Z626 73),(R u73 Z626 73)⟩,Z1726,Z2472,Z3297⟩,⟨Z809,Z1905,Z2679,Z3551⟩,⟨(R u7 Z1145 7),Z2154,Z2810,Z3925⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z4058,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1555,Z2368,(R u121 Z3143 121)⟩,⟨⟨(R Z702 u94 94),Z4137,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1773,(R u57 Z2493 57),Z3313⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),Z1958,(R u37 Z2716 37),Z3641⟩,⟨(R u24 Z1193 24),(R Z2219 u123 123),Z2847,Z3951⟩⟩⟩,⟨⟨⟨⟨Z156,(R Z3974 u14 14),Z156,Z156⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2266,(R Z2910 u88 88)⟩,⟨⟨Z500,Z4079,Z500,Z500⟩,(R u91 Z1591 91),Z2394,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R u71 Z749 71),Z4157,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1852,Z2580,Z3385⟩,⟨(R Z1046 u5 5),Z2049,Z2766,Z3752⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z3993 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,(R u90 Z1433 90),(R u101 Z2307 101),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4108,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R Z1653 u88 88) u94 94),Z2437,Z3257⟩,⟨Z794,(R u37 Z1880 37),Z2627,Z3491⟩,⟨Z1108,(R u121 (R u73 Z2106 73) 121),Z2792,Z3868⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4012,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1494 u89 89) u94 94),Z2346,(R u57 Z3111 57)⟩,⟨⟨(R u73 Z632 73),Z4125,(R u73 Z632 73),(R u73 Z632 73)⟩,Z1732,Z2477,Z3301⟩,⟨(R u1 Z825 1),(R u37 Z1910 37),Z2687,Z3599⟩,⟨(R u71 Z1167 71),(R Z2167 u122 122),Z2817,Z3933⟩⟩,⟨⟨⟨(R u73 (R u65 Z431 65) 73),Z4062,(R u73 (R u65 Z431 65) 73),(R u73 (R u65 Z431 65) 73)⟩,Z1563,Z2372,Z3155⟩,⟨⟨(R u7 Z707 7),Z4141,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1799,(R u57 Z2506 57),Z3317⟩,⟨Z924,(R u37 (R u7 Z1974 7) 37),(R u101 Z2732 101),Z3651⟩,⟨(R u24 Z1197 24),Z2250,Z2858,Z3955⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
