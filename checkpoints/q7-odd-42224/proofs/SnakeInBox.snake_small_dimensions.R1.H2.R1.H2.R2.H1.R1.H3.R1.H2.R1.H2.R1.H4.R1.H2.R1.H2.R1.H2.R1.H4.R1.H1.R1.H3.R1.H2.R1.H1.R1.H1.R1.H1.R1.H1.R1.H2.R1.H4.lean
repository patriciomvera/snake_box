import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (lf 125906229436579) (lf 7121298999747529801888) (lf 136904835899593)) (node (node (lf 5436088337) (lf 136350717116456) (lf 5436088337) (lf 5436088337)) (lf 486415151055273996) (lf 15906611405) (lf 62129856913457)) (node (node (lf 101715094462613) (lf 13893107776) (lf 101715094462613) (lf 101715094462613)) (lf 3557187603) (lf 123709622395033) (lf 17114800353)) (node (node (lf 35736342749213) (lf 138553901154406) (lf 35736342749213) (lf 35736342749213)) (lf 104466222637210) (lf 8523603999) (lf 3309867))) (node (node (node (lf 581639) (lf 98966247473176) (lf 581639) (lf 581639)) (lf 56628540203047) (lf 125358017413317) (lf 15906726059)) (node (node (lf 1812127763) (lf 136350985551916) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 53331750395921) (lf 679987)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 103366442524836) (lf 1810525) (lf 1144052860462170304)) (node (lf 87046200935750735069642768) (lf 106115557073053) (lf 15101305049) (lf 3260747))) (node (node (node (lf 110511187435657) (lf 92369446043676) (lf 110511187435657) (lf 110511187435657)) (lf 26940786647049) (lf 128106595131529) (lf 130307900350637)) (node (node (lf 46732801122309) (lf 138550545711156) (lf 46732801122309) (lf 46732801122309)) (lf 62126769446959) (lf 745555) (lf 136904768684216)) (node (node (lf 121506840682651) (lf 1867855) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719541) (lf 68725718491165) (lf 3178761)) (node (lf 123708011454617) (lf 140200686117047) (lf 128108474179749) (lf 3244399))) (node (node (node (lf 1302673) (lf 138548935098396) (lf 1302673) (lf 1302673)) (lf 96218878664867) (lf 1925339) (lf 62129856929839)) (node (node (lf 2080579607) (lf 105565599039546) (lf 2080579607) (lf 2080579607)) (lf 132504104607919) (lf 118761551593620) (lf 16980353213)) (node (node (lf 2214846487) (lf 136353669906516) (lf 2214846487) (lf 2214846487)) (lf 136902151184553) (lf 139103053717709) (lf 3244315)) (node (lf 1400995) (lf 532512) (lf 66528037642313) (lf 12080701492)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (lf 125906229502117) (lf 1613893) (lf 136905372803241)) (node (node (lf 11879456909) (lf 100067101294636) (lf 11879456909) (lf 11879456909)) (lf 97318390243469) (lf 663631) (lf 508967238281003056)) (node (node (lf 101715094446217) (lf 126456722931776) (lf 101715094446217) (lf 101715094446217)) (lf 3959840803) (lf 1008925627771322520) (lf 17114603713)) (node (node (lf 53330676293663) (lf 139654083887216) (lf 53330676293663) (lf 53330676293663)) (lf 106115557187757) (lf 1008928926708908190) (lf 3326257))) (node (node (node (lf 1630343) (lf 10201096216) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 98531217785703672605851654) (lf 68727060930667)) (node (node (lf 29138736029715) (lf 102266661453876) (lf 29138736029715) (lf 29138736029715)) (lf 12819243183) (lf 62128917192721) (lf 991351)) (node (node (lf 120407194837147) (lf 116561655005256) (lf 120407194837147) (lf 120407194837147)) (lf 1499191) (lf 68725718605909) (lf 1135043461647171776)) (node (lf 123705863954589) (lf 139100905971885) (lf 15101206689) (lf 3178845))) (node (node (node (lf 900803498022609030) (lf 102265050841116) (lf 900803498022609030) (lf 900803498022609030)) (lf 468400752277372936) (lf 8560262138234951729288) (lf 139104396091597)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605713) (lf 46734814781461) (lf 8389615675)) (node (node (lf 103914654638229) (lf 16107044943) (lf 103914654638229) (lf 103914654638229)) (lf 106115288719529) (lf 123709890978005) (lf 3244303)) (node (lf 8265006124671624741008) (lf 105015911309471) (lf 61029808136231) (lf 3252619))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 129205167038635) (lf 6241787981) (lf 69826438324327)) (node (node (lf 84022336846697872777953286) (lf 13893058618) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106114751766673) (lf 6375923735) (lf 572024230805094494)) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (lf 9150418326558640242840) (lf 9298167940976811344076) (lf 3211553)) (node (lf 29140078338083) (lf 106115691421881) (lf 132506789404901) (lf 12483354682)))) (node (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 46734412128261) (lf 9150666052579047833768)) (node (node (lf 11879587985) (lf 109962706092076) (lf 11879587985) (lf 11879587985)) (lf 8707655931444491223180) (lf 1712335) (lf 16175177961)) (node (node (lf 119309428007049) (lf 139650862661696) (lf 119309428007049) (lf 119309428007049)) (lf 3557179428) (lf 6376104027) (lf 16980517089)) (node (lf 35736342732817) (lf 103916399665309) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 40134925950981) (lf 116558433779736) (lf 40134925950981) (lf 40134925950981)) (lf 127005338427555) (lf 1646665) (lf 68727060930605)) (node (node (lf 15944596496389) (lf 12080242740) (lf 15944596496389) (lf 15944596496389)) (lf 12819226791) (lf 132506252353737) (lf 8523800631)) (node (node (lf 1286173) (lf 131954818023496) (lf 1286173) (lf 1286173)) (lf 531454995955236886) (lf 68725987057749) (lf 3219847)) (node (lf 88521223381137) (lf 9298023808194401632412) (lf 1876131) (lf 3211615))) (node (node (node (lf 112160656195725) (lf 10469629980) (lf 112160656195725) (lf 112160656195725)) (lf 8560081976655523119240) (lf 745549) (lf 139104127590573)) (node (node (lf 116558702772373) (lf 116560447045686) (lf 116558702772373) (lf 116558702772373)) (lf 62125695639569) (lf 46734747664404) (lf 8255266875)) (node (node (lf 121506572181645) (lf 16912449615) (lf 121506572181645) (lf 121506572181645)) (lf 136901614297241) (lf 121510733455517) (lf 3178773)) (node (lf 2885984291) (lf 140200551833775) (lf 1071984270166769830) (lf 10201653272))) (node (node (node (lf 1187857) (lf 109962437656616) (lf 1187857) (lf 1187857)) (lf 1053944579064422562) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 1253401) (lf 126456320278586) (lf 1253401) (lf 1253401)) (lf 132504104607913) (lf 64877494845462) (lf 69826908110942)) (node (node (lf 10671579287) (lf 139653010145376) (lf 10671579287) (lf 10671579287)) (lf 67074169126954) (lf 1826911) (lf 3178789)) (node (lf 29140078338053) (lf 12953575585) (lf 136905372803303) (lf 1105987)))) (node (node (node (node (lf 1105927) (lf 17046757502) (lf 1105927) (lf 1105927)) (lf 30239724216359) (lf 125907840344261) (lf 8255299691)) (node (node (lf 1543675923) (lf 123156845821996) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 1712209) (lf 974931)) (node (node (lf 7969822186296669536392) (lf 1867843) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447573) (lf 4501428942933745877018) (lf 16712081601)) (node (lf 53328528744465) (lf 139100906021021) (lf 53332622835744) (lf 3260743))) (node (node (node (lf 40134926082057) (lf 131951596797976) (lf 40134926082057) (lf 40134926082057)) (lf 8486322024707295297670) (lf 468414498119122952) (lf 13429788191944845393964)) (node (node (lf 46730922074117) (lf 15302295604) (lf 46730922074117) (lf 46730922074117)) (lf 26941189365801) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 51129505521685) (lf 14227767375) (lf 51129505521685) (lf 51129505521685)) (lf 104465954168982) (lf 68725987057693) (lf 3285391)) (node (lf 123705863938193) (lf 106115691405471) (lf 128658297356450) (lf 3178861))) (node (node (node (lf 385041) (lf 15302098972) (lf 385041) (lf 385041)) (lf 1400875) (lf 1794253) (lf 8855504637150434525356)) (node (node (lf 17044108140563) (lf 131953610063926) (lf 17044108140563) (lf 17044108140563)) (lf 106114751783085) (lf 121510599237781) (lf 8389607532)) (node (node (lf 8117414157133615939724) (lf 123159530176596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 101716973658265) (lf 123709890928797) (lf 3211543)) (node (lf 11476967587) (lf 9371806279240076607646) (lf 62129454243881) (lf 11275395112))) (node (node (node (lf 2214731785) (lf 123156577386536) (lf 2214731785) (lf 2214731785)) (lf 24741897609229) (lf 14027432077) (lf 9372026984762365821102)) (node (node (lf 17593863946260) (lf 139650460008506) (lf 17593863946260) (lf 17593863946260)) (lf 8855301943827497287824) (lf 136903762026697) (lf 17114833137)) (node (node (lf 14966841503) (lf 16913301628) (lf 14966841503) (lf 14966841503)) (lf 549471593488007194) (lf 6510338079) (lf 3211559)) (node (lf 99517145063587) (lf 106115288670369) (lf 128108608430249) (lf 1695879))))) (node (node (node (node (node (lf 286725) (lf 1867783) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 565315) (lf 136904835899561)) (node (node (lf 5436219409) (lf 138549740404776) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 14832738445) (lf 62129856716849)) (node (node (lf 119307280507029) (lf 116561118134336) (lf 119307280507029) (lf 119307280507029)) (lf 3959873587) (lf 136904298930329) (lf 17114800321)) (node (node (lf 53328528793629) (lf 139653412798566) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844155546) (lf 105785658228184424664121374) (lf 3326251))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (lf 88858040197222780681601030) (lf 125358554316997) (lf 16040943787)) (node (node (lf 3422740499) (lf 138550008840236) (lf 3422740499) (lf 3422740499)) (lf 7449468971) (lf 62128917192777) (lf 67078128812082)) (node (node (lf 10404368998033204142098) (lf 17046683715) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103366442524820) (lf 53332555817045) (lf 1144052860462039232)) (node (lf 87046201075363972919820304) (lf 139101174472877) (lf 15101305041) (lf 3293515))) (node (node (node (lf 110512261177481) (lf 94568469331996) (lf 110512261177481) (lf 110512261177481)) (lf 216195324652584968) (lf 8560262142083443769540) (lf 139104127639725)) (node (node (lf 83417800140907063963435012) (lf 139650057355316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 35737416605737) (lf 679955) (lf 8523849851)) (node (node (lf 121506572230805) (lf 1867983) (lf 121506572230805) (lf 121506572230805)) (lf 101717107974313) (lf 105180088500219139439820828) (lf 3211529)) (node (lf 123708011454609) (lf 140200686117039) (lf 130307497435301) (lf 3285391))) (node (node (node (lf 1433745) (lf 139648446742556) (lf 1433745) (lf 1433745)) (lf 102816082665643) (lf 128657491869900) (lf 69826572574823)) (node (node (lf 3691192343) (lf 12482797626) (lf 3691192343) (lf 3691192343)) (lf 106114751766697) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 136902151184537) (lf 121510330736797) (lf 3277083)) (node (lf 1351717) (lf 4362469408) (lf 66528037642281) (lf 12214255623)))) (node (node (node (node (lf 1327238) (lf 16107044871) (lf 1327238) (lf 1327238)) (lf 1026915284316102818) (lf 46734412161093) (lf 132506789159081)) (node (node (lf 10805715081) (lf 102266124582956) (lf 10805715081) (lf 10805715081)) (lf 130303739076749) (lf 647239) (lf 508967238012370992)) (node (node (lf 119307280490633) (lf 131954281152576) (lf 119307280490633) (lf 119307280490633)) (lf 3959840787) (lf 1117015867454554264) (lf 16980582641)) (node (node (lf 18143888220177) (lf 138555109113976) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187741) (lf 1144037465621381278) (lf 3350935))) (node (node (node (lf 1122313) (lf 109961363914776) (lf 1122313) (lf 1122313)) (lf 127004935774371) (lf 113263121064070) (lf 62129722712109)) (node (node (lf 46730922074131) (lf 105565196386356) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 101553310987325458780586000) (lf 8121147447)) (node (node (lf 120409073885339) (lf 123158724870216) (lf 120409073885339) (lf 120409073885339)) (lf 30239925518358) (lf 51133398294557) (lf 3162371)) (node (lf 106113677910169) (lf 139100905971869) (lf 8302034753247350751392) (lf 3195229))) (node (node (node (lf 1155085) (lf 105563585773596) (lf 1155085) (lf 1155085)) (lf 468400752277356552) (lf 8560262142083443769480) (lf 139104396091565)) (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446957) (lf 51132995510293) (lf 8523833451)) (node (node (lf 121506840682645) (lf 16107823216) (lf 121506840682645) (lf 121506840682645)) (lf 106115288719513) (lf 139103322218715) (lf 3260687)) (node (lf 8265006124671490523280) (lf 140200551866551) (lf 531485236149411910) (lf 3187075))) (node (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 102816082649251) (lf 7315529805) (lf 69826438324271)) (node (node (lf 100615985504407) (lf 116560715481146) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607917) (lf 64877494943814) (lf 69827176611950)) (node (node (lf 423355959239458838) (lf 131956428636256) (lf 423355959239458838) (lf 423355959239458838)) (lf 9150449853405433495704) (lf 9298167940976811344028) (lf 3244321)) (node (lf 29140078370853) (lf 106115691389089) (lf 136904835916005) (lf 12885426183)))) (node (node (node (node (lf 2483200005) (lf 16912449543) (lf 2483200005) (lf 2483200005)) (lf 25841275035683) (lf 11953832472922519257092) (lf 1925227)) (node (node (lf 14027071633) (lf 11543371820) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488486540) (lf 1695943) (lf 16175145137)) (node (node (lf 6789122479188201341064) (lf 1695811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3557179412) (lf 6241869851) (lf 16980517057)) (node (lf 53328528777233) (lf 139100906021045) (lf 53332555735073) (lf 3342661))) (node (node (node (lf 22541666230281) (lf 123155503644696) (lf 22541666230281) (lf 22541666230281)) (lf 127005875298467) (lf 44535120453701) (lf 62129722466349)) (node (node (lf 29139004497941) (lf 13893009460) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 123709085524113) (lf 974951)) (node (node (lf 18143888236565) (lf 136352864600136) (lf 18143888236565) (lf 18143888236565)) (lf 64874877337622) (lf 53332555767837) (lf 3227907)) (node (lf 106113677893785) (lf 9298023808193998979228) (lf 1925351) (lf 3277151))) (node (node (node (lf 112161729937549) (lf 13892812828) (lf 112161729937549) (lf 112161729937549)) (lf 8560118005452542083208) (lf 876621) (lf 130307497500845)) (node (node (lf 116560313385109) (lf 123157516910646) (lf 116560313385109) (lf 116560313385109)) (lf 62126769446929) (lf 414377900465750036) (lf 8255135803)) (node (node (lf 6936696433977169445004) (lf 16913129596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288703145) (lf 139103053766813) (lf 3227925)) (node (lf 3422855203) (lf 140200551833759) (lf 1908841) (lf 10469212167))) (node (node (node (lf 1140957193) (lf 11274936360) (lf 1140957193) (lf 1140957193)) (lf 1417261) (lf 14027432133) (lf 132507192058031)) (node (node (lf 18143619768341) (lf 131953878499386) (lf 18143619768341) (lf 18143619768341)) (lf 132503030800529) (lf 123709622493385) (lf 17114718399)) (node (node (lf 12819095707) (lf 15436906598) (lf 12819095707) (lf 12819095707)) (lf 67074169126938) (lf 6510338139) (lf 3227941)) (node (lf 10773096719422698307588) (lf 106115557171361) (lf 132506789404841) (lf 13422878792)))) (node (node (node (node (lf 73735) (lf 85772107743256) (lf 73735) (lf 73735)) (lf 56628003282983) (lf 125908377215173) (lf 7449960491)) (node (node (lf 1812111379) (lf 15302230060) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 53331750395977) (lf 974899)) (node (node (lf 7969822190145161576584) (lf 15435874371) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973625493) (lf 14832853147) (lf 16711950529)) (node (lf 53330676293657) (lf 106115557138605) (lf 53332488618016) (lf 3162443))) (node (node (node (lf 79790579942186610048679940) (lf 136349643374616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1384489) (lf 468418346611163144) (lf 139104396091627)) (node (node (lf 46732801155093) (lf 126455917625396) (lf 46732801155093) (lf 46732801155093)) (lf 35737416622125) (lf 696403) (lf 16712016089)) (node (node (lf 144131132739452940) (lf 14228774996) (lf 144131132739452940) (lf 144131132739452940)) (lf 101167352037526) (lf 68725718556749) (lf 3293443)) (node (lf 123708011454621) (lf 140200686117051) (lf 15638241477) (lf 3195245))) (node (node (node (lf 647199) (lf 126454307012636) (lf 647199) (lf 647199)) (lf 32438747504683) (lf 1925325) (lf 1957999)) (node (node (lf 30238247673875) (lf 136351656640566) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849709) (lf 120960776315076) (lf 8389607516)) (node (node (lf 8117414155484147122316) (lf 15302557780) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 136901614280873) (lf 139103322218701) (lf 3227927)) (node (lf 1351843) (lf 1581121) (lf 66527500755017) (lf 11543085063))) (node (node (node (lf 3288473609) (lf 15302197288) (lf 3288473609) (lf 3288473609)) (lf 59926403964965) (lf 14832738501) (lf 1974385)) (node (node (lf 13745371906056) (lf 12885450816) (lf 13745371906056) (lf 13745371906056)) (lf 3691421747) (lf 119311307448473) (lf 17114833121)) (node (node (lf 8191210140627843104918) (lf 17047519358) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 69825498701855) (lf 3227943)) (node (lf 125905424130211) (lf 12953526449) (lf 136905372803301) (lf 14227767303))))) (node (node (node (node (node (lf 286739) (lf 1867911) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 581699) (lf 128108474212521)) (node (node (lf 2951695242168969035784) (lf 139649252048936) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 95119232770189) (lf 15906480269) (lf 62129722499121)) (node (node (lf 88520954929289) (lf 123158187999296) (lf 88520954929289) (lf 88520954929289)) (lf 3691405347) (lf 136903761928345) (lf 17114734817)) (node (node (lf 35736342749209) (lf 136355548954736) (lf 35736342749209) (lf 35736342749209)) (lf 103366643761306) (lf 123710025195679) (lf 3178801))) (node (node (node (lf 1237127) (lf 102264782405656) (lf 1237127) (lf 1237127)) (lf 88859811084653856798556166) (lf 1630279) (lf 1925291)) (node (node (lf 1220629) (lf 139649520484396) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 53331750363153) (lf 8523817079)) (node (node (lf 10404369013426501148690) (lf 13422420040) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101167217803412) (lf 68725987057755) (lf 1144052859925168320)) (node (lf 88521357631641) (lf 139101174472861) (lf 15101304993) (lf 3342667))) (node (node (node (lf 110512261243017) (lf 98966515908636) (lf 110512261243017) (lf 110512261243017)) (lf 468400752277372964) (lf 7969930299079227113608) (lf 139104396091621)) (node (node (lf 83418980732527781374738436) (lf 102266795671606) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 26941055115281) (lf 1744981) (lf 8389615723)) (node (node (lf 121506572230797) (lf 15435874383) (lf 121506572230797) (lf 121506572230797)) (lf 101717107974297) (lf 105181121531399715726917660) (lf 3162383)) (node (lf 8265006124671624773784) (lf 140200686117023) (lf 1062977070777794724) (lf 3309935))) (node (node (node (lf 1302663) (lf 94569274638376) (lf 1302663) (lf 1302663)) (lf 102815948431523) (lf 1679437) (lf 62129856897071)) (node (node (lf 3691175955) (lf 109963645616186) (lf 3691175955) (lf 3691175955)) (lf 97318390276241) (lf 6376022039) (lf 2089087)) (node (node (lf 2080595991) (lf 139652204838996) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 139103053717661) (lf 3326235)) (node (lf 24741763391523) (lf 4362469408) (lf 62129453998121) (lf 12214919222)))) (node (node (node (node (lf 1409359877) (lf 16107233392) (lf 1409359877) (lf 1409359877)) (lf 1026919682362613922) (lf 42336097181701) (lf 136904835670185)) (node (node (lf 11879456905) (lf 105564659515436) (lf 11879456905) (lf 11879456905)) (lf 6936768500368374268044) (lf 778319) (lf 508966138500743216)) (node (node (lf 119309428007061) (lf 136352327729216) (lf 119309428007061) (lf 119309428007061)) (lf 1482805) (lf 1117012018828214424) (lf 16980582625)) (node (node (lf 35736342732825) (lf 139654620758136) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472891) (lf 1843297) (lf 3178821))) (node (node (node (lf 22541666164741) (lf 10201194520) (lf 22541666164741) (lf 22541666164741)) (lf 100617059377319) (lf 1035941177416278150) (lf 68726792478765)) (node (node (lf 29139004465171) (lf 12080144436) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 101553901283135817486237712) (lf 8523800679)) (node (node (lf 119857371906203) (lf 15302459464) (lf 119857371906203) (lf 119857371906203)) (lf 64874877435942) (lf 68725718605853) (lf 3187075)) (node (lf 123705863954585) (lf 139100905906333) (lf 1892581) (lf 3277149))) (node (node (node (lf 95118293082253) (lf 10469531676) (lf 95118293082253) (lf 95118293082253)) (lf 6789194545579406164104) (lf 8560262142083443753096) (lf 132507057627309)) (node (node (lf 117110136316053) (lf 12214460470) (lf 117110136316053) (lf 117110136316053)) (lf 35737416572945) (lf 50583239802948) (lf 8523833435)) (node (node (lf 121506840682637) (lf 16643981391) (lf 121506840682637) (lf 121506840682637)) (lf 101717107875993) (lf 123709890977949) (lf 3293455)) (node (lf 1335331) (lf 140200551866543) (lf 531485236149411878) (lf 3219847))) (node (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 129205167022243) (lf 6241755205) (lf 69826438291503)) (node (node (lf 86871620378758) (lf 123157785346106) (lf 86871620378758) (lf 86871620378758)) (lf 132503030833297) (lf 64877494943766) (lf 69827176611934)) (node (node (lf 10805829787) (lf 136354475212896) (lf 10805829787) (lf 10805829787)) (lf 9150449853405299277976) (lf 9298154428528259072156) (lf 3277089)) (node (lf 24741763391493) (lf 12953575609) (lf 128108608659657) (lf 12886007872)))) (node (node (node (node (lf 4630683653) (lf 16912539772) (lf 4630683653) (lf 4630683653)) (lf 30239321546787) (lf 11953868503918561476612) (lf 7449976939)) (node (node (lf 14027202705) (lf 13892943916) (lf 14027202705) (lf 14027202705)) (lf 8707709974640019669132) (lf 1827023) (lf 8892402629997261095088)) (node (node (lf 7969714099905612644488) (lf 14227767363) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 29140413874196) (lf 6376087579) (lf 16980385985)) (node (lf 53330676293661) (lf 103916399599773) (lf 53332622934096) (lf 3211591))) (node (node (node (lf 40133852274697) (lf 15302066200) (lf 40133852274697) (lf 40133852274697)) (lf 127005875364007) (lf 57729796874309) (lf 68726792233005)) (node (node (lf 46731190542357) (lf 116560312827956) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 132505178546321) (lf 7986798647)) (node (node (lf 51129505521691) (lf 138551887888456) (lf 51129505521691) (lf 51129505521691)) (lf 855785096552431766) (lf 68725987057741) (lf 3252619)) (node (lf 123705863938201) (lf 106115691405495) (lf 1892515) (lf 3318163))) (node (node (node (lf 139271) (lf 116558702215196) (lf 139271) (lf 139271)) (lf 8560118009301034123400) (lf 12175328519692063703106) (lf 139104127393965)) (node (node (lf 116560313417877) (lf 15302311990) (lf 116560313417877) (lf 116560313417877)) (lf 91882494582086001678942224) (lf 50583239688212) (lf 2072701)) (node (node (lf 8117288054694580748428) (lf 17046683727) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 106115288703129) (lf 123709890928845) (lf 3277077)) (node (lf 2886000675) (lf 9371810785588751483038) (lf 66528037642343) (lf 10470088732))) (node (node (node (lf 2214731789) (lf 13892911144) (lf 2214731789) (lf 2214731789)) (lf 26941055131685) (lf 14832771277) (lf 140203773452463)) (node (node (lf 18143619751945) (lf 136351925076026) (lf 18143619751945) (lf 18143619751945)) (lf 132504104607889) (lf 136904298930389) (lf 140203706269886)) (node (node (lf 14966579355) (lf 16107995248) (lf 14966579355) (lf 14966579355)) (lf 67074169061402) (lf 69825498701915) (lf 3309861)) (node (lf 10773132750418740527108) (lf 12953559225) (lf 136904835915977) (lf 1695751)))) (node (node (node (node (lf 188423) (lf 92369177608216) (lf 188423) (lf 188423)) (lf 56628540153895) (lf 125908377247941) (lf 549499634927362090)) (node (node (lf 3422724115) (lf 126455380754476) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 62127843418185) (lf 1007699)) (node (node (lf 7969822190145161560200) (lf 16107044931) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103915996881045) (lf 14967070875) (lf 16175079617)) (node (lf 53330676293649) (lf 106115557138589) (lf 15101321437) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 138548666662936) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786663461) (lf 468418346611146760) (lf 132507057873069)) (node (node (lf 29139004465157) (lf 131953475846196) (lf 29139004465157) (lf 29139004465157)) (lf 35737416622121) (lf 6107603027) (lf 16712016057)) (node (node (lf 3394345040695296950284) (lf 15033172047) (lf 3394345040695296950284) (lf 3394345040695296950284)) (lf 855785096552431766) (lf 51132995575837) (lf 3326211)) (node (lf 106113677861009) (lf 106115691372719) (lf 15369543845) (lf 3309933))) (node (node (node (lf 9961593105864873607174) (lf 131951865233436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 32438613270563) (lf 1794255) (lf 62129856929895)) (node (node (lf 1677910035) (lf 138550679928886) (lf 1677910035) (lf 1677910035)) (lf 106114751783081) (lf 990910679573102740) (lf 68727664902236)) (node (node (lf 8117414157133615890572) (lf 126458065109076) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 136901614280857) (lf 123709890863261) (lf 3277079)) (node (lf 11476983971) (lf 4362469408) (lf 66527500754985) (lf 11543830572))) (node (node (node (lf 5435957257) (lf 126455112319016) (lf 5435957257) (lf 5435957257)) (lf 216197523944275980) (lf 15906480325) (lf 62129856946257)) (node (node (lf 17593863946248) (lf 109964048269376) (lf 17593863946248) (lf 17593863946248)) (lf 3959857203) (lf 136903762026649) (lf 17114833089)) (node (node (lf 1318945) (lf 131956831289446) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 8523604059) (lf 3309863)) (node (lf 99517413499043) (lf 12953526433) (lf 132506789388489) (lf 14228185172))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435874311) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 680003) (lf 136905372803273)) (node (node (lf 10805715085) (lf 98967589650476) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 1695823) (lf 508967238281003088)) (node (node (lf 119307280507017) (lf 15302393920) (lf 119307280507017) (lf 119307280507017)) (lf 3691405331) (lf 1117015867454554312) (lf 17114734785)) (node (node (lf 53328528793625) (lf 138554572243056) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187765) (lf 140202699612319) (lf 3260721))) (node (node (node (lf 1368199) (lf 105563317338136) (lf 1368199) (lf 1368199)) (lf 88859811120685952352403462) (lf 6912811079) (lf 1941613)) (node (node (lf 15944596496403) (lf 100067638165556) (lf 15944596496403) (lf 15944596496403)) (lf 11879702695) (lf 62127843385361) (lf 8121147495)) (node (node (lf 102815008792731) (lf 13893173320) (lf 102815008792731) (lf 102815008792731)) (lf 103366241058964) (lf 53332555816989) (lf 1144050660901912768)) (node (lf 106113677910173) (lf 103915996946589) (lf 15101272225) (lf 3178833))) (node (node (node (lf 756688309946753158) (lf 100066027552796) (lf 756688309946753158) (lf 756688309946753158)) (lf 468396903785332744) (lf 8560226109437932765320) (lf 132507057823917)) (node (node (lf 83418980840616371454885892) (lf 105565330604086) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 62125695672361) (lf 51132995624981) (lf 8389615707)) (node (node (lf 88521223348365) (lf 15436734566) (lf 88521223348365) (lf 88521223348365)) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3211535)) (node (lf 8265006124671624773776) (lf 105015911309487) (lf 1892455) (lf 3342703))) (node (node (node (lf 1433735) (lf 98967321215016) (lf 1433735) (lf 1433735)) (lf 129204227498147) (lf 5436448837) (lf 69826572574767)) (node (node (lf 3691241495) (lf 12482895930) (lf 3691241495) (lf 3691241495)) (lf 132503030833321) (lf 7986733127) (lf 69827243663455)) (node (node (lf 6375596059) (lf 15302656096) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433594024) (lf 139103053652125) (lf 3178785)) (node (lf 29139809902627) (lf 4362469408) (lf 66527500509225) (lf 12482723847)))) (node (node (node (node (lf 2483101701) (lf 16643981319) (lf 2483101701) (lf 2483101701)) (lf 1026919682631049378) (lf 46734143692805) (lf 8855486620552901755048)) (node (node (lf 14026940553) (lf 11543273516) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486564) (lf 909391) (lf 16175194289)) (node (node (lf 119309428072601) (lf 138551351017536) (lf 119309428072601) (lf 119309428072601)) (lf 29140480991253) (lf 1794139) (lf 16980582593)) (node (node (lf 53328528777241) (lf 139654889193596) (lf 53328528777241) (lf 53328528777241)) (lf 103916399665325) (lf 53332690051105) (lf 3195205))) (node (node (node (lf 40133852209157) (lf 13892780056) (lf 40133852209157) (lf 40133852209157)) (lf 127005875314855) (lf 126457663250566) (lf 68727060930637)) (node (node (lf 46732801122323) (lf 109963242962996) (lf 46732801122323) (lf 46732801122323)) (lf 16040452267) (lf 123709085556937) (lf 1040503)) (node (node (lf 119859250970779) (lf 126457259802696) (lf 119859250970779) (lf 119859250970779)) (lf 64874877435926) (lf 53332555767885) (lf 3195139)) (node (lf 123708011454623) (lf 9298023808194401697948) (lf 1925349) (lf 3342685))) (node (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (lf 8560118009301034123428) (lf 630851) (lf 139104127590605)) (node (node (lf 117110136348821) (lf 13893025846) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 50583239802900) (lf 8523833403)) (node (node (lf 121508719763613) (lf 16644694136) (lf 121508719763613) (lf 121508719763613)) (lf 136901614297257) (lf 139103053766869) (lf 3326223)) (node (lf 2617548835) (lf 140200551866527) (lf 531481937547149350) (lf 10200743943))) (node (node (node (lf 927837191354318982) (lf 11274838056) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053937981860438178) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 100066162565254) (lf 15302344762) (lf 100066162565254) (lf 100066162565254)) (lf 106114751733905) (lf 64876689539094) (lf 69827176546398)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 9298167940976408625308) (lf 3326241)) (node (lf 29139809902597) (lf 12953575601) (lf 128108608659625) (lf 548871)))) (node (node (node (node (lf 4630814725) (lf 17046683655) (lf 4630814725) (lf 4630814725)) (lf 56627600613411) (lf 117111747322053) (lf 7315742763)) (node (node (lf 7674638256168252833928) (lf 116559775957036) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488437388) (lf 1958095) (lf 1007735)) (node (node (lf 7969822190145161576596) (lf 15033172035) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557064724) (lf 6107586587) (lf 16712081633)) (node (lf 35736342700049) (lf 139100906021037) (lf 53332622934048) (lf 3227975))) (node (node (node (lf 40134926016521) (lf 126454038577176) (lf 40134926016521) (lf 40134926016521)) (lf 8486285992611741450374) (lf 468418346611163204) (lf 13429734148749316948012)) (node (node (lf 29138736029701) (lf 123157382692916) (lf 29138736029701) (lf 29138736029701)) (lf 1450033) (lf 8855378520966094717072) (lf 974903)) (node (node (lf 51129237069845) (lf 139651399532616) (lf 51129237069845) (lf 51129237069845)) (lf 104465954168998) (lf 53332555702301) (lf 3260675)) (node (lf 106113677893777) (lf 106115691405487) (lf 1925283) (lf 3342687))) (node (node (node (lf 253969) (lf 123155772080156) (lf 253969) (lf 253969)) (lf 8560118009301034107016) (lf 1695949) (lf 9298240007368016167116)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 121510599237829) (lf 68727664902236)) (node (node (lf 8117414157133615939732) (lf 17047347326) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184565) (lf 139103322218709) (lf 3326229)) (node (lf 11208532131) (lf 9371810785588483047582) (lf 62129454243913) (lf 11274616839))) (node (node (node (lf 3288473613) (lf 116559507521576) (lf 3288473613) (lf 3288473613)) (lf 59926672416811) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 144128933447761928) (lf 138550948364346) (lf 144128933447761928) (lf 144128933447761928)) (lf 8855301943827497320592) (lf 123709622493337) (lf 17114833145)) (node (node (lf 12819095703) (lf 16644866168) (lf 12819095703) (lf 12819095703)) (lf 549471593488007194) (lf 8523620447) (lf 3326245)) (node (lf 95119098552483) (lf 12953559217) (lf 136904835915945) (lf 1105999)))) (node (node (node (node (lf 319495) (lf 94568200896536) (lf 319495) (lf 319495)) (lf 56628540137507) (lf 116561924391109) (lf 1941739)) (node (node (lf 5570207763) (lf 131952938975276) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 62128917192781) (lf 1007667)) (node (node (lf 1269787) (lf 16643981379) (lf 1269787) (lf 1269787)) (lf 846777897163456660) (lf 122060556427418) (lf 1144052860462170336)) (node (lf 87045020344130017658339344) (lf 139101174472885) (lf 15101321377) (lf 3244363))) (node (node (node (lf 92919001391241) (lf 139648178307096) (lf 92919001391241) (lf 92919001391241)) (lf 26940786663433) (lf 114912455598217) (lf 139104127639781)) (node (node (lf 46732801187861) (lf 136351522422836) (lf 46732801187861) (lf 46732801187861)) (lf 62125695688745) (lf 5704933395) (lf 16711884985)) (node (node (lf 414348759850500108) (lf 15034081376) (lf 414348759850500108) (lf 414348759850500108)) (lf 104465886920854) (lf 68725718556701) (lf 3350935)) (node (lf 123705863905425) (lf 106115691372703) (lf 130307766132933) (lf 3211631))) (node (node (node (lf 1187975) (lf 136349911810076) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 1925327) (lf 69826572574827)) (node (node (lf 30238650343447) (lf 139650191573046) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 120960776315028) (lf 8389492828)) (node (node (lf 2214846491) (lf 131955623329876) (lf 2214846491) (lf 2214846491)) (lf 106115288604825) (lf 139103322218653) (lf 3195163)) (node (lf 1368227) (lf 532528) (lf 57731273269289) (lf 12080021511))) (node (node (node (lf 3288604689) (lf 131952670539816) (lf 3288604689) (lf 3288604689)) (lf 486415151055323172) (lf 13758931085) (lf 62129856946225)) (node (node (lf 17593863929864) (lf 12885549120) (lf 17593863929864) (lf 17593863929864)) (lf 3557187619) (lf 136904298930377) (lf 17114800369)) (node (node (lf 18144022470681) (lf 136354877866086) (lf 18144022470681) (lf 18144022470681)) (lf 104466222637226) (lf 69825364451359) (lf 3326247)) (node (lf 125905692565667) (lf 12953460897) (lf 132506789388457) (lf 15033171975))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1725ccc0cd06452e5e0678322972b05d40974b93895a01743d387cb0e892e461178336971f12ec2674b8d840e0d4c1904b8b84120c9a5c4c4a308792e1e251859a970b1aac46f4b838f3e11525c0c18d07c12dfe0cd80f896fb0b3c1f34b7b807203fa353c6a713052de61a6833896ef02940ae4b75817613425b9c295023e09641bb4b7184520cda5b7c1ed04951e863d6873988aa1ce43d04b6d809e0a5a5b5c21906592da610e85ce96cf05c40974b65807203ea5b1c39704d20a525b0c2fd13b92d7e35a821d06592d7631889b096b717bc1274b59803a007c1984b578a9e138a5aac0bb062d2d4e1da83808c431204310846296a3146c0964751800e031439587cb0ea12d3e0ff800a969b05f41f04b4b83c60c425a4c7d513950b7e16f806e85eb1f5417a4b478faa2d162da800a968721642d6885a85eb272c42c42e185ea0b840374b418c7619242314b3f8dae1a7436386c5099e133422a80c10f37104c3cd87cb0f191cb6396879b08a92cf633185770ddd2cee3e6872e96730b4c254868c966f0e0428e86f493431b0c36c41cb8d62198c2ec89a0838b071403081ca966b01ec03c83e4966712ec2764b3181762cbe18986f18d421342377c6f10d2e1bba596c6cf06e12cae34d869f0dd92ca64af871112b12c9e0d981b512092bee1718afa964b1ac41974b238a022bd2590c26506fd2c7e3648372963b1a7c36d4b1b961201bc58cc12707920e02584c26316112a9e1318afe952b2a9c54a4afd905e2bf441a4b178c4e1b8a58ac37d034e2c4e131806e96231e7422a4b0f840e20d2586c30306e52c2e103832696130f1c1bf4b0387562c0a583c20706492c161d5832296070d641914b01879a0f3c0374aff824e01ba57ec6510b5e267c3714afb83ee093257cc26507092bde0658ac895eb06d408a4af387920ce2554c4fb15512bc622a873f8e7e1e92546c3b7151909ae1bf826b00152bbe2bb86ec95db27941bf4aeb93ca0e12562c381070a05bc5624ae986b22b9e064832295cb27b40374ae384c62b861e6837e95bf08b41e3833495bb080443d4adb8196045256cc2650705268e30689a295af182c12b4ad587860f14037425784aa075c12b4ad38a62166a568c4fd01960462567c265051d2b361cc838095970f2c19c4ac98aca137a563c5b708c52b16156806e958707ec1294ac18c0221ea55fc5d5157b21ec55dc5ad10f92ae61d48ab783fa0c9a55ac1fd14792ace2ea8ab194ca20d2557c6e30ca220d2556c20305ce095a555c20314792aa62808a6d12b12a9e53e84490896106425c47998eba1f0c3cc442388461112552c9a706492a8e29f8aa18d921b6a54aca9514e12a7e12a8027134e095a54ec255143a095a54dc4f90d812a663028906952f1fb44e58906952b112c224841709712a4e17d8314952308a40054a8f851a0a3c2428050951b0ee40374a8b804e002a544c22906692a1e1548a8582de01ba541c7ed13952a060058a7f84520cea53ec4910926112a53dc7dd1396226a53cc2dd00dd29de45c87e11395083e12b825503ae083a53ac1f9064129ce30686c094e3112c2248473084529be0e0811494db12ec2684a6b80de29a6130800a94cf14145264a658b5a20da531c3cf070129862d688ba8ebf1f343af4a5f901a002a52ec7ed134d296e408800a94b3148426f4a5785c6080c1a9824c94ab080c1924a5394a60b8c173890a94a72234178889e94a31f840054a4f90f61f644e54a4d8c021b02525c2050c0a0942524c7dd0015291e44d8805148b07dc0054a3f86be28fa521c83514831f444e54a3f85c6093251ec3a9064128ee32886e294730d641af88aa946f12c42254a358a0a13ec4b04a338ffa24ec0374a318fda002a517c7e9001528b637d89049457081c1904a298b5a10ba513c2f104a928961ae83591101288e3028359040e094a510c47b0841287e00581db064128760eb800a8ccb199432e8a1b80ba115450cc747142f1f343ce4a15866e0cec0bb80ec9427156426f45c18d7617042704a1186ba283e27e86c0941b082419046118b5a1842505c0cd14130e7c1914a0780960a5a502c533032a165a501c6e1064528064e4832493ff047c1b949fd832a0f8a4fdc12b0a3d27e616189f7831a0f9a4fac5650dc527ce11783370ba216cc159867893e315742a6846293df14fc36d49ed824e0e024f5c0cf064d27a61c8832693cf0a344f2c2650015278e29086de93c3013414b474f80ba1cfc3a749df8a72165a4eec1eb0621276e026809693b3189c36e49d786e21b6413b83de93ab12ec35149d385fa0c4a138c2970526076413849d183360f824e7c19507c1273616183dc939716c400549c98402002a4e3c1db0b712716003805d0e5e1f343a349c38d32133a4e0c0070e6b1cd439949bf85fa0c424dec2fb062126ee17d83129373029419349b7800e115439987c90f3d26d61ac8324936711842b649b18d921b624d7c0070e7e1cf24d6c07f0f0b017416a87450f961e124d5c203064126a61ca837b052506a60dc81a900dd269e0fc800a934b17cc117825493470d6c36047318e8e1d2439887350e5e1d6c003821501d1268610e85cc933f154c2b38462933b088433285cc9337039c2bc899989da1a841974997893e14dc2cd45278a4e15cc2cb499591ae175446c49938836136a4c8c2cb07bd) (ReplayFast.packedGroup 6 0xa940e78017175d2bfe290871d04d631a436a84c50ad60e8417581b7009a1c1c57f815102a6146c62f89a898d3222440f80bb1526078c26784d50d3a102436b8627113617f42e24aeb8e3a09ac36a84c518a615ac29086b9061a0bac1d089ed15d631a41b484010e0e05340a58c6b0fca1f4440c80bb0d862a4c637c6d703c631b6313829698d70bac26286d513b21b54262856b07420bac2908b150d220a5c0f18aa1175602ec4124c698daa13142b589ed05d614843058b15004e1f4412880bb18cf078c5d54b158daa13142b583a10a422a840a889d9104a231405d8a93099e13540f1869d08121b5c31385c511dd27662b583a118a62a9c0a08b1482a3148405281511756133c0f1869d13b20a5a575cc670fca1f4405d8a9303c6201426a86470bfa2baa633ca8d15aa2bfe3398afe98cb0844628c65b0ba12e160f18a9293db0bac0db89da8ce71a945c2426b8daa131438e8c530ad614843398023008231446328aa111160e2c13582e193da0b82135c6d5098a15ac2908aa111160e2c0118c550ad2120c0208c3518a610040848153024e09ac0374c658e3a19cc011804118a21b542628c350ad6148417583a118c2315e3838c4b9542312a57fcaa1118a2bfc47c467394f6131438e86d5186a15ac17583a118ae19cc01287e5022a02940a88a9303c60a5c32388048ce71b54262856b186a0bac4ed83a118a21c1c3394c63969e0a5a630c56b154e050c56ccad900152a9e62a8aa718bf12042b446738a4219cc62ec0a5171d316e55088c510d623c462cc2fb16bd314626286d518a614845508c5098af1b54262871d0ad630d417589db0742314c29086a9154231442008707021a19cc40c87e515ff1b0c17d89d48ce714843548aa10daa13142b589db0ce617f434888ef154f314c2b58c550ad2120c0a98aa7052519ce29084c50ce623b462784bb13c61654275840909321094223467398a615ac62a856908ea11ec4ed8673085e111a339c64d09061a540a9867315fd315628d838098a7115c22e856898a331441dd87e915a931463548c49189e2a3440c85771001313e476857711f1276e25a89da989b1f54546884898971b6c36188f898932f9440c8a8d11f1311e04b8483009a15b2622c52117dd310e05d881a98832f4c4214c3193e2212254cc02500461f5459187d093c712ec266446593c621b4463830d0d720d9c54c80bb104e02fc42580a508ca14040da811701ae0bec355832e95c70e54531c26906fd119654c80bf109602945de888d0fda240447f88fb0862148426286d5120a2a84470839518622cfc36b84650d3a1b0c2b484cd1222146c233859b02fa054c0268ae314c601ba618ca9911f61fac21885211812301e05780c103ce1e4c60a4a9991f61fac21885211526079c0f784d5099e1a7425f86d70f27001c237873d08261e2c3c949e39532278a575c4090b89278e46386ab13c626ec05d8827008a2baa5fac14507092bae17d80a5017e212c59180d7065d278e2908aa111c2278c5de888d0daa241c262856b072a08142e2847b0ad2146c3f68aea93c7189c4f14bbd97ea2ef46188c070a422fec4884c078a422fec6034c3f8b5a21ea61ec52117f530ee46a8c398b5a235a61bc8090015301e290883f1872237c603834b110a1b542628c350a420bc436d8aa10d3a23e426783b5017e30dc2004c3985f63054204897b0dbe27741888627110a078c2ff85c4986f0e2c4314c35836607042b54c3381aa0472618cbbd0a4230ac5fd8988985f25f4616c5ad12e930ae2908c12985316b441a46a78d4a1a9a613c0d709d930962d6890698470efc1de806e984307ac43d4c1f804e00a42e84c1d93e2210260dcc1b0bce176c43e4c1b90e217744974c178fb2179c3f94a7985de29e21e9c3d107a601ba5e3cbf1120d26ce22d89b2977b14846038bbd182e1c1c43685ff181230540f18409178e171260cc0230225305e5de8707120d132626486a2982718c436f4bbd8a42304c0f481f10db61b7c5f786350c6202bc4a4891d10162ef260ac6db0d3a1332609c5211811304625d84ee981f18c44ba4c0d89461a32605c03f1539302658e8310980f2c744ee4c058bba15be2d689688ad715bc22c856a98070cdc116806f180303ac19c4bff92d22ff62d6896697f71b0c36d4bf98b5a25f25fbc7e900dd2fd62908bf381762ea25f8c5ad12112fbe58e831297db002c5f5c1f704ca0a325f4c2f3008609525f3c4c10ae613aa5f2c6c30dd92f8e02681b102b92f8636386c508a92f7e3e5872b000d1e463e4879097bb08bc02282548f1f2ccc2ca859702c2128c2548413033e1e3c3e6876897b714c434684a308ce2cfa226c5050c1a01142264bd981c613b25ebc9830d6a237a5eac6b711bd014624180509433286402e4bd3817e2ea65d4831297a31b245e7c5390db52f361a9831e97971e9422a4bc9871e0c9a303c6c10c0e1c925e3c6270dbd2f1640c89cb12f52f0e2a7851e9783156427984dc977f129421d4a8586760ce41588a84954b20645524bbd8d8e1b144db4bbb816603fa5dcc39d063d2ede05d80fe976b1414306804508912ece29884ce97631a742674baf81be036c4e24bad874e0c825d5c31517531a842674ba78c0625ea5d2c22914292e8e07186b7065d2e86093837c973f0ba416c806e973b0b2c1f24b9b8e8e)) (q (ReplayFast.packedGroup 6 0x15ac1ca87ed18a609ac553804d18c509ae323826a88eb191c232c2050b8905360a681b1034a2c4c149426b872a1fb439183cf079a01bc02689a902a5010e5de85210862119413584750992010c4478893112a227c40f80bb15e227c43098bab099e135434e84bd002e2cfc36b40438a42010c578cbd31882206c42e87d3109a214442080bb1756133c0f781e70d3a12fc25e80070dae1cf4314862f15e131065e9881b01762eac26784d503c61a7420486d70c4e310442c40438a422c5429080430966311c4f885af1009311e29084b3189615b617482d9074201bc5468127070609a44f840438a42010c57587d080870e840dd85210d720c34021836908021c24259856d074206ec546804d0a4205440a9837b13520a3431381e30dae2eac36180bb107d010e29084c50daa12cc02187091542209447c80bb0d862eac26a86d703c6102431388ef188318142e2456d85f62a845d1882489672fcc41740438a9a06ec02183a1151a3132021c4b30086311a264c5210992310444d88950b5e27c2264c4c90e1219ca264cc6d0a4231a42b68c710a422a842648c7f8e1223e2634c8cf0e1213244ab49478b5a251a2b6c56d05b20ba41f783a101e2301c0988c688adb15b46364c7b817e274a636c70918d931e605f831298db14845e9884710c6132636184c88adb15b46254c69953227c40a182690705312e3848c4a98bf2fec4ab45ed8b5e23ba264c2fb099115b636a84c5186a15b42d183a108020d7c384826b0bda233c62645ed8a0214846268493129621d44ab85e31286278c20484430bda251c10e8c5b8cc61732264c9e309922e3a626ca6313e1312e2908c4a8adb09ac2b647938b5a316a2b6c30d0daa13143c9852115422f4c2b6845d189915b62908bd301e20e8462f81511531117622b845d0ad9317e2908aa1061a1b5426287930a0230d41d0815118662b5454688f311f21b0c375866318af315c4784c33919e0bec19783ed01ae045a3c9c501186a12cc0208097009a0fb46194475977a119413584310a4211d43c9888f1126222444f881f01762a4c26784d50d3a12f400b86d70c522cfe317879b8f3611523c9c5210f261aac58ac82315d702ec5f747938daa1314629856b086214846348aeb0f26069c58a82b705c60b6463c806e962b1b54262856b0f26052c0a6817d18d22bac2188521162a1f4462f87d901762edc63c824117552c56634852115421b54262856b0742276441288f311da238c47380bb15a62eac24f81e318da2cfa3c9cc6915d6148455086d5098a15ac1d08c5308622c5415b82e305b231e4572882511e6231447688e311ce21ac05d85e31756133c26a801703ce12fc3c94c798fee1fc4400880d0fa21f6405d85e31756133c26a801703ce12fc3f2879385f62d643c98bda98ef1cb43c64b1598d22bac2908aa10daa13142b583a10d720c34200815106d2317c58a8aa70c0a23ba62fc023004e292c4024aeb8daa13142b583a10d720c340db82e9009a317c5754c698daa13146298521145231dc54683bb00321fdc3f88801101a1f943e8881905f60cb419780bb18d131de55087e9104a23cc46288ed11c61f9c4738ad501760bec196832f11f231a65d584d50d861bac00b81cf0dae19f43338ad303322eba514c6d5098a15ac1d08063036e0ba4026815102a6146c2b4845b090226a413844758daa1314629856b177a119413584310a4211d43ed888f0fba222444f86ab1542222c6348c7718f231ec5144c7d8056045263dc38b05ba2b9263cc521111e1f6c21882ef145328a44324c778a422ef444f86ab05f62a844458c690daa13142b5838b186a10041af886511360cb410e8c7298eb050c1c04c738b5a2272634c3bb114a1b0c375866315ff227456cc5ad113511d636a84c508ca15ac5de826b074231a457f847505c60b6456c4c078f1e01ba56cc4310a422b6400c87f10fca28a43ec4ad98a422a8436a84c518a615ac218806f0f1e31c443588e30fce28a617d8b8f180e0c423c7c12715b111d65de846504d61b542628c5315fe11d4634856b074230d4290840106be1e3c01180290fca1f6417d880513c6102422385ed16be20223c7c4650daa131461a8bbd04d631a42b583a108020d7c57f852118c231c4355878f005614845de846504d631c45508a2911e51d2e3e1874a94531aac550886b0bc623bc47182fb16b210c45c78c071452091a603cc070dbd31c655088c48f1f1b542628465177a09ac6348aff0ad60e8461a8c6108020d7c62984750a422a84479886b0f1e2312514c21d0b5a23c23c7c6d5098a31842908aa111da178c47782fb11c615ac078813113c62e3c20480c1145217b4478821d06621e3c2338c6b0b291e3e3c78c6b89d2173a514cc531452111a23ac475097131a657f86d5098a314c2908c6910021f943558aa10fd20eec40c8577189131a636a84c518a61ae456a871e98af16b44774aff8daa13142b583a1186a0ba4020804d15d7025c23a85690a36054c36a84c502a215aa135c5210d72131436a830d0e3a15ac1358c6905d60e84575802315fe317c36a84c50ad60e84175852102a2276462b4c5f836e010c1b4840095ff148438e826b18d22bac011802b0daa13146298aff151a2b543398aa1118a209447688e30fce239c47c82fb065a0cbc05d8bb70d861bac54984d50332) (ReplayFast.packedGroup 6 0x14840dd815105d60b8c16c82e90ad6188409887090b42167449380650e5215b441280bb0db9249e03787e9804a009c19a472981d605ec0a181168ad70f044f2856a8cfb23a45fb4151874206ec290815108021c2438e834906961ca4550867c8e53121c3fa89131296255c41788750176120c31787288cfb04c4310867d0176313436ec52111c61f9c47388f910d630c430984830c5e1e3a33ecc4d1049188662688f282a3148455081508ad7317c6114151876a0e842a6852111d21fa4611804d02a2209405d8bab03c60a5c310828c82a30ed447487e9184601341d081bb0a9a0d2c2d0815102a62d9c08b414d829624044f8814d15c619f20a6c9010296053415489f1008614842b5804d076e1fb41ca826907962444241862705c20a522b5c7ed1202010c290806f07920eda0a6c14b0a4205341ca83b6829b24044f8856b0299120e36186dc8523078c148414d920214844ec83b68297010c0a6814b0a42249c01280271542120c3f4492785d20b6436a84c518a614840378c231366249c6008a2893670ba436a84c518a60e8458d414b829a010c290814b004a009c4d9892717f620641e0833c9367009c0128483876a0cfa0a5c14d07421b5426280430a42052c2418927080230d45144927869628a2398c0bb06251ca6314878e89070e8436a84c518a6148461181b7009a2fbc60480a503c6054c14b828d0a361882106c0bb1755052e36a84c507420ed462a830d029610041a483a10ad2120c240829316da0764631820c8cfb12cc47045ed81d60cea259c521154111761ca8b1a829b053436a86b90e4505363f680430a4205341dbcaa111c10b7632385c4829b0e541e58aec80872ef4021888905f6053463c8842829b2ef40218895029a27c42d7889a8087148433e8b150a4219f4021814d076e0b745e9881b109e02ec267869d0dae117438e885c88bb148405d8bab03c6135420488590c4e171420584cf097a12fc00b8851109a1f4c36a84c508ba26cc17d86ab0c521e3c22a8c1d0f3e17bc3e4885b0e66001c10f832c85bb0b740988521154223a42f68c3085bb0e8429084b3124e20ac3f980bb0ada27c413482dd18ce0a32259c52109661aac17d8b590a421ca4171856d0fb21fdc3f887d113e202ec30984d508161e3a394c3a113b21c24394467d829a14841db867d18e21484398884715cb02fc5f747318712233c3f28731119e27c44ec864111a919f61db814d008614845e98aa10cfa249c3f988e5109e0e2457882d905d22a345724af1924e27c44ec8641125919f62908aa1076e053433e8bfb18fd19f62908bd3071219f43fc87d513e209a45fd8819154f0eec1bf49e597f6206233ec52117a619f461e870910c51e3e5d584cf03de079c25f84bd136d19f6384867d0a42317c398c2e905b20e240378a8d0f1d184630885c48cfb1c241c486ab02a21c7436a84c5186a14844f2894b12ae2a9c1af88750d561b0c36b85e11226121c17d8b5901e20cbc19686eb17ca086433e816913c60394274840f08761cc401b805c954f10042d08c3293cb0e2439489d993e209a416e82928e53148431386d70d8627c4320897a876f0534290890117a6212c4f88aa111c20e5413482dd076e0a542b5c641120d0ede3f682e1969e241a16ec39517e905360218bbd029a222444c82dd14a6207a16ec6d5098a15ac5de888d11321484550888b071622443ee813118a60edc1dd8729056e0b7443285e705c2227c25185950d1615c432d86f485c30eec1c582e085bb0eec1c582dd05de2b92394cbbd0a422a84445888d07761b542628c3501e2224c3ed84010e0e0d7c44f88650bc2128c5c3859502c615c437a865b0d160afc1688af0876f2ef444c852111221aac1db88a487730bec5af8c72876f12ec4f185770f25052e0db814b13b105361db86ab11a619cc34c814d0a421b545d980bb104631c41dd87e5098a15ac1d08c53186a31d462a85690902120c0a9812711aa2d3c5cf89e4876f0edc0a682e30e510ede1db8521077228a65508bf310492676553805c877314840a683b7154223143f488ef07721ca23c9c595086613aa394c52115420edc3c988ee87731b542628c3505f615ac1d08c530d720d7c102840114522b54196871f042217fc12743b7829a0edc17183b9133a1f921dcc6d5098a0ba416c856b0742314c1dc8c06876f05341db872910021f44529c0bb143312ec5d947298daa13142b583a102a21ae418683b913b206dc026840117da0da21dbc14d0e521f9439483b706be267640287d905f62d7c2d688088e531b54262856b074230d41dc8c6118aa01342b484810016099414943b98daa13146298a2915190ede36a84c50ad60e840a882fb186a314c20083b9076e28a4197806f01ae30620a6c043177a14843f588fb11fe1fb446388fd120a2a84470814d104e02ec5498bb309aa241c0f1869d097a1024205840f0dae189c2e285d30e520adc4ce886d00722d940f38bb70492066410c8bae933b174c35588ff11f61fac52985ef170e18a44848187033211544ce8a188e531b5426289e4829b1b5435c814d0e512bc602e819f154f1d143e5876693cb15ac4d4c39509932794147414d85f62ef433d814d14a621b4135c90716be2fc20a6c6d5098a15ac2908aa111c20e543f68c530d720544483864704d60e540a6426b8c8e))) (q (q (ReplayFast.packedGroup 6 0x25c33982fb04621b0c0808aa10f06274a080c2a702022a4c47780a507ed04060f18b6d051e23bc0bc81570202002c130826700de05ec23141798e7a29aa04bc6730c4e025c0bc89a111bd05e617d862702f208c4253848284631e1c47c417985f62d6431389d3152621ac47c88f303de079c361848311de14a429d864105221cfc0ac8157050e0404005817b00de0a640bc85710dd2196c33182b5046223c20bdc58502f51cfe28e812902f20a640374291865e05a45f241798bc6239c47181a9093216ac280817911c9025e0268be3012e05640528499023e1cfc14888c48e7f19cc3ce886b11e6178c549868d047a26ca253c6c30f050a9e0268be3054e0a5a1ecc5e312e905e625d817914d906a6343868d0cbe0b4450d4179894e10cc02e84ef0e9203944e0410981220e84085840106be010c1ec8109035205e4298865311de31741fbc15d02ae013c39e83f700dd1cf6094846300162d3c133828e87ef29a45a7828e8213042438383f68dbb234c2988c7087ef189c1fb89b111d90fde313853102de2a8434e88e30fce239c43588f30bc62ecc26680c1015e2f6c15f82d100160734003873d0e5e1e2c3e687a50e8e2f8402e849f15a6058c2ca4179809a2f8c0ac80a5023e0a4450c88ec8213189c35c86d50e3e05e42988aa1090623e204bc04d17c6042404b43d982161cd20b7c5310dad042e04883a100860f640b7810b118a21ac17d8b5f18ad0f6617e86c9055b274c05282a193fe055a0d4c8d30f0e23b20bcc64712cd042e0d48ad502de0e841af83f70dba1c7439f810b014a055c08f817307b20ab4147820513ce23ba085c3a102de06a456a835f07ee1b7438e873f0daa0a84027867313e201bc0bc817302ae042c4e989b30016084457d49f1855a0a3c10289e593a623ba39fc6d50542013c313828b0e7e02940ab811f13ca279e17e8b1e93cb268447c473f8ce61cfc037817902e6055c085824d0422274c4d9c8c50eff0bec196410b808a042c25b85aa8e7f08ec339829913a6231447c88e30fce239c47982fb15260cb436186eb0906073c32f86630a5214ec11284550e7e1dfa150c159054205cc1ec812f055a1164230828d169e195a36ec971037223b21fbc6730b1a14c45508c4f18910a860ac829302e60ab41ec41a982de0e84031806117c60f6405281a90e12274c47641a98a622fba0b7ca8d009a0a841fb8b4f11a9052e2988baa812327940d4816f02961fb448086dd104e02ec5c2809108b926a60488a868dbb05bc0d4809102961fb44808b1508ba23820d4c1a913c90b865b9815883532c4c3f6873513ca06a447086c90296010c17088e103722442170c7ed120227c41e941b98d4a2bc45fd41a982de052c3f689010d721b541e583c905b61c820b7c2e1104e02ec5c282e1104e2ef442589b302961fb4480839502de14c448281b9163505be1708827177a212c0b783950fda08340f189a90dba279a0b7c2e1104e02ec5c289b302de0b844138bbd1096052c3f6890107960f1c1ca891100de06a43618087120a14c4637820c93670b8441380bb0fda240402184c5061a2ef44258b3f170a0df61ca8ae313b226cc027828508c604ac1be49d993521b744ec4bbd817614fc5f74b3f85c2209c05d814b0fda240402184c5061a2cfc5c2c9d311c12cfe1e383c9072a01bc593c04d13652c563298b2716291cae00381f30e561f2c3b84b159546212a170c2e1162723843548aa115e30bf418984c715db1b24572c2fd0d450a4636482fd052127c6470804d05fa0c4c05289ff02a90b86170814b13ca1fb4480839503622c6a170c9e50fda1cd40a587ed1202010c1e383c905c201ba4f2c84b13b714fc572414b918e052c4258927817e26ea0a5c8c70296249a36ec3950db927661ca89b381a60572493c8270edb0bec5d1414b918e052c3b642db85da0b6c03747bf82460dda3b6c76d0f0e23823cec6c905f60c4c0528155023e0a461bb86d90622096431382908f0f2a8436482fb0d560c4c3c1c4c70d451db63f68735872a2bb2394c1db00151b76143837e8c4301044ed414b829604c446388fb0fd6010c31088e10b3b1aac55085290b39194e2988aa08c430aa43f68901072a1884037804d01222f8c0ac80a502560dec54981e3052a241c320c6530c82118a310c39502de05cc0ac82830709167636482fb065e0dc41b989d306220744050816501820ede09180070e6a1d820a5c14b076e1fb448086b90daa16740da81b116021c8a2cec7ed1202010c2ce8b0105c3013417082a08b3b231c48886c305f61aac4ea414b918e1aac47f88fb04e614a429d859d11c20bec0a5459d918e14c459382fb0d561fb4480804307ee2c04488856d8d8627522b4c4550cde1e743e687be8297052c19643f7872a01345f182a1054f02945c242a1872a05641bd828c829b1e1c3e1876c82971b241b883110db20744150861704be115439f878280872ef4021814b111a0a9c0a68842854f1484153870917f62292153c5210b3a15b41fd83f7098a1b54550888b18aa0cdc1bf8569054e07742d0c45b04dd15b629085a10a42167426286d5186a0d2c200838b0ad91686575881e8b3b0ed42b6caa11115052e0a5852117a60bd22b5c025004e0cfa0a8c34d1805053605f8c448297010c0a5814d09660544290870918bd05460a883fb0742) (ReplayFast.packedGroup 6 0x27841358bec980725fc600c5ad12ed1efe02e810b0f021d8c12f87be97db243437e898d0e262fb44c24bf78aea15ec50d4bf58066066407f4bed8d9e2fb44bb4bf3807217941254bed8d621bac3318be98b5a25fa5f0cab914b52f6e07f80f9006615b2135c9e104d5255e2c6818f12ad09ae387826a97b312fc267426b860609aa5dec70f0dee2442578c515024527865788961107623d415a8af113c22ebe3e488a093c32bc44c588bf06520f6c4f04ba18e16227a5b9c0b306252d8e385885c96270bec3984af195e22c4c47b4b4f8f92228a59fcb5f16772604593c5ad12f12c9602e87c5092d2c6e58889c0962b07f41904b1394d620f2588c1cd0ef52bc657888250e1a1c2c57dc8ed133623ca578ca6b0dee20fc36786b10dee20fc3868aef10652b5645b8ad3956a1e1a24ec49d08792a1e371865112f529ae1818ba294d3127c50d4a4592b2266c4af4a298c36001e003878104bd288e3e48886942f1c2c45e49ff8f921f724f9c2c307b9132e01c85e509462dec21e84cb0b3527c63e488991336227a4f3c6b1060612b446f832c93c30dac4eccab514b5270e41c89b3859e0f7a4cdc19b16f9255e05a80ff01f200b401989570a66166c26a84890806237c4e1832c92af245c49e89710f86237e10c88de928f063c07180f887bb066c1ee493f8e1e1c3448249138c02241a46fc2150ad920be470870f11ed1fd6163868c8fab1b3c37647cd839a1d4a3e5c81f0f930b0c1ef47c38d620cb23ddc87310de27123dbc917127a1ffc4e247b5858218a450d47b1872a27823d5c74f0f6d1e96249874913891e8e0fb822906760cdc07583c700de00fc172824c8f3f0ed41c4834b080230045cf479d85c60d7c200448185fe0c044e042e9890211f427142d987120b641748a8d174201ba3cbc6df0db214b42a086c517051e3e28d83848f1703bc089478985f60cba31ec2930c7a118a0bdc6b702f51e1e400800a8ef7205400547778fa2002a3b9c7e500151dbe3fe800a8ecb1f54005475b900a002a3abc81900151d4e3ec800a8e9b1fcc005474b8ff2118a3a4c7f700151d1e00c800a8e8b00a400544938fe2002a217c493085d10ae249842a885b124c216442989161014214473f8f161e2239ec78b0eed1cee3c5876e8e6f1e2c3b247358f161d5a22ac7b508a901763da805c800f1ed400345858f861612399c7c90ef51cbe3e487728dbb1f243ad46798f921d4a33bc7c90f2d19c63e68b1084c31f34130466f8f9a1eea2cec7cd0f55162e3e5858a88ab1e8c22a405d8e9a01722c5c74500b916263a4805c800f1cec00345858e6e001a2c1c34313e515b600e8bae8ad31adc4cd44c9891e15a225cc60b17d112de3218b62895b0c0c59244ab808a288a113c01f044d088e00f822281d300740744225803e0892253c4890959104e2018412892f123c3374495891e19c2248c48d0b0510562018414807b006c01e403b803600ea214c0210851121e24484aa808f008c0234049804601221fbc491096d0efe24884b881db009407640ef804a03ba11bc027046d0da624b86768473009c11c42a7892e19e2148c4950b1108c624a858a8287050c5a841b997621b6a048c9db01220bd20bdc4bb17b105e638e885682971854374410b8e960172084c00716761d6204bc5310db50246048810902f2125c24a809711d206e44ab83c10de9025e04b8179105e02ec48987f5090e125424b8109065202441d083b508020d2443a86f512ae1b0c352814b127e1c74085894a829705ec0a541798122025c153870902f21a6c3528731107d05e6084809107420c342628043012e08c4148840106920a9c384871d06520da436183bf05fa274c36c8311014a02ec31381e3106a05740ab8b6d051e01340bc43bf8d86238c3f388e7104a23cc435810b8bc6042c37543bd86020bfc0f789c0821702ec361865f0cce198c1de87c90f3e042c26a86d708de1e3a085c52902150ef605d87330ef60ef4350830105fe2dd40038227005a005c12343bd8e660c540f781e7000e0df625f86a286d323e441f82b58176274a148c3a105210a9e1188097054e23b42988a28854f2a844e98531017620ca148cb27184508c608480970122010c262830d076a0df2084c109119e025c3b6882e82f7078c5d9869d02de189c2644109812205ec0848231118a06e4138c70911bd08c608482fb0d56025c0988b5904620bec04b87311049099e22a8a170f61098639780068463274c2ce80bb1051042604b80910742010c084417b812e02441d08043098a0c340bd86dd0f0e209447680bb02962ecc0f1869d02de189c5b68297051e23bc026817901a6055a0bdc3a102131ae4262830d021210041b484c5061a29144ec410987422c9c546409781220e8404b8109119e0d2c20083c1076a255c0dc88e8821304243c388e882130bec35581090e1215b44ab410b8a761152084c2fb07421ae436a810902160d7c43a894316be251a085c40107761c7a084c3a11286191c0058b4f159d025e04883a100861b5404b834b08020ed41de83bf184601340ac812f08b21184138800b02121c742d886568213024404b83a106961004611804d077a0ed40218159077e04bc23082710c4e0f0435c86d50e3e191c080c9b111dd025e04883a10086042c200835f02121c2438e8735012e237c0dc88c4812f)) (q (ReplayFast.packedGroup 6 0xb45bf8c7f0c651a1e244848d0b3118ce6488ca71736162425d8cd90c661b443384633994e1a8c06e830913810dd63198cab0bc60dd415f8cdd0bc6337c15f8c91194e1a1c34e84d119b2336c3cd4ce18f1a104a66fc2bf0072128c12482a50d151a1e2f184bb0d0d337633086890c4e18ac371839f07522232343c2bf18fe324465384d119b21a1c66d86a3061227045ef8b830f1a198434584a30825336e016801704951a1e18586a28c67255437e88fe86eb31fc6488ca717360dd434e86d119b219c21bacc7f17361d7c02e877d0bc63244653863313aa1a841818309099e134462f8cd904c2005c0918671005a091c07f82270b261974343861706e9333e24f852f0b2918ce0028001061618ca0a5c6a50d9e32dc63f87bf02961bb43758cd517023334626866f0cd6333a66cc4cf08da1342667cca7097630d653684cf08da1ea639c87ad0a8919be666858b0f5212ec53684cf08da15120a5c14b17ea30d4352803301fe020403f8059194e31fc2f1868d04921a2c12586150cc6073c33786a106060c2c2688227002e09843bc466f839e329c367837d197a19bc130801703da13542388638997b1de45d182268297052c6268c358a321d9e48287111215146638a871312d506a64d78c3482971a943df8c7f0d9e32dc657814b03522dec07f802d0b161e345c78cbd14d906a635287bf0d9e32dc63f8caf00ba1df42c587671736178c65381a30a3206a4350830306120c2c26784d104c214f400b802d0ce2091c07d865f044e1ba427485ca83531b3c0d44519897a04842958ccd0a3106a635289d482971a9465787bf0d9e32dc0a581a8994f101c20184d0835303fc0168b7b18fe162c3c68b8f194e29b20a5c6a5192231fc3df86cf196e32bc5cd875f0bc6063c0a586a1097e2a1a0a5cc91196e133c268852f0b26163c20181a9029619c2659c005150f048c1b9417182e232cc05d88c3199e2a1a659ccb313a6230c667c6fb0df222dc4cd88bc998706141f04cc1857a0f7a659c9d3150d32ae65589110df2242a655c6fd0e262622543c8c30dfa22aa4abca87114918ce65a8c7f195505c613586a50d9e32dc0b88633014a02ec05a80b9114e22b442284ad13ce335407988ab0e2a1c4c1d288b7117a05740258cb28c6718cc0198bf501fe065c459895711561c5445b495785fa2e8a459c8c70e2a234a319c6a50f7e333c31947bf8d9e32ec66080f88c671a9463f86cf196e1b944e988a7115a22ac18184ad13ce1c5438986ed0dd60cb406d8003116e22f4666865f0432255c2f187bf0c662e6a0b8c26b0d4a1b3c35c8cc307b62e041b687c90dda0ad43ef88ad108a221c1d68cd5199e029405580b902ba055c0268cd704c205c40c2857b07ca22dc16782998e2222f20b8c8b30fbe1f843678cb717360a64037817302e20ce266bc1cd14a1333e3528cd50d9e1bb46688cce99ab0b34669c19707c933460c2816901f1333e35286cf0dda333415a88ad0fbe1bac65b8c4d116e1c4445e8caf0cbe2e6c3388b8f08da29b2666c4bd0a22133a663c30b06f9330e13586a50d9e32dc15a87df11561c5438988b7117a32c42f18caf198e029405a8845074a05740258cc31736332e0cc8cb299871b3c45b80a5074a055c08f8cc9115a32dc3198887198622e2664c4bd0a4615d428c4cc78d4a32bc2f188b7196222b43ef86cf196e32445fa8b9b117218cc4438cc3108a33162998b8e998719441d286e299831b3c0b486ec997f162c5cd878d04c212fc26784d1197b11b42094cbb82c61bb265cc99d034532ae6558b9a996f123c24686e8996b101c3514cb380660b44254808499631b3c2bd86ec8c670b1c60e862b0c6619c260ec68d0d12127c60e4caf8d9e32b633386ea99570df41304ca99476241a653c52f082509ae1358883194e220243ac87508c5329e40e870f0e1a329664e886c99472ae43a94ca18892110c0478046993f1c2c43f4c9d93a221e2135c26b193725e464cc5b10ef5302627f8c08992f08043bd4c9584220cda606c5e5181909ae1358c8a9927198c35686e8992312f429184ce991f198c3444c8d8c961b8a645cc8712ed18fe31f86e2990f16c452d426b84d6321a644c0b313a5321e387870b120632164d9895e9867257449fc5ad12b509ae619893f04d5320e4808462990307ac44d4c7f803a006c07d493f81761c2c49f89d311e524fe387893f056a238263ac3ad0dc531ce1d68a3a927f1c3405d89d3127d31c60f58316894f129c39687a698df17ec4834c6d8c0222e2634c64f0c7e319e4598462988f035c07d40ed866e0cec0bb80ec977b066c0c68856919f233c231426b98661c3c386870b04d6242c4f8c9d112d509ae386870f186609ac470893f933623b2135c70f04d627c449f8bbd0d9e311c48486ad0cc6318e2bb86e898c308045184c5f816a314e29984ce988f1c3c61249f198660b3c4f88c4685630ac411b4c4d8d9e3062625c3470d812b5635686630d9e1baa4f8c70b0e1a27c41f2819b116e0d1c56a4c49868e0c82623c2cf0e1a0f744694c45874a0572620c523186b14bc5e54c338e1e1c2c4e1882698630eac0684c1d8cbe19c260cc6af15dd30262fa86c0980f1ab4417c6630dd509ae135882f11ed2fb62d68980967f16244f0c677085123d605d8314905f0c0c59f426b93c209ac41788f484d7) (q (ReplayFast.packedGroup 6 0xf6c43f88830fae21cc35c8c9d0dca1a943678caf0f7e2e0439386ed0b1a19bc59a8cee993b221437d8c9c99db19742e54ceb85a60f92666cc9713822dbe0168b6e992f079410a8244991b0cb446f832e986b1dc40fa4c1d832e162259cc69d0da21b4c66c8bca9653092c0e782488f7f1a943df4afb830a0f92522c2c3114528b664b832092a7078c125494b81420dda02ac055193522ce18589c08503254c231405584d6015441882810bba30ca3d4c5ad12b90a0647582810f52257c594871313a2240a3d4c7a9116a26cc5b089030746225a3d4c39f0752240c17cc7c9112d0a0647587a90dc501a63e2893b009e0564097876f00d2018417c82808f531ea44b286a5127224543fd862712b618fc32886450c9e225c4af87c5058e143c3e489030e2a25646578cb109291f1649d84628f531bf437d86f9148a240a3d3ca6111711d9e162824a899700cc0c580fe85731b3c15c86eb054a09121bac64b0caa252c23142178c960dd206cc6a91665016e44f86451135015613580550fce238c473882500b6238437e87150e2623e447688f30bc6036405280bb016a02ac05c88a9109233d4678815d02ae2314025811f19961e9c13082170cce0afc2c942178ada2e6c2bd818702d50366412805b11c21bf447c871311e61c544768217115203641d18b5503d6222a229c4811705085e470871511da1bf447c871311e60e7c06cc4530d4a32442f188e711c6164c32f8667042e15ec0c386ed199e132c07f869d170600b406c84d08b272c5c34444538dc60b1c445865111dd09061a08320842f239c47187e70b25016e41288e711c61f9c02d8217115202ec4d988f30e2223b40cd80ff005a114c1f282bd04820c542408b2b19a2162210bc825042e0ea41d5888b13f2212210bc82500b61d9c05283270f8a23cc3d480a5064e209437181e30c96222c16182168f8b078c2f182cf042d1e9e0e68a2e8ecf1d9c3d347a98bba315a3d3c8f30dc61914477476788a61b941ed88e711c61f9c35c867b0bc60b3c393858d16fa06140c68b170d4a1a343448ce30cbe199c5cd866f0ce21b343764453806633ba02dc82511f21bec37c8afa80ab09ac02a845300b5198609880d080b7016c4138715189a20ca2c9cb17092914660c9859a892b1a3460e84a91735121e0eb833688a726cc41c871110661f2440f864b139e31d440d437985fa0dca140c1fd16da118a0b8cccd186901c666c87a880b720b43e78829107e1bf437d86f9104e20cc41c82cf00e227f440d805b014a05c441089bf015e030466083e503ce09840ce8b9a82e30eac371832702ba189c0f1804b05160a0440f405b904e0b3c2f189fd103601c441687cf1052274c648882100b60eac371862702e22ce43468689093e052c0d482a5173616243af86710e66048c368865d0c36089c181837883530914007824882e307343bb414b84c227045cd86611705016e4e98821097e016c26786270a661b8c1d5881a80e306245be405b8bc60b3c34684bf099e164c1f2405584d605c402d80a5016a02ac05c805500e206a40a5851908a61f243b3445388a61c4444f8ab914bd114e4b58c8d1131113e1048966842f092c07a83e4829702942f1814b00660b4467b41a999c21f2467a414b8d4a32bc2f186cf196e02940a5821719e60b1c0d442178e2a33c448b89e7116506a636788fb064e1fac4f381e3048a06a41308779180e089a0d4c1cd1461052e2f180a5059e0c9c5be81e301ea092a038cceb19da178c51682cf19ca06a41d5815d0dc60c9c0a5828b090a01c402941a990ae1bec431414b8dc60c9c31381e30d1a1a245f9824b048a1224152801b1736162c02e87a70f8a121c227845304c2085c24a4055817202ac05a80a50b1a052c35289d119ea01540d48033033233ec67b85dd178e1c4c6174cfb99ea1b3c05282c50106166c2638cf30e2633c446c83030d4533ce67a8cfb0dc506a605280b90d4a1b3c65b80b519ea06a435c86e519671c9c3718645120d06a63898cf1123a279c46c405599ea1a943678cb70dca163435c867b0bc61c9c6788cb519660154019819905a212a412582490b321a2c2cd81cf0aea197c0d44cb38d9e33d46788cb5195e32dc65889e70fc6211c5cd81570ebe098408f8309199232ca65accb506062322655c5230b2d255e00e801b01f9052e05a80a5029632ac67a86e319e60b1c4ab4cf399ea33ec37e8cf3114933ee4258327111a33e6145815c92af02d40a58cf5014a255a67bc24b03c60c9a67ac39f0756212a4abc6e312ae1bf44bd86fd064e08043ab4cf395721d5a678c3410645255e313884b064e05740f1804b05160a04446414b816a02940cd899b07ce0b0c670832719c21b8c0a589570df2227a0a5c2090516057442c405b82e209ac0a5805b00662fd46768a2d19df065c07f405b80b633ac67689b3145933b637e871512e128b6516891099d733a44c4871112e133a637d86f912d5339e244848f0d1533960c28b7c99c711a423384d499c30ea41d5884299bf3304085479b82ca0dca1bac65112e903663c8841280b71aa46488c7f06ea016c0c38b7b01f203fc0b480d902ca00b42cb852f194e337c34e86d10f36134266fccdf0d420dca66fcca709a21a8c1848cdd97be3382319cbcb135e0c24351437586ea066c31982bd07c918ce0cd868701fe) (ReplayFast.packedGroup 6 0x279e29f8bfa898f00042ee8c3304d6000426385dd0bc630bc38e865317fd131e00085dd098e2ac24a5c93d1505131e13580010bc617744a584c717e1252e2638906927716b4459c5b1186d1ff60b081690b2d057e0af83e08f7f185c1b847bd8a222f923a4c8d50b621dca0fac1f512811cf6152829f0489057e0af83728e6b0a7c264467386062daa185c30301be0cba162c24b05732f7c61a42898fa6213450d425b994a2b740fac5b10e9107b66568a1a83cb037c07c40018002037647785b1145d00060008a42809714c45fd400184d6000406e87fb122a24e445a804b05fa1b244e9831115421b6405480b703ce11c44e08b830a260dca025c6c90096240c0f6895f0e3a1c1c4ac89650d4a268430a8c62809724e448a87fb0d9207944ac81f512be1c144b2804b0c2a26820fac6c903db18a436c41e585fa066c18983e5015202dc16682bd19860c440d4cb9b02f3079c13040dd8d92037415a86d90db622f43ef88ad116214c42388529116e1c7438288ab118633046618cd50096185450d40dd8d92342c0bc83db056a1b6436d87df115a22c431886290a7e14c429488b717961c2446180dd015602e40d440dd8d4a32bc5e5873d0ce22ee406e41a9915a1f7c66b89ae82f30ad467788aa800309ac364830d000205e43fd89151272257c0fa871d0e0e25644b286a5196226c436d84710a72149442a830b17962e0c39a81a9112e07943a7803317ea066416280fd0496026400980c683cb0ae412d81e503da22cc1b841a9873a1ff449d81a9014a05740ab8289023e2c34468430b8d920bae30a86ea83530bac65889390ffa24ec48a87fb17ea1d3c37686eb0b1e0a9414f80ff035200ac01c89e7125223444f68341184610020fac939122a1fec36489031982330c66a86d90db61d3c23881f51796149428889590e0a2594138c6a517c907d648186c90db2185402589650e0a068e4e8895882f31b2418589b10db614fc29884710a5207d40d1839d02f221720d1c3db0ce609c438e87070ffe24f448b885712e2068c5e5427187b6202c48e894910ba25ac5e587091312068e0d180a5015602e40ab89af023e0c2412e837683eb1b24316861503ea1c74383804b12e107d60fa896b12ea1c24684898904e21baa31bc63708aa1ef20c3c18712cd19ce339871d12ea342453588d88ce7259c684863394d6234a185c4c7152d068e22a87bd1796037401980ff01f601fc594824b0c6e09ec0f689af0616252a06ecbcb0e761efc35281a301f203fc01684bb01ba18ca263c6c919821b6436d853108e214a43398cc314da335465284c715062a1c3828b7b0d4a0f840798c8d004213ba646ca1b080a13ba5bdc8171246286a543c80b123a286a541c7ff122e286a536c48f127a2524025870512a919ce3648615009619ca4dcc85d074e227a3d0c857074e2262339c069030e19cc353c5b10ead19ce38282e18b62297a0c3c5b10f0d01a64ba89670e0a25ea025c6a50dd5000613586c900d2000448186d90c62225c4ad839b041226e436486d90c5218bc36d8939122a1fec025852d0a722f2c4ac870912ca1a9465784cb0f7e1d3a025c6c90db218c444b895b04120e6c314862f0c4e1b6c49c89150ff6215468488d10d560c0c170804b030e256411f87090a222f944b2418786061aac66585250ce632340c380fe851301341a08c23051119ce1818c8d14360afc10c8248847f1e842a140018d92342c36c86db0c6218a429f85310a52000405280ab017208fc54181f51a1209c467d8cb519fe339467b423f920e250442c8919100607d45e58157135e047c184837280030c3465e8a830d4e07d46848d01000107d61ce839b10850006653872d0f1a2f2c39b830d197a342411f867303ea00040168cdb01f613440b086a1150d07d639e873b194e31fc0fa89ae8ce734240e68d0d165108fe13882d1047d07d600284bf03ea1344339841305a22fca353cb7b01fe29b449e8cff0e1216b43534a6d805a329c396878d082629b2646c033005a3232686c7870e1200cc016877313ce1d5a65ecca7120e25044b38bcb0ce21c2439e897b0d4a32bc3df8add177300cc16880ff1652092c124808103ea1a2c66d866309a21a8465e428997720a242004d0b8a7633ce31786d68ce709c411f81a319e605845b242718d5619cc38488d2847f31fc15f8cb90f7e058407d823f066609c44694d0986820c84683c2091a0b08045244d03891212342ca4d01927a233438486ab196e255267bc0a5179626bc67b86ab042a0cb267fc93d196e1c244aa4cfd880e100c2664cfb860633de1938209111133ce66d841299cb2d643f14069861a33bc49c89150ff60b3c1ed867b0d9233944fb83e512b621540cb8cc10db22e6c31386310c5e18a433888970a1e0e9c2d7806899df0b3c3648ce507ca065c66086d90db618c431786290a52339c65280b901ea0924125801f039e162439781f4994b31fc6538a1a95f7224c3ed888f14352b764a089191006286a135c26b00aa21ac43b881d11062b74389871119492b7640e888315f621b437e888510da220c56e82b510cd328e32f86ea95bb0e7c56e8869193b038c2564add86820c8456e875295f721fc40e88830fae0ad44338c9d014a02d405580b910820eac651815d064e219402581e305962bec1f2827d032e096c12e87ba993b))))) (q (q (q (ReplayFast.packedGroup 6 0x21c4717887c9c7322f460388ba9c6f14142154e3592221c044824e33931a25b438289849c6325ec37f8974977f00dc5df4e2f90fe37b44424e2d817a120257cc39502562be24c9c4f9132538ae31f86e30c9e233a714c2091b31389e70f832684f70bf41bb831104f61b62712c1f10901388e09581589c430d541914e1f91aa08043b94e1d833200cc07e4e1b868e38666eb8b449c2f03246e34e1583de079c4e0499d933a06826efcb2b16bd35f604582509a931ac43c441ed8d6207b20b8cca702e1345e0048d168f4700243d144958aee1252673c2d31a9132fe6538cbe83db32dc0f6461d89121872337c48d0cdd1996673866482e312340b8414b891e052a68ac1db1a2935e600d8d789a8b1abc6ef4d21891e3512534c48914d1266635b899897ef007c6be47a58d6e34823a3c7470f492a562468bf694fb29f454a4e138d66172a543c949150d0a26428828880ab08ec02a47a3869a1e8a3ddc7d70f752a166eb8a84974b00245d24b6d8c9a2db2536c3a714d938461a78d628d1f0d3c3474cc98d9a3322707c0cf0edd0dd60648776842f190c1ba405b842e016a706c89508c5253e4a78462885f00a4217442d805210b2705c19d0b1138260ee82369c0f176416782449af300cc0168d789c0b035c0be81168da71b4c3514e0384d20e12700c00d0ea137fe25185d7086d05e61898311017a05e26fec1fd0ead37ee34e86d89bf308746bd40ef80c200fc077811a9bef37b445746859bda24b230ec6850c3937d621385ca8b7716ec26d442b805210aa6f9c809174a30da6f8c3b5066d34d611683c7066d171669a85c49bdf16b445c4ded8bae37ae3318d9e9bd310842714de788b61082046cdd70015012604680489bcb07e461b4de3894a16626f0c3a7172d377e2bb8ddd98321a7427540498092094a0bbc33b02ee0cda374c6c30dd1376e548833a9bb329d43bd4a21944213826ebc025004e0cea6eac5390dbd0bde127808d05ed1bce11683d1066d19d633a86f29523009c5484dd38c6226826e8c6ad1b9f19b43754a5d94ba0c826e6ca750f0d372e1908dc983f229226e3c391064537161c98dc3989a03726e0c847075636fe1908dbd83f21dca6ddc1f914bd36e6385896a9b6f07e43c34db58e16257a678c39d19e136ce48482cb113936c648382cb113536be6d787190e1e261a6d7c90b0e16243a39fc73f179536b6518871914bd36ae011802704a936a60fc877a8473095c11c4da792061c644af4da5874e0c7a30eca690d0618726d0c19d06e2074414d89c48ec7042c3b18a1b02461b441b9402f816e00bc07f423384660cea60fc53f171d0236127808d04a51a3e117868f066d285605f80b310611a3e2fb86c1142a0ace159822f0bee1bcc6d0868f04a9285611785f71a82307c21585051429368e3618bce8de716cc19b86f3054d36860118b4490a7214c2314d9f884e1abc2e54d9d8d4a1bb25a0c94f1681366e3a5800a9b330e9c4f54d978946165219ec0eb0679365629c80b317dd357e2968d5e9b2714cc5e94d91869a03ac08d4d8f8e6616226c6c0ad0625362e2b386490dc5361e0db8d869b130bc41a9824e91d323a44cf4b6d85ce2db26c3c1a700dd361600884148a3f01f403c8598825304a428f4d838d3e2e8a6c0c6c50c5a1b626bfcb83039e27023dac2d30c5e1ed26a7c6971a9d35f610c82151389353e1898d4f0db535ee35a80e3084e13bc35083309af332345cd4d778d4213ba6bac6b501c635ce2138c109ae302ac05c82609427033c5094d6f991a0cc26b6c21d1ad71ac43bf423d85f608f41ef4d69819613726b3c5250dbd2eb61018bac9acb180c3604d638bee1b026b0c5251abf1b1c36d4d5d8a6a356e31786de9ab31b6c36c84710a4a2e0a6abc6b105f608f6196823d062135562c78be49aa7067450d4d518bd61b02694c2cd1a51353e0528a589a9b0c5c18880b70901352e5cd858904c2120405483129537183454d4d478c52351a6a4c2c10f6a286c6a3c6c50db13516333865f14350ef618b83bd0625350e05d8bb29a8317dc2e84d3f813203a269ec5d7084e10ea69dc5f10d8134e606682090649186630c86a29a6f03341924d35883e193c23d86e29a67128c2cc4d318caa1b8a2c8c5910d1512561f286ef183206240ce86670cbe1b3450d849514d211c42ca4d258d963492697c4bb09d534b6595832c9a570b041f24d29833a0f9a693c663180e1bbc3658bf69a4b1b3450d4d238a9e137a534c4a914d134860718ba30d4213b268fc4a30bca1a2a68ec39f19e1346e32184629a3308041904d1786862e9268ac1df0d82093c12984f9011a0122631c42718c5344e1ad8b0694070d1c5014a219442137a688c2071799170e27185c30dc5343e46286c911b934360c483e09a1302940be811c9a030d6c67d426f8556077413742df85e60b7a67fc6cf11ed33ee101838f064133de2048444835307bc0d44cef8cee2e0a66dc0cb09bd335e21084da816300b405880fe99971a7c3754cbd868a0cea646c305060e0982631c5df0d6a2da261ac0cd17912fc620d84e0977307f43b74b7b8d5e318a5b5c209074e3122594c3730142185e1b883730c2e048c39b8bca961b180427f8c4a95070d1c19249f7859e27da332c68d0d1212a424f866494db31244f6c1fd14bd131e1818b5e800300042ee84c718ad) (ReplayFast.packedGroup 6 0x29421b84c50d2e10543c88d58886f128c21b843d09ce00ac08e817d1a653bae16789fd04960f9c015817d023a032c42c4ee98dee267a772c0411dc936860c48da09dcf01040374ee583620472771c99f0dee16b476c8351141e3b864b389790d2e025c4ad4bd797ae1ab435888d697ab1abc5ea442d8bee183421642b38ba20acc19b4edf8c2a1cd2628c211084a314273ec9771cfa263276ecd5110693b6e35a8c289db31ad441a4ed797c61172751c6af1d453b560ff87769da719542b386e29da306146a54ecf83fe296a4a7c5530ace253a766c6a90d6625fa459c8b312e53b2e01584389d8b3b144ba4ec98256118a763c3cb067d3b162f0892c9d87131442982809d8308b40374ebf8bce24b275ec5b50eb5107620e84628d6b1aa435a89770d6a321a75dc8d51476222275cc6fb0e0a261a75bc39901b93ad6398895a9d670aa404647c58ace154c3e24eab9bae272a754c5610a9e16bc4a74ea58d66300a6a1c5f512591ad635a8ea51d521ad635986b501e2350c6f98e99845e03b26a1ce991d561c046a189669d573a6435a86af0d3625c44bd8eab0e622592755c4f51aa23a8e35989829d33267c3818e99120e16b47554e99933e1bfc74c887b0b5a3a8a74cc99b185a3a62758c6af12f53a6e3598e9b0b5a3a923e2c5b30f890f7616583dc9d5f07ac161824a9d5b1acc4ae4eab8d662422754c6b30b5a3a6a753cb7d0336259a752c6b711a93a8e359887c9d431acc4b44e9d8d6625ca74dc6b711ad38d635989809a871acc2b74c819842320443246b5933e1c0471a834f1a86234c35a8bfe9a873a6c4cf86f70e0627446a1477385521dca74dce9d133e1bdc4bc899f0dee38d41a788dd0d6a2fb271ac99f0e021bfc38186f71d363a846a1c6af0d3238d44878d4312053a8675088791106294c43b4ea18d363a8439889589d4303c4186869b1d42266c57c4ea18e62258a74dc6bf133e1c0c37b8e9b1a9e243a74fc2a90ea53a6e4cf8e9b0dee220c74ec6bf1a9d3a6e4cf87011d36061a6a7c69b1a9d3a6e4cf86ff1d36266c4ba4e9b933e1bfc1ee82cf0b5a3a66359897c933f1abc5e247f98ff2267a71fc7f91c7d29e63fc8a78958f1fe456341ff8ff207fa154c7f90551361e3fc8d8685bf1fe416f4b9f8ff22e7a3d1c7f90f45118e3fc84628f3f1fe43cf4c238ff2308a4d4c7f913510f4e3fc83d296031fe458041518ff20542542c7f915092b163fc8ac488bb1fe422e4a8d8ff22a322c1c7f90b0501be3fc806e9d2f1fe4154800a9d2b0b041ef4e938ff20aa43bd451b82a6057428d812e9d2331546cd4b7f81762dfa747c9d301b93a3615a80dc9d1727444b3408f811e025412a4e898d621ab461d4e878bee17ac43d4e85869e2a6a741c0a9135d3a063fc82a914b539fe05283129cfb1ab45f44e7b97f614844c94e7980b6228c32389869cef15945b144698b2e11a42cc428192c621842b185510501214e2b2854f0ac2214a73ac5f706ca283a739c34f0d8139661cb86e2940f0eac72c413f940e04fa0e9cb550d42074c26880171a9639c61698cd299d70674675451989521462737c0a9016e26ba736c2e3012139ae0228a209cd314c42414e6781c61e22732c42709d527160e789c49cc70e9c72c4e61814a274a72fc62f0a821b7a72ecbf706612e661aa8b989c5b15dc5994d8f9c5a0c5a113cd8f044d396e6b8866e9cb303247204e57821a0c8272ac19b1a65394e70a8b828b8303341ae8a110b820c92728c5771409393e0ed820a95cf0eac5734e4d8a221b6a4a1c6690c6d1fe63fc89cb1285390e1a283249c830d141914d8987260c8a5e4c209179135f615b83de93d3033c4f44d15833a1d3a678c21d06552f361a28e169203080c5e64895819e33c23e1c2c91435136e2ff82071b1111de33882bb05922e6a22fc393191d115e1a7824e889b0d5c19042f786061f0a069c2111be101b61a98a7480d7390c035806d0e1e2402036c70f073211342b386e30c9e241a035ce430b6a39341cc806b0dc6159c2d88943089901ae069839900da01ac37283db05ee0f5c590899111290bde33d845708be01b417b865112850bde114834f05ee1962069c0d3089b16dc72740d3873239042b3870d0dc6193c242847d08ee077c0ed81e106fe0e1409380d309b61afc35d84fd1a29034e1ed86850012183422680d302ba07244d48d7c8d0b1a144b94e4f8732118c09581e10709393672186f70b6225ea721c5b112f139061c88c8e85ef07ec30182f69c7f05dc69a806e9c0f13fc2154c8f86b629d25f5c88510fa323c43f4af992be22f441c8a5312d519364d9897486670874703432b86661a6c19542db8ed6068216cccfd015e09820ffc1db03fd042606080af021234fa0ffc39515f2099432681ff052a2b1c4bc42a9872a2c84326839504ca3904154839500122be4132864d03fe0adc16c82db1c990aa6326839500122fac17282a91c7e390a726c9751c9a0f7c4364e4d9366241a725c5590b55392645e897d0c8335b446c41ff83fe190414a463d917a0b3c43342db84ca0e541bf838502e619340048af905b618f2723c6c31831391645e876d11b1390e1328395070939060ed828c8c9b2be43264e3f82e601ba68dc90b11fa24446f68908958f195468d464d809e2b1a31ec2930c9a18f271ec57717c938ee0fe8d989c5f)) (q (ReplayFast.packedGroup 6 0x3cec7a08f870f3222ea7c3c57701b20ca4336c48b080a12ec2bb8b3d18321bbc36586cd0cda3e1c7c74f959df6225a088c6b9134a0ca4078811109f63e447c9887d10ce21cc3eb8871084e15dc7c284f09f271ae431d8d8a9f231594764c3ad1e41362e3e48f228c77159406583990dc61c9c33d8d8b0c760e6479e85771832351437786cb0d9a3e3c0be8ec902ad3e3e24583e508d21a4c15e8427099104460888bc30d72141c21889a5065203c47c6cf3d0aee313460c86ef11e2239c3f388eb0d3a1b2c36686630cda03643498f87831206747c341118d72141c21889a5065203c408882a91f1221f443388730fae21dc2bb84bb1f0a13b27c4cf8905f13e2e1cc81dc9f133cec79e8c191a8a15dc25d86cb0d9a122c06c82170d2606240ce8cc11f0f34940858cd90eba34fa088c1110ea53e1668680a30eba343437783e10cda0674085411187322c6435c8507086226940888ee7028a3cf47c18577183235146cd86ef0d3a1b2c36680210916085c349817d0312067408980a519b230dc3368a1a9dcf0f1c19a82ab06fd1a4e1f284690b320b34253414580463b9a088c9a50d72141c086810f022205147c14217859e178c24a414587322c6458486b9028a2b34571812b0d26189c3258651042e0f6416786890cc630da349c6e30ace1c9c3a586b500dd05161cc8b1916121a4c0a28d9b92ba28cc59e86b512bd05162bb81448d270e641bd826902ae154c2b38d9a828b0e642178385028a190c32885b8828b0e6435c86e30a42051439389e30b2a0a4c20484990d26111a7c1c7c91491077619f81dd06fd3e062a981569c170f840578cc11a1a382a7bfc33f06fe0aac11b4f7d9abe36044e68bcb030206443a74f7b9c820ea47bcc7c911313dde1d489cd11493dd62bb80d89ee738b44b14f7187c206547b7cf2f10a93db61c78f6b87be0f84161819510853da64e787649e073c0c441408d868a02327b3cc4d11dd3d965fd8b4f11053d8e5cb83a70f9222927b0c3451c313d7e60c869d184e0cea2fcc34d045e01142fc8d7d04a93d760bc86ec9bc7064c6f141799b1a1a7c34e831302f213b43ac8d3e9eb7028c3ac859d0dda1b0c36685469eb31a842618313062207bc0f387509eaf215c6c68f511eab0f847a9c181032216227a8ce151b1d36361808d8c9e9f0f7c03f899c9e9b0e5c51d4f4b91323d1c4764f4991323d1e15487868a47165c23485230ce13d163658c1897272df42348599059a2e4a3cccd0d0aee3d0406c84290f32028e69f80e901460c4a7a1ccc11e7610c40c4819d167e3d062bb8d2e967f122c59f4f3f9e3a225a79ec4051a893cee00e8f3980423042677c577183235144f185950d961b34214846719dd3cde46188c11b46211279ac8831b462102799c5250a6a18544d984c89e63364c797c04b10c1363e6c783109e5b1f244214f2b989a212276dcf210a9e3b6a794cd5507c13c9e62688f68c93192443b4f2581962f8c22e8e4710293c76154876e9e373c6c5e188849e373c6c7918b611e393c8e626888a97873134435405b8cf6016a324c939122a1fec47582fd0d9e0f844df89d306e60f7c0f78ee2846321dc2b282310dc61c9c31d864910ea04ac5e14f218dc6192c39347c59466225c3e28be29e3f0bf43678da187c226fc4e983df03de368278cc3ad07323c6446188851e3722945b088f89e333c6451188669e333c64435886505fa1b3c4df837104ea0f7a78ccf1919823c7436783e1137e1f2465889d3196e1bb40ce81e70fb6163c78d4f1d8f92222a78dc2d917353c660f780c1062d3c5e0c485969e2b012c3bd4b2996520c92789c20114b53c4602589349e1f012c4bc42b3869a08bc71b85f705653c364b18e5110c13c2e728884e9e13394442c4f0790ee3c1672888409e07012c43b4f0187320e545a74eff8096220a77ece9311453bd645f8ef512c13bee0ca89cc9df328144b04b418aca1c9c58c86e3046227ec5a04ef798e2228277ac04b13160eb41cc88a116c203726d0c0af1b4108d611a83c7067d382e70a8e0a9de7078c12582c31bfa2292594c1f914b51e6e3cd8b289de329d452d4eef8d5e2592776c6af126d3bae35787569dd310dc35788c29dc7026c6d04ee183fe1d6a76dc5611db316cc2314ecd89be14842cb44378d5210da113c01f044d3ac60d881148a37013428d4437886e3ac47664ed781ba3b5c450447b883e013c23d815c9daf3a0442f4eb1886e30020d5c1bd035601ba756c98f0d622372752c6af131110de21b87031d4610dc38185ad1d613a8635789709d3b1abc4c7494f8b66253a74dc1b100dd10de21b8e9a9c6b1bfc380896a9ad326cc61f4d4f80be002a6a1c0cb144126962d68ebc933f0b7c4d243d3869a0f4a35dc5651ad11ad617686218362188234dc5af129d10de21b8ea48ceb0e5476b4437933e10dc33a86b50d360d3c6a186bb1d3a353c1e9cdd707a605426a7c03f15861acc61b4ac384522b0a6a1c675069e359474e46759db608bc1a786ff1c2238dc33a8d40886f267c380899f086e1bdc71a8ea10d6a1a6c34b8d4f09fa350a6a7cea10d2e353c6a1c0971d591a6e35988368be3354448344379dc617ac21b890689cf148466d44379dc617ac7748ed906a23b8443d86bb0be217ac2e98d4312ce25d434b869b1dd607bc4bc894112321b6431786290626) (ReplayFast.packedGroup 6 0x12ec7324237846e04444728877019a3904626886b07260e4479a48e5846e131478182370222281c78242378222269447284fd046e3dfc6e289630d862efc5e78854846f141411b804b13023ccc49a4bbf868a385c6e14237846e370a472c111134a3d5c7d088e51316258436180cd1c822efc5e78a34977f0e446e148e58aee3e347cc8cc11a1a3ea427d80cd183639044728bbf032a27344ef88a3071e3c9a5dfc57710c2216c428884f0dd22fec21386690a6a2efa472cc4d07220e9c47b88e711e2239479186c317f61b642138d810c6a2efe2928bbf14353ea64ae896312721ba45fd86690a6a14946948a1a9f4f163c1f04fa1868a3e247ca8e4107520e4c4fe82c31e453e56066876f156a3e527c4ca0705e93dfe1a2832306420334081876f03ae32f27abc9a51eae2d8c2bb832901e23d0479d80d91c8e19b44c04a4587be0e9c5224f57822226945038f571ca2217a7abc5771e823cec79880d89e7f3c8c77d8f2a9e6315dc503832901e22814336885a846f0d141c983230642040c65e81d7011904464d28111046e2434488890512122b9628284fd11fa240c6f6804b1b5d08de0888237116e25b44b884fd12b212ec798896f0d863cfc57280dc9e7f21e44f38f3790ae1f247a44f3192da3c0643c870b15db26cc4b542378222269411b88bf118622ec28284fd1bee22d445e870b0d6b012c46042378222269435a8237131a263c27e896509763c044318f3115da0372798c8850f923e244524f01817e2862158c33b05620ce211bc2371e0213f443b89631b4621543e488971e3a370a780c98b1b46217c6e188811d022eba11bc4c51e062d8c11b8dc29ca7012c4c0423786a2131402587c91e1a228c780823696c7012c4c546b582221ad44c688850e1626cc4c446b58222269435a88810a0a24963858e2e8d6b04444d286b5124a273c51ac85f09fa2152492c9250a0a3c2c2bb8a0510b637b45b149259b26217a35ac1110d6a370c51a89250f923cc2492c3991682141a35ac111134a24946e18505175e204435a845c924b370c49287c91ca524963e489249c130dfc19b82ab1c1124961cc89249e67109c7a04f3189fa3cfa729c97f113a0d447594925898a141c1a88925046f15dc1548b09046e0cec5d0c0d7166524964488ded174104464d280f10222249445588fb0fd6244443689051212243c6d1804b120613ec72988fc924b04444d28925116e25c44b4893d122e1ffc43c896f0d8637447ab8f7f12e1337e1ef83e1059a2672492c111134a0ca466f8f371f223cd47988f3309f6306c7c680f11ed609cc7d0848f124a25127d0c5771f3234347d08da317f6268429a85251f3e216a7d0c5771eba2182799c8551b46258a66fc11119be230c6cfce471181337e08889a5065203c466f888510fa21cc43788831a1a1b0c025887709f621c42bb8b7b084e19a42788d539ab21b740514cdf822204c44d2832901e2354c6cf8817124625544c189650bba3d6427d8937084e13ac2778bbf0af2028c66f875c9b3f367c2bb8f989b3f044479949259b3e2492799c0f1065226940988d531bba13ec7c68fa1130215dc4d08bfb19823ccc3744fa1826203c47cb8f299e522fea7cfc6c30dd2324c4a14f979f1a394c49a4f938f9222727c6c405080e15dc2754e538aee3e7a6eec95d12c624e448a86c317f615dc7ac8d0d16f614d429284ed0cd219c43ac80a29aa73cec6a9892312aa263c04b853117de1a7c36286c713c61b7c057831108de394a6a9cf3b098a0ca4078804b130225447b985771f0932a66c08d53139904464d281111156244448289091bba212c2bb8d93195137760888905122222ac4d2890901e215dc0cf8ca9920613ec47e84271bb9067e48289110aee04c4436832901b2067c7c6888d075a14846544f8d8a421ae45b08d9b91c21dae1cc8cb2833f2e3c2cb85950ffa34fc04086dd0ed6067a641c5530ace16bc6414d8b8dc6191439341119f2e044406b89a51b16366c461881712462554442898310c6364c6c689fd12ca0b3415e84fb126e3d4421385890af213c26cdcd8b0222035c4d28d9b10fa3c1c2bb84fb10e23e1e21384f09b37044406b89a51b360ca44d281111b16035c0788fa10aee3e642bb84f101b210147c388549b17362c5e24f8985521d5a6c5c11101d6035c35c8d8b178615dc1cc80d90461366e45d857709e2036421388b509f622ba6c5c11101d6035c7c48d9b0d722694194863b1b15366e35c89a5065203c428384311f1a0eb4584857701b2366a7c4c6b9065203c47c9850708623e22088c1111f2f22dc49e89170ffe21e47cb88571f4b36347a88cc11ea93e5e4b888b71eff21e43ff893d01e204c47c588ed1e8e3dfc44c4f8b8d9e0bf41f08cc102be3d3a7bfc7c910f13b267c58f7e822304447648f91939e218a764c111118622143e488a50d723e442838965102e25543e488a51032248c764845d11f2382e4e98e0b137d3b2635c86b58d6a1c9a0eec1dd1efd362e35c80f11f2e15947648d8a9f2f1ae428384311f1904460888f971f47273c4204f97822226940788f971f4313ec2bb8f991f393e7e2138f5909d53e762bb8f3d1832351437786cb0d9a122c10b8f8f032a3e6e42d8427109d3e6600e802109e13e5e35c83290a0e10c42bb8799116a21543fd89151f0f34347ae47998652))) (q (q (ReplayFast.packedGroup 6 0x1fec6ee4281872a04c44b182811e49205e794813101e2205440988171f2d26962ee89a5126f0b0c0f589cd126e092a4d2cf8d1146224c4a6c6c317f61b642bb84710a4a3e7a49bc17d18f9247e03b8af71e3a0be20cfc19f152d203e0528a31055231c4446419f868a24dc4a6891f101e220445f819f131b3c7c06e419f868a24dc45f8881033e260c4c4c9cf10bd260e0528a5b05523bda49bc19f068a03c449b8f63014a0ca44e9857510d524de1a2819f014a25c4433804b1b26220c42083990ea60aa449b86ed1f4e2ea24b8c0f1065215d24aac2a918e2228a49bc69f0d3a0c542678c810f3314846c5419f8f320d144558dc512462434078819e9247364c42548f9859a1622461c2fd1b41205e1e483c700de051475847998aee12ec6138577068a131407888170f323be442f47998aee171c7a08a05084e1e644204817868a13142e38077102e220477a8c4d01ba230c0258ec91315230e40883c9078e01bc0d8811500823ccc4994817868a19962bb80d91e823e6419480f10cca19b443346659e82122c2bb80d91f320ca40788f848cbb166404183e48aeb3d042bb80d91f3219b20eec5af08c504ee2ba8caa82230e5c0ee4107969a0452081c6630b9501de0888077020604ec0838ba712f60d34561875682770d3409d410380ee04444b8834d0206230c32e84fb12ca12ec33280a50192314c4314665822201dc08188c3069a2a9232ec507019a2a92081c077122225c44c689a50222260c081896509f624dc32e88f901963e4232ec98d1306259427d8937084e2f9c2ed834d01ae03ac08384f109de384c2bc86a10b9e08445a58983126e109c4c685db103225544918817049a0adc16f8989094619946ff865d1a7a11bc63b8d8491f3176c7c8842712ca2064491881701e204c47608fa9005623e421c89bf13a6005c56b8f57898602642774ad78ea2073c2e7410380ee04441a684c50a0e2b5c081813a9e1707dc12682d705ca01ba56bc911008a3b04075834d0eae2dc478588a513220f7c4c482b715ad3c2e114834d03ee1e8c12682d707a93b061a68f56827729fc3ab407780ee04ec088834d134a25a47d785051256109c27e895901ae304209dc07702220d344d2813b020629fc61b84fd0a0a38b6052876f0e9a37b452f8b8f0e1614c43bd42578aee3c2c5028ded10b904ee09d80d700ee13f44d282571c5a257212bc13b020e03ac012807709fa1414088834d1d8224a46f6895f0c12095a7d8c609046d04ee088834d14fe04ec5184f4f9bee22f209dc111069a01dc53f84fd02761dbc5bcce510ec92b7e784895a8277044409d8dc2955337b452f42378d0a25d2116c22d049904ee1a68ef315be2de41e48dd700dd01de088834d046e01dc554810302752aa611b8fb1022104ee6db832480ef08dc482896d0ffe245c49e89a512d204441a688b71f62035c07581071f6613ec4ac80d90afa16047a78857017e36344e98313062e2aa434f82ff002e37444e087b70ec23d4c09283e700ee04ea7a7c9050ffe24f407881311f6a23b436783e11ba23d3a7dac131120a1ffc49e80f10f0e1e8c44c83e107be01fc15d899c9f6725b445b88011256176c21384ef1c261a8433185cf12d6084416f8b4b049912e61a68adf100208a454487a3079222640378991097225aa3bccd8d062e0c4405e869f05fe37442e782610ef2088a7d8c34d1f5f29fc3c34b07819a2c1c4834fad869a3dd41928fab83f21dba545ce1711ed23c662688f0895712ac5618a8a9f4328144304f879b462152797ca051e5d2bce5f286219e6a24d211bc577046e2694484862101ae2bcc48184fb1f0e23f2579c0d912191a567d084ea8c4308dc7d5420f808a1fb41a68c4d0dde2cf45f288e10cb6242c4878adf0c162bcc16f806f0c42083c25a86450d293eae088834d14fe28c27d4c34d01963bcc56f8b79079201ba11bc2371e47035c791425785be095c3b74fa18d3a1bb2791c5771e453b8e17e8ee29e471bb434e84ec846f08dc08889a51e4613ec4ae8c4d11d60d3456f8af314661dbc11484b9167a257a771c3130622004c17e86cf06e60f8477183de9e473c8c7bfc9cf05e93dde21385db0b9d3c8e0888f230a0d3d8e62688a89e470d340658f231eaf2d340894f35884e3512791c34d00462a02779c03f0362044a74dc1a51d3508de11b8ec181ae38b26edc0d71ee9332633186ee846f08dc0884ae58fd23b0419a4a958dd637443348a9493931b9c2e648859176364c42d4237869a376a088c111046e25c444284fd12ca12ec572898f13922ece0528bb295cb13f44b28a0710c614cc27e89650976272405284ce9393206454189c912f5221611b8885122225c4088834515ca25947b18f9095cb269411b8885131a24444b88111098a141c25d843115ca263c2988bb313c6029400a8f91131e260c44285dd12aa248c1a280f10db61b7c36486c50d8e11bc47c872d07221d0418f8ef3166a00f2572c345140e218c0ca8533099e02947bb8322846f269411b890512123324572890c999308dc08883451992240c0668e659cca0c92781c84b1b46243a732cc61120d332611b8905022233246e2c04b121d332647d88ff065203c4503884b0a6615dc25d80d90b2e165426784cd0ffa34fc09984670eb2332433886cb0dd908de11b8186977f259c100878691cb) (ReplayFast.packedGroup 6 0x1f164e7813b0c9231dc09d8f6300ee03c457b86e98c763cec7c683291a1a330469486e90d9e32dc46146e99e76239c627810b16661d7405145239e8a148a332c04b11ee254449088131c162302324c845109221343e988511dc518ee32488b4827704ec1a28d890c7606542bb89df139a0c8c1c788a28c770d146c48d0d19820c8c70b838f10c2210c5fd89cd1b02149429a819d051111a665488968277273c09d42f992721fec48a8fa4833f201c48d89451f4904ee0458b43011604ec6cf80f106520be40cf839508d23c9461e8b2688d315dc2348be512c511a60258b26833f0ca40788d0d0f923e342bb8f991146224c361804b1342067c37442f99f1a15dc7cc89451176394c4c086c313421ba4686819f9eb218546a984ec827704ec17c8a228277022c31d819f07322c647c6857700ee09cc584813b01ae03643e2413b87322c241398b1902760e643e2413b8aee3a5c011811502fa11a409d83e516fa306437786cb0e690be631d85771f320ca407882f91e822ccc2458d0d1982028c3ae8d290215067e45d895d1eea035c0cf864b913a0aa461b419f80ee273449b8f43183505e652c8bfa822313142d989a509bd022e078808b127a245c3ff8879120a05e408888ed033e22dc1a280c9019a215c3c389590f922a8c44c8ab512dd0446045890502f2029443c8111116e0324066885712b22e3c290853f12de0e4c140cd8b12cd05e643c87ff122e24f4078817911da1b3c0cf88b70502374437686eb1ef60f7c2be85810cd225bc1668bfb0a82252a140c0f1127a1ffc3678dd10dda160466f419f9f4a3e2a0bcc8790ffe245c49e8111116e0d146c4896f0d8637445e688570db22fec2388f7d11320e3c19141118ffe245c49e8fa51e6d03a66c68f508117022c43680e9014a05e44558111170905e605280c9019a212c662890282231fac47d88ff065203c445581111206032c0bc4111901e248a074c08b121a21b447d88ff022201dc194819f11c215dc07489031cca238436788fb11fe22ac325890f15421ba44d08c9316c214d4292894281d315dc36780f1196203645bd80d70cd2331c08b80e902fa148c3ac419f811604440cf8d891c2e3c0a0cfc08b1312022c486886d00ee044445585770502240c3f588fb11fe0ca4078819e8503036406b8b5082873c4c4bb408b8116050c0658f7e8287050c63b81430116131408880770502281c19183a91e7e2f0a140cc271ec5050e0458281019a032c33281431101199604582810196247c045828101963e8c140808b019a032c26289cf10a62112140c08b00ee0a0433245fd883617f422146659e6a31f2140c1110116199414088830fae21bc439865c85030a041918e17071e3e342bb8f99102e06544ef89cd11450a06140891f9f1a15dc7cc89cf102f2184428865c85033e342bb8f9905022304458865c850315dc7cc8f8d02621314078828101ae2e9a332c077011619945648fa28ccb04446c480770116131431d85771f32330468686651162211479a8195172627f2332c9cf0aee3e647c680f11eb23dac27683971612035c48f83388117022c6e1457587523cfa045c66501160ca407885751742367c06485771e5d1996045866512c215dc40b8a07140a217a40bc577110222fc77c898310bd1996088808b0cca21dc40b88b51f2a3e2240bc8770bba273c40b88548ccb19945038f050b8e3cec2bb8b331e623d02552c3930641022e088808b154a31d2640cc4d11d531d67238f26954b0ca40788575154a2e8649c87fb122a19744b14aa59b3e15dc70b8f2e8aeb15d45b189608aeb171c4e78575154a21da2bac04b0aea220a577c6cf15dd022e6e189cf0daa022c43b885505f225c60ff876e811701dc08889711022217c1cc8b190aee2e8408c81171dce022c037497192e221041cc8b190aee3d0406c842701ae21c408c8ee702892d4608c811701162a12088c111152d192e4708b61111a32c436787eb11f60ca407885771926242c3258b411eba212a5a0c56518e92626723890e833f067c0bcc17910951ff61c08b5109bd05e66c68f51183215dc34e86cb0d9a05e42768b830a6e1ff20cfc3990aca32ca088c1111b85050e42f8a5b0286368c4c54143917e029463888a104ca0e5c59083850792050c6c5897682231c8c088819f12c22d044c44c7d92662fc44bb4b4187322d02629c9cf1089044608883451ec604446298c779e523c9a629c111033e01dc613c64917cf2bdc7bf4111868a29dc0888a4e8cbb1b0c2bb8bfb0a6a14946e886e91a1a19a450d819d0cb9253604185988223067c2ee8111014a205c6608d0d139e0c4c18b884d0fa6214417f830103de09846948b9a90a7177440b80a5062e07ac4e7885510b2210c32885af072e214c371481781e204c406589150ede0aa440b88968223067c078894d02212e9e7ac84ec929b035c7c685771f3213c4276848b0d3a13042618b7b0cd23d647a8819508d22e0a40bc2c303d62774125831705fe0c0400d8e008223177403b8937102e04444e7884d10a225344304ae397ca2b5e1f0819510c1044640b8f6b072e2c242e380771f1a15dc7cc891f022126964298854923f15dc2e383c91f3a306459e8d450dde051436586cd1f1e05f408a4817833e247c140c1310b8e01dc19480f1134a205c5718aa5072a0a0461e8f24954b)) (q (ReplayFast.packedGroup 6 0x2346b2890700ee022c0468e11069a3594051896685b7359445c40a381160d3404680771aca028c5078a9b1f6109563a68aa9186d028e045834d011a01dc6b280a315bd083e21686c0814702340458077014600fc022820f008a0d346b28d42841f01dc045834d011a375c10780eb00de34d46e1420f869a29fc1078a85022d083e7168c36814701dc045834d011a028c507860915ee1c92051c07701160d340468a7300ee022c046834d1bae028c0758d6504aa01bc0d8811d05b630dc4ae822916e2012c10783d500d625f216dc34d1c5a08a4107823684ab34d47b3420f8c120952051c34d150102360468bfd011a25b445b82db12de2414045834d047601dc0518959041e215c21c8045085e181221cc9690ffe245c49e84391255083e5fd852112d20d3406584dd0812083c495841b12cd083e2ed84271d961a1a051c6c312d224146e888010ffe24f4045834d00ee083c05184b91255028e2c0832901e2176c2138687182200ac051843b0eba0f84040810a85b7023445b82db10ae25a44b689050ffe245c49e808b069a08ec03b865d12b210bc21c892b008a181630289668873363419485db084e1aec3bc857d0d0e00ac21c843b08ce005c2e585cf0cd235fa343c4270d0e035c27786a1062634241f04687969a046a32ec0bf06260c5c34f86a11ba2134400b84811ea90b6e03b8af7011602344b4880105b612e6374896685b701dc045808d120a25b445b8959041e160425d8131065203c449585db084e13bc06b84b9005610ec1f080a301021b7416d44b990020d3408c811b014a1e1c0d881a513a62a2403783c711d9083e1a686bb166624ac06b8045023202943c389d3097223b2046c08d0cba3094487820f1b46212a107c9090d861fb4045834d0aee083c35d80eb11fa1e4c649890a8cbb210c046865d0aee2b8a32ec08d011601dc32e8f2301960d3408b8ef3150919762bb86871f1a3e6442980d71ee613c4245865c90a70d3453f8f150edd02360468c25011624242bb86bb11fa1fb43748906841f15dc35d820f11f9210e2bb808b069a08bc7af408d811602341a68e188f2701143c9460588361814224425585be095240bc0230231203e4b98605158630da3c9c60b05be2a72046c08b069a375c04687930dd2273c42c47939a8a273c7cd408d81160d346eb8077011a011437489771172250440189191dc623bc69a8399163201bc77281b10196046c6ed895a8dd30d3402286051586002a046c08d12e624b42bb86bb884e1a5220fc2050bfe2db420f82dc811b022c3938dc3073202322dfcf4f11750a06140889c811b17fc1a68d351bae2c6403782df1815022e04685bf01160d4403b86c10e4a17ec4b345bf811a2414780808a85f3153c2b081dc811b022c03b82f91896023439285fb0c760d4470b8f6689cf033450184de811b022c17c808d1b85125642a8f9b1e810236046839303b6312217cc08b06a20be424a84e7141e31bc39244e785f21254487804b12051256045807706a20be42f8835100ee1c2c36089131a350be6045835100ee0be450784950e4a17ec2df88831b462fec27388408d6b032c0bc45bf9ece16fc31dc9791b4621622dfc3511bae032c4bc87c917f6226c2908674892b0be42df849501160d447438a0e892b022c17c870b0b7e0d4424a8a0e8b7f022c1a882f900ee16fc6a8870b12ea01dc0458af706a2354450785f50aee24b435a88588b7f1c2c1a88a0f0b7e18ec45d4649872e221a2dfcdc306a2283c2df86010e1619244ba82cf13fa2162324cdd701960e6458c8ee51c120f1c03745bf8e160d44507860f1b8616fc32446b5894606542cc46498c9224c44278665859e27f2324cf35033f067c42d45bf8732159435d85bf0dc5148e69d872485f301dc04583510d82022c17c87250bf63c3c4ad42f9811601dc17c8c3f06a21c2c3608495958238ba17cc07701160be41a88e1885f30d4436085d30e160be4403891b128a25f4167849485f30d4438586c11b86148c31d870b05f215dc50282570c022162291c3510e161b04291863b917a31b46fb452386a21c2c3608523014a31c475982810c02226a291c3511bae0e6458c8e09078e01bc3858eb31dca1f24140c8911bda227a09dc3990501022e09d808b17fd04ee09d808b178d04ee09d808b180504ee09d808b157904ee09d808b0a4603240668f6110b639444ae45238276148c35a89cf0cca1924065863a8d6b273c23480cb10c22fec7d38ae288d3273c7b784690d6a22d2234c6e90ff6245449c89630ede26845fd82a919823434238852508d11ba6052804b12aa3c52343ce5312b9148e291813b014a03c47b189d30dd2239c3f388e301963e9417a45238276022c29180cb18a6032c3c985771f323e3440781950d0e3e92407c0cb168d1e4e403891b128a22ec7d2885a8a4704ec04585230f261f1645a82f985f221523c9c7930b5a3c223c9c88512b9148e291893f0a460e6405284bb099e14846c58ebc8a4730dc1548f92846b16d42d88972828b362c45c413b827615dc0a28be51105051609d857700ee05145648841032a3b320a2c13b178615dc4378873011621f403b88771e0e3d04599839901ae2c6411a879310e210a40a28795022a05f429147938aee15d42908d8b10f515d625d879313c504ee09d87c518ea0d1450385750645) (q (ReplayFast.packedGroup 6 0x22c423840d0756022c0648e26881b022c43488cd11921f8c4538ee30f9208c646188c4821b022c118810d09fa13ec426891711a621e4482885712da24ac4a18793081a15f424e896f0d8626843758bfb07be11c430a82cf0e6912764828917127a1ffc7d288b70f9222644b483a91db5103646985e71286245c49e89990dda2cac37780e70d961b341968913054a22144a58031081a1272426c10d09f608c4045884d11fe23ec3f588c710da212c47e85771bc6266460c8b2b0dde1814073832d054a14dc692484d8116043427d8231098a273c426484f8aee2df46ce869d0d961b3479e84eb1f1e1bba426c847146a21043e98851109a213c2bb8c63042e15a46a28c1916561bbc36586cd13120cb2086c231021a241442b892512b23c044f3896e924b04344c14793859a06441f2410d846204343c9886c901f0d746c447938116240c42581838a66231c47d88ff0aee12ec4f185971656133c00a81930306244a302c6ed1bbe2cac37785951b2e1b2c366832d09361e4a086c2311f4608c4045810d139e1414423884f18c62d0a283c1891a2904361188f710462141c42f8605032a0f9416188a117c204344ec46939792082472b45078462022c07885770a0e10c44d28915127221540ca8b7d1b3a1b2c36686928f8b007400f832a8c0b022c0788507086226943e244b98c0a2222118c08b01e204c4118893d0ffe234c43c8905097225bc5f287c90b0222647a388ed0ce6337a25cc231120a21e404588d30972203c49f823d116d08c625c84fb011608c4463886d11fa318c5e34231897213f40458231124a09c644088830aee09c2492c4fd09f604c44928a59145a24cc6318c02945b15dc79e89431f3215a47238c191a8a2cac37789510d961b34516832c94b3313446283911c3e27aa492c4fd098a24942bb823d117e09c44604a2d842e262610c8885033a3e3a492c0f10fc6232445388dd0aee3d645fd853509da34347ad42318972032c27e84c501161594407893f124a2f0c1cc8231034a049c0ab493f87562e5a492c4b909fa15944928399075a3c6c7b149259b161f24790889a883b1074271480f8aca032c27d84fd021e0d9c1d586e302ba362c2428de88973203c4828879097224fc49288b6927f04c4064893f0645249607889050ffe24f40988f8b0f923d2a407c80f0a0a262461f8e47124a220a4c4c80f0972022c5168989101e022c25c8a2d118e1de457388aa945b14145168a5914e629fe723896294e73c447238c6316752966516850515ce29641cc8dc294b329644578c630f4d296652c892d18c629c675e897294b316b452c8c59125d29663e4857718c622743858a3b12fa14846cb4a2d91a2197428288cb0e1623646f68c3a94073a7c432480f8116203c283887708621d7447848539906362a407c853120612e450180c90262203c19148538972280c06488530f92225c1d38bb9063d214e0648b05145a29641d383e110a6163c7b24a5981920c7c51687c9148b210c44d4a2d809629145164a038116280c4638779115528160ce8884929f253c7904a039406281475e4a238b0a1d540614a058b5a280e04580f10a0e10c44d3c9a50cda25724d2c66d11e11a6e34d8d8a8973022c25c89a506ba22dc469887918b22ffa4d2c4b91307022c469887912da250c5ff495582563e024a6c0811339250e10e85dd1bbe31ac678493f8f921e8225cc6bf09711de662c8bc689730434098808b06ce1de4481880f097124de03f894c901f33d46e24779901e1de443d492387563bfa3bcc5ad0ef1247e0ae86e3090a014a489c32d065e03945fb490d92b632041c8832704021dba478cf3d1e82306424584290d961b3467787950a5e19c2461c7731111203e3bc8c010ef2171c04583670b5a203c1d583a71a523d9466083e107be34342c782cf110b367459586ef0d9633942478b24901f0434407485397ca25e2407c327101e210e0fe875a901f16d41054779811615dc28384310ef225fc403891b128a21f4484895d11ae367467782170d3e1b2c366852f0dde0cb43c9c21909911de62bb808b0ef2231c6ef886c8ef3022c3bc875d8aee21a443b875d11011de604580f10cd91d766ce869f065a3d042e486ee8cdb15dc7cc8c191a8a2cac34e8b5f09da19b446846e9840230da343c8d10cbb012c46e460587522e2a25cc9070957318419341a984021d4a051c013039e1d42046ccc10351022e5e2807780ee022c1a6808d0872028c4d18d651c223ec46254439869a0b7e25c843881470b7c61282df120a022c48480a3008a3cd447e42df811a022c1a680770956008c25c8b4505bd12e602280cd064a081c51042df811612ac04684b912ce011401f8023069a0b7c6e18a5b045238fa16fc57705be257435d892885bf0d3416f8c37045238fc47842df8aee0d3435d874d05be29fc06b8fac8973008c4e544ab811a022c1a6807708723d840514439819a04641928025134d10b6538834d0955028e051807701160d346eb842f0dd210b44b3834d101e15dc6648974885b1ba43058a7085bf0324502884e84ab071c08d40a381160d34051896912b224ac2138c1101ae3eba051c07701160d346eb808d014608dc2d8825481470d3405182df153d0bce103875a85bf0d3416f82f301d62a146c840a38bfe25cc2ff8f3512590236045834d00ee) (ReplayFast.packedGroup 6 0xb6c3858c4d1d6e024a0ffc5051c6e07fc16dc2db07560e4c79542db908a095e1cc8f6283ff313406e839911d616b424a40ef90a604340778c8f15d22de2077c9cf0e92043442981ff01de0d9416d40ef821a214c1b2870b1ac61d2404980ef1b85024e217836510b61e2412b80d7008a18345da811b0896024c23983be81df043442983650e16358c217874901161714022860d176a112c23980ef077d1716442842b0b8922161b28d650daa3b8444241ff8a0a07fc3858def0b7d07fe6e18e370a0a17140ff870b04ae216c2d68ade8b8b1714475c5771ad63d0437782110cb617246a089728b8b1c2c2d685771ad63d0437785c9121107fe28286d5110a07fc3ad86030ca208142e2488591361c2c2d6828090a7214c481810d129e1d24429890312c215dc49c89150ff61b5404588b50f12128477180e7033a065447588551ad6351437785c9054a22144c88971112d214e08688f110a628e44558a5d0726244a429c8f110a6364c425839912273134470485391e2364c4258853120d23c63a488f101160434489893387563dfa489c3591de2244c299835914ea24cc3b2491399fa213a478c749011623c445f88ad109f15dc4278d2c91e31d2408688f10aee244c6b58f410dde17244bf85ef12ed15ee2bd8f1691e31d240458d6b1e7a213e49187c50aee128447885691e821bbc0ce8427054a213c4424983833a0f94041859a929f253c1d58955939e21524a7c35914ea1dba4a5c6d503fe2942478c57711e23d043778b2b0b920cb2499c35915cd24961ac8a2a9247123c24686ee922715dc2f38d6b1e821bbc2e4897e921326444be490587322552436c3651ac903be0d880ee8e93022c3a447c7914e0d6455545f586b20e4c6df444f9a1a0f7c1f082bb059216245cd844f0a5e163c69286ec889f2ea406082d9022312040f48310821b044448288790116234c08685f50f8e21b445b835d089e148c4b4444f86ba3de426388ed071e113c190486d920a21e411e88d28f8f04444b385f5022221e404588d3021a36e43e388b706ba35440e589688f8f21e44698c590add1e6644c8ab90f0d17d60888982830717d451041798836241a088ca97022205e47238882822305e40888183021a1f1c3cc808b10da273c42280cd06ba148c484885b098e0372484cf6d06451e66086811102f21f1c045818312121f2448980dd0f323d8c1ae8de08f33131c44387991139244e10b875c921b0874485c2f701b92426453835d0c0e17046a1486d91ba368c42347c782f2022c25c87239aae0f7a0b9c37f02e60e122f8ce0d0c7e226a25cce4711b912862bb8d9d0d3e1a7436586cd065a15a427586ef0b320a942e483b994d2125c26487c709421d3a0bcc183021a2f9a088c723030604340888af71f4504460c1810d02f2044445f83b912ed0f5e03183d68773033475484de8223022c0c18179021a0ee44a189cf15ee211442d80cd02210ee657b88a7108e23540668195139a12e20bcc08b030604341dc85f110d2220c0bc884d814a26ea2f8c23d0be11de606582f48be323746d186b5108d0ee60c1810d15ee3e8c0458183021a2bdc11e87e3119223347d2884683070ee42f8890b03060434045877911560d7463786c08be3203c0c186d507721fb4086884d11560d746d784ab11c22b542f88908909b022c1dc877990da1de446343b9877221dc77f85771099230e6908d250dd521361dc884d1579213e37786ed0cce333c692484d8772060c3858cc910fd17ee0578bd88773273c1dc44ab8726287a0b9c17302590ee60c1810d09560ee4426823d108a203c1ae885d0d8217ec42c484d909e21141ae870b10ba072c426484f98b22d0a426c85b1aa221621dcc5770771203e33d8724877312ac1dc823d030604346ef8be5118226043ccc35d0a450ee62bb83b88d37227c343c2a914bd0ee61dc87d501b90ee6255818307721a1c385869b11791d7644387358552294234dccc90f4d1a1e064880e87730ee434886868bcf1dfc7a08c510ddd0ee62f387c907711a46154875a8d0f1f2444d45e7855216b462c8c368957060c04588d1108e022c32e84ab114e233446487e3131a1f2446144ab81920d74582421781920d746e34183842e21b425589030116060a255c21710da241c42589031b8a022c4638779115603241d584aa8aeb0a7414f846999960cb2206c6510ea609c60fe8ace842f273c17a840d011611a410b8877110215dc3ae82711246367443e88f10d3e10c42ba86ef065a10ac290865b04221b8c2e886910e4d085e206808b01e2179c53f821716c5179e23480c9121a11a420685e712ee0eac34d45e7811603c410bc5770f8a3cf46ef8b2b065a0864377848f0dda1b3436589a5042e179c2ba466d85920f92302ccff1b3911a6206808b08d221cc43787d710ee220443385770eba23c46ce86cb0d9a1dfc2ba86ef054a14bc62084c90a0e34ca234c40d011603c42348961175e3bd4025898b129e25fc63189a688d310340458367021a03c4336860518ea11a42bb80d91c0a213a336c7c51e7a24e445a85770ad2351460c866d042e1dfc37786cb0d9a2622302c40d01161a1c30288b90f8a3cf462c877f043225042bb8569042e28144274687811603c421889a48c0b3cf478c823d115e15dc3cc86048bcf14bc264449d8b5e21d2206c08b0d0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c3ff8917127a191436a808f01ea234c16684d1032e061432e80ef0dd61bb433782a50cd60cb4350817081df1a7c34e844f065a336407786ee8cbb02e405580f3065e0cac34f83050dd60a943db44d191a61ffc48b893d0daa0f9415d82c90cba02943c380ff01f2073406f856d0cde00446ce869d09a119766db8326859b0dac5df832081eb03d4121c3431b9903d64b687ff122e24f436a887905860f940cb818504860b3407a866f089e37445ff42cd90f225b41258c0512cd090e37686ef0d3a1b2c366824301ea01c60388bb08487090c12582a50bc61774592408f91d6125403187ff0c8a1b5444c808f11a6197447686cf061612b417b86eb0dda0a94569836b04060b340cb80f30cdd0b363ff8327014a03fc59a866e811f23ac32288990cba23b447c887910ae125403186d5059a0f940be808f00a90b3636786ed113223e443c87ff0daa0b3415e8799014a3344337491391121dce3b988469213280c420490386860c8a47cc343155523ae4e8849488cb180c32884648c9f28ec45c4645803a29da2bdc3ab14ea0dd2272cb0f0649125603184e510721c2c03184e5107200744108833092a193c3e5857b0a42191441a464f80c620cc41087cb0c9d191632286e28f970eac302464f903a20845878476892b193c0318833003a20843e5857b0a4212522bdc983082320d405284cf0d3a1bb426a857b0f9e20a441685ad106e2a546e8840b19c610442cd8cbf032a07341ba881a8c9f018c00e882100c620d4031864f0f970ea43e54885875623ac44248f19046072c2da88368f63072c41b44e5803a1394031883310421ec44d9881d11d6394440d48eb8756323c1ba48ab9046072c53247b180c61ec441a488586b60c8a3e1c34706451ec600e84e500c620843d88d1310391ec600e806310421b5411d864f07560e4c0e286e104d5193e19382010eed139633d872688ef0c9c410401d803a2a5a22bc64f0dc50076031801d09c9105e6c087c2827707ac31b401d882e007423b813b110a115c4b746479b02114a22bc6c312d61ffc49e80bb0c8e21e45aa89bb03c6234c3d8889905ce115c4b483e107be065c0c28dd10f091ec63ff8917127a214c57585290a7636045c146478f62200405d8c7111320ad45aa89bb01ba078c46989670c8e0bb23d8c9e710ad0bb622e82ed0f61221620b89d10277018c09d883288a72fbc189852908a511de4078417882e256403184768ff712f425f8122882f105c00e87fb1b71214e3988e2516a91fee031841710661d4625c8119056a23b208cc13113220462147c64304d20a3a3a4c60d1ce519767a388568bcf154c711441793a2105a22bc5f7045e115a20bc5e700c6105c1d683971036197441244178bce018c20b88250cba2bf440d465d942a274a20bc0630c0a018c20b85e780c6179c00e4605939e206a2f3c81f0e16264441c45c58e1620e200ec063003a13960d18830803b007403184e1106624f448b87ff12de02ec18986c315d61a84294853b062e2dd44d0801709020bac5c144e193a204ee025883c803b018c00e883312b202ec15a88ed175204ec25ccbbd07c104ee290813a889f1a743658170803b018c00e82df089e11dc0318d9313a2206c2908063105a3b8c41284a1873212566c58834889f018c22784771b26310c5d4444f80c6113c23bc9d11061113e0318ba90176007416f8d031dc620942278473903e105e36a8ed485bf101c201891516ea20a200ec01d0ff62dfc3e742399a1a08e216dcdfd0641095e0648da4847311dc1ef42179a1a36043e183de83ff004c3c4809903fd083e04f86a280c7018c5e24037806e2fda0ffc3df07c21dfc03f829d138905e61f380e911f1052636181490f1213945f2414985f61a8a031c063030d04667a48856812b323c3c3408f8aa6159c23185af12cd022e05f899c80c70434047806301160d64583408b80c622ac031808f0116046404a88fd02f21382045c08b109a231a08cc08f09f6018c04a88fc81df0a94692409580c6022c46382fb0fd623ec47f808f098a03c41898311002615dc3bf87890dde073c07280e7054a1d441308de31735018e047810d0116018c08c80950472284204ac4b91c8e0d64490881312a2262c2bb84a1032a218470b860480c7023c086808b012a03bc27e83651cea1c2c107806305be16fa0a2c35905bd046604a8a7681df273c17a810d011e03bc0658b0281df023c04a82570aca0512051c8d711b237b4465406386ca13f4022860d176a112c20b8062812b1d2404784c501e20bec5ac83131e7a35ac6a489cf137a0264051408f812a023c53f4095811e37140868095011e03bc08c804b0a0a268c46041198096023c0ff809501de0434022850506ca022c46e87891e1a035c08c8149023503be04a808f01de012c4608dc30aee085c7d040ef811e025416d810d085603ba16dc08b0cb908e6304872483ff012c0478095011604340ff83651aca25e20ffc65d009638dc28280ef1182323c3bd40ef8aee23ac57986030bce394a04ac08f0116371432e8b631e7a213a049cda9063d023e04788530126023c086885306ca35944ad40938a0a24a46da8ded1865023e077809280c70efc03180950472023a049c093021a214c1b28d65120d03be04988530a0a1c2c6128d1a8127273c0778749021a214c1b281ff1ac6) (ReplayFast.packedGroup 6 0x80444442b18dca01ac1ed872084031dcc46240d58cba23ba035c0550e2e0154386806b14562fb406a82b1017601ac5158201137630e2100c2b101aa03c4035820100aa28b451a892f128a201c48d8a0512f90ac6035820114560ac41ad8a6085630f6c2d6898112fa22ec4f382b11b660f7a2d4c0f1069e28d46f940d580aa0804515806b0b5a20dc281886c80d7015438b80550e1a01ac2eb8a590402015406a893109fe1d2473388d881ab035427f87490eda29ca06ac84f126901ae1008a690bae0804515805514da01541008a2b14b20c342e38603085e1314427883d126a2b54281804501ba112c2d4811d0ef601ac06a45d7950229642eb880b129224744c386c315d614ec2948a3905d52a061008a8114d30d945344a81840228ac02a85d714db260c41c4a5980aa1c5c02a870d14b2171c5368201145601541ad8a810d8224c2540c20114560d6c02a884f0d8224d2536c8c10d8638e252cca5901e210c4515820114da2a04024821114fe35d446c4a819aea229a024c60306b6081c0244a7f9af629ce60386c311b929b652c80f104020d3c5d28a5f0baf109c2eb810294b3080452c8a2b00aa260c534c83d109e20e2515c0550e1a28aa52ec18d016a03e252cc36506b6208251ccd8110a62e0a515c0550e2e25d4515820112f222e451c80f10176213c4b98a35149b26ec46a4a398d86080402a88350a060d946b18a37980e25ca51ac34f1d3128b627f8748811f06140474a2b92ea080451580dd15aa29c2515c3db1a0236c41ef420180aa1c341004a1f8a96118a3d8c8390f62208a50ac35d10690806100871700a928360b1899c9217061460e42018402242c6164a0786e2075411249d98f8a1f8a485cd690401113e2278886840308044d388828403080443f884f10f9216e00b8480840308044d9880b129224744be885b117a35b446c835110721cc45aa82ff03de0f846608cd51da1216e4be835d068e20e446c80e319e10806100885b1106261c4c081cb11b9216e361885b10fe301c43e487182c207fa42dc20110b626cc724485b936625f446c821d13ce21744ba89d91215183e66083e102c6337a158c85b074e346461b420180aa080415887d710de21cc441887f0c1e219c43d86c110e22816575853b01762cc420784539a8e114a158c20100aa26cc4c38a05117a25d436089311d1a00e44a4880b123a3e9442e80bb18e2227c15482b085d726841758636940b279c42e8a6d13b71f2444f49d98722346452f42b1988e0ac2360c4ff1499080610086c110ce220c43f887d1ba6219456a80dd13b63a7c42049c59d2e2182360c6c112db26cc4be46c1922a080402a89b31072202c4a4891d117a140c7d286c110ba18040da893112da045c06b8d7292db202c48e89491f4a21740528a5f18e2227c1548e8e84030804441860f92da2682100c60f1506245410089b314bd183e02a860f122a2c3449889b310e12456326887a8c1f271435c89c30192183c2ef89d9122a261a4ecc9d913ce21724ecc6b9109e183a4e2c81d110603244f38840934f26cc4c349a5936621724c6cc311de125b643f86c310f618c44328b6b12d91b9e01f811c8d2b1b9c34a49898a0635424b6c9ef1081183e02a860f12da2fa44c1c5031ac925b660185031c2225ca307c0550c1e25b45f485030e1a35444c0496d8c1e01544bb870d1c362602307c60f17d201542818d510d8625b43748a8292db03244f7885a8c1f25dc02a84310a06312c38b8e1b0c1d1aee2e38055085e25e45038aab125a1404022894f09763cec49186eb1ba21bb460386690afa160448e8dbb113e0c940528cd910ba286c0c8866c82e3176c35d842702e21b9e37385ca82e316042be80550b1a1bac6e88669097625c419280a512da05c24b8c1f90eb525b625d80a519b21d6c4bc8add156a0644336889a929f182c51b4939908203240d4832484af216444d820304ad24562138102910b10142e5484f8d86301a302c6c30db614fc40d8b0f0c0a0c923e5c5f71c22381c2c147998a521b6a0ecc75303b20dfa0d4c2070351145e28b84bf02491e4e412838f103d15ee2bd8645840637222bdc79910c911de15d841688230a7c3c24095812a21e2047c197173501560c380550dca0f6c262864480ab2744025808f03c61b941ed84c5003a018c41e87cb08ee0f6c372806300aa20ec025883d082220744e7881b105215ec1a1884f104510461ed86e500c6023c0f1804b107a1f2c1938411103618161ba85b1106910462998793082101564e8805489ab005c26a405587b61b94031805506b6012c41e870b10720f6c37280631366207202ac04b00aa0f6c372806313a220f440e81c5910a181202ac9d1122a012c04781e307b61b9403184c5107a0c841d581c50dc2015248ac04b011e078c552832107222b5a475c8dd0686220a421cdd714011ede1c78a0c8ec71f5c3dd83090ec51e660fe87528d370c84348c2091085023e37283db098a023a335ccfb1b95197642c84e18d22226a268c69b10b9125606e82a90eed113e39a8844811f018c04784e081eb3a4c430408f892a2e0404788eb0c8a215c1d5809511d61914047844f10f2234c07a8db888af159c22b444f90ae0eac62481db0f0d0b3610c8d7881eb072c5ff408f91d6191424a808f07562e0442b408f892a2e04475896d092a)) (q (ReplayFast.packedGroup 6 0x1634045801f00b21f8c46681031189080e02a858d003e26cc02c886b0d9e1f5c43988c283f701644128ad5156107661d683df058218f2081c6cf11850166239805500d619ec158801f136611a426981b50abe0e6402c85d30baa17844c88a0308ba0e6444e889b112217c422b80450bce29240fd822b00a6022412840598cf60ac4269839900aa157c23981b5055a1b94045801f136616341ed820300b20b4c16081d91ad611743c4810302d21bbc331854a8207248c3e2839900ba1df42f88103120a089405281cf152507661cc840d15d2076202cc67b056201542c6801f055a134c49186d507ca0f5c24480590cce068437586890d161da439d86cb0d9a11ac2ce8bcb0a8a33f2244c67b00aa163400f82b1055a1f141cc855f162e1222101c7c505960f9458b848e83b30e642af81b510ce032410181d9064d134e00f82f488e719ec158801f103611cc33d82b1003e206c1cc80550abe1f3c156806b08d2163416583e50dc6189c559848f8d12199c244c3d709121a32234c85f1d02281222ec2a912891036422894b110d0f5e0b08cbb0d3e0cba156c67b0562007c0458055108e157c1cc89911d75080e1cc80c90dc6057419381570516049c1eb891e803f080c1f08e9501ba26cc00f87c512463d4c3998ad506061b3c50382f6803f080c045867b0562208c46286cf0dd60f7c16782cb0d0221a4444801f0f8d0a3e333821908d105960b3816516560cba134c52b0a7a123a101c20307be02fc00f86810dd61a7c189401f817e022c00f89bb1875080e045867b056201ac1ef82b7059e0b2c3248269040619ec15882cb0c920a3c156840d09a6040c3d3440d86b219aa156c5f5114d0a3e33d82b105960b3c15b886710ca103443d41038cc6040c60342038cf60ac432480551042207440f8203051e1fa45574269910220ec4e488be811719ec02a858d04d2022c22e83df05a60b041f0817d13220ac431e864f0abe0eb434186cf05fa0ab2341c92300aa16341f087e70bf226740b08b328c9f248c3e98683109118f6491888b0fb61a0a22ec08b0c7a09a402a858d0cf60ac41ef82cb0582248c3a488f911521f7c3414223814a2412045c67b056209a422e899100aa01ac111863d0faa0d342c683db07be193c491801f16863acc1ef82c105a60f843ed85f9133a058406c401f9246198c603808b0dde007c34b445d80aa19ec158822304d218f411d8991143e221c32488450fc20aa422e855f0eea2f8a3eac6d510be3b3c502463d8c7a09a402a858d07be26cc16088730fae21ac341c5f90fa918f633d868284d318f433d826907be253405f831313a61a7c6038c56929b0b2c33d82b10e9223e445486cf1bde38e23a4c88b15aa2bfa31ec67b044609a41ef867b056219ec16782cb10d621943a48c7b0c791d261a2857b1479088e02a858d0e92088c41286cf105a1f3c461ccaf0dda17e61f083df00fe2832111c5f90cf6088c15847498cf60ac413487488ec721cc3b1420984122882216c04508590b6606082d884f71b2413d476390de1d8a247c923118501c636180708773123c1dc442d887210b2206c397081908f621b823c891312244a641498d5e0522000c23b0001095e1ac825693930d6477847cb8e2e1f2a34bc697139128ae0048f0a935b0d444c14901875a3b4a2f3c3990bcd0a3e1cb828e91cb1acc472402180422cfa349c38f0d2509c61c782708f47154c6394789886e1e223bfc4370efd1dd60648a5080db0e7c03647738736240223fc47f08411d2640d899108e51a0e13482b100aa0f7c16782cb108221942af8399147621ea269c5d50f4d09a6134806b07b6134c2fc874913220f7c327c5e10baa0d342e982b71b56193c3d1800a8c9f0adc1a68db317ba22422fcc06b156620ea269c06b09a617662f18abe89a7176444042698562088c4d6805507b6248c1ef82cb04d202fc189869f180e1bac341854b072e3cec269455b807e0932269c0bf06260bfc350831707c206041ef82c105a60b2c11d805d1ea61dd40f9800f0ab6005c269455b923225cc3b985f9087a24b22a5cad91b6509a611d8649143e221c098864f0ab6152c1348c668c930e4c324474993221d22502c991114126b615889ad00d62644502892307be0f8400d82cf058221bc4328f53143e18f405f8773062621ec35084d3947614842694a1f868a15ec5524a05936622024d6c393072e264443288871126223c3ed8fa4844726cc40e882d0f9e0ca41ef83e105960b4c1608181103e162411188f9104109a61348172925f24bc45c494594761d6a2f8c5f108ae226a497cc690dc522ee057887186020c4a00dc01b003e1f5c16785e30491088e39980bf06260bfc1118c5b1561201e53a875a8fd3156c50f47739b1e216c18945d98bb2300a390c69d0ee5173603886ed19a21c820e9c0bb03a60c4a2b6cc8d065d07960718a5c81df39c402a858d01de06140f240ef81de1c8210fc6630baa301c2e6869f0d3a088410f832f0ada037c05c877399b23492274cd4907c226ec43889bc811701542c686630dd61bbc1ef83e10d3e058c16982c101160c4a081c6ef02061a7c274832e882f2fec294853b0d862f9437583df07c2160414f841713591d2645087a314b505461a687e902a101c636586cd00e11c8637586ed0cce19ba038c69d00e1175e30786ec8403) (ReplayFast.packedGroup 6 0x20ac4c985630aa207720e2c145106e20cc21886d5086e15dc57941458e2e270a0a1c9931055022e410843700d620c441a808b107a17142068a648117208421b806b106213d471e883280ef016403b808b10760d14512897712c2033446d87c9114216b45e4890d12fd043610e82f681170d74418835d011620f41ad881d068e1ddc47885c482072b1c371408b868e0d74411835b103a022c4198835020616b441b821d0f92207c5c582f70f25040e1ae80cf1b46206a045c34706ba0d6c40e8a1511561c5c41c4077820601640a1810300ee1b941ed81c5011604340a280630d622f5c73a8868828b13f4066870d11063594104410d89fa1b941ed86d5021a07ec031410d89fa1c5c086814510fd043627e810d1aca033469c84df18562192086c10d09fa0334104c4df1cd6169408e410d909e033427e847310f9022e08180770dca0f6c11d808b04122f5408642098e2e1c344d3408b8476040c0e284fd00ee1b941ed86d5011604340fdc52317ad022e08181c5019a1b5437283db0e2e07ec104808b0dd20c92104c71712ea033427e89731812264444d8209064907ee08181c50c9a213c3e48d39113d071602c810300ee1b941ed88d10d62018c0e288771306256a0e2c8d10dca0f6c35880631366060e38b895e820701dc02c88311076060c08184891039060e081881d09ea20cc0c181c51079060e27a88331b46206c06784e48207060c41b8edd020620f4385883909ea13e4419882b0aee34cc0ca893f1035060e081883d0b8e1c2c3d841038206391c419410389ea040c76e88368207171c38b87b080ef016437283db030607ec0818961110210e427b8e7d00ed040e02c81fb0306040c27e85c1087221ea081c6e507b621dc081895d0d5a018c4d6895a83f7060c0fd881c8913359441a41fb9a2e1dda0c1c0590912050c244823b00b21b941ed81830e1a043477784fd09cd060e02c81fb0912123c4b18981019a284427e85c10305123e37283db0d5a018c38689630b8225e2244c1fb107620f455885c51bae2b542558824881b13e46f6882a83f708ec02c83db081a07ec0a186e50e2e1abc086447398122882206c40d156110b62388616881b016437283db0d5a290c03181fb0e2e050e4b080cd02860c920fdca4300b2375c0fd8a0100b2290c0fd82ad1366261444f89ed15050ab66e9897483f703340ecc76f0b62256a0b8cb3b1562279c0b882f50192210a0b8c6a513ce1b0c0ec40e180b203840fd86a500aa0ac42068171055a24e4103832501922d22156c1fb0d4a0154158840d02e2171c43d842f055a10b2234c5db125910b635280550b1a32dc6e8892d1e7617e4472440d8b8e1a943618883085e0ab449a85db084e1a52156c5010c1610b20b8c17113ce32620b8c9e711061a940b886ba83f707ec20682ad0d4a330402a858d196e11a42eb864f1cc61f243ed44698f6e385c796440d83f6103436786c311ee1edc5a7440d83f627bc64c41fb81de07ec156c6cf0d862a2c43041fb81de1a940ecc0550b1a32dc40185d681df03bc361897881df27bc4bc40e180b220f407086051039038635286c313de20b43e780550b1a175a02cc6af00d6322a00fc0e100b23a3400f40e181c2016445486cf180e1e9a02cc0e100b2007c07781d90d4a01540fd80a5017621142af875d07320b2c1f2817d120a24ba0ecc2ad086e03840ec42ad81de01ac23440e18406016407080ef03f60ab41ef82cb0819117647186cf196910360528645064d0ab64c88ce081c303bc07082030d4a007c02a89b300b21b5407884c510820eac2af826b03f605f405283e5064e0b2c2bd40ef9702007a070c20300b20e4c07080ef03f602946c483270686081c48c89d901de016410180e103f6007c05c86a507c2029449180f304d20cbc646869f195a023a134cd8906860e4c6de832683f7007c63f8ca703f503be6b480ee843f06143e687ba83f7007c3528e71124601542c680590daa17320f2ce2b11a9038610186a5003e063405a8a5d1a56255c6538e71016a03841348b8e81df01641c982030d4a007c02a858d13661b540f289231ce20ab4206834303f61f1410f891b01de02946f28326843f1a943e289230cc6087c2ea888483f70e4c33d8913132a235c42382cb0cc607ea206c32314ea029461b849300e2301a156c3930cf61b9443e88410baa0ab2159c62503c216e2156c55f0dc6242431382cb17d5079600f81e5003e02d4653818d12ae34ac02c83db081a248c73883e5055a235c33182b2881b007c05a8ca7031a255c69589b310e621f43318e710567301c3778cd10e410ab61c988f906860c841038db084570eac3714203840608ac60082030456236c00f897f0cc609463588ccb174508ae4d98059003e01ac34c86b110d20d6c6e0870d18be234a101c01f040601644d98881068603c4262898d1651080e357806a83f7157c2c940598cf60ac421b805903b31ab43d3405980b219ec74482b080b319ec15886a50d5a300c33d86e507b626cc0ec8059187d07664d9867b05621ab400f85a910f9007e357801e82070acc708408b93121c9202cc7cb0e49007e33d82b100aa163400f805905ea26440ec81fb04062ba4045855f020628ec1158caf11dd08ae02a808b0b1a007c49187c507be0f8416983d71339040e49187c5111e13a4443408b80aa))) (q (q (ReplayFast.packedGroup 6 0xbf45d188d28287180c2d68e7313220a0423284d714760eb425c40a38e1612ac30181430b5a1db405141438856229c0a185be8957180c2d68e730e1612ac140899113e112ae23284d71e9908de0248223021a00dc273823688bf3d8c45b42378e1608dc347845f0956391222fc45f119512ae2da85550f0d117e3b688ae80930434111835b006e03c422f8049040e1c2c1088027154a037425585ad05ee028a22fc10d0e160434111870d09ea117c29580dc88bf117c52f44f5821a088c01b870d085613d434289d10bee050c46944f588561b9434285f70b05080e08684f5021a1c34111835b021a00dc07885a90a121c2c6b18059040637b44ae453d803e327a273c70d0219088e08680370b3a088c06e870b0e1a139c295cc4d12d5139e2d6853c8447088c38586e50b5a38ba111c52b09ce1c34111892b13361712111c70b0e1a088c4b589f3113e3d345c08e7684471c342b78b7d02fa066c5de85650732115c7a6863f1132118c1118c708a570e4c385870d0a961c2c078852b0b5a028c29e8df912f91676086859d006d1736372801d1169171638589308b770eac19345b99d4201ac4ac45a98dca3bb4035892880b30164035895e8b3b1c2c38689751d4e21ea2b7c8b70aab15dc72a454b9262266c495453d8dca26cc717452b868e31246eb8a1d01d9139e27384370d5a2982273c06b0dca0f6c27388b489eb1b941ed8489086e139e386801c891322d400f8a16887707a44d78148887326845fd84710a223b7a1a8c525029107ee238823e829318d43168bca821b04346438977021b04340a481fb12de18845f64149821a07ec0a480370b5a260449a8427028a258c27a86031ce623743728ead09a505260868883021a07ec49a8717130e2fb42f28dea828b007c0a4410d83f600dc0868145087203741a889d10c6510e61a889d111a61db445b820706b60c841c884b886a303c41a78dd7174a002a0a2c10d028a07ec01b8351091216b44e884e686a30d4443c843b1b46219c42080cf03522a0a1a8c5ad13a20d445c087c90871139e49588d31bf225a221dc4e710f10d464e884370a561b0c3ff891712d20f846e785551215067e1a8823f0c2a172a086c1fb0b5a07ec0a284f5033e180c739810d006e10ec3b684f50c0639cc38b88d8887700dc427876d11ad067e086814503f600dc0cf80dd0b5a13d438b853d10fe25f44988949123a202c7d289a50bbe109c01c843707c205f45f285711c96126421d453d95aa26cc43e419f83f604342d68717006e067c43f897d126200e42ef854b1d5e13420cfc991033e213c325419f909e067c43e410d828a07ec086853d14c2213c17c44d381c6134a29ec4f506b63592086c1fb0a7a03742b786c3021a1c5c43f8c07157504362d6871712da26cc08688d88adf1c5c2b781fb068e3aaa29ec1fb006e14f438b85ad0d861b945eb859d10fe20bc43e459d936624c44be8df911b114f60fd87170a7a15be43389b3117914f638b83470f6e14f44d989da8a7b21fc6e98864834710dc00e4145828a07ec01b81a300d61ab44e8856e828b07ec01b859d01e214f438b81450b4b007c03586ad185d167621b806b0e2e257c2c9c84f0f5115566a68e1501520ef22a5c18d177514f62a5871701e214f449488b512be012410885ad14fe25722a5c6c30dca1c5c51a8ea300d6257c603895c8a931c5c29e4545990a14f600f806b0d622362272c8b51dd201aa104c815170227120fdc97903f600dc104852310f61394273896689cb1b0c01b80f1146a1c5c272452b8d8632da291c76d11a9140e3b688d289cf10dc71e420983f610dc104849283f707ec4bc448f9b0630620fdc8b9091e07ea272ca3712e9134e6bb8ba28957345c005448f8d5e123c249ce3d12cd123e01b8b8110b213d450944898dca2f5471e887888e7274445b4439916e215c3d08347172d0d4628884c109d507ee03b81c59d1600da03bc71700ed050e071825118ca0caa045c2a91c1d01de0fd86ad185e007c4ad40598dca3bbc00f8ea4806f016401b8c8680b325dc01bc0770dca0f6c0458143006e21b401b80770116016455d83db038a10dc37280630e2e26cc5fc405980ee022c0e284370dca0f6c031870d00ee022c0e284370dca0f6c0318059110626cc0a4c717130d016603b808b00b200dc0e286e507b6050c21c8351029221a21a8c4370dca0f6c0318351141e16ec2a48555093910e603b808b00b200dc0e28439086e1b941ed806313661c5c32044398dca0f6c0a18351141e30f42dd440d83d609120e2c6e507b60714031886713660be638b88bc806f01dc04588b9086e1b941ed806305f21c344bc4031806200da17cc0770116016445c84370dca0f6c03182f91cea1c5c4b9884f12e90be603b808b117210dc37283db00c6087643d82098e2e19320e2c6e51dd101661ed86e500ee022c0a18059086e01ac0e288d1041210dc035872310da21da104c43703f701ac4ad41c5886e01ac37283db00c6256c4d68717028b321443b405980ee016445a41438a063ba4031408b80ee022c41e883514ca1c344198b3d0b89022e0458143103a208441a86031ce6052441141439042051441e843700d620c441a82f9106a1c2c41c870d1066299421b806b10620b3c3318d1f028505164108c29028a20cc6d1881b086e01ac4188835038a) (ReplayFast.packedGroup 6 0x2e04388891d1016252444f83df07c20aec03f8185011e064405280f31ae209a4182832e83231a94038866f0dd905c611d827311f21c4446c868702e221720a6c01d0d4a015400f84c5029a06420d0c299056a1c4447941918daa03c45c083e102fa09ac2af871110b9053600e86a500aa007c0708711113e1f2443f40e1803a1a9402a801f0e221a1c5c0885c808f007435286eb008e1bb2035c1f9064d011e6688410806f03bc00f82e1032201ac077803701c2254449088131106011c4608fa50299011e00e86a50b5a26044a1804711b9053607083b11146007c0778e79102a00dc441881312a2007435282b100d601242c68861029a183c2eb88dd16561b3c02388f711822d2c17640e193ce068407086c3003a1a945fd8cb7040903860d080e0840b14ec29486c3003a1a9400f80490b1a175c3f782ea806f007435282b100d6007c077804904760ec41eb89511026228c01b83df07c201fc10288f70d9e1bac65d8410840b08141d988c0840b17fc10282dd08122cbc05f821d10c100de1738045072600dc52588dd118208446b543d7876208ec070c0490b1a03821d9c3590f6d0386361801f13ce03821d8c1a1102a272c07741a18d8600743528cb700921634361801d0d4a279c5fd85290a760f7c1f08d8105920aec65d81a1133a1da43f7867087270d342ff8501008a253c5618744846f16dc231421d872a107a035c06b003e20e40c8c711009101ae41688290f9e01242c6883d032201aa104c111040703040f88316822304444e0419193ce20f2070c01d0d4a038201bc3590c1600da077c0ef12b505c600e89230f8a1a941ef83e1032206042ba8784829b1f1400e89230d4a33041f083d719bd03be00f804901de1c444ba40ef80921634077880312322504035897881c31bac1ef83e1053e01fc65d82d5029a068203bcefd10c101ae361801d0d4a007c2eb841680b314845fd89788093007435286e507b6018c02a8830808f00741a280e102e100de0228aac803b00dc00e8c86806f25dc00ec01d0b5a01da00ec047003a00dc024806b13a2140c45b40498092011c27c842f00b2183403b841b0886168c4c941c58552037203bc047006e00740358523117101ae02484f913460162023c037008e274410140478dca00745ea806b11a20164024803709fe1db44d18392803b0164347804900b20d3c54d80470dca3a8c035807704121c3400e8fab189101de3728ea300d6012402c834f153600dc0788ba5008e28b4101801d00ee1f0a02cc059187e01642d681c50e1625d401b899b00b208745fe4059843a01240e280590e1600dc078842f028a08dc43c887d167a21fa11bc96712ea266c01b414589f210aa02cc037038a051410e82030e16266c02c421d8e1a071610e83b1038a00dc0788049003a08dc4bc43b1806e03c402481c5043a00741d8823789f208da1d8c87b038a1b0c024821d003a13e445c8967100a18ec62680dd0db6148426f800b014a0aa4638889a846f180420d83b11941087611b85ad043908de11b804909fe00dc078842f0856087211bc6e5038a3ba41d941c580921b941ed81c509f2117c232847d0b5a08da23ec3db0dca01240e284f908be119401b80f1085e10ac11bc03705f21b9411b4465868e181a22fc45f0b5a3af422fc03701e2012438b81c509f210bc48a842b8c02106c65041c584121b0c0e2842b1832080a215c6e517aa0ece03588770e2e26cc02c41c5808e00dc0788c49068e03b40eb876f0dca3bac03540779c1e3e1a023c047009201dc0e286e11325007637283db1dd200741c9c6e509c901de03b839304071b942dc41458a7a21da023c077006e0be402482031cf60124023860d040613e473986e517aa38f403b8966808f05140e283b3130e082402484f90c0200dc07880468767080c0e28077009200dc07886e507b613e43008725008f011c1d8c5ad085d011e20d85fd089212d402343af963a2e8a101c077006e1b941ed82031dde25642e68c4d01ba0e447c341c580ee07121c9c9d1006d0be64e8896e846f2f5424942098dca258c74e806a84071b9403589d11d41051603b86e507b6203a03bc70d00ee0c3402483db028a08dc1048203075d082617c83db0092051403b830d046e00dc101820907650be611b80491cf6051211bc049046e28b401b852300ed08de0a280490e2e087411b8e7b130d08de024821d028a08dc4418203006e0a064fb8860846f05140248e7b0439060e4d9887a828b01dc21b806b12c6060c03b843700d6164c4ad40778e1a01dc0a282f900ee051445c88c10d8619ec2d68e38840715644c941458092051427f8bf106321b020a2c1450406088e44d83a710b1080e5c08036828b051402484ff07b609cc50983b0828b0e4442c838f006e063444d8717173a25d203bc70d006e012411b807701ba080c0a28b0d14d623420a2c717028a080c42a895f074e264444b42038e2e16920a2c95b13ce051203bc0770726122203bc049040601dc11b8b0d071e152444b4203809201dc1018223046f22d400f82f884472c341c8854910a9080e03b8273009213fc1ed813107662c342a487170a8a268c43b4143876e270429b8b82821b11f43714049821a0124643410d809225da051c2e90841012602482030446043401b823709ce028c06e870b014614ac22f814313a2)) (q (ReplayFast.packedGroup 6 0x1244276428985760f7a04ac7d31b020a2422886351bf60252144c28901c61b1c2608e4d09d9025642880e302160254276424393d2081c4b8414d8002225c4e889590e0a26444af4085949e0534645834f01e22e944e88c8b0e021e1a01ac035010905360a68c8b0e022744281414d991603c40a6834f174a0af4528414d9916090c0a682eb01ba0bb405282de85d7322c1218d010e6a211438089cf116d0536645824305d6037438082ed029a12e2176ca6b114d0bae64582431a02229c39a88450e02251c45b42df86b6295216ac0b313750af615a800a855f120415742b18d3e1b62157c31301520442121c9d10485068621381a08487090c157870111310abe4c88e348487228437289911c6504a62c38128840b15742a6874a810f056c0438156803f0c9c5c58d048003007c000897b0002007c35341d393c22e0a0b8c29d07bd046605a8c1e80032e04000408f83a20dc2000c001011e1bec0e989d10ea103ce17d82fd1189023e000808f0df611ca047c2f5011e00041d5817101e6074c4d989d1048503ce4e8800103a6245c49e87ff11a603cc08c88ec83a72744674417180021bdc0b8897683431adc269417180021bdc643408f8df60006000808f05f22304490895110261c144c383df05820f840c281d2811f0004047817113a2081445b417180021314078870502e202ec39883df05fe0c041f08185032e2d5463f8b2f05be0abc00b81a117be1dc40f982cf057a2524485417191621f7c45682b11179023e000808e812b1ecc248408f812a1c141f08185011d02564e888b7162605c2047c3df011e229c46487e3119a236416081d2811f1f1458988b1115a0a7c45e4001811e000438082f8811f0254000808f0dfe27445764095812a023c4e888568533180c3ad4095800202541c880dd13a21bfc04787a116ba25aa04ac001011e274404a408f8e020006000808f10c20e9c45182991322261a14cc70505f1023e17a83a707220a6404789b9111e224c3ed82b0811f023c36489910db20b8460742998e0a27440c3419193222362047c88b003726444794001811e0ca4000801b05f226cc75c401b91d637644414001811e03c464589d10d523cec1f083df02fa06140cb801b122e24f442b880104860a6415e88991d2e000200dc3e1032e06140be83df01e2006c4d987c9057a000438284d080031aa40238f3b098a000429089e30db61b7c67e846f0d8a1b244738a1a80370f840cb818507be1c1402382d5055e351c02a82c115f6064400d4243848621e216ac87f068629d452f42b59bae0d0c3ec408f856a204c4a889211316237407180d917460cac1f083df060a0a740c281970336396c04742b5803e0ad43548f3b07c20f7c0238185032e066c16a88c9119a234c14f870511b10b5679d80e309a605ec195848b09220a743d542b591b629ac4e8801f1c660ad46c186d8856b18c476b42b187be330c14f40f386061aac197832d06160f841ef80db01e60a740cb808f0e9e1d7c59c837302461fec28984ce855f011c16580931b020aec543429f80aa011c67342998126011c23b426b8952166a134c0d701b109764808462843f188c1578368843b12f4267420594a61ffc48b8801127a02ec26280f106262fbc34f82fd0a7614fc476885716aa2cbc36c81e3002e189c323845311320bb457c4171914e294c469401b803621cc437817083230d0c4d54171808e351c02a8a1b19ce334a0a6c35b175903d63548d2e81c30e4417a40938a7601ee31a86de80e3011c36d86df182a33f4362846f0e71015629d8d5a808f1b1c3cc401f803a1a94070814d07be0f8403f8185008e1b0c5fd89a1003e1bac294853b0c2a0a7c65280bb0fbe22b450d4047803a1a941f08185031a0f7c03f804701c2053402a858d102623dc49086cf0dd61bb414f81911216023c05580b913821d7c1848af106e5007e00e86a507c206140c6817d07be01fc02380e1029a007c26280f10d862fec4d086eb0a4214a429d829f0c2a000465280a5015602e40388add00f61d8c435407b803a1a9410383251e760d0c22e847680e31e1416a87ef0e7d011e00e86a501c2053402a858d003e0f7c1f0807f031a061404980f510262304490807b01760af415d8071008d03d6049801d0d4a0f840c2818d07be01fc070814d0d862fec4d086eb0a5214ec14f8615194a02ec0b887df115a11da049c3e1031a0f7c07082050126220c16180768127038400e86a507c20634102886107222484409818507be01fc0a680550b1a08ec07a88a30576064404780a5017203cc2b688eb0125081600e86a507c206140c683df00fe03840a686c317f6268437585290a760a7c30a8ca50512029405580b9040a087457d82c3043d08765e48adc840b0e445858adc80f7007435280e1029a204c460892101762d543988b2f05fe005c0d08d4b12160f9c03d8bb68343216c5aa41718176113a0a6ccb70d862542008c0110825038600e86a500aa007c07081a1003a1a94070814d17020f7c00f805507c206142c6871102e107e6184825d165906464918ca7032105c603f86a512461b5448e880b11e6217436783ab0dd60a7c0c880a501e6240c25688d881c30074352805502e2038449183df07c201fc0c28711003e247440588bd113e214c15d858882e3053436a801d0d4a01542c6801f02e2) (q (ReplayFast.packedGroup 6 0xdbc3f2806700ca009c01281290dca0e12094c7e5004e009419d812f00121d5c09486fb100104a609780090eae28c40fd87e500ce019402f86f9101a097451981290fb20ad41a687e10eee0bf41ee8313149202cc3b2856518e62012094c05f00ce01940048a31025e1d5c37c880d04ba28cc0fd87e5004e009411d82cf100a04a465e87e105fa0c444fe81eb0eca29242b28c7284bb1f9400087d1069a067e4d987d88253067c35c80090eae28c409787e506da04a47b4419f80121d5c09786f7102104be0fd8815025e1fb40bc87e105fa1b243f280270012009419f8dd707d60fa41e0834b10321ddc1898bfb014a02cc29082a10ec905e63f283411bad04be40a81fb06de1f94033806500be009c004802507b605e43bb80011466110c0cf87e1067e375c1ea812f050d067e0fd86c9102200243bb86db0db2000417e8313014a097400481fb19121d9423886a900be019c0328a330fe21fdc2c688050b5a0bb445987f3084e176c0cf444382f200243bb89d110021ae421cc01d0e021d5a0bcc815004e1f940128cbd0fc207ec3648023001205e43c389bf03c610e43ec834d1afa093221cc2fd02be0c4c21b87f10fee0064107808c82f3009c3f2802503f60f6c1b7806700ca05e41c2c3d5067d05e602f806700ca20540fd80270fca009465e87e1070a28cc0bc83d30fb105e627b86c905fa008c3f887f7003200240128313014a04540be81b502be33040bc8764870b0d3c0fdc7e500ce019402f867d004a009c004833f076a28c421c877703f60a1e5c0876483f700240128027067e0ed451884390eee07ec12ec9d10f0d07ee0fd881500be019c0328009004a009c19f83b5146210e43bb8001146615941cc86e30e2220344c88a4904ba04ac4fd83850b3e0a1c2f34439804a009c763881900120cfc1da8a31003a1a9419d80230fe21fdc00c8063197a0d3421c87e10fb213dc7d28765036a2b6a0fdc025004e3b1c40c8009067e0ed4518801d0d4a0cec3f887f700321b0c0fd80f100c632f41a6858d0fc21f647d285d683f700940138ec71032002419f83b514621fc43bb84430eca0a2c01280271d8e206419f86c300120ed4518801d0d4a1bac33486ed0afa306400087f10fee04c45fd81fb1341110e0048b810eed10e600480370edd10b60cc8598882f22ec20b434f8d920d3a057c313018202bc20b42bd8d9e0af21d1c3a30f3e2c240d540078d9e001a14fcd0d053e0f7a12ec3ad04ba190c4fa442b874628ea20fc0c1165e005c18b44178222024a209c3b506fd10460938acc880f0bf41bb409f855e027a046cd2901190f5e1448f7c876714c436f43b18c621fd21c9c2c716dd05fe25884f30bf900b603f8cb88043038c35584cb01be2d9407d802d004213bc35084c31cb9008621480210f2a08646b740df81be05fc07c4037800200da1b4c34d0452156c1e943519a1a07fa09ac6c906061aac197837302be0f8436c86db0142144c09a842c869f274c17e86db086e1e0a184c0cb18890be636d83510db1020e0cc80330b36020c12542ed88362f02158c1eb05610bae0548870856318c4158831081273604049804717050ba628e8b9485bf14e4609409b94be16c44ba4007832e004c59683730dd6186c0e8809b000d0af60cb8013095a0bdc59686eb0132073c51441819cbe0602079c0f306210a8e1d48a7a85370c4418b82fd016623841cc884a84930b4412441a383462442145c6c3003a1a945f286eb07be268433f843884db0e74067815c82cf0dcc0b386ec846f360436f8535170506066af83df07c2060467341dd84da0dfa0e4c01d12ca000441f419786e20a8c37540c789da13ac0738020813f36046ac409d81f203f400680c7013e0274351415b804a205a094c34503ba0eac371815b0c3e04a4231415b83ba0eac37180cf05d104a60ee815b0df60eac37189eb0df2225406784590cb2076c145812902b9056e1d589eb019e170a097c12f0b6222540978e2900160ad47c187ec825f08dc0ad82bd1c7636641d3829b03ba033c271819708fe072409742bd91362254483834304850a6e2798a1284871f2443d4237879627a42b5872882b70d0c11b815b1c9e27a20adc89502b608de71d875a82b70d141a1890710f6056c11b829b12de090c451429b9b02226a11bc237106a27cc4b34237903e22644518cc319aa14d42928cc115f5056e13b896f1146056c44141dd8ac615440ee85510ac608dc3ad42778db61b24477424386520d14475815b93e620f2097c12f02b50726032800a8253118c0948d4f0391065e22c85bd0841064636486d906e2057c1ef829b04ee1e120b4c0cd09ee04720a6c1690f11042e3548f768037006c44489d111a61c140c8401b8036021435580e311261f6c372824319861634382889f1ce23a546a3810b0f660af436c86db0c5e0b7c57d401b810a1aac0a686e5032e1634382801b05d5090e0cb89d11131065e3558cc30512065c4e889170ffe038c1214197832e19b2175c3e1030a065c17542af855e07c46a642eb81c6025414482430fbe0bec5ac424385d6122c24684f0812b101420384ee80371aa41f0818d0036236442386310486343c36c401b832e06140c6858d0dca0bb400d828904860252176c6c90606275a175c10b0e9e1ecc15e86db0db2052416fc4c10a2213b215ec69d0d8e) (ReplayFast.packedGroup 6 0x1c43aa415b82521fc400c86a1060a0c1c26784cd002a288a087c1290d560024087412580121d940078129024a02944dd8774824b04940048a310eca2d3409483290d72003c01180250226056c0e385bb06cd071e0078023004a044c09486ab00121e1c51887f10fee00641ac87e105f60c4c1a8831082b7003c0118025022604a435586b900c6078c0ad8359137a1f820adc1e3001228c4094832900be1f641b383ab02b6082c22b805302ba154c3a585b311661be4199880c82b70eac0f181290df224044068333101216cc3a5855319f208aa092c0090eca003c085812506be1f6440281290b5a053e62c88b2828311ec3288610824b003c094810b0366008c012884d0225042e0d98023001200943f0877506aa044a04ec027004628fa028c00f00121e1c09486ab029e042c40a80510eca0e940a04051825202743f082fb06261aac188801303c602940858815029e049400784fb0fe600243c3802700461fc43fb8019004a04c46c680510fba27740f487d9100a26bc1af8113049a094c0be82f10ba617bc293880d1166265c2138ced179501460048051145e2bbc0bc405180a211642a78b571e9a10820a0c06700ca017c06581b30dfa1594184881915de19f44fa89050281013e0ae8157009e04ac3a5410b829e04a404e87e105f6049400784fb0fe60024194806500460c4c052810b0eca06cc3c5835f038d042e094809d0fc20bec18983110026078c0a78125001e13ec3f980090f0e009c29c8d5f1b1a1b7c1038a4902b6079c0e787d9021620141af82e316b620220adc12905f60c4418980131abe363429c86df040e1fc400c815b0e55081e3f887f7003210ea0e3c7d902b7318c12e414f80121e1c094809d0fc21aac087ca310ad20bec3f887f700320c4c0ff8310813b003c00480cd02b602741ac82f3063d02760ad81290d56027400487871462003c03180cd024a13ec3f9806700ca017c3ec8c1718c620242d981c70cfa0c8c087814f0eca06544e68a490d2620120a7c7d9029e05740ab812b0e96013c4ff41c7901216cc094800914621fc43fb8135139e205476186f90dc6203431384a3059e1a320adc129013a00243c38a310fe21fdc1f081950eca0e441d58a2f026a20520a7c5510ac61d2a04ec0090f0e07ac5cc800e80fb081c402400f825200243bb81250f0e1ae428584c5001e02944a387651c1e053a007c00902521aac3c38777025e038c0ad84ed001e03f4004875703361fb437e88150b1e0ebc094400f80121e1c09486ab0eee038c35c81250a16056c2768579025e1d5c26287f100322e8c3b6832b0d3e0c1418381fb0fb2088400787470b0a066459a807d0eaa166c04e87ed0a72071a110c129044209720fdc1290fe21fdc166415b82521a845d1400f8252003400780f91526066c3f088050fda07ac688412f891e04a2092c15b025e002409287770f0e07ec05281290012251c5c78e0f0ec907ee052814f0251056e09781290d56002409287770f0e1fc43fb801901c6056c0cd856901f203f42cd800d00fa0cac2b683e5053a2e6a0adc009024a1ddc09487ed02b61db43f0415b801204943bb81290f0e07ac0ad848f103107ae0048387073e0e74517881517a21d920adc05f00ce01940ad8a33001204943bb812901c61e1c0f5881503f61d9426f85630aa21d2c15ac5b3116604a4191835319e21f620fdc06700ca017c0988bd10cfa0eec3fe41eb8dca07aa0adc009024a1ddc097815b0f0d071e37e881482b70024094817b0aee1d5c00087ed0dfa0ebc40a412f80121e1c0928777025204bc052852109be1dbc000853102f61fb440a857702f10506242874b0c86014a097c12901c603e42c78998824b04a40118025025e1f84092884d022904960948009024a1dbc09787e105f61e1c35586b9065200a401187f10fee00640be814102b6071c5c785970b3602fc24c8765036628c41b384bb13c615cc2048467088a1fcc5c384350866201440685ff0b5a11d445987dd0b96186411c41c782fa04a400481250ede1e1c35585210a6614c43b28815036628c403188050df231cc4068b9d0fb9053e4dd87e0828304a4097813f909a1f82097c009024a1dbc3c38023004a04bc1aa811b02b606cc052813e825f0c3400481250ede1e1c0118025025e04540528775027f33143b2412f801228c4186806500be05f40e3877502b60d643ec812f00120c343ba83a717162012092c12900ce019402f80230012009409280cd03f6056c08a87d906aa05f451881c709be158c0a78551028204bc3a585b31166131c701867c825f27343ee412582521aac3f0812500c6008c012812f014a056c1fe8114825f26ec094405180a23964321812e80a3017c2b08051096e1d2a092c1290fc20bec1898023004a029408a817d02b604a43f082fb00121e1c032805f0fe21fdc00c831103c60ad43b281c71b1a149c1af83f307f21f644ee80e914921d8437e881513be2f4429c87970af20494313813e856b008c01280a5022a05f400481b305430f84518425d901216b440241fb819a0d640ad41eb801205e637e8756825f19543a5412983f604a40bc87e105fa04bc3f2800903d6375c1a4834b0fb21ddc5b98765074a15940048b61149228ec40241eb83f604a40bc87e105fa1f940138009004a1dbc19d800906961cc43bb412983f6))))) (q (q (q (ReplayFast.packedGroup 6 0x204200dc00f10221c0c016880d001e204400d8027101217ac4024027801e204401c87f30c02201200dc02d101a019c22d82a70052009c2e888b300361fcc01ccded1031006e40280291032003c4088023001210642238449095e14143c3812f0eed00560078009002a006c518801d103100b633d800f1022002400d8819003a36b2010c76f0a0a00043bb401b801e1bfc4084015801e2044304802700460d84513400f82521aac3f887f70032002400780150fc20bec010803900e200b41028313062213a405280130eae01f402786fb02520bec3ee89dd0fb20ca4033806500be1fc43fb8019102a006c20b87d100a628ca027c395009d01f65a68038805b16cc4598071025200543f0800f00ce019402f800900fa025c519802d0eda1dda04bc129002a1f8417d8313014a1aac1888071026200e400787f10fee00645898a990fe623940b181fe80fb0f8401c4071807204a400a87e105f6003c033806500be008c00480250eca0c4c49380a5016628cc3e884f7020d00b627b80cb00590156294821c80731fb40108129002a1f8417d800f0d72008c3f88019001200941898311014a078c01c876503760e2c038876f162622ec3e88a9902260d7c3ec89dd1c2a2014524847b00aa0b742f4814e80ab00243b787f10fee20340a08815008e351c02a8b8280e31fb400780150fc204a417d83130012029401c876500a61ddc3b6812880a713dc0164039814a019c032805f0046009405f80b314661f4427b8a6e804304a400a87e1001200843b780530fda00e4493876480a7002451781290d5600543f087f10fee00644df89d303fe1e24028c16107c100e601c800f03760024010876f145e04a435580150fc20bec01187f100320094589831306221f44089835f0fb22d841a782bd02f2205201cc129002a04fa010c009145e00543f080391cc2008201cc0090252003c27b84f30eee1fcc0d0825c8043003c0048a2f00421d94094802d14d61dda016c023004a2bd2010c129002a1f8417d800f004600240128c890fa20c4c27b80a5022a05f40e082a0802b017c033806500a228cc00780210fa213dc0668023004a04545a68014804304a400a805f00ce01940048a6b0cfa00841c8828680431ae4028801500120a1c07883db00be019c0328a3302520ca44f58b9700fa0daa00ac00f0fda005409480090046003c02f806700ca014451987ed013a1ddc535800f00be019c0328051146600843f681290d5616340048023013a1ddc07180c3021604c43fb80190cfa27a45cb805303c60d4c55387d900e220642c08ba304a20cac39e81fb01fa00b412540218fda04a40048023001e017c033806500a228cc04e87771b0600243b2806500be019c04b867d00121b6c36c803914922014011802714ae1f640948009001e017c033806500a228cc04e877701c61fc43fb8019179202946788020807304a40048023001e017c033806500a228cc04e877701c600a40138631101a20140bf84db0fe61f645b28039027203f2085c1290fe21fdc004838707360e7451787dd0eca12b4364830b1b02357c36d84910a82099a061c1290012008c007805f00ce01940288a33013a1e943bb409782520c0c0048023001e017c033806500a228cc04b809d83820d540b4409797461dda029c06700be00242ac81bb13d209b414285a100a501460048051012e1fb41c3839f073a28bc40a809995461d9204bc051001e008c004802500021f4404b876506ea06d41d381130fba0d643e487d8812f003c02880010fa2026440a80970fe6011c3f887f7003206044f78c1f0a7e1b1405289e30dbe102c31b880507ae06a44da87d88133009c011802507521f741ef83e10f920adc0be87d906b2093418e811280a313140048051146200dc04c88150012003c37d8756813300240288a3100021f440078023004a025c04c876506ea06d40898359182e00240288a31013220140048a3100021f443b283750046009400781b502260d643ec81290d56025c3f985ad1166109c5b44099801e025c3f980010fa21fc43fb8019030227bc29f8c15008e1b7c362840b100a18dc49283d70fb1025e00087d10052008c3f887f70032002428080970eca060429f880d182a12c467b40978fa2008c004802506ea2c8a028c00f00120144384875680a3003c00480510eca04a4186810b0eee038c04b817b0ae206ec26286b900be1c7404c84310a1a20142d58b8d07ee1f6423c8b7716c90266007800900a21d94094830d02161ddc0718715102a1b0c38e880d1a1605ec2be84bb0d5613bc406812904a21fc43fb865f0cc6074a04bc129001e0c3402880090eca042c3bb8521040a317407182b480e31f642f1871d1019014602887d1001e0704011802506aa044c0528c1f002901460078119002b1c5440a400f801201443b780150252003c49387e0801f00243c380510ede00542998c5d00121e1c03881eb1c42003a038c0090f0e00544e78a30802b0024028876f001e1d9400a810b0f0e049440a8531025217ec17d87f10fee006420f8097182a011c36f8311082e1b1423781e314922e0c04e8e150fb1005609486ab00121e1c092881500a21dbc298800f01e2043c0ad832f018601c400a8098818700243c38125102a01443b78531182902660dc881480e3205429881b9102a03c43fb80990186) (ReplayFast.packedGroup 6 0x11642308656835f06bc0e18020840b0814225413b8f7e04ea107c437050a0ef4240820f06cd0e4623886150565009e0958026870b1e4414241f5819a2ada03cc079057906860fa81a080a307d402840af83ea02ba17cc1f505f106060fa8180826b07d409a401983ea0062007c1f5001d006e0fa801a811b07d4046422783ea089a11bc1f5046d024e0fa809286db07d4253419183ea06420a1c1f5028505260fa814886cf07d44db403183ea00c21b0c1f50bf10d460fa8476867f07d43c2423983ea08e209dc1f50275085e0fa8216867b07d4692433383ea3e92197c1f50a0d0c760fa8ee2861307d44ce430583ea35e2179c1f519cd0bc60fa8d2685db07d46ac42e583ea2fda16ec1f51a950b360fa879a857b07d465c42b583ea286a159c1f50c6d08fe0fa823e854f07d422a42a183ea1cb214fc1f50e710a6e0fa8670853307d45e5429183ea2e6a02ec1f500b90a3e0fa858a850f07d446f428583ea2e0a13cc1f50b1109d60fa8bda84df07d43da426d858e2fca133c39f0481097654b80c90002290a0e0c1c1022d09560668253838e137a128c6b10579031e35b80c6832f1b3c0cb41678d9e059a08ac3db022908ce358828e82cb1ac40b2417986be05e201ac713006908be2c687248457163438f42218b1a1c9a10fc58d0521061e2d58186837f06fc0c341c38386061a0d6c1ad030d06be0d78186838307040c3421d8b4e061a103c501030d0816258818683ff1c140c341fb8ab2061a0dac1b5030d07ae38e818683a713dc0c341c78aae061a0dec711030d06ee37d818683571c6c0c341a98e12061a0d1c1bb030d0666380818682ff1c540c3406389e6061a01ac6f90e2200d454b8049803a2f1201ac43700c6061c02488271222068c0bf890f11f61fac47f82eb033e212c2b281a9014a02dc0d58311037a238465886cf032e071c1d6888d03d2241c6a580350b5e107201ac19911f61fac2878b57076e106c1bb88fd04ea09e42528034838f10dc03181870092209c488817f121e068c0cf884b0aca1ae465941bd886e018c0c38049104e24440bf890f0346067c42585650d721daa0d5c1a902fe012448781a3030e10dc03188271222067c42585650d720c3c14d8cb2835305fc024890f0346061c21b8063104e24440cf884b0aca1ae418982fd1b35067e05983130d3e3062024c18713a2061c0bf843700c61ae4414883d0f9e20b441f80491dc620940cf881b0aca12820cfc9cf030d05fe21b806302fe2a5c0cf883f0352207c41687cf1052061c77184948353061c21b81a917f635541f241a9905a1f3c414818703432fec29285351a1a11da0cfc18713a22a5a0bfc43700c6061c0bf884b030e274440d417f9b2a368c41f408785ca0b5c0104027810e009c0ab405185f610dc4de831300a20cba0bdc343064905e60de86e682d308ec04241638b5e09ba0b0c1df066d046e01f811a82b700941c0414f858e10320a2c0d70f1101c61af83ef067a01c20a0c4010702049c0384107869a041a094c0eb004101861a686f307a604a4030851a80a301440ff413f84ca0aa40b9412f86aa282a004c009074504a60048e9a822b0024736410f80123a5a061c009021d027e0048674812300240d5407d8012030a038c00914f101be0048d8680cf00245cf40658012024202fc0091845013e00489a880530024580402780122b12012c0091519008e00489ca80430024037401b937a26ec3cb81f1015a044200cc6c90db22a8413d851302910056163868880170024005400f8d86027a004c009001e050414c825d001e04fc0048019004e1d5c00a8ded0e990056010801b009e017c0078015077e050401480230a0a112a010c009003204bc3bb4019801e005411d8009009e1e1c518801900e21dda007c009001e008400e8a31009e00940a080650e9a13e402f802900461c6453e86010eb500860128141001201943a68029004205143ad402180121d5c032874d004a013c0a08703146201f437f86bd004101960328141001e002452f8dad0dfe00743ab4065801205040cf8a310e06053a012c0090ea60504007806700ca017c0118025146604a43a6815b1462007400087570eee1bdc37f8a5f059e12ec0b181150d7e0584089416380121dec0278bb30f0d04560048a310046009408a816182fa0f8a0adc14100120f6c3818dad029f1d5c6f6825c825f05043818757009e04bc3c341298012013c3c381410252056c51887030e321d5c0a78505091e1dda0a7c01b009e017c1df81410052008c0a78a7c82b7017c03380651466013c0a0801b001e00a40118009003a00043ab87770dfe141401083bf029f18042114141801e204209fc015101904e6352801c8263171c15941258b8e087a08cced91165043e5a288b2821708cc4594107972222ca061c99f116502fe6a888b2813b08bc45940978be622ca029c5d1116500e62e389c6805b171c217401b801e2044004802d00721f640278787003628c403887d100a6006203ec00f1022019402f8023004a13f456882548033003c4088365001228c400e8757101a1fc43fb8019141e1bdc3b7829f102901c6004800f003a02143ab4021801e204402f80290046002453e84f90041013e0078811009e1c6c3f640538c062012027c009001e10e44084039805a2034004801b136628c2013c00f0e06)) (q (ReplayFast.packedGroup 6 0x7cc00280c484130c24157827883f31a9465741df8a521b0c6858285041233320e4c6c50c5205ba0e1c2c10b2234aa0b4c1e705fe0c4209dc353075d04463838bc481db0dac07640dd814e03e2068c1f91b02044411282ec81170bf44d886c9154204ec4df404980461bfc35c871905ad00e60888074803f00e400f8049068e0d5c0b4835b10ee0d74068866110aa022c06e84c7186505a601c804906ba0d5c12e801e81a3231c4688001104502661ea875a8093012406e838501d9012601c81d901322a5c02486f707d6194c64d409981a2007c01c833f0e1e0f541ba876f01321dea068c0f1003e00e4068836101d9007e00f835707d1007e00f8175054605a20bac3d30eb505a600f816912f1007e00f835d1a0e0c9200fc039003e05ce140895a803f2a5c01c83eb02e60d8400f417382e600044aa417385b2206a0b4c38501ba0fac5e8822280931ae400e803907d607241ae82db070a0a8c1b080dd131e2f44431403987ba00e454b833f089900e601c804881db0f540054089872e002a042c3d3001500e635c80c307d61bdc0b480390016077c0f085b103fa033406786ff01da0d1c1ad8319010a0fcc0ba81730052070c138808905290fce06e83f3138503b61ea80ed070a037441a83f394d6235201cc4df09c613e435f83251a0e379c01c43eb83320f9a140c281120d0fa619f832284bb097406843e783560f8e54b80498d7201221eec1fd00150be617c8a7a83ab075453d408b811629ea1ebcd3114f507d60fa8a7a80c3018453d413f827e29ea043c08714f50f5658a8a7a8013002453d4103820629ea1e9cab714f50efe5158a7a877b2d0453d409f813e29ea154c2a914f50ee63b98a7a876f2c8453d43af955629ea1d6cc3514f50e9e3ce8a7a80cf019c53d406580ca29ea1d0ca6314f50e6e5f18a7a872f2ae453d4395951e29ea026c04d14f50a0e1418a7a871f190c53d426584ca29ea171c3ad14f509ce1718a7a841709cc1054295852a29ea149c29314f50a5e14b8a7a871b194453d4389872e29ea1c2c38f14f507de0fb8a7a83fb07f453d42e785ce29ea1bec3a114f50de61ca8a7a86c30e9c53d433f873629ea013c553004d0cf60198766844b18d4088822484e309c453d401985fa00620a4c2fb0622358418981e9015239bc0a481f880330c444e9801903d207c4741432f815e045608a8a7a838b071453d426384c629ea152c2a50efd0a361468a7a863b1b2c65142f9819a2ae4005417587020dfc0928b3702ea1bd2037c38d00dd0a2e6758d0d07be0b0413c413b8a6a04ea0d0c28b0d86068417c832f07cd0a2e3618dd1051504e61648190826704cc09c4307956a29ea172ca3b14f50b866a382b485b3273c413427d84fa14d45fd427d86061b244d88d6104f9043e0878a7a85af25ec166c01d120d0a263d18a7a82d305a453d4281800220d20b4c6b90512007437f82cd01ba05a41d782d705020b84718428189660a0216bc69105ae170452042d785b220d2042c085103905a6348828902d20b5c40e82d986ba34da16bc6b9010905a634886b9051205a416b883506b6359426c832485af0d6c69b42cd871e002c132878f027d0a2654b839b06ae1a6a11cc6310d11085e1d986350c5a358411c407b9ac20a2410b853500f505b629a8cf282c735c45c74131871229ea096cc8911dd01be1a483b508260cdc096806f02c504b62098131077901be21582e306920ed45a9806f18aa10040b6812c857b100c1c28414855706240ce8290846f133425f84bd06cd07e611b86d902221a7c0f883108283198c3678b7a80df0d2403783b50281028636782fb086e12b41b981f90dda32c418880a10a2a07c41db429f85ca0cc213ec2cd095909ae0588274843f14740bac175043d09462fd826105b213545494247833a09aa077c00101dd044e0a28112845b09444df42258d8a1b1c142400d801a004c1234209860e0df2037c41300de0aac6f840e99cbe357c0748d470509081e66a82dc8383074c0e042058c160114103820482730bf43678139063a1bb40cb836082670f84104813313a50826367837883ab0b5c1164007937e001c4e940718016076c03841bf884e1acc2e7407195220d34038824d007e017c0a841ad838e1b8a0c9c1d303f6336a07ecd8103e20d9a073c1bf035a0082049c2090125011e298804681cb26fc68680c783d2270403ac07507bd0206262803680eb0b2415d827880bb0a7419f4057857a03f2029c0810b2d00ee02284fb023900c653a800a8007123c2bb86ab0f8a3e344cc8c190dde2cac07380e50d3a1b34365865b065a13ac10882a5084a172402983b90ba6165402b828f00ba031c19e87410efa11b421e80310076000c11240578aee1aac60c86cd0f8a3e3437786cb1332039c595832d054a1a7427585c9077216542cc82110cb6109402985d301ca391c02b83bf0a3e064c03a843d08da132414f82a1050a1a343d687b90a8e103c31c89c1039e075413e40818102165202bc0570aee3e3460c86ef077e1a7436686cb09d60ee421485950f2a19dc14d87c108e21a3424b43bf8aee24da07dc1d309bd01e607c807901f50ef61a4809d1be10ebe71d800a85b70b6c4524249806609221d1c6150745082645d8208875307c40884047808e1b6c60a86df163a1b1423780af05650e8e2ed8df48387) (q (ReplayFast.packedGroup 6 0x48c39b87ae807b00040ec80f1007a06ec4e88a42807b290c01e805b01360e3413c875b021e2f143678047980e08d201ec3bd04f100e62b083d6805306ec5e24027817a02b41b3401794ee011c00b80351322026a00bc027002e076453b80470052364c17a803d0072014c17181fe80a710dc2cb82fb19ca1dfc0e7825102e20aaa01cca770052011c00b8027007a07646c982f505c6020429082e50df2026c01c843705fa22ec20f8ce5051627040e7832d11a900f607a81d8804f005c0ec8a77008e00a46c989bf004e26f4100403983b2364c17a85210389009e6c982f504060c5c4de80f3014a23243f18399004e01d40c485970a42079200bc1d914ee011c0408029086e364c17a8001148600e41718d0d002e26fc04f80610a42159c2a980530b2a17ec5d580c100ee023404a80011e76128c2f182cf048a092c01e87430e820984109828e80ef044c06c80d700ed0236435811510e901de1a68acb145d01860ec8d9305ea00e403b4017808e076453b8d9305ea00a401c82e3010210dc00b82e50df2071404d80611e7622ec20f828b1232270200bca770052011c0638d0d03b2364c17a803905c6020421b85210b2a1fe408a80350136333c79d85fb19fa020400b886b0516018420f89c0802f184c2fd8cfd03ce07bc11b8613086e005c2338367097a3244187808d0da621aa063cd0d0072076421b8f9901b203d406b832903b2020400080c713a6018408440c783b202040008a43069a2b2c08c4077937e071201cc1d900ee343401c4077886e3e6201cc0f51176080c01c40758622120403a40478052076453b8047000220f4409892100ee080c01b88bb178a039447b80c711ba046c3e48882818f34340634077808e248440981d914ee01dc47b814d137e22ec20f81b880ef07646c98076829b248440988f7137e343445d808c82370d341348aca8053011c0148c9a818f031c4de402994ee00a404ac035013500a64c881d914ee364c17a82e3010200a40238095038a159c08d82a907960e84748411b91de16bc4744119822628ba04fcca719fa238c0528521013d00a60ec8a770102011c04a84371b260bd400081c1006a026c4c882e304020bec67281191052329c67e88e3014a148408d839b005104660ec814d1b260bd40e285210ace154c12382510522070c2ea8118838b0b8c17288ef055207120e1c2a5038502060408bc4838b0b943ad41c185fe076404a8d9305ea0c440f48231086e0bfc18881cf065902560ec84371b260bd417e89bf006e22ec20f8bc50382071404a8ce5051607dc07289c105c6073c19681ff91aa0a2422b85af119d07de7d38cfc812b10dc20f88bb1a1a274c000832900c23cec14586dd138234fc04a40618002290c4e980a5137e0dbc6c982f503d2079c171806110f60a2422b849c80c30b8c03041c58382076420f88bb1026248458d828a8383076401b8bc5083e22ec68689bf01361be44098921011a03940dccb110e5505e608d8bc4805300840148410808f011c21b8a76808f011c0ec41778a6230542378cfd059e0b0c15940478a62000436d8d610766305434f86c50372100c23783e107be0a6c0c4875902ee34fc79c818904de011c53b417796b20cb414e82aa828b0de417a411b84c62b8208ac3cb0741044e1a681f704520da4043c177010d04060ff8bc48197024445c8c0f00e2235400d80cb05e9006e60788031232006a065c38b020102fe1af8806812301c446a88b901220bec1af80bf05ea31e44ad8da3137602940a281c0817f024445c86e5017e25dc03888d5019625d400181ea819706cc37280bf12ee1b5403888d51006246433d89a10c620e9c08a81c512b6046c477409180e2235445c82fb06be200c48c8bc50dfa25e43838703035225d44bb809103660cbc4ad80cb007624b476289bb062235840098d471aba0af45c4802b022502460d486fd12f20bd404880d197a223ba048c6fd12f206a417a853900e2235445c870712ea200c48c83bb012224b45c389bb1ac236340be80bd01a20e9a048c2f5035201c446a88b90dfa25e429c8bd312b613ec383897505f60d7c15780a5007605e41ff809106220b7c13181e307290abe45c8071149901b6036875a854f07ac4ba423982fe241a0efc2390cbe077a0aec15d05e9043e08788ee852b0e444d0425f8d862dea116c55105e9071617d822d13a504861b8837304be04840e2428191de327446a427997020bd212ec90701df03bc4ad422f8bba21ea07ac40501e9033e06782f482730c0c5ae813907bd07161538780836b06d417a40bf87c606ac5e280bf04f208bc387897904ba0a04117870f12f21b0c3ad853102de2a8431881c48397072c061428186c60124533897484f30f9c05f827900962f1213cc2790e1e0f8a13cc979178a01244c3893b1bda24d205fc3e30e1e326c5e28049017e141427e892912be37b406140bf87c602fc0d5422f86c6299a111c39d05be0bd205fc2230daa0124117836312b602fc5338223178a1ae400e8da71bda24a212ecda305e9088e1118bc4844b336c17a42239b461ad417a420786fa0bd20fdc4fb08fd04a615482f481cf07ec17a403f81ce047408b803f0251064e0c982f483e70b1c3188c0c8347068c17a411b877600941f887890456035c0e9835f023503164df81ef03ce33046618206800b) (ReplayFast.packedGroup 6 0x32ec07c407384920b4410a82c480bb2a8c03940598056241c02c80f300ba07ac156833e80bb00ac483805903d603cc190875b055a07f202cc05d11aa00ac4838059011201dc120408980b20c9402e88d50056241c060833901ae029407c818f019e28644ad408782b6044c01040818d561b0c60786d712ea246440183d9058e077a02ec02b120e01744778387006d01ce361853f016a120c314862f01be015426781ed0532062c39b80ff0a2e01cc09e405d8056241c02e81eb12ea1b24079807f980e29c202ec05d0056241c48c8bd1010200ac483811910f61b2400f86d512ea04245ae857b077209cc03f895b02de189c14b8147009a0364200405d86060dbc00f89770d560ca401589071232200c071830b050219cc198811101e6085402e8bd11c3a0a4403f895b0a62058a03fc02b120e0cfc03f408184fa044203fc0cf02e901de01589071b460462035c3030d8624644ba82f70db20854314862f0241017660789b0806f0164190401f8056241c0d5802b120e0d5c02e8119037600ac483895b010200dc4bc8049003e303c734405d806e25e4024897505be007a02cc1db0eb500de015870f120d00ae02e897900b20f6c12e81d900562464401821700d2200c48c803700ba06044bc405d806e01ac0154059806e022402c80cd006e137c4e781d280b301740158059132201a202cc05d038e016202ec9cf006f00ac01b824280a7303c36c403787b6017401b897102f500de11d83db00ba00ac40188d512e20c9c070812311de04e44bc402b87b601dc322802b034e0174193402b80ee191401b801f12ee014c36a807f11de028c1a1817b014a0334005883504520634043824d00560cec06b80f680ff01dc3228037075a022203bc037003e25dc02983db00fe026c477838500ee07d43ad407f87b601fc0d3805d010901fe0448037019a2914721403787b6097403f897507be0f8401b810080ff014c36a801f12ee01fc47780a300fe23bc1ed817303b2014c1a2875b03fa2a8c0d3805d063d01fe3ad80531232200c0c0812880a70f6c4bc801d0546027c4ba805302e61d6c1ea83590305014e029807f019a02265c0883480ff0f6c029805d8192033c0b94053811225e201bc19b106a065412b887b059e25d401b8979003a027a01bc03700a614c40ec4053833620d40ca825710f600dc0ec8d610dbe1b6c3628176806f066c41a819504ae21ec1678975033620d40ca8779006e235403f88b9034e390201bcd61033620d40ca818902fa246440180370a4214c429a895b06a20bcc3bc897500ba22e40d384e309be07ec0ae40379ac2062415b891910061b6c36f86c904de23bc01b863506a100de4ba8195028a03ac0ca8145033620d40be803711aa014c07680f10042013402e88b9019205740a9852106f61b7c313829280a72fec361858f00a500de0a283c9015a0f1c010803717f601343bc852102b901fe0ca819d1232200c33d80d51ac20bf4045819080bb200c33d8d0d07be0f8403f805c81d70edc3ad405d847a1dfc02e83de814725e404dc919026a2352018c437032e059c16e401d92f200c400e88b8808f03ac092401d803a1ae41ed8047006a043a023c1bd013603bc0008a4303a6071c4018919026623bc00589910712040c69180a506261a7c023403192f200c40d680a28373138c26f847f043a0572051c0ef019e048c09584e301461b8a0d6c03112f201ac4e782a301de06e40d6803908c506b61c781ac837303bc0e3845919ae074c0e1406b939e0f7c0de82cb013500c64bc81b900d6073c1a189330061073e4bc81b900d600740e2c00311a906ee067832280d706f404d806b13220a8a035c0ef037601ac07780cd03872e0452141bb8246033c035c06b001506e64bc81b91486274443d81bb01de00740de81ad07b225d431382cf0d12198c06141c1845e030a0ddc1b914860a8c09189f9149d06e60dc81c10376048c77d8a4e837706ec07780cd1c8223520e0c0ef09f609520ddc0ef09f603341298003003906e617c80ee8353033c0d440eb88fe0572072c7c9120d036607280d90041025e04b809d049d013e11484fb008a0efc12680eb1b22013c19a4159809a0562086c10d084106de3788314836705641418382836308b426f41a981ce137a092c77901ce137207ac0ad01ea04941bf40f5815a03d20a9c15305e905660ac82f482ab055417a415782ae0bd20d3c36105e9069617182f48333069417a4185834e0bd2026c04d05e9051e0a382f482e306dc17a414d83620bd20a1c1b305e904ae2b282f4824f0e2c17a412387560bd208dc3a505e904661ce82f48193032417a411582560bd2089c12705e9043e372822082131b9411540f58dea2f12079c1a9178903c61e68bc481db0f3c5e240e5878a2f1206cc3c31789031e1e88bc4818b0eec5e240c187822f12056c3cb1789027e37c8bc4812b1bf45e2408d8dee2f12040c703178901e663f807880ef007c07640758a26050a00ac5e30029018635483a2807f0d3401f405b8d861baa029cd9d003900de01b81d8800b0bf4000828b06260c4433c872f0026001201ec1991789000601189d100020f7c15d82c91232200c5c083e1030a0822000cb8105ea000401e8803123225e44e882eb09c223bc36482fd1986274c06289bf154226c405b872b08e207441bb85130a86)))) (q (q (ReplayFast.packedGroup 6 0x2c45c804912ea001c000883506ca060a003c013001622e421b891910061974003401d896623ba009c907022225d41038009001622e400189791232200c009814302e2061441a802102f223bc17e86c913a626fc0b68d6105d6351c05b808f06cd004e00588b9002600744f24013920e04444ba82070012002c45c800312f2246440180a5003a23bc17e86c9002620d418880a9016e1b6c6b085210a6a055c08f8d4706ee07441b34013800625e400588b90d920bf44ba89191006024443d86d90c5e18a41888d610026079c107401d920e031400e4009801622e40048001106a064c00a401f869a1b9c0a84015800625e432e88ef0d92002c45c82fd00620762004c907040e068c004895b01ce005400f88ee804b09cc1a48400803f002c45c800312f20bf458f811f1cfe055a00ac015120e007610380ea802b00244ad80e7120e068c103800b11720fb400a88ef003e009446a801d00bd009641a800b0eda22e200fc0e703a61de4092802b023a055c21f82e9030d005610380150049002648381a3040e00240018979001622e4021801f00ca23bc03383ef022606ca019c77901f500c600588b9086e2752015c0e703a61de4023401f800625e4005834f117100760268e6102b900560ac8115002900264bb803d03560b32001c00b117200d44ba8003120e264400588b90006241c48c88030012007c0ca803512ea199400e88ef05fa26fc6c683e506260b4c16080bd1a1a149c4cb872b056a074436884070c3a04dc2cd401d801622e400189070012007c01a89750cca21ec36a801d000220d41c4802b11aa02b41c08107043e03d2015c0030053241c00588b91232200c02840098006241c00588b9000220d40d28009003e005c095877900721b8c1c7846303622d5c27d810c803f1b540018907003a00a2004c6d50006241c00e808d12ed000e00588b90e261c3c04a817f12ee000c004819f106a00ac0e240098006002c0bf80951172067c004400791de0bf4003400380161c3c4bb871312ea05fc04a88b91232200c00188d5003e00ac41a803300de23bc17e89d3062202dc0f480310aee12a421640338e1e25dc00588b902fe1c4c00188d5003e00ac41a811b12ea2464401887b18420f641638b6104da0e4c477841304b200cc4ad812b162e09fa019c0bb11ea08340db82ff060214bc66e402b801625d445c8071069621ec1ec8b61029e034c477401f82fe025438989750cba23bc0a080c28013000c46a817f012a20d40048f6680071c3c4bb800302fd005609f875a80230284477400b801625e4008802b047100460058979003e25dc0158907002200cc4ba801510f60f6402a88d51a3a0d0413380a501921d6c18381e303ae20d40e682c717ea091401b8df1090e23bc06081f90d4a32c411340558066005443d897503960152008c00b12f200ac48387130022291400f89770022002c4bc897500ae176443d8059106a063c01589071232200c13388d50eb602c418681cd072e029413580f9057e086406d82b9048901660158907001625e41aa83070eb5015e0158907001604ec4bc40558056241c005809512f100de4ba802b120e002c4bc8b3d0129004600589790056241c38980108067002c4bc802b0e26241a00ac00b12f200ac0368906802300cc008895b002a20d405a8b8e802b00ac483800b12f20e7c1aa8036802300cc00f897712ea00ac483800b12f20e7c02a832112e221ec1ec8011025e20d2008c02b120e002c4bc839f064225c443d82c703c6007c4bb89191006063c0418997048a084400a88d51a3a029407c875b01ae004200ac18f01620b1c48c8c9704320054053827480ab00cc4ba801f12ee00ac483835506820d4c41a88d510f6063c1ec82c70162325c00a80db01b900560c78597132e1464293891910060d9c31580150af2052a019c0330056241c1a088d5001625e400f89770007000c04a40338a66256c29b801f12ee25d40158907001625e41cf891910060c840f1897110f60f64163812f106a063c0588245067a08441058a09014a03e406b828711aa004619a810b0182086c178400b8056241c019897500ae002c111833e801700ac483800b106a00441aa80988023007c4bb8033001620d40158907017e21ec1ec805712ea0d5448c8c0f03e60b1c1d882df1ace127c06481bb12b614c40e4816f05421a743c684cd0022015202bc02b120e00cc4ba80f30d8601fa02ac02b120e0d544a9831e806700ac48381eb0066368c01589070232002c41a835501920c8a005c01f12ee00ac483805906a60704015890700b20fb4015890700b20d0446a801f12ee002c02a800302210156015890703d6002a019c02b0222241a005c02b120e01644ba83f50066002c60789b111de0dfc0f0875a8017002c07588ee8017002c1e9801f12ee00ac483805906a621ec1a088d50d561b240b6867306162f4405280cf17ea256c0e4805504b500ce02c802b120e0fec1fa835310f60d0446a89750daa03cc119803312b60ab402b808506361d6c02e806b11dd0176138826503ba0a34242865680af033c0d480e700c606e2019c02b120e01641a9887b003e25dc1a088d512ea0c3448c8803010201743618d0b01c608cc3558077015602e403c803300e6015a019c033060a0a7a03cccbb02ca05ac195831d0afe08541b3407780f2) (ReplayFast.packedGroup 5 0x5c0098977002200241a58c2110f624644018ebf13ba268417e82ff0602358431a862d11de0d9c1da8317192a0032009c0050026001a00bc005001622e443d800312f2004415882a6800f0024002800312f2002c45c89191006007c00380c100e20d2441a801911de34d4093808702e20bbc2004007802e256c00f801d0012002c45c800312f2001421b89191006241c0008835069a1de400389771b0229c4010803b125a11a4213803111de09dc17e86c902be274c4df827b1eae07c40f48074806302b419b8211037d00865a68906800f005c4ad800b1172241c00088350ef20024003801f803e241c002800312f2002c45c887b056200aa00fc87b0f92001200ec009001622e401080f3120e00740008835036a1de40e9803f018e007a010c0f3002321ec072800480130024001897911aa001400588b91232200c00881491069004e02480208023001446a8013001200c4014800b1172000c4bc89191006024409380108063002c45c82fb18420c42004c013001622e40018979000a10dc48c8009098a2fec4d084710c5a1ef411f4009801622e4004883511aa0bec75a402180060ab44bc401391aa002c45c800312f2001448c8803004220d40a4800b117220d40008012804300140108907001224640018979100601ea004c193001100860028021005704444ba4021801622e400189790cf60ac4065887a803b256c00bc00b1172000c4bc80051232200c0494015932225d2009c0f3120d00264ad800b1172235417d800312f2001448c8803015d001e27e8e8514410016004800312f2246400280070d86097c36d8d610529001e00189790d86301c0614005803a002c45c8007000220d400b814d033200840098977001219744778005002a031c0018979123226fc01581e310f62b9408281d4802f001c00989770016002400b865d11de001400a8975003a000c4bc86c91172000441a8779123226fc01586db1ac2078c43d853505ce00ec04b89b1125a018415940058cba23bc00588b9000e00240098977002e131400189791232200c36482fd0db63584002853502be33ac66082e0803b1974477800b1172001c00088350012004c4bb800312f2246400e8015069a21ec015cd610115007600588b9000e000441a801d069a060a00ec65d11de001c0098977002b000c0514013801622e40038001106a004c00a895b09fa007400588b9000e00041128834802b000c4bc801311de194c0044013801622e40038001106a004c0a68199004205140bc4013801622e40038001106a00543bc84fd036219740098a0f022e04745b3801d09ba0554220847e803b000c00e89788027)) (q (ReplayFast.packedGroup 4 0x20d41a68045001e0814016809d0bda01f2007c00f002a241a007c00d0012004c00588b9120e000441a834d000e003c12e400d8012001c0018979001622e40028919100624b4009800d120e01c441a80b317f6363418985410a5a0bf417f88ef062e03f41da823b02621cac012817d005d0036003800312f2002c45c8005086e24644018bfb1b1a150429689a1001a00446c082850752363a008c67b0021004e4018919001622e40018979000a21ec1998013120d002646a8029002e07ac004401791aa001400588b9002e0b5441a401791aa002c45c8017000625e401482fb000a024409888ef154226ec09b8b1e802f2354014800312f2002c45c80051232200c43d801381d20a9a008c39100b5003e523804f0eb500360018979000a2464401818112e9002600588b9000a000c00d8978800f03cc4838005000625e448c8803030201a2002c009000a002c45c800312f224644018007001a0044009890700e2003a009c011000e001400189791232200c0d04011802207ac0018979000e0ab40024011800e002c45c890704ba00040738033106900360038005001622e400189791232200c00b800d001f003c41a400d800625e400380170096256c008800902860d2c3bc800d09f60474020875b00be0582006c007001622e40018979000a) (q (ReplayFast.packedGroup 3 0x46d18009000e00040018979001622e40028d95106a003408880ca801b002c00189791172001400380011b2a20d4048813101a100260028001139e241a003c005000625e40008da3000e246400588b9000625e4002887b100603a401540079232000c4bc8005000221ec4838665000e10c40ca85391baa34a46b086db0b361b14235836c800f200c48c800b1172000c4bc8001000a065429c892d179e35840b48bef0b361b1424d80268003000c4bc80070d8600240098001001a003c0f58052801f0d241da8131004a34d40d7400d800a002c45c800900260004038812d10690006009800d0012002c45c89070002) (ReplayFast.packedGroup 0 0x8c002800312f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h31 h43 h44 h50 h58 h64 h66 h73 h113 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3926,(R u1 Z5 1),(R u1 Z5 1)⟩,Z899,Z1653,Z2687⟩,⟨⟨(R u7 Z343 7),Z3996,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1102 u30 30) u150 150),(R u101 Z1939 101),Z2866⟩,⟨⟨Z575,Z4069,Z575,Z575⟩,(R u57 Z1245 57),Z2267,(R u128 Z3296 128)⟩,⟨⟨Z761,Z4160,Z761,Z761⟩,(R (R Z1496 u89 89) u125 125),(R u43 Z2401 43),Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3942,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z935,(R (R Z1761 u66 66) u97 97),(R u101 Z2736 101)⟩,⟨⟨(R u1 Z398 1),Z4014,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),Z2026,(R u57 Z2928 57)⟩,⟨⟨Z609,Z4099,Z609,Z609⟩,(R (R Z1336 u89 89) u122 122),Z2329,(R u128 Z3312 128)⟩,⟨Z780,Z1540,(R u128 Z2473 128),Z3666⟩⟩,⟨⟨⟨Z185,Z3960,Z185,Z185⟩,Z982,Z1860,Z2786⟩,⟨⟨Z460,Z4032,Z460,Z460⟩,Z1191,(R u57 (R u43 Z2076 43) 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z682,(R Z4120 u50 50),Z682,Z682⟩,Z1421,Z2349,Z3351⟩,⟨Z803,Z1586,Z2583,Z3821⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3978,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1050,(R u101 Z1901 101),Z2810⟩,⟨⟨(R u43 Z500 43),Z4050,(R u43 Z500 43),(R u43 Z500 43)⟩,Z1217,(R (R Z2167 u105 105) u122 122),(R u128 Z3200 128)⟩,⟨⟨(R u7 Z710 7),Z4137,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1438,Z2372,Z3445⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),Z2664,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3930,(R u65 Z26 65),(R u65 Z26 65)⟩,Z908,Z1712,Z2691⟩,⟨⟨(R u71 Z363 71),Z4000,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1114,(R u37 (R u7 Z1962 7) 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z586,Z4074,Z586,Z586⟩,(R u57 Z1253 57),(R Z2271 u107 107),(R u128 Z3300 128)⟩,⟨⟨Z768,Z4164,Z768,Z768⟩,Z1528,(R Z2430 u107 107),Z3551⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3946,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z945,Z1788,Z2755⟩,⟨⟨Z443,Z4018,Z443,Z443⟩,(R u71 Z1163 71),Z2031,(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z629,Z4105,Z629,Z629⟩,Z1341,Z2335,(R u128 Z3316 128)⟩,⟨Z788,Z1544,(R u128 Z2481 128),Z3742⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3964,(R Z189 u66 66),(R Z189 u66 66)⟩,(R (R Z995 u28 28) u148 148),Z1868,Z2793⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1196,Z2126,(R u57 Z3112 57)⟩,⟨⟨Z690,Z4124,Z690,Z690⟩,Z1425,Z2356,Z3385⟩,⟨Z809,Z1591,Z2613,Z3854⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3982,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1058,(R u37 Z1907 37),Z2817⟩,⟨⟨Z514,Z4055,Z514,Z514⟩,Z1222,(R u43 Z2188 43),(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u7 Z723 7),Z4148,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1444,Z2376,Z3470⟩,⟨Z869,Z1633,Z2674,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3934,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,Z1730,Z2698⟩,⟨⟨(R u71 Z368 71),Z4005,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1125,(R u101 (R u71 Z1988 71) 101),(R u128 Z2896 128)⟩,⟨⟨Z592,Z4078,Z592,Z592⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),(R u128 Z3304 128)⟩,⟨Z772,Z1532,Z2444,Z3635⟩⟩,⟨⟨⟨Z157,Z3951,Z157,Z157⟩,Z956,Z1818,Z2768⟩,⟨⟨Z451,Z4023,Z451,Z451⟩,(R u71 Z1172 71),Z2054,(R u57 Z3012 57)⟩,⟨⟨Z652,Z4110,Z652,Z652⟩,(R (R Z1365 u28 28) u155 155),Z2341,Z3320⟩,⟨Z795,Z1550,(R u121 (R u113 Z2523 113) 121),Z3752⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3969,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1019,(R u37 Z1875 37),Z2797⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4041,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,Z1201,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3123 57)⟩,⟨⟨Z696,Z4128,Z696,Z696⟩,Z1430,Z2362,Z3412⟩,⟨(R u1 Z817 1),Z1597,(R Z2645 u123 123),Z3896⟩⟩,⟨⟨⟨Z334,Z3987,Z334,Z334⟩,(R Z1075 u69 69),(R u37 Z1913 37),Z2832⟩,⟨⟨Z546,Z4060,Z546,Z546⟩,Z1226,(R (R (R u43 Z2195 43) u44 44) u171 171),(R (R (R Z3236 u31 31) u64 64) u191 191)⟩,⟨⟨(R u71 Z742 71),Z4152,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1469 u30 30) u31 31) u157 157),Z2382,Z3488⟩,⟨Z881,(R u128 Z1642 128),Z2678,Z3913⟩⟩⟩,⟨⟨⟨⟨Z88,Z3938,Z88,Z88⟩,Z922,Z1750,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z389 1),Z4010,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2011,(R u57 Z2921 57)⟩,⟨⟨Z596,(R Z4091 u50 50),Z596,Z596⟩,Z1326,(R Z2299 u173 173),(R u128 Z3308 128)⟩,⟨Z776,Z1536,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3647⟩⟩,⟨⟨⟨Z161,Z3956,Z161,Z161⟩,Z969,(R (R Z1842 u44 44) u164 164),(R Z2778 u50 50)⟩,⟨⟨Z455,(R Z4028 u50 50),Z455,Z455⟩,Z1183,Z2061,Z3052⟩,⟨⟨Z665,Z4114,Z665,Z665⟩,(R (R Z1390 u89 89) u123 123),Z2345,Z3324⟩,⟨Z799,Z1582,(R u113 (R Z2537 u97 97) 113),Z3810⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3974 u50 50),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1023,(R u101 Z1891 101),Z2802⟩,⟨⟨Z494,Z4046,Z494,Z494⟩,Z1210,Z2156,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z702,Z4133,Z702,Z702⟩,Z1434,Z2368,Z3424⟩,⟨(R u65 Z843 65),Z1605,Z2654,Z3900⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3992,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1082,(R u101 Z1935 101),Z2856⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4064,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1233,Z2263,(R u128 Z3292 128)⟩,⟨⟨(R u71 Z751 71),(R Z4156 u50 50),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1473 u31 31) u157 157),(R u43 Z2389 43),Z3500⟩,⟨Z892,Z1649,Z2683,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3927 u50 50),(R u1 Z6 1),(R u1 Z6 1)⟩,Z901,(R u37 (R u1 Z1666 1) 37),Z2688⟩,⟨⟨(R u7 Z344 7),Z3997,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,(R u101 Z1940 101),Z2869⟩,⟨⟨Z576,Z4070,Z576,Z576⟩,(R u57 Z1248 57),Z2268,(R u128 Z3297 128)⟩,⟨⟨Z762,Z4161,Z762,Z762⟩,(R Z1497 u125 125),Z2406,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3943,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z938,(R (R Z1763 u66 66) u97 97),(R u101 Z2742 101)⟩,⟨⟨(R u1 Z401 1),Z4015,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1145 7),Z2028,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185)⟩,⟨⟨(R Z621 u5 5),Z4101,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1337 u89 89) u122 122),Z2330,(R u128 Z3313 128)⟩,⟨Z782,Z1541,(R u128 Z2475 128),Z3668⟩⟩,⟨⟨⟨Z186,Z3961,Z186,Z186⟩,(R (R Z991 u28 28) u148 148),Z1865,Z2788⟩,⟨⟨Z461,Z4033,Z461,Z461⟩,Z1193,(R u57 (R u43 Z2080 43) 57),(R u57 Z3106 57)⟩,⟨⟨Z685,(R Z4121 u50 50),Z685,Z685⟩,Z1422,Z2351,Z3352⟩,⟨Z804,Z1588,Z2586,Z3823⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3979,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1051,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2811⟩,⟨⟨(R u43 Z503 43),Z4051,(R u43 Z503 43),(R u43 Z503 43)⟩,Z1219,(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1439,Z2373,Z3446⟩,⟨Z864,(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),Z2665,Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3931,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z913 u66 66),Z1723,Z2692⟩,⟨⟨(R u71 Z365 71),Z4001,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1121,(R u37 (R u7 Z1971 7) 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z587,Z4075,Z587,Z587⟩,(R u57 Z1254 57),(R Z2272 u107 107),(R u128 Z3301 128)⟩,⟨⟨Z769,Z4165,Z769,Z769⟩,Z1529,(R Z2433 u107 107),Z3613⟩⟩,⟨⟨⟨Z141,Z3948,Z141,Z141⟩,Z947,(R (R Z1813 u97 97) u107 107),Z2757⟩,⟨⟨Z444,Z4019,Z444,Z444⟩,(R u71 Z1167 71),Z2033,(R u57 Z3003 57)⟩,⟨⟨Z635,Z4107,Z635,Z635⟩,(R (R (R Z1362 u28 28) u31 31) u155 155),Z2336,Z3317⟩,⟨Z790,Z1545,Z2483,Z3743⟩⟩,⟨⟨⟨Z247,Z3965,Z247,Z247⟩,(R (R Z996 u28 28) u148 148),Z1869,Z2794⟩,⟨⟨Z479,Z4038,Z479,Z479⟩,Z1197,Z2135,(R u57 Z3116 57)⟩,⟨⟨Z691,Z4125,Z691,Z691⟩,Z1426,Z2358,Z3386⟩,⟨Z810,Z1592,(R (R Z2615 u49 49) u179 179),Z3866⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3983,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1060,(R u37 Z1908 37),Z2821⟩,⟨⟨Z525,Z4056,Z525,Z525⟩,Z1223,(R (R (R u43 Z2191 43) u44 44) u171 171),(R (R (R Z3233 u31 31) u64 64) u191 191)⟩,⟨⟨(R (R Z728 u31 31) u143 143),Z4149,(R (R Z728 u31 31) u143 143),(R (R Z728 u31 31) u143 143)⟩,Z1445,Z2378,Z3471⟩,⟨Z875,Z1638,Z2675,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3935,(R u1 Z43 1),(R u1 Z43 1)⟩,Z918,(R Z1735 u50 50),Z2700⟩,⟨⟨(R u71 Z369 71),Z4006,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1126,(R u101 (R u71 Z1997 71) 101),(R u128 Z2903 128)⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2285 37),(R u128 Z3305 128)⟩,⟨Z773,Z1533,Z2450,Z3641⟩⟩,⟨⟨⟨Z158,Z3953,Z158,Z158⟩,Z958,Z1819,Z2769⟩,⟨⟨Z452,Z4024,Z452,Z452⟩,(R u71 Z1175 71),Z2055,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨Z653,Z4111,Z653,Z653⟩,(R (R (R Z1366 u28 28) u31 31) u155 155),Z2342,Z3321⟩,⟨Z796,Z1552,(R u121 (R u113 Z2525 113) 121),Z3754⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3970,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1020,(R u37 Z1876 37),Z2798⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4043,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,Z1202,(R (R Z2142 u58 58) u170 170),(R u57 Z3124 57)⟩,⟨⟨Z699,Z4129,Z699,Z699⟩,Z1431,Z2365,Z3415⟩,⟨(R u1 Z819 1),Z1598,Z2647,Z3897⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3988,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1076,(R u101 Z1932 101),Z2839⟩,⟨⟨Z547,Z4061,Z547,Z547⟩,Z1227,Z2260,(R u128 Z3246 128)⟩,⟨⟨(R u71 Z745 71),(R Z4153 u50 50),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R (R Z1470 u30 30) u31 31) u157 157),(R u43 Z2383 43),Z3491⟩,⟨(R Z887 u50 50),Z1644,Z2680,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3939,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z924,Z1752,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z392 1),(R Z4011 u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1132 7),Z2022,(R u57 Z2922 57)⟩,⟨⟨Z597,Z4093,Z597,Z597⟩,Z1328,(R u101 Z2311 101),(R u128 Z3309 128)⟩,⟨Z777,Z1537,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3661⟩⟩,⟨⟨⟨Z162,Z3957,Z162,Z162⟩,Z970,(R (R Z1843 u44 44) u164 164),Z2781⟩,⟨⟨Z456,Z4029,Z456,Z456⟩,Z1184,(R u57 (R u43 Z2067 43) 57),(R u128 Z3095 128)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4115,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,(R (R Z1391 u89 89) u123 123),Z2346,Z3325⟩,⟨Z800,Z1583,(R u113 Z2570 113),Z3811⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3975,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1025,(R u101 Z1892 101),Z2806⟩,⟨⟨Z496,Z4047,Z496,Z496⟩,Z1212,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z703,(R Z4134 u50 50),Z703,Z703⟩,Z1435,Z2369,Z3425⟩,⟨(R u113 (R u65 Z847 65) 113),Z1606,Z2655,Z3901⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3993 u50 50),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1083,(R u101 Z1936 101),Z2859⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4065,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u57 Z1239 57),Z2264,(R u128 Z3293 128)⟩,⟨⟨Z754,(R Z4157 u50 50),Z754,Z754⟩,Z1487,Z2392,Z3501⟩,⟨Z894,(R u128 Z1650 128),Z2684,Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3928 u50 50),(R u1 Z15 1),(R u1 Z15 1)⟩,Z903,(R u37 (R u1 Z1672 1) 37),Z2689⟩,⟨⟨(R Z360 u136 136),Z3998,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1108,(R u101 Z1941 101),Z2875⟩,⟨⟨Z577,Z4072,Z577,Z577⟩,(R u57 Z1250 57),Z2269,(R u128 Z3298 128)⟩,⟨⟨Z764,Z4162,Z764,Z764⟩,(R (R Z1498 u89 89) u125 125),Z2412,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3944,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z940,Z1765,(R u113 (R u101 Z2745 101) 113)⟩,⟨⟨Z440,Z4016,Z440,Z440⟩,(R u7 Z1148 7),Z2029,(R u57 Z3000 57)⟩,⟨⟨(R Z625 u5 5),Z4103,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R Z1338 u89 89) u122 122),Z2332,(R u128 Z3314 128)⟩,⟨Z785,Z1542,(R u128 Z2477 128),Z3670⟩⟩,⟨⟨⟨Z187,Z3962,Z187,Z187⟩,(R (R Z992 u28 28) u148 148),Z1866,Z2790⟩,⟨⟨Z462,Z4034,Z462,Z462⟩,Z1194,Z2117,(R u57 Z3110 57)⟩,⟨⟨Z687,Z4122,Z687,Z687⟩,Z1423,Z2353,Z3382⟩,⟨Z807,Z1589,(R Z2593 u122 122),Z3824⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3980,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1054,Z1905,Z2813⟩,⟨⟨(R u43 Z509 43),Z4053,(R u43 Z509 43),(R u43 Z509 43)⟩,Z1220,(R u43 Z2183 43),Z3211⟩,⟨⟨(R u7 Z716 7),Z4139,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1440,Z2374,Z3449⟩,⟨Z865,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2666,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3932,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z914 u66 66),Z1725,Z2693⟩,⟨⟨(R u71 Z366 71),Z4002,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1123,(R u37 (R u7 Z1973 7) 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z588,Z4076,Z588,Z588⟩,Z1288,(R Z2273 u107 107),(R u128 Z3302 128)⟩,⟨⟨Z770,Z4166,Z770,Z770⟩,Z1530,Z2435,Z3632⟩⟩,⟨⟨⟨Z155,Z3949,Z155,Z155⟩,Z948,(R Z1814 u97 97),Z2762⟩,⟨⟨Z446,Z4020,Z446,Z446⟩,(R u71 Z1169 71),Z2034,(R u57 Z3010 57)⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4108 u50 50),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R (R Z1363 u28 28) u31 31) u155 155),Z2339,Z3318⟩,⟨Z791,Z1546,(R u121 (R u113 Z2516 113) 121),Z3746⟩⟩,⟨⟨⟨Z287,Z3966,Z287,Z287⟩,Z1017,Z1870,Z2795⟩,⟨⟨Z482,Z4039,Z482,Z482⟩,Z1199,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57)⟩,⟨⟨Z693,Z4126,Z693,Z693⟩,Z1428,Z2359,Z3388⟩,⟨Z811,Z1594,(R (R Z2616 u49 49) u179 179),Z3868⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3984,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1067,(R u37 Z1910 37),Z2824⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4058,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1224,(R (R (R u43 Z2193 43) u44 44) u171 171),(R (R (R Z3234 u31 31) u64 64) u191 191)⟩,⟨⟨(R u71 Z733 71),Z4150,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1446,Z2380,Z3472⟩,⟨Z876,(R u128 Z1639 128),Z2676,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3936,(R u1 Z44 1),(R u1 Z44 1)⟩,Z919,(R Z1737 u50 50),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z370 71),Z4007,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1127,(R u101 (R u71 Z1999 71) 101),Z2908⟩,⟨⟨Z594,Z4085,Z594,Z594⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2291 37),(R u128 Z3306 128)⟩,⟨Z774,Z1534,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨Z159,(R Z3954 u50 50),Z159,Z159⟩,Z961,Z1830,Z2773⟩,⟨⟨Z453,Z4025,Z453,Z453⟩,Z1177,Z2056,(R u57 Z3014 57)⟩,⟨⟨Z656,Z4112,Z656,Z656⟩,(R Z1388 u89 89),Z2343,Z3322⟩,⟨Z797,Z1580,(R u121 (R u113 Z2529 113) 121),Z3756⟩⟩,⟨⟨⟨(R u7 Z303 7),Z3971,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1021,(R u37 (R Z1888 u5 5) 37),Z2799⟩,⟨⟨(R (R Z491 u66 66) u73 73),(R Z4044 u50 50),(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,Z1205,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3158⟩,⟨⟨Z700,Z4130,Z700,Z700⟩,Z1432,Z2366,Z3417⟩,⟨(R u1 Z823 1),Z1603,Z2652,Z3898⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3989,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1077,(R u101 Z1933 101),Z2850⟩,⟨⟨Z557,Z4062,Z557,Z557⟩,Z1228,Z2261,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z746 71),(R Z4154 u50 50),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1471 u30 30) u31 31) u157 157),Z2385,Z3495⟩,⟨(R Z889 u50 50),(R u128 Z1645 128),Z2681,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3940,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z926,Z1755,(R (R Z2722 u49 49) u181 181)⟩,⟨⟨(R u1 Z395 1),Z4012,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1135 7),Z2023,(R u57 Z2924 57)⟩,⟨⟨Z598,Z4095,Z598,Z598⟩,Z1331,(R u101 Z2317 101),(R u128 Z3310 128)⟩,⟨Z778,Z1538,(R u128 Z2464 128),Z3663⟩⟩,⟨⟨⟨Z163,Z3958,Z163,Z163⟩,Z971,(R (R Z1844 u44 44) u164 164),Z2783⟩,⟨⟨Z457,Z4030,Z457,Z457⟩,Z1187,(R u57 Z2070 57),(R u128 Z3096 128)⟩,⟨⟨(R Z674 u142 142),Z4118,(R Z674 u142 142),(R Z674 u142 142)⟩,(R Z1392 u123 123),Z2347,Z3327⟩,⟨Z801,Z1584,(R u113 Z2577 113),Z3816⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3976,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1028,(R u101 Z1895 101),Z2807⟩,⟨⟨(R u43 Z497 43),Z4048,(R u43 Z497 43),(R u43 Z497 43)⟩,Z1213,(R Z2165 u105 105),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z704,Z4135,Z704,Z704⟩,Z1436,Z2370,Z3427⟩,⟨(R u65 Z849 65),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),Z2656,Z3902⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3994,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1097 u30 30) u150 150),(R u101 Z1937 101),Z2862⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4067,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R u57 Z1242 57),Z2265,(R u128 Z3294 128)⟩,⟨⟨Z758,Z4158,Z758,Z758⟩,(R Z1494 u89 89),(R u43 Z2394 43),Z3505⟩,⟨Z895,(R u128 Z1651 128),Z2685,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3929,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z905,(R u37 (R u1 Z1677 1) 37),Z2690⟩,⟨⟨(R u71 Z362 71),Z3999,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,Z1958,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z581,(R Z4073 u50 50),Z581,Z581⟩,(R u57 Z1251 57),(R Z2270 u107 107),(R u128 Z3299 128)⟩,⟨⟨Z765,Z4163,Z765,Z765⟩,Z1527,Z2424,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3945,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z943,(R u43 Z1773 43),Z2753⟩,⟨⟨Z441,Z4017,Z441,Z441⟩,(R u71 Z1161 71),Z2030,(R u57 Z3001 57)⟩,⟨⟨Z628,Z4104,Z628,Z628⟩,(R (R Z1339 u89 89) u122 122),Z2333,(R u128 Z3315 128)⟩,⟨Z787,Z1543,(R u128 Z2480 128),Z3689⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3963,(R Z188 u66 66),(R Z188 u66 66)⟩,(R (R Z994 u28 28) u148 148),Z1867,Z2792⟩,⟨⟨Z465,Z4035,Z465,Z465⟩,Z1195,Z2124,(R u57 Z3111 57)⟩,⟨⟨Z689,Z4123,Z689,Z689⟩,Z1424,Z2354,Z3384⟩,⟨Z808,Z1590,Z2594,Z3825⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3981,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1056,(R u37 Z1906 37),Z2815⟩,⟨⟨(R u43 Z512 43),Z4054,(R u43 Z512 43),(R u43 Z512 43)⟩,Z1221,(R u43 Z2187 43),Z3225⟩,⟨⟨(R u7 Z720 7),(R Z4147 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1442,Z2375,Z3469⟩,⟨Z866,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2667,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3933,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z915 u66 66),Z1727,Z2696⟩,⟨⟨(R u71 Z367 71),Z4003,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1124,(R u37 (R u7 Z1974 7) 37),(R u128 Z2894 128)⟩,⟨⟨Z591,Z4077,Z591,Z591⟩,Z1296,Z2276,(R u128 Z3303 128)⟩,⟨⟨Z771,Z4167,Z771,Z771⟩,Z1531,Z2439,Z3633⟩⟩,⟨⟨⟨Z156,Z3950,Z156,Z156⟩,Z952,(R (R Z1817 u97 97) u107 107),Z2767⟩,⟨⟨Z450,Z4022,Z450,Z450⟩,(R u71 Z1171 71),Z2048,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4109,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R (R Z1364 u28 28) u31 31) u155 155),Z2340,Z3319⟩,⟨Z794,Z1549,(R u121 (R u113 Z2519 113) 121),Z3749⟩⟩,⟨⟨⟨Z293,Z3968,Z293,Z293⟩,Z1018,(R u37 Z1874 37),Z2796⟩,⟨⟨Z485,Z4040,Z485,Z485⟩,Z1200,(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨Z694,Z4127,Z694,Z694⟩,Z1429,Z2361,Z3390⟩,⟨(R u1 Z814 1),Z1595,(R (R Z2618 u49 49) u179 179),Z3895⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3985,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2829⟩,⟨⟨(R (R Z545 u73 73) u107 107),(R Z4059 u50 50),(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,Z1225,(R (R (R u43 Z2194 43) u44 44) u171 171),(R (R (R Z3235 u31 31) u64 64) u191 191)⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1447,Z2381,Z3475⟩,⟨Z878,(R u128 Z1641 128),Z2677,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3937,(R u1 Z45 1),(R u1 Z45 1)⟩,Z921,Z1749,(R u37 Z2710 37)⟩,⟨⟨Z386,Z4008,Z386,Z386⟩,Z1128,(R u101 (R u71 Z2000 71) 101),(R u57 Z2919 57)⟩,⟨⟨Z595,Z4089,Z595,Z595⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2294 37),(R u128 Z3307 128)⟩,⟨Z775,Z1535,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨Z160,Z3955,Z160,Z160⟩,Z966,(R (R Z1839 u44 44) u164 164),(R Z2776 u50 50)⟩,⟨⟨Z454,Z4027,Z454,Z454⟩,Z1182,Z2060,(R u57 (R u43 Z3015 43) 57)⟩,⟨⟨Z659,Z4113,Z659,Z659⟩,(R (R Z1389 u89 89) u123 123),Z2344,Z3323⟩,⟨Z798,Z1581,(R u121 (R u113 Z2532 113) 121),Z3757⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3973,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1022,(R u101 Z1889 101),Z2800⟩,⟨⟨Z493,Z4045,Z493,Z493⟩,Z1209,Z2154,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z701,Z4131,Z701,Z701⟩,Z1433,Z2367,Z3420⟩,⟨(R u65 Z840 65),Z1604,Z2653,Z3899⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3990,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1080,(R u101 Z1934 101),Z2855⟩,⟨⟨(R (R Z567 u28 28) u140 140),Z4063,(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1232,Z2262,(R u128 Z3291 128)⟩,⟨⟨(R u71 Z748 71),(R Z4155 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1472 u30 30) u157 157),(R u43 Z2388 43),Z3496⟩,⟨Z891,(R u128 Z1647 128),Z2682,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z932,(R (R Z1760 u66 66) u97 97),(R u113 (R u101 Z2732 101) 113)⟩,⟨⟨(R u1 Z396 1),Z4013,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1139 7),Z2025,(R u57 Z2925 57)⟩,⟨⟨Z599,Z4097,Z599,Z599⟩,(R Z1335 u89 89),(R (R Z2325 u105 105) u125 125),(R u128 Z3311 128)⟩,⟨Z779,Z1539,(R u128 Z2471 128),Z3665⟩⟩,⟨⟨⟨Z184,Z3959,Z184,Z184⟩,Z976,Z1857,Z2784⟩,⟨⟨Z459,Z4031,Z459,Z459⟩,Z1189,(R u57 Z2074 57),(R u128 Z3097 128)⟩,⟨⟨(R (R Z676 u30 30) u142 142),Z4119,(R (R Z676 u30 30) u142 142),(R (R Z676 u30 30) u142 142)⟩,(R (R Z1393 u89 89) u123 123),Z2348,Z3328⟩,⟨Z802,Z1585,Z2579,Z3820⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3977,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),(R u101 Z1896 101),Z2808⟩,⟨⟨Z499,Z4049,Z499,Z499⟩,Z1215,(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨(R u7 Z707 7),Z4136,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1437,Z2371,Z3443⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),Z2657,Z3903⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3995,(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1098 u30 30) u150 150),(R u101 Z1938 101),Z2863⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4068,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u57 Z1244 57),Z2266,(R u128 Z3295 128)⟩,⟨⟨Z759,Z4159,Z759,Z759⟩,(R (R Z1495 u89 89) u125 125),Z2398,Z3506⟩,⟨Z897,(R u128 Z1652 128),Z2686,Z3925⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
