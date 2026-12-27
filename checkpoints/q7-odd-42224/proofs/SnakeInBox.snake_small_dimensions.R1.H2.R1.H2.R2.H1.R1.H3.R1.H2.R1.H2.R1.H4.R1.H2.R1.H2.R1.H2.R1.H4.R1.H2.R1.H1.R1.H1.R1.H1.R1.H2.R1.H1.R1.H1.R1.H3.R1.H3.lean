import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2295014 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12282388627) (lf 2023603) (lf 1736911)) (node (lf 12013707411) (lf 35738356244527) (lf 3162371) (lf 12013707411)) (node (lf 8117414157133615890572) (lf 1794243) (lf 3375473) (lf 8117414157133615890572)) (node (lf 1351817) (lf 8523604059) (lf 10469531676) (lf 1351817))) (node (node (lf 13221601413) (lf 93696104730989123407855638) (lf 16577650871) (lf 17046683750)) (node (lf 99516071190661) (lf 105015911309471) (lf 3293455) (lf 99516071190661)) (node (lf 1318945) (lf 909391) (lf 3473789) (lf 1318945)) (node (lf 11068532859376786292772) (lf 13208400242012121219110) (lf 138550008840236) (lf 11068532859376786292772))) (node (node (lf 24740957921293) (lf 138001528610971) (lf 16846250171) (lf 24740957921293)) (node (lf 118209782210711) (lf 1441187619047604256) (lf 3408183) (lf 118209782210711)) (node (lf 11476967587) (lf 1108007568553951430) (lf 12483354682) (lf 11476967587)) (node (lf 11879702699) (lf 139104127639725) (lf 14362787894) (lf 11879702699))) (node (node (lf 1695919) (lf 139100906021037) (lf 2089087) (lf 1695919)) (node (lf 102814874558611) (lf 1613893) (lf 3162463) (lf 102814874558611)) (node (lf 12148056197) (lf 8389369933) (lf 12215058486) (lf 12148056197)) (node (lf 11879686289) (lf 202317522370608) (lf 13893107776) (lf 11879686289)))) (node (node (node (lf 1597573) (lf 31339638464533) (lf 1859795) (lf 16912449615)) (node (lf 29139004465171) (lf 35738356211743) (lf 3293443) (lf 29139004465171)) (node (lf 4228112411) (lf 5167947789) (lf 3482023) (lf 4228112411)) (node (lf 32438747504683) (lf 140202699579551) (lf 14362574876) (lf 32438747504683))) (node (node (lf 7231862348606289805445) (lf 105015642742935) (lf 8523849851) (lf 7231862348606289805445)) (node (lf 117108525670533) (lf 140200551833775) (lf 3522845) (lf 117108525670533)) (node (lf 4362346525) (lf 1728595) (lf 3383707) (lf 4362346525)) (node (lf 103915460059301) (lf 7449960491) (lf 105565196386356) (lf 103915460059301))) (node (node (lf 112711552868493) (lf 9224227824150620029082) (lf 208915598884972) (lf 112711552868493)) (node (lf 84122774184073) (lf 869299194305052832) (lf 3391803) (lf 84122774184073)) (node (lf 15235080355) (lf 6241869907) (lf 1695879) (lf 15235080355)) (node (lf 16040452267) (lf 130307833036972) (lf 105565599039546) (lf 16040452267))) (node (node (lf 10805715081) (lf 139101174472885) (lf 14093884496544365527102) (lf 10805715081)) (node (lf 981886983952629915) (lf 116561924366530) (lf 3490145) (lf 981886983952629915)) (node (lf 56628540203047) (lf 121510733455517) (lf 1597592) (lf 56628540203047)) (node (lf 3691421747) (lf 1007735) (lf 138551351017536) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 1387139475112755220) (lf 2023543) (lf 1753300)) (node (lf 99516071190675) (lf 106115691405495) (lf 3547567) (lf 99516071190675)) (node (lf 10805829783) (lf 15906480325) (lf 3252619) (lf 10805829783)) (node (lf 102815948431523) (lf 843875) (lf 98967589650476) (lf 102815948431523))) (node (node (lf 1122439) (lf 1107986125593821334) (lf 8523833403) (lf 1122439)) (node (lf 1237015) (lf 9371810785588751483038) (lf 3309867) (lf 1237015)) (node (lf 106113677910169) (lf 14698602707) (lf 1245319) (lf 106113677910169)) (node (lf 8707709976289488486564) (lf 1941613) (lf 14362771508) (lf 8707709976289488486564))) (node (node (lf 9961593105864873607174) (lf 106115557187765) (lf 141304224768237) (lf 9961593105864873607174)) (node (lf 87971199107220) (lf 1153027620096835744) (lf 3408193) (lf 87971199107220)) (node (lf 3557138469) (lf 14967087323) (lf 835591) (lf 3557138469)) (node (lf 1450033) (lf 8523735143) (lf 13893058618) (lf 1450033))) (node (node (lf 1204243) (lf 139100905971885) (lf 9445881521099734106334) (lf 1204243)) (node (lf 88521223397525) (lf 113263053914246) (lf 3424613) (lf 88521223397525)) (node (lf 12282290339) (lf 139103053717661) (lf 1245286) (lf 12282290339)) (node (lf 3959873587) (lf 1007699) (lf 1736899) (lf 3959873587)))) (node (node (node (lf 4630814725) (lf 846776247694688404) (lf 2089207) (lf 1753190)) (node (lf 117110136283283) (lf 106115691372703) (lf 3244301) (lf 117110136283283)) (node (lf 14966579355) (lf 15906480269) (lf 3375485) (lf 14966579355)) (node (lf 129205167022243) (lf 195720318304324) (lf 13087637548) (lf 129205167022243))) (node (node (lf 9731907717) (lf 11585104751532957909034) (lf 16980598971) (lf 9731907717)) (node (lf 118207768879251) (lf 35738356162593) (lf 3424565) (lf 118207768879251)) (node (lf 106113677861009) (lf 120960574963860) (lf 11543830572) (lf 106113677861009)) (node (lf 8707709976289488437388) (lf 8389501005) (lf 102266795671606) (lf 8707709976289488437388))) (node (node (lf 1302663) (lf 103916399665325) (lf 1153060609606910140) (lf 1302663)) (node (lf 32437673631771) (lf 1614019) (lf 3547567) (lf 32437673631771)) (node (lf 12148056227) (lf 14967070875) (lf 17046757502) (lf 12148056227)) (node (lf 11879702701) (lf 139654017663182) (lf 138550948364346) (lf 11879702701))) (node (node (lf 1812127763) (lf 9298010295745849426076) (lf 141304359002305) (lf 1812127763)) (node (lf 121508719763613) (lf 1679555) (lf 3408231) (lf 121508719763613)) (node (lf 1368229) (lf 1135028616763703452) (lf 98966515908636) (lf 1368229)) (node (lf 12148170915) (lf 13651140118577370775602) (lf 1597542) (lf 12148170915))))) (node (node (node (node (lf 1106053) (lf 12550824099) (lf 2056419) (lf 1753167)) (node (lf 10403111059) (lf 35738356244511) (lf 3195139) (lf 10403111059)) (node (lf 1302559) (lf 1925315) (lf 3408241) (lf 1302559)) (node (lf 1450121) (lf 8523603999) (lf 13087506460) (lf 1450121))) (node (node (lf 11074183301) (lf 93696104703966975552176150) (lf 2105591) (lf 139654889193596)) (node (lf 117108257235077) (lf 140200551866551) (lf 3178773) (lf 117108257235077)) (node (lf 35736342749213) (lf 1695943) (lf 3506557) (lf 35736342749213)) (node (lf 11068532859376786243596) (lf 13208400238163494748198) (lf 139649520484396) (lf 11068532859376786243596))) (node (node (lf 9887797121270329483268) (lf 138001260044443) (lf 16846119099) (lf 9887797121270329483268)) (node (lf 6715326495144419672198) (lf 1441187618644951072) (lf 3424567) (lf 6715326495144419672198)) (node (lf 15235063971) (lf 999917328870719638) (lf 12886007872) (lf 15235063971)) (node (lf 12819243183) (lf 139104127393965) (lf 12214648886) (lf 12819243183))) (node (node (lf 927837191354318982) (lf 139100906021021) (lf 14093884496544902529118) (lf 927837191354318982)) (node (lf 120409073885339) (lf 630853) (lf 3277151) (lf 120409073885339)) (node (lf 99517413499013) (lf 8389369885) (lf 12483493946) (lf 99517413499013)) (node (lf 106114751766673) (lf 202317522370608) (lf 14228652096) (lf 106114751766673)))) (node (node (node (lf 1204359) (lf 1387139475112869924) (lf 1859763) (lf 16913129596)) (node (lf 29139004465157) (lf 69823350956087) (lf 3326211) (lf 29139004465157)) (node (lf 6375596059) (lf 7315628109) (lf 3539313) (lf 6375596059)) (node (lf 58827831877675) (lf 1004422578034032798) (lf 10469818396) (lf 58827831877675))) (node (node (lf 188423) (lf 855784546461073558) (lf 8389615723) (lf 188423)) (node (lf 117110136348821) (lf 140200551833759) (lf 3326245) (lf 117110136348821)) (node (lf 4362346513) (lf 14430150867) (lf 3441023) (lf 4362346513)) (node (lf 130303739125925) (lf 15906726059) (lf 12080144436) (lf 130303739125925))) (node (node (lf 95118293049477) (lf 9224227824150619963546) (lf 208915598884956) (lf 95118293049477)) (node (lf 88520954929289) (lf 1153027620231151792) (lf 3440955) (lf 88520954929289)) (node (lf 8338730055520019054755) (lf 6241869851) (lf 1736711) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 138554371571884) (lf 12482797626) (lf 12819226791))) (node (node (lf 11879587985) (lf 106115557073053) (lf 14093884494345342271550) (lf 11879587985)) (node (lf 1286173) (lf 112163408068740) (lf 3514795) (lf 1286173)) (node (lf 10846928735012479320070) (lf 139103053766813) (lf 1245263) (lf 10846928735012479320070)) (node (lf 3959857203) (lf 974947) (lf 139650862661696) (lf 3959857203)))) (node (node (node (lf 1597603) (lf 103366241173668) (lf 8523800679) (lf 1736806)) (node (lf 117108257235091) (lf 106115691405487) (lf 3383707) (lf 117108257235091)) (node (lf 12819112095) (lf 13758931085) (lf 3449251) (lf 12819112095)) (node (lf 129205167038635) (lf 876643) (lf 100067101294636) (lf 129205167038635))) (node (node (lf 1237127) (lf 1107989974220062870) (lf 17114833147) (lf 1237127)) (node (lf 30238650327059) (lf 9371810785588483047582) (lf 3522861) (lf 30238650327059)) (node (lf 88521223381137) (lf 14430134419) (lf 10469212167) (lf 88521223381137)) (node (lf 8707655931444491223180) (lf 8389501035) (lf 12080431156) (lf 8707655931444491223180))) (node (node (lf 1187975) (lf 106115557187757) (lf 141304224768221) (lf 1187975)) (node (lf 84122707067016) (lf 565315) (lf 3440961) (lf 84122707067016)) (node (lf 3557072901) (lf 14832853203) (lf 1106022) (lf 3557072901)) (node (lf 4362477615) (lf 7449927727) (lf 14228602938) (lf 4362477615))) (node (node (lf 1543675923) (lf 139100905971869) (lf 9445881521099734106302) (lf 1543675923)) (node (lf 88521223397517) (lf 581701) (lf 3457381) (lf 88521223397517)) (node (lf 12282355879) (lf 139103053652125) (lf 16912679036) (lf 12282355879)) (node (lf 3691405331) (lf 1007667) (lf 1753155) (lf 3691405331)))) (node (node (node (lf 10000343173) (lf 103366241058964) (lf 2023639) (lf 16913186940)) (node (lf 86321931657349) (lf 140200686117039) (lf 3211535) (lf 86321931657349)) (node (lf 12819095703) (lf 8707854109071898083468) (lf 3391869) (lf 12819095703)) (node (lf 1053937981860438178) (lf 195720318304292) (lf 14228488236) (lf 1053937981860438178))) (node (node (lf 10268778629) (lf 11585104751532957909018) (lf 17114816747) (lf 10268778629)) (node (lf 100615985504407) (lf 35737953509409) (lf 3473717) (lf 100615985504407)) (node (lf 864779649745649808) (lf 117112082825364) (lf 12214255623) (lf 864779649745649808)) (node (lf 7449485359) (lf 8389500973) (lf 105565330604086) (lf 7449485359))) (node (node (lf 1433735) (lf 103916399665309) (lf 1153060609606779068) (lf 1433735)) (node (lf 50031738724379) (lf 1630403) (lf 3195211) (lf 50031738724379)) (node (lf 99517413499043) (lf 1810525) (lf 10470227996) (lf 99517413499043)) (node (lf 106114751783085) (lf 131407344681134) (lf 139650460008506) (lf 106114751783085))) (node (node (lf 5570256915) (lf 9298023808193998979228) (lf 17249067201) (lf 5570256915)) (node (lf 6936696433977169445004) (lf 1794253) (lf 3424615) (lf 6936696433977169445004)) (node (lf 11879637129) (lf 1135028616763637916) (lf 100066027552796) (lf 11879637129)) (node (lf 12148170899) (lf 2056439) (lf 16912449603) (lf 12148170899))))) (node (node (node (node (lf 1204357) (lf 12550824083) (lf 2056403) (lf 1753295)) (node (lf 7748434236364146507923) (lf 69823350956091) (lf 3227907) (lf 7748434236364146507923)) (node (lf 2214846491) (lf 1925339) (lf 3441009) (lf 2214846491)) (node (lf 96768164659336) (lf 12913288357382577569822) (lf 10469629980) (lf 96768164659336))) (node (node (lf 13221666949) (lf 93696104730988573316399126) (lf 2097398) (lf 13221666949)) (node (lf 117110136316053) (lf 140200551866543) (lf 3211543) (lf 117110136316053)) (node (lf 4362346527) (lf 1827023) (lf 3539325) (lf 4362346527)) (node (lf 97318390292645) (lf 7449960547) (lf 100067638165556) (lf 97318390292645))) (node (node (lf 95117487743109) (lf 7010609527555859234970) (lf 2072701) (lf 95117487743109)) (node (lf 7895918115861830975622) (lf 106115691421873) (lf 3522871) (lf 7895918115861830975622)) (node (lf 11476983971) (lf 1108003719927611542) (lf 1597575) (lf 11476983971)) (node (lf 11745452199) (lf 138554371817676) (lf 138550679928886) (lf 11745452199))) (node (node (lf 9731940489) (lf 106115557138605) (lf 14093884496544902529086) (lf 9731940489)) (node (lf 120409073868947) (lf 565253) (lf 3318163) (lf 120409073868947)) (node (lf 810742502000967812) (lf 68725718491165) (lf 12886147136) (lf 810742502000967812)) (node (lf 12953460881) (lf 24696963120) (lf 14362869824) (lf 12953460881)))) (node (node (node (lf 1335431) (lf 1387139475112869908) (lf 1728691) (lf 17046683727)) (node (lf 1243008891726479364) (lf 69823216705591) (lf 3416479) (lf 1243008891726479364)) (node (lf 6375858207) (lf 14027432133) (lf 3359091) (lf 6375858207)) (node (lf 10994736874783114616866) (lf 1144036915530023070) (lf 138548935098396) (lf 10994736874783114616866))) (node (node (lf 319495) (lf 1107989974220161190) (lf 8389615707) (lf 319495)) (node (lf 117110136283269) (lf 9371810785588751548590) (lf 3227943) (lf 117110136283269)) (node (lf 88521357631641) (lf 14698586323) (lf 3539327) (lf 88521357631641)) (node (lf 130303739076749) (lf 16040943787) (lf 12080242740) (lf 130303739076749))) (node (node (lf 112711552966797) (lf 9224218816401005428890) (lf 1711436586065690716) (lf 112711552966797)) (node (lf 88520954912905) (lf 1153027620231151776) (lf 3350935) (lf 88520954912905)) (node (lf 1351717) (lf 6376087579) (lf 1736839) (lf 1351717)) (node (lf 16040583343) (lf 1957999) (lf 13087752250) (lf 16040583343))) (node (node (lf 14027071633) (lf 139101174472877) (lf 141304358985951) (lf 14027071633)) (node (lf 10478164982626875818004) (lf 116561454579844) (lf 3539297) (lf 10478164982626875818004)) (node (lf 10847144907794593103878) (lf 139103053717709) (lf 1736856) (lf 10847144907794593103878)) (node (lf 3557187619) (lf 974899) (lf 1597519) (lf 3557187619)))) (node (node (node (lf 873787397950718084) (lf 103366241173652) (lf 8523800631) (lf 16913170556)) (node (lf 99516339626131) (lf 106115691405471) (lf 3178765) (lf 99516339626131)) (node (lf 10671579287) (lf 15906611405) (lf 3187075) (lf 10671579287)) (node (lf 102816082649251) (lf 15772442787) (lf 102266124582956) (lf 102816082649251))) (node (node (lf 1368199) (lf 35737953558581) (lf 16980599019) (lf 1368199)) (node (lf 1252017190627065862) (lf 1581121) (lf 3375413) (lf 1252017190627065862)) (node (lf 106113677893785) (lf 121510330785989) (lf 10470088732) (lf 106113677893785)) (node (lf 8707709976289488486540) (lf 1024109) (lf 138550545711156) (lf 8707709976289488486540))) (node (node (lf 1302673) (lf 106115557187741) (lf 141304224768189) (lf 1302673)) (node (lf 87971199107208) (lf 680003) (lf 3473729) (lf 87971199107208)) (node (lf 10773132750418740527108) (lf 14832853147) (lf 16912449543) (lf 10773132750418740527108)) (node (lf 4362477613) (lf 110621361574202983892762670) (lf 14362820666) (lf 4362477613))) (node (node (lf 1812111379) (lf 139100905906333) (lf 9408965512754617893054) (lf 1812111379)) (node (lf 121506840682651) (lf 12175328519692063703106) (lf 3539301) (lf 121506840682651)) (node (lf 819750800901554310) (lf 1135028616763703500) (lf 17046896766) (lf 819750800901554310)) (node (lf 12282405043) (lf 811059) (lf 1753283) (lf 12282405043)))) (node (node (node (lf 11074084997) (lf 1499191) (lf 2023607) (lf 17047404670)) (node (lf 99516339658901) (lf 140200686117023) (lf 3244303) (lf 99516339658901)) (node (lf 14966579351) (lf 647239) (lf 3416479) (lf 14966579351)) (node (lf 1053944579064422562) (lf 195720318058532) (lf 14362705964) (lf 1053944579064422562))) (node (node (lf 10268844169) (lf 11585104749883086422042) (lf 17114816731) (lf 10268844169)) (node (lf 118208171548823) (lf 1441187619047669808) (lf 3522869) (lf 118208171548823)) (node (lf 2617548835) (lf 990909030104334484) (lf 12214919222) (lf 2617548835)) (node (lf 7449468967) (lf 8389500973) (lf 13087719478) (lf 7449468967))) (node (node (lf 1433759) (lf 139100906021045) (lf 1139548160517701820) (lf 1433759)) (node (lf 10404368998033204142098) (lf 1728707) (lf 3244363) (lf 10404368998033204142098)) (node (lf 12148121765) (lf 8389369947) (lf 11543969836) (lf 12148121765)) (node (lf 12953460911) (lf 139654017433774) (lf 13087801408) (lf 12953460911))) (node (node (lf 10134659219) (lf 1564735) (lf 17249050817) (lf 10134659219)) (node (lf 8117414157133615939732) (lf 1925325) (lf 3285391) (lf 8117414157133615939732)) (node (lf 1450151) (lf 1135028616360984732) (lf 102265050841116) (lf 1450151)) (node (lf 12550856883) (lf 2023651) (lf 16913031292) (lf 12550856883))))) (node (node (node (node (lf 1335429) (lf 1482805) (lf 2056371) (lf 835663)) (node (lf 1220629) (lf 35738356211759) (lf 3252619) (lf 1220629)) (node (lf 2080595991) (lf 1053962173398220994) (lf 3457393) (lf 2080595991)) (node (lf 1400875) (lf 140202699612375) (lf 14228357148) (lf 1400875))) (node (node (lf 13221798021) (lf 100617327796375) (lf 2056315) (lf 13221798021)) (node (lf 99516339626117) (lf 140200551866527) (lf 3195163) (lf 99516339626117)) (node (lf 35736342732817) (lf 1958095) (lf 3359103) (lf 35736342732817)) (node (lf 103915728511147) (lf 8255299691) (lf 102266661453876) (lf 103915728511147))) (node (node (lf 95118293082253) (lf 9224227824150620029098) (lf 1711436586065690716) (lf 95118293082253)) (node (lf 7896026205551422750854) (lf 141300197744817) (lf 3359035) (lf 7896026205551422750854)) (node (lf 12013854883) (lf 1108007568553853078) (lf 1105999) (lf 12013854883)) (node (lf 12819226795) (lf 138554371817644) (lf 139650191573046) (lf 12819226795))) (node (node (lf 10805715085) (lf 106115557138589) (lf 14093884496544902398014) (lf 10805715085)) (node (lf 981871590655615122) (lf 117111747289221) (lf 3408225) (lf 981871590655615122)) (node (lf 1368103) (lf 139103053766869) (lf 1245251) (lf 1368103)) (node (lf 1466419) (lf 24696946736) (lf 12885737536) (lf 1466419)))) (node (node (node (lf 1335443) (lf 1387137825643986964) (lf 1126035161941164210) (lf 17047347326)) (node (lf 86321931657363) (lf 69823216705567) (lf 3449251) (lf 86321931657363)) (node (lf 10805829787) (lf 14832738501) (lf 3424627) (lf 10805829787)) (node (lf 102816082665643) (lf 193520355475488) (lf 139648446742556) (lf 102816082665643))) (node (node (lf 581639) (lf 1107989974220161174) (lf 8389615675) (lf 581639)) (node (lf 6641530511650192507012) (lf 9371810785588751548574) (lf 3195179) (lf 6641530511650192507012)) (node (lf 106113677910173) (lf 14295916691) (lf 1245191) (lf 106113677910173)) (node (lf 6936768500368374268044) (lf 9224444023324234498218) (lf 14228553780) (lf 6936768500368374268044))) (node (node (lf 918820095555379332) (lf 9224227823600260169882) (lf 208915598770268) (lf 918820095555379332)) (node (lf 720660063086346376) (lf 1153027620231053472) (lf 3375425) (lf 720660063086346376)) (node (lf 3557072931) (lf 6107586587) (lf 1753223) (lf 3557072931)) (node (lf 8781505959783715651750) (lf 7449960551) (lf 12482895930) (lf 8781505959783715651750))) (node (node (lf 7674638256168252833928) (lf 103915996946589) (lf 141304358756543) (lf 7674638256168252833928)) (node (lf 10478164982626875768844) (lf 1630279) (lf 3391845) (lf 10478164982626875768844)) (node (lf 11745419427) (lf 121510330736797) (lf 1753240) (lf 11745419427)) (node (lf 3557187603) (lf 1007715) (lf 1736771) (lf 3557187603)))) (node (node (node (lf 2483200005) (lf 99517749035156) (lf 7986798647) (lf 17047388286)) (node (lf 117108525670547) (lf 106115691372719) (lf 3195149) (lf 117108525670547)) (node (lf 12819095707) (lf 14832738445) (lf 3219847) (lf 12819095707)) (node (lf 129205167055019) (lf 128658095751330) (lf 105564659515436) (lf 129205167055019))) (node (node (lf 1630343) (lf 1531963) (lf 16980599003) (lf 1630343)) (node (lf 100615582834835) (lf 35738356228145) (lf 3391797) (lf 100615582834835)) (node (lf 106113677893777) (lf 120960574963908) (lf 11543085063) (lf 106113677893777)) (node (lf 8707709974640019669132) (lf 892973) (lf 139650057355316) (lf 8707709974640019669132))) (node (node (lf 1433745) (lf 139101174472891) (lf 141304224522429) (lf 1433745)) (node (lf 87971199090824) (lf 811075) (lf 3522881) (lf 87971199090824)) (node (lf 11611185315) (lf 14967070931) (lf 16912539772) (lf 11611185315)) (node (lf 4362477585) (lf 140203773485231) (lf 12483084346) (lf 4362477585))) (node (node (lf 5570207763) (lf 9298023808194401632412) (lf 17249067261) (lf 5570207763)) (node (lf 121506572230805) (lf 1695949) (lf 3359079) (lf 121506572230805)) (node (lf 11208532105) (lf 995415378645057692) (lf 94568469331996) (lf 11208532105)) (node (lf 12550840499) (lf 679987) (lf 835651) (lf 12550840499)))) (node (node (node (lf 13221568645) (lf 93696104730989123407855654) (lf 17114783927) (lf 16912449638)) (node (lf 117108525703317) (lf 105015911309487) (lf 3260687) (lf 117108525703317)) (node (lf 14966841503) (lf 778319) (lf 3441021) (lf 14966841503)) (node (lf 1417261) (lf 13208400242012121219142) (lf 11543560236) (lf 1417261))) (node (node (lf 684626317392527492) (lf 105015911211163) (lf 17114816699) (lf 684626317392527492)) (node (lf 118209782161559) (lf 1441187619047669792) (lf 3359031) (lf 118209782161559)) (node (lf 2885984291) (lf 120960574849172) (lf 12482723847) (lf 2885984291)) (node (lf 7449600047) (lf 7315497005) (lf 14228570166) (lf 7449600047))) (node (node (lf 1695903) (lf 103916399599773) (lf 1153060608667254972) (lf 1695903)) (node (lf 102815008792731) (lf 1859779) (lf 3342667) (lf 102815008792731)) (node (lf 11611185285) (lf 68725718605853) (lf 12080840756) (lf 11611185285)) (node (lf 12953460909) (lf 24696963180) (lf 12885549120) (lf 12953460909))) (node (node (lf 10403094675) (lf 35738356244535) (lf 141304291885248) (lf 10403094675)) (node (lf 8117414157133615939724) (lf 1925327) (lf 3309935) (lf 8117414157133615939724)) (node (lf 1368201) (lf 1826911) (lf 105563585773596) (lf 1368201)) (node (lf 12282388643) (lf 2023635) (lf 17047249022) (lf 12282388643))))))
set_option maxRecDepth 524288 in
private def p2295014 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x81412640e581ca0c0229ac6010322064c004851d80221452150c25f0541145e02c8696802b155c00a45138a62144a288c53d0a21143e2a1850e8a2b15342f845098a9e1422283c5530a0d139629a84e489c3156427044db8a72136a183c549060d13362a384cc85b700dc16d41c5806a0712178c32305e10c1e2a283068027004c183400980120c1a008c011060d00562fe80148a2715a400a45118b7a0052287c5dd002914262fa80148a0f17e400a44e58b060052270c5ff0029136e2cc8014899b17b400a43018602005216dc2db00290b7616e801485f30be400a42d985b2005216fc2df0029122e266848a89571334255405189ca0142000c4e5000112b628884ac89b3145c26d44838a2e120a24bc517092d132628a84e08967136425943f98a260fe2250c51d09911276284850687f3143c1fc405189420142244c49d00a1000624480008917122c00042a183fa0a8234bc05f0d2d05ae016816a82db00b40b643d586420f521c2c31f070902d601580b48d2b0a8c37f464183f21a5201fc031007d031601980c4818f00cc06340c38066030a0e2c1c50c810f6e19383da82eb00d40ba438d864a0e32174c2d905d10bae16c82ea85db0b6417643d9864e0f621eec32707b90e5e16f839687170c941c542f185b60bc2228c43308a1033601880cc80ff03dc03f446b864a11aa380c3d107430e441d0424b8496014237fc41f087e11d2241c483000100e601c81848d5300f43544529879a073a263c529098d1a0e03586828c8f14a432342af8322091a156c441048d0176157805d05591bf611f81ae8df70dfc1a046f98842030411746f7862a0c5c0da46f582be0612379c0bf06851bc60fe84410326091a27ec149028e103a1a3c0e704910d0e1a183ff068d127e214844a849713f424f42458496101c12246ef808e03ea34dc22f045a02ec34d46ed82e608b21a9c35306a20d0214bc299052e018a33fc1e50cfd0aae15482ab00c50df601e806e86f30df417d83788dd7055c0c881ae8dd306440a546e78852119a372c345068e0cc41c646e38b8e105c31040cd80d2006c066803e8dc310bc26fc36308950bd626f82f4843307dc12c82188dbf07a411146dd86e20ce2340c231045e072c34046d3842e103419d46cf891a0e6a350c4490d13195c1f3462982e21972279c1e303b6018a25bc3b50731124e2248399091b1a242794455876a1122228c4070ab217fc36d845108aa18a430b4451886616dc21986170bfe183c35084390bb607ac04386db08aa114423e85eb0aea187404f858f02521b4c10684b5096e124c24684c709a20b0c15f86cf04fe02fc2e346d38c1e15642ff82350b8e0bc436946db8866199c30e449b8936014236cc391073d18ce319820e8daf02ac10a46d5809a06da26ec4dd05e91b4e20283fb0da302fc1a246cf884e07440ea85a30d9e08e415f8187025206d4026858e8d9f101c1fd827d04fe08bc2e346cd87220edc1cd46cb84da11f422f46c9817e08ba065c0cb030906760b8822c828b07140a2819c8d8f02fc11846c587360fbc22446c383fa0a44124407f80fe0d5407344a382720794167448184a207dc109408d80020234240851509451ace13486b28d8309a422d464b8c96131a35fc1eb04151af61c8839a8d77075c1f346b98852112235bc63f089111ae08c8359071911a623583e908d11abe319820a858310bc13f844b0c720b02354c1df0d510a86357806301be0a8412446af831e1aba35ac3d107bd1ace23c865a8d6319f41f344db89b60bd2357c29f048d1ab623b845a8d570a9415380628d53055c0c246a783220932343c2930d0d1a5e0878249049a044c34b46a583b2018a351c2a3045d1a8621a8437060d1a7e1a6834b071d1a7632985188ccb0a6c14e806289ef199427b469b82e6018a34cc09f01a51a5e0e380628d2b056c3484693883e0aac117469184e2084a347c4290d1b0ef4224468b885e112a344c5090a410c660b881ff0461013e0d781b10632013a343c29500c512a60b984a9052e1a1620082328d07070c340c11300c512a614b822a89231244254467f83ba018a33ec50309df1474277467b82b2084a33cc32d067119de1b180ee894f0e442f344a5894a145c253467583f619ce04882148ce318b426844af8a2e12ba2f8c5f1002919be2a6860100c50216197808489e3144c27845cd8b9a150400a466d8b5211f42da466b883a1092293c527058119a608c80e68ccf106c21246658a521402331c28d08cd198602882f50936145c26d465f860a0dea32ec22d0462046c06244bf897e124c26782be8cb710cc22c44eb8c720b0a274c4eb09d1196619583448caf146c28146558ca61402327c1fb01320852293c64f0a4d13ee28984fa898b124426246538a52149a314c213042a026431444c38a26130a328c32d081d193e29484ce897b124425e464d86560d02286c3f908961434325c5290a311926049832f0671191e28683f88c8b02ac10c464382a2082a320c14502e918fe247851e8c7b07ac106463b857e18e6268851b8a3a146a31bc52909ed121e29484be872f050c1cb44858002121c2424635873618ce25d86318a1213ca26bc1e9041912e624884d6891f123c25c462f885e1122316c51d096d18ae0ae82128c5305640b0801486070c0c00a462783aa0af2312c2350abd) (q (ReplayFast.packedGroup 6 0x1a160ea859c8ce7168423b85a28c8b178c0ea859a8bb7179c0ea859e891b0ed424685ca8b9f178c23e86148b970ed435e45b98c4a158208ac3b5085204522a7c4130e010456223841307a2146431b83a0818b0454062401b81a2006c06a42db83fe0b6a26fc42909bd08ae342822a8a8310e422187068a7f071c0e5814a890b09bc322423383ca077414b8063017608ca14dc6cf0d1d044606b811101a502260a7815303da120c044820c826f053c242412f826e04bc03141e386c6113a066c47b03be078c0ae82650426086c16581f9019a0a6c0ba81848a5b1304243851b099e0ee415f444b86560ce21dcc28907720d7438243b98896113c21683b889c7138c1c2448d891a1ae21afc66708f60bc41af43b98772153a1afc32b08361c6c32c807d023a0ce409ec3510719005e2b180170bae1cc42ea852d0bb2150417885d30e361cfc1bf844f0d121d0c29185db09d21cec1c782bb0b91005e2b187330b7214b42ec85410a7e172c2e78017027a10641af85a70b2a11ec2e485d30e62175c1788741082e175439f86590e36113c058837f0a32148c24384e90a720ae41c74595883210921afc13d06be1cec2e4435f8a5a17642ca87330b7214fc2e585cf0e3a0d7c33982c303ae1cc4224844f085a1c161b0873c8ce71ccc2dc852d0bb214fc2e585cf05721cc43a045958a3e13c439885d707220e641cd86730ba50d7e15e82bf03aa04a42ca857d02ba09bc382413d8a5a17642ed87310d72148424e8724802f158c268851b027a005c1af85a68e4b175c39886b486bf14b42ec8731089e174c05287250e5904f639985b9082e175a00bc7330b7207a4268851b0c5a133c243813d0446082c1068073002e14b42ec853f0b96173c0a783b5090a0d7c046413d89a204f431687330b7207a4106808709de14b42ec85d707220ed41cc82e10ba610941ff833a827b134429685d9027a172423d85db0a36122e1da86b8827b1ccc2dc81e909a2146c316852d0bb214fc2e585cf0416083400b813d09160a1c144874706ba10b4225474789a2146c1d984d5093a0ed422783610d761982245c4d10a36133c24387330b7214b42ec853f0b96173c1108073090a122c1d9830b085a0bd43a2c3610772113a185c44b08920c2c1ae84dc8e830f9c34486a10a160d741b0842b09721d023a1c429088e195e32b86b48e830af4161871d050e04ac330473f8ba60cac396473b883211ec21246898d12113a1d9c3b30e751cf60e9854f0cc21cee21584488e730ed43504735817e1b441a1840d08de08ba398c52d076a1762396c35b06c60ce404f857c8db3104c1e886d88e530dfc32646d3891a113a339c14d05c21b4c05285628b9b0294369407d868a0d0408e807d018514b6296872d08ee176c39485c90a82175c17885d50e6616e414582350ac6169c398859502ba19041388673043607ec05085cc8e630f440ea83e50a02194c234837f0e36174a348c343068a1b94206811f0df119ce34881630c8209c433985cc8e5f0cac19b452d8e52172439684770846176c2ea87350e6616e42eb83d10e62158c2e9872d08ee176c20a832b0cb21c6c05880bd06fe0e3423483670a5a0ce426280a50e5d1cde051833b003e034a399c7330ba91cd62ed828b0b721cce2a082f10ac61c5c2e947318a820bc2396c72d08491cbe29c85a68e5b106c2ea472b82520e3a21bc43706ce116a258c4b10b291ca639485d489ef13dc1cf472988fa199a393c13703ca0b42392c40d065e085c0b081590b991c8e23b84248e43103419c471f87f2147a38ec289024a0afa38dc41b0c990abe10182ae892f08140708248821307a4145822081df05740fb8259042503b607680ef0212010c24b849a8e3300941754717884202fc32c471583fe080416c44eb89d6113a231c4630caa0f7a389c3d708e51c46318852108911c3e224865707bd078e13281e28e1b07d410b43a5874a191a0f1c2cd05a2078c332410585060afc082823a8b030e4c1cc45338a66160433044af895e126a382c213043607ec0fc87048e1707ec289470984ce09942bb451183f61442383c60b0026002400880148a3b180428e4705814e1732381c129057d1bfe04a80a70a251bde13482730afd0b7e16e82df081d0b5616a82d70c8d0a3e2188383051d1a5e053867182c6086a2ffc2850be117f61e8841308c50a3e14784668a3b002428e45f98ce20af2060c345018217d61c683408be310c42e845ed83ea084a2e8c41307a211922dec39107450e061c083830cc1117e300826d08be16f2258c5d1096117760fc815b042512c622f85dc894b07ec04a821480030004258818c88bf116c22f8435086e0f0c00440dd80f202d606e84a50169177622d845f086a10dc1e18013002217322dec45b08be10d421b83c30a3b004c28e459983aa0f9a2c1c41b0c3115a61b1812901d9156612f8047035d155e20283388a9f074c1d9866087fb07f40c8815702e2052c1fe8231045a02ec14f8063007a07840c2454d83be0b222a4c027078a06e22a3c191055a004a0f7c20504060c020f6c1ed03de12122a2c5450dee06d4189833c8a8b0c54188833c86cb07f4151843f048d076e12981db03c61a1c03180df04890d7e227844906be0d9421584dc81cb0d5422180e50a7b080c126453983d2088210fc1e9043d0396221830101ca) (ReplayFast.packedGroup 6 0x86a0ccc0b70461052e21086c8825f097410a40f582ba086a030c0730445017e10181b70872098c02f806105ee0bfc2f0847d08b2116c1e4819103be093407a82d080c30034030812f055a17aa097c00d00c2179c12085a901e219f42cb406188fa04ba02fc1b704aa017c20d860500be10e413180610846116a030c0f104820dc40f7405f88c210e4131820300be11741b883730c020a841ca8199075e0734123405f864e10e4131806100be0bfc17b8461056a052c15982af0791052e17b82ff07ba0c8c192820302e20f240c8814b08120d0430243dd82ae0f220e6c1cd07b90c9e1f082a1040610e41ca840f01e20c9a1f0c0f104c610e4120837308ba0c44193833703dd0c9e1208327065607be15a861307a219142d781ef0b350c9e30c82ef87a216c434281ef0b390a8607882630872004c1b583c908b909560db8439054203c412a42ad83521c8a150c1a9064e0c94307847708e1095615a81b704c610e4120820304aa167c2d985db0c42054423b875b08b20f240cc82ad06ca09f42e182350bf203fa12ac1a9036e090412a82a10e4616dc2d181e9046a1b340a886ae84ab05c412a42a183521c8c2e3425583520904101822d054616dc2d1822f83aa1b341db86b0836f06dc11785e8836f187c12085b50c1603c42d086cd09ea12f40a88203056a03fc2e2841d02e208b415181b68483096c33d41b78bd207541db862307a206da117c60b01e2168430f800d04aa19ec2da812f08f619f4311412f84aa1c9c343812e83df0edc0dbc3e10a0613bc36640ff83d208d410540f78e920a7c03140f183de097c006819101ee08bc375868302ae03c40db80df01fd08be12f819101ee08bc12241ef84be003400381ef032203dc009853d045f037c07841db8976123c318851f0d8906d612f80f7036a1baa0e1c41d0ea506d612f800d032203dc0da820301e2037c122824d0d06150407fc31501fd06d612f819101ee055c0db41ad8c6e194c36c85fd05de1bea0a1c41d0d8d03de006800703de097c02681ad0a8d03c600686eb03c21a92041c2030322097c04180f7080a091c1268117035a064412f800d0dd60f2c0f086ab0285020e12f800d000e07bc0e18547055e080c0da81db0a7e06441228083080a037c0788485087e109c12085e5054208bc27987390c4513ce279828b0e721712279c2bd09a2146c245861a890b08bc2dc42a18386097c006800703de151c02681d10dd503c6279854501e20b220e1c00d035a121434181c30542045c0f080628a7f0cac07b42a18322003400381ef04be03fc29e836f002506b60c8800d000e07bc12f8203009a011c00986870d560e5429e8441022e0a84159853f039a06b41d744858322003400381ef04be080c0ab86eb0ab2013400983950a7a14fc08b80628483003400381ef04be10e41b8845d07860f0400941db87fe03da0dac15b0909050e0e181db056503de3ae8191001a001c0f7825f0e22050c19b836f01ee14f400941438322097c101800d000e0bac188830f06261b540da81430d06070c0ed80ff0482045c207841d08320aca3aec191001a001c0f7825f0a8e0dbc19b831102ae1b523adc47708661cf622c831508b51a9e0fb82148cbf0bf432f408b811607b20f7c25f01c6110c0f786a68a2307e4288453d888214f2396c18f035d0ab61d582ac838f1d24116814b038e0ac2061c3390e5a1c4203ec32b0c9a01f408e8711000a030a2a4c25f0491042620a810887fb0b9c2a443cb801a0ff21e3c3c705fa0f2a2c2c1d70e791526010854887030c7c1c045338b0a14ca060c4210181151e10185468d031c2c340419d801a067201cc1e100710aa620f82a88da31084368451780aa145a312c6250ac91bfe04e86fe8a8311042a047598142058410b4737800a106c20e83ff014600ec39b80c78222031a3abc193049912fe1e08458863712fc10f41a98832106c30e406f80aa00f406380d4803b01140028027003a06a40d281ab049201bc18d80f501cd0d5e08f835707191d56149824d0282066a3a9c29103fa08b201cc15f0071117e22f859a8cfb0edc366867d0d691d461e884290e9f0ed438746f9852e1be4031429f83fa05cc14f822c8d9b0544366474d85f60d4438cc44b0e320cda097c2cb059a0774097469d8d3a17c20cec00f03391d2e17e82ea86170ecc18547498462046c11645b98b7215923a3c01f030918ce1db81510c661af23a1c151041d0bc601b82f08e7f1624135859c8cbb0fa422445318a62165227bc4f707bd14c620c847708f615cc2b285310cb91cce0ea842f0e7114c6298857105e20e441da85310ada1ccc055855b06c604a422785230ade13a4326837f071d1cce3698725865e1c1c20682168e0f05640b082dc8cbb15b423d85650c4a158439284770ae614c420c82f1076a1ccc1b1855b012e02a428981ff02e20314383865c8e671a2422782bb0a4613a41c7837f0e3615ba398c32f0e211c9623b87250ae51cb61b7836900111c962b883b507221b4c195856e8da70cec19c82e106b61b4c1cc471186760ce418782ea8e1700cc01a82308e0f11bc32642a982e60aa41164629876a1c442e5419d83fe18a2062c1ff0339020e04180c48e0b086c10a815902c21c2a380c15902c2138233dc1f90cf51a3e053868e86ef0c141bb46b984b60852347c1610435))) (q (ReplayFast.packedGroup 6 0x109419c81cd08ae086a09dc0a5030204ec19784c882d3017401a8207011617041458235036a04a418d828b046a1c0c2678653063e135424e84d10c5a00b42f9861902d20f4423483e50706075c04441b58c321624193832d05de11741e183c10cc9022e178832b08361c6c32c811d071a0bec1b387188113126c24480890115017602e8611030f106c084c47f0849017622885e30516184c02e818709f1017630983d105e211442f1828b0b5e08d4084805d0c21061e139825d04e2161c00b8645025207ba084c703099e121c329810908d202c41bf83430c2101762c386130b5e178c22880350cfa166c0da823503d20a2c02e417f876e166203cc03b01a5017602e8017086201e425a84cf0c7a0a1415e80870242074406b80d1006205fc05883850a72130426184a10a5608e423281870a5106d620d82f1051e02f401982e9088a06d413a82dd060217d213ac15f04e90a3e21c83450686103423583570cfd02d60a880fe80f310c40f4828b090e131c329810904760a3c2338079069a02d227cc67b0cea145414081b6847b08f410d431f86420c7c2344451806a16fa174c41b066602e4178834484eb09d401d809b0096044406b80290266018c0ec845105d1127e0ec872c85cf18fc26b40838106097c2068405065a0cbc16e824705ce064c0044231814a04ba073c24701ce093208bc12906c608c2073c11701cd0ec6050867087430814070875700210c9604e81f70d710a7e2188016846318ec24f402180420baa097c1f7025d00d601a86850c39073638880270675071e30b8035806a1abc035c1f5030201ac09d4181807600c4052821702b20734388413b814a034c10b87590066056438382d9067503de09d80d480d7024405b80d2806b1a1c20e803500d600ec01e82f10a8e1abc0bf818101ee02dc05d80c900c61c4414f8409081a071c16e40f786321a44118406b81ee107401a86af0cd61a1423f8601016e02ec30c82ef0d3e0f441c880a302be035c09d806b00ce00e4014816705c20e8427c84fb09de14ac1cc85ff07620c9400b46af8d0a184234fc50902e212ba300c0d3063214f604980a30a1103de34286010c2200f401d841d006a027c29e871102fe060405b8409081a0b7407b81c68d23080428446018d0a107401a86910c22027c08880d70266018c0b9861905de12bc0ec86f50a1114f604f80d301a2033c01d853d081a1c5419d4327813e1b7201ac033006a016402d8601064e0ac2348c0b7011e034a242c3f307de1212343c2f10a8e179222ec09f08b9151e20e80bf0a8d1a1621086868c8f09741094557884202fc06980d100d214f222ec37104ea155c22e42db881a0b6c36844af82ae06140ec81e100c50e4e0b98184855305640b0850e850305640b08514847b05640b08508819f00f409980ce825b04b4154420b801603843778062831b131c323823b047a0e4c14084af0319022e045820a8d07012c28a4569813e15a2302c43908b11786047809b0a1115a6047809b0a29132610b849582c21c42238c099015a0b7a229c2f10e2d11461e181b887370024009839a88231b3c22443ed827204c403140198032104421240198032104423d86830d0a1a1c35143eb8676007c38842bb84fe005a00cc0190d2211c4228866708a20fac1f483ed08ee17841da86050a4a147c29184bd09e213a417884530e720e6419586d30e360b84043837f066e08341ad82bb071d0e6e0088512870b034406b80bd007a018a143c28703a60af2154c13300c5006634880190cce006420882a905e21aaa154c47700320fac1f685310ae618141da85250ada12f4195820d010e1b4a00cc41100321092085c70b055614fa00cc5e508ee186c2b7846107d60fa41f684110c0a0ed4292851f0a42148c25e849109e21274274839907361aec170801905c605340a887390c2207441548087013e08342c482bb0ad20d8c33b838f02161a7c021838509921252154c33b081a0cbc38582a90d5e08b40c2803d05551abe0b8817f05ba044406b802900ce018a355c73508491a961c584748d231a44351c3e10dc510562f584150b751a6e17886d08d23104434286830d0f02fc17885468d0b187420986188d0715d420985708d03061c0d7467f84c6092216dc20105b5199600480110026142231ac0110026002428342e786de0b9a307c1fd0d45182e0ed820a8c0b0fa422a4601806600d411545f98c2e11dc30a45e18c3e105c2e244538b7e105c30944518c32105c2e0407d865601f41a2425588a2114c2ab861681ef095407b40f184aa03c2061c2550185176e12a867e836b09540da408384aa020a119c2550465156612a86f8819b0954066454784aa1a42004c2550011004612a8010879709541e5401384aa004a14bc255052d0aae12a82aa8a8b0954355454184aa199229fc2550d3514f612a86808a4f095437244f384aa1a1a031c25500c5121631a820a88e316ec20b85e685cf02a4173833e88470cdc012833887c3105420985c287bb18642258612872b186c2258614850b0a1415f432783fa08c2192c26103710c8e23e8424852311f412b81c3052205f416542ff8256075c16142f7826a1532159c161036d0abe21482ad87a21c3a150c0c90309095619183250c021c6c30242418eaa0922045c08b042107be29385f0839b0cbc16e41b78142) (q (ReplayFast.packedGroup 6 0x162c310847d0c3e1b8428c86530c32160c0e085b30032114c17885c30c9a0dfc103404f8c32160c04381c10b66071c3108571013e162c0278235084a170c178831e809f07042d9863d091e134c381845304fe170a010c571009e167c04381c10b66027c04980a30b1601bc04b85c300ca008430f406585ce0e72010c1c10b66170c0f485070032154c182803504ae008403240978146024c28381c1012e16ca037c0a30126141c04f804f010e07042d9806f0b86025e101801902e206d40e1803480df141c2c5859f038216cc2a9821d046a07a42f3873b0042019412b806e80cb167c0e085b30b16154c03285db02620b3423e806f8c3e0e7429284bd0e85019610182c907da04c40b7819504ba0f640e74021852613cc1f681e500de1cbc175830d00420df2027c1c10b66006404b858b046202a428380af03220a540db861f0796170c11a81e90bce094c39d81df02ae1bac310804f00ce019426f86a90a9a035428c816704fa02c42438224836f067c11b81c10b6600640db4295812e162c0e085b3003208c405480af052a187c1b18507010e07042d983b5089e149425e84d708210a560cf8237036f09841fa81b68463028c2b840a9812615c204bc0a9012e1172026c047009601342798507082a125a0e0c6130382119c2a983ab0ae107060e085e7052a0efc0e386210ae207dc21f832b081e02941928231042e112c32f8396852b07042f384670aa6175c1df8613052a187c2178571014a115429184e905e21c941d5835706820ce406b837f06b604841c743ab814a1c9400f429583821212120c42d06ba111a103c4310cc507060e0862108f604ba0e0c619038209942cf82690c3e09442eb84670b86099c2c583e1051a0e7428c86530dce0dfc1f28612825f160c212407f83ee04bc103829500fe0eac12041c18ae219d433d82b30a0d0696056821a833706940e0819a85330b4416682990bb5119e2338612890b179c0e383050c41119e035857088cb07fc0b882bd0215033e05b8201019e042a221c23b0c96112220ac443088218d2208c3cb0b850fd623e830700690efe0e381a8866700641988341070e00d205cc33301720d121cec36308c90d9616882cb027213ca00fc7110676001400f430788661ab2009c43b0e25004618380130012004416c82dd066d0aa61df81a306120e7214dc60b090a0fd4208424f817e0bba0d3c249034e093a108c71f0899083e2f180a50a861c9410785e90bc60ed40528210803f007c0634211894e1b4a107c5e3014a0c1401a85e5082a07d42ab41db81e215720dac41f08cd059612b860480bf071c30b4023855216a4011815700be00642b2809f006a0c1413d40238046059202fc02300be055c0b2c50f0283024c2b24109876a18a40ed810880bf165c02f82a90b52008c0a68165001e050405780870032179c36684f5097a083c0f481eb0b7617241b2803480bf0aa42d48023010e053404f80970a1e017c2e481eb041e12ec31881b480bf017c2f483b703b60844107853107ea0a6c2f5405f888a017a154c0990551133e0b8831a818f031c069446988d214821fec40d08121ba20d7c1a90849064e12f804b00520ff40c981ae83df067c0f744c382ba1c3225ac27f0dc218e438144b18d1618fc31e4327857e133c26884870a3619741938448895f10bc34642818502005a250c3bd08d7054435e42c38586134431686428503096c0fb84a5069a1b5c140413782a604da234c49d02fd119e151822c87b718ec22443ad84fe17120e4c3ad03920f6a16fc30700220b7a232c3bd089d0d661ac8668875711041d5445d81e2141a228c68f094a19ec28a43ab8756093214dc151053503ee37e80fa8247006409143f382ce153a1f2c2f10e350e860eb8738870b19ec32780ad002901f620d807c81830cac38d874d01810d3610d821303f21bfa14dc3bd05350d0e01082eb062206ca013c02705b1071e0e3834d070a0ad4230834300690e1600c82b508c200d21c1c0970152144a0e3c34d038e118415a86a300690d5e01d8710838f0d3415a806b08c2184c20981c6869b11842b6834d0ae6022c2b7434d8ea215c21a3c0ad0132144a1a1c4130b650b7e004801305bd0cb624b8506864f0fcc110401d85f60072085c41f021509562198254803b015400e420b84be082a18fc4210e690c6e00684ae850b097c1424313803214e210fc019043d095612a86da860b106439142ef883e183a16bc2690cf503d613280f480430c4c01042d383ea144215ec03d0309049e0eb8127058502d625c84bd057a0afc0eb81d301690a3e0b1821885170b4c16b8398850b0e84220801083df09bc0f74275807a035a12ec30508820d1a10ac16109c905660ae815902c2136a103c1f70c8d07be33d821b042a05840ae81fb09b506de22d8439096106d636685e6824700d42b6410987e6083a01ac035024606a40844187829a0e720c0c0a50436085420681cc82d319ec33a8701036e1382091c0350246022c30e4123806a185a05ac1230111017611a862709a218b405a4035806a017408bc1870bc9017601a85e50116017201ac05d02d200d4052810908020ffc264403582d2061c2d8805d02d2061c01a828b046a186c08b818708fe1624212809f07fe1cdc388403582d2061c01a85c082d301740b4808b0b62029409d8401081a) (ReplayFast.packedGroup 6 0x162430e861b06c60452032c0bf040e0192068c1ab02720474068417b83ca0614018c03d00b2002c20e8030827b161c30a83b503c5002e005813d030a032c11380d482d318540518014827b10040be813c80171004005817b0279002e065820103fe00ec005850882cb0614065803d03d901be197806e811f10fc12f808f092e00dc15282a70266082a034c0f100d104be2b1855b03b60e0a087c1dd035504060808622812f0ef404b410188fa185c08085c70c3a114c2ba410185e2017c2db81a9043a187403e80e18cb2193419982e6818305fc1db850309de08c203fc0190dbd019621080590dda04ba02fc5750c2e02940d88495014a085c200816900be188c13882690b4617ac0c3842480bf029410b8445036210041788425022e030423f404181c2178c0b2861504d201042e9807f021d010602f80e10bc6059430a82690202010202fc0e10bc6059430a826908a20192020c02100be166c1db804103a20b2c13e81898d6a19542f84041886200841e8805f0b3611442c383b70a9617bc1f185010a16140c32984b309de06840d182a90316062402083810bf9040607085e302ca1854134845100be053410984070d82040422c416580be166c1db81650c2e10a40c7c2ad00410596070873b0bc501fe02f86150872059403f86c0821f07dc16582cd02de145c0878441048a120433d819a80cb185c02f80650c29046614e816e80cb1b6c03286b302031cf41bb83c881c3071c0d740cd84e2196a02fc05f0ada1854138864101c1017e02f85e304ca1774080851502c617b42df8119019a185a08cc0ef0ba610bc245828d0a32194c2e880208203017c2f1826503f618aa07ec26501c30ec433a851480bf165402f406d84ea0a9c23a8119034d01a62b480e0803b090c0c78535047e00340368069003a00a418881b881c303c407e810101c21a0a173c0bd0719061e15a83b708fe05fc28184ef0c2e0604052845706720cfc20682e1030e085a133c26709490196219806485bb112c32480c6816b13a41c74035806a02d2044c0350111063601a818c85b300d418542cf806a1612164c0350e810b1e01a852c857b00d41dc40ed806a03b2159c0350cc10aae01a84d8853300d417a424b806a092a14bc0350935014601a8050852b00d426e4293806a1222057c0eb015d045e052801f039a1c3201ac293006a045c304429387d200d430483210e9d0a3e1958718806b15ac01080350b5a0a3c2ef82d704d219d415984cc851f180c0e3860d08ee199a142c42f0885045e08b80208247199c3084035806a006408bc321063a0ed41c884f6806b182401a86670c0500d623e84770069022e0718548806b022c0e38019006a15d2045c1170246022c2f241cb815a0a3a0bac1cb02e909d60f081d90019032e0d58173019612a212ec0b705dd094e0a281b2833308040cc4139827209d2127c2cb027200ca119c1f7027508c60a886bd0041089601d80d68447009c3a34207807a03520dbc257036d07b602c82ce83cb0b1c0b781cf817608aa08ec0bb001903ee366802081831c6c0e1873b023a03041c680fb06a2029422541c388360bc432c40e7801e064407880e68383067c1e3400380060a62027c003009d04b6001812c804f000c01341b780060d92041c003010506c600187248357000c1f64195800611c20b7c0030bb504f60018232825f000c2ac40cd8006033207dc00306bd03de00182d881cb000c18040a980060c0a037c00305b9018e00180e480b7000c17c405980060a5a029c003055500de00185448067000c2a04031800614fa006c00300c5002e16d80bf0035000e0058003001a144c00680030016016c02c80530066138439d80310cdd00ce00680030016016401b803308c2142420d852680630164029803100661a6407b406588f21b02027c25706ca0b340f284f2809b003c1018359049100862b8861305e201340e085b3009e170c11a85e70e76008430c85830e36196405e813c809f184c2298618809b15c4026861f038216cc00c804f025d013630980210ae207042d9835b009a175c25880870d160bc429184e900ca0cd41ab80d702420e3c1bf816e80cb0cec1958618809b02a403281c10b6600642b8804d006a10fc2f3802106b6181c2fb85530aa201bc01d803d0b8615141da844f0d12149407d81d703a612e425e858b0e3a022207dc25f01e20cb2032c04d00ca07042d980190ae200d42f3802106b60ed422785190a4a148424384b9097a127417f83bf01f6054c34483df03a2074c1e6818502ce0654106808701a6186405880bf0446170a0cac43f038216cc30385f70aa207a40f685c309120a8c127869502060d4435240fb838203ec2d94065838206542d9404d838216cc222857100ca01340cac14d01f70ed414d404d83be094c0108553037201340d8831706f6063c20a835507da1b0c2a681c5057a13ca032c2530ae211140108315032a013432f83c4809b077c129813505ee019402680fa832b008418a85530356057c0ab83c501ca141c142865e82df1c6c30c413184da12fa054c59f077607042d9809782a20a6a026c0f10aa60132037c03d00de0804085402180420f72037c41f0aa600ec01e850705560312010c0210c250196047809b08b900860108570809f11f423b8034804300842eb804f0bce160c04f873b084a)))) (q (q (ReplayFast.packedGroup 6 0x64607780168257071c02f40278256009a036c311062a0cda018c06d006101a60348030819b0334018401d803a00c2047c08f006103f607e8030831f072c01840e781ce00c2045c08b0061062e0cf8644830f09d4018417b8bba00c2098c131006105e62a4803082ef133c0184173898600c20b8c49f006105be1fe803082d707bc0184165868600c20b1c31b006103c6078803081eb03d4018415f8dd600c20aec6f10061056e3658030808f011c0184159878200c2025c04b0061055e0c8803082ab06cc018414b878600c20a2c19f04ed050e12c8030827f057c018413982ae00c2095c15b0061049e0b18030823f0784018411d82ba00c208cc26b0061045e12f8030822b09bc018411384ca00c2077c0ef0061043e195872f0c92108c07b404f809e06da000c14f02a60002080c0410b5d03ee1fd80ce81cb11dc23e8575038e159206ac2710061033e06780d1860a15d2067c1c70646159205fc3e703760f7a008c0110061018e20d81a9038e1792008c15d0022071c0d48063002e02fc06780a98a62156c0948573085e071c0d483b5096a0f6c2b7856104fa0cac05440cf814a173417881b1061e045c1bd83870e35004600880ba817f02ac0f7406383ee096410c81cb087e06540c8806301cd02ee10785648023067c13285dd0176193c0ac864f04360d3400840bb84ca17741bc82670d2e02ea02dc05b01ca0dea008c0ad002102ee02d80e506e9019e033855e81070ecc1594067801a02fc06a83b5017616942d580cf08f616a4033837f00420e4420b80830b4e10bc03581f104fe1c3c39c84490c520b941718025079e075428c8299098e12ac11c813f02a9020e01083910b5e0ed422280d109ce140c1f3817f03a200c40768579013e020c3888357039a064a076c3630e5503462d783b509de146c25b82e1089e0d6c1b180d1067d033e05f80cf01a903a61c682fb06a20a3a05dc0bb017e03562da84770cda071c08040bb817616a405f847b019f16dc21483b50b5e033c01040d1813e15e2067c6b50b62032e280841b065606b205fc6670b6102ee0e381a90b6e109423780678b5e0bc438d85b080670d8c09484ea803700cc033858d0b0e02dc384801b009b1cec2c7401b885e115428c8637003609f4146857b03ea1074026401b8036008205bc67b0175019e15a847d05ae1bdc05d8040807309b401840338066163423e86670b1100ce2bc8237088a00cc13c819f008a163c23d80330cce1cfa019c3b50c5e147c278803301f600c2019c03303be00e42c7847b0a62093c05b4039876a18bc290849d007100ce1da862f0a42127429284bd0a32131c21781eb012e1afc018814d0066163c01cc03907bd00ce0ef847b016e0b2c13e80330472019c34040bb8c9e08540d284e4816f0b3408c82d0815307d4062834709910216092812b052d01e6003822280cb19f4010404f821e013a030c3a7074900d625e84b9006a049c1438289011101661cc858107220f5202ac42b085a0a52029c1f300c1013601083f3045901261cf83a3037a05aa022c429076a063a01cc3d1004100c62ae802105e200c42d181a90b2a1cec33984770b2e166c01c8427085e005c02280a5009101162cd83b50722011436940498126027c051827b00221674326846f009900e62cd83b507221154314870f0e720e84292851f029a0f4c0e884b9092213c425b82e105ca0b8c2e6859100720cec022c32b0b3900e629b80870126027c05184db0aee119409483630b2603b411a82be8063008417881c70b2e0f44209859d08360c8c2d083b50852166c3948462804b009411d834b069e0842012c4cb098e0fe428c83490899006e34e84ae801b009401c8031001a0094210811305e21b4419886ab071900360188025017e035400d803d05b6050c0b9800d023e00e617886f2806300940a5840d0d3500960548045004a07fc0b881b50baa0084170806b060a186a012c045007203dc0128027004200c400185e50e1a08bc2d84039808a02a40028201016e0974065869300920bec07482ed01260212018c0450152107c2ce8031040209740cc810b03c201240bc803880930014175403985fa0c4402482528063167402280a900b2009c07b8031030a00e413a8053039d00c62ce80a900b2011401280650062162409680d68063167405480210722011417080eb00aa00c4130861b076a0e64278851f03c500c621f82a303fa091c124835900610156010804505c2175403580550c3501ae1c883b5085e124a02ac3050151011605480030bca0084022810b03ea08040ff85b100b21424117859d02be019400680bb00f21842022c02100061794022859d076e0154278850502fd015623585b100d61842022c03d00aa133c067815f008a00a429e8610819f1424308853d0e61032e05485e1019d02a600185e5038e187203cc5090a7a01e202cc03b007a0164284406583b20e4a018c1c9006101660ff810a8063107c23a869508760512005c1eb0c65000e00180bf0015000e001814d004219ac23d847d0c3a123430d40118152039402d837b0021002e25481ab01aa000c0bb803d00b208aa001c065000600c406a4003800605cc00580ca8007002c032800302ca05bc16281ce819702ec11484a30019019608780ca801705ec0b3817102e6034400581ab00ca00842f0847b08fa) (q (ReplayFast.packedGroup 6 0x940af407d8116027403e40cd80061592065c0eb0289011e075837a8037011c00d40c381f2006a053c0a7003502fe1b8801a817b098c00d40b784e6006a04ac095003502d61b7801a81630dcc00d40ad81c6006a055c0df003502a6230847e814b1184158407d88ea01f2050c38900f9027e237807c813b0a8c03e409b88da01f204cc47b00f9023e20f807c811710fc03e4035846a00d2000c1510001020e22f806880ff080c0734003860a000a038c00b0b9d01ae39d800280d3002c2f1405b850e016a01ec1c701a100de23b807c8063048406b402b805600b403f853a805307140aa4025822e006a00ec25b0035002e0e3807d056a002c0c5801d0b5e04042fc847702fe140c39c851b085e0a0409e401d804208bc005c00b01321852005c00b079a071c03e856d088a00a2005c1c700fa002c1828614801700740e3807d083215b41da8031001a11140048067076a002c2b685ef0a9616fc0f4823505360b240a68153029e074c01b8025002e10bc317828507b6149404284bd090601d426b40258012019c2df8235038e01f420c843f01e200942394037846a17bc2a58036803b002c0e385f9076a007201bc01b00d604f2012c1c700fa17bc2a58025007600f428a803700e2005c241842f010a0f6a012c175030900762b681c700fa10642fc8031003a071c00480670bf217bc2a582350592074c0eb802509820b1c28d812504821d1404140258012019c0e385f9046a0a6c0a681e90ada01f400c84190626087c0588167030a0bc4010803b004a005c30882e9068a05bc28a4025872210bc14284b5004a041c06e400b8ada071c03e80990c2a0ed404d8029001610fc00b827f003b00342df400b838e01f420c80990c2a09f401881bf0bde152c23a837f00d20d741b0836300360074005808a803b026430a836106ba06fc13e81c700fa17bc2a5801d0117005c217828307420acc1e7802080d3113c3448523057202d200ec35b06c6006c045808f01e2045c0bc85690a2a091c03480df01e60072018c1d10e721a24213842f06c6005c00d800b0061026e0e3807d0ada02641e680298c2a0ed41ef870f0a060fbc21784ef0a36005c3628399027a023c078814d05c214542b4803b005102660e38093860a01f2048c019085e07ac16a404f8e3e1122025c36b003501161b4801a80270264056850880170814101800b081a03dc28a85690675002e005812d009604d4009809b081a011406185e2808b07f40fb80670026048404d840d008a08d406185be808b07540f382c2802704b40998401009e01f401b801308ee04b40cb8045080e102c1d781c10097045c025813f02e1013e2308002808b04b41eb8002803f02ac00d400b81360892001c04500fa071c00185cf0245000e022807d038e000c00582f100c603842f2400b80fa0114001801f012211f4191866707f61cf422d8367009e005c00581310cc9007e03e80450006024401c8257002e002e191802107fe11f4333866b003e021c0054091808a186c0e183e5017a03a2001c1c700ce002405d8181012209a400b80210006171414683b703110116022807c812309440c0407d835215d430b82f10c3a0cac1a2871b017a0e3417d8353051d01e604f801a80d700d4292405f8232006a014c04b0051016e38e829280ab0fdc1f886b70419013605082248037008400d857f038e163c2ad8587060a01340338009027602dc0fb8144809b006c2bf81c70352161c2c7855b060a16341da8391045e016c026806b073215f4278843f0a3e1414120844f07661d141f386bb07be02fc299835b03a20f34081864900aa017c00380a3007601e4087867901a60b7411486a480bf05940ab84e480b7156c09c813f09ca01bc0498710809b0b84117858d076a0e440268055089e149425e805f066e1b4c04380930146016c232857b046a135a02fc32b0b1101561ad872f0b1101360e8818702fa060c34486a102220d6c217809301460cdc2be816f09c9006e00d857d009a163423e804f05220bc42c4807d0b0d01360268587076a10a4010858901961ad2013c2d90e8a0152008c00d0b8100260048041014a0274013800901420244169811d002202ec0e3805f0b7e042c08f84650a2902760c880090ada02a405d812b08ee0024013809d0c2a10bc0f885870c2a0d8c09480cd09ce146c09e40cd838e06a41c7861106fe0084178841707220d04194850c81530024089817b01fa0296004856c804f03d405d81c70012010430b854b08ee17e41da811d01de05ac0b98217002e161c09e85bf03ce09fc217812906c6148c14282c109d2036406d83a103a6092c271838e801304740138009022606041a3821a8013002405d4027801207e405d80118226084a004c1c700be009c20681f903f60294289801101aa11dc06683070eb60d9c0ac80088023009c0fc81fb081a029428980ad00221c82052c0a5030203540c94027838e06a40ca8011015202940cc8649004e0cfa054c1c70352065408a81270336050c0548016822b045436b4143887e103c2028143031e039c037419b887a19420cac0d5086611dc06683070eb60d9c0ac82de824f071c0d484250806071c0d4802108ee00440938195014a102419b82e102f6050c00b806b0ae5049e204833d042e049c3a583968333029410b419380220ce2098c4350261) (ReplayFast.packedGroup 5 0x4611a802107220ed403c86d30656004200dc0070012019c1da801b06c604a4019844f03a6075c292851f0a4612e425e84f109d21c0c14580250a5e0224086838e804b0ed41b1844f0a3e13c414583b506c6113c29284b90e06148c27484bd0a32121c01981d703a603b4006810d0056022200dc00900ce001c1da80690036159c2978055002e04bc00780270ac1003e012808b035200a40fe805705be003c05a844a804f0ed414d814f003207a416481d303ae009c03785190a4a148424384b9097a127438e805b041a0f7c14b8051095a04dc02984ff00ee05b402c806107220b8c027842d0555006e00380690012019c1da829b029e054c00c801b002e18bc28c86370122011c017802d0b7a008200dc079076a008c0d4806d08a6006c007402783ae074c1da82410e8a009c1d982bd05560b3c09b808501660c9a037c4f509e212e428f871d04821d14167406d80420e4400286d3065601bc01d80c680c7023c0674037812a00da02bc09d015a092202ac29b02a6053c023c01903d610bc31785190a4a131c25c84bd020a0bfc106808d00ee01d40c64037814e144a011c08b0045003e012808b03fa02740078047071500a604e815c8017071c01b82550052002a011c203004501360b0821b009a030c3904047804a02ac1244045875a176201fc251070900a605f80bd08b500160028730800f001c010401b808a19e2007c09d00fa07241234007800e018c2124007800e03342f483b5072201a401f8056800f01a4003850f00de05043884007803602ec2d480070b7607a417880cd0bd20ed41c8801900d2003c02a807f089218a4027851f0a4205340a8832909e21274388839907ce02bc17081d101520cdc0d485e50666196402380c900da0c5c014818480ff001c00d805505e203342f483b500d2109c21481a906c6113c34485650a3e074427885e50b960cac32c814d081e1c4406481490309015605d85a90b7607a406685e9076a0e4400c806900aa013c213842f0b92008c250809709e2189428f8079089e17941ad844a80470094011405586521c440438079013d008e0ab807f015a093200dc40d019a17a41da839100d21b4c0408023085e1724101801b0a1d008e05d85a9019a17a41c883b5081a01a436980870102008c20080070b7607a41788019009e1ce402a81d10c4a028c2f2850f0cb2051c150409f8b720152003c069019a17a41da8391000e015e369832b0bc9001e03482f1017616a406685e9010e04240a8803f028201a420e84250176001c287403f80d2006e0518564800f10740038319018a046c0c38177019202bc0ce803f0e36015c00d809f014a))) (q (q (ReplayFast.packedGroup 4 0x194000400d80e20102005c251007e1a9a004c06b0ae50016025851c8003000404c81ae800702fc22d4001800e000c002800101260edc004857308d2078a004c069030208cc0654005800a002400580b70e0a19ec01b400b816e06040344009800e001400080670012018c2b0805d00160aea002c005000e00040348009003e1c1400e80170e6615ca004c00500d2007c0d88711009a04ea002c0070007000406080668003001c000803d000600060008573000e00240338005046a0032002c0090002019c003857300d2001400685fb0aaa00d427681a905e2109430d801507ca0cac05c81c3013602840b480c909fa058a002c005001b00342e2400580f20044002800f09da005630d839507ca0cac1ad837f07d600c41c74011830e060c088400f83d2087400c85fb0aaa12e425e84c505fe016c26b80ff029a04dc03980530442059c0228185004600ec00a4001800e002403383b500d2006c00885b90002005c0078363089e148c2b784e907ca0dfc07640018a5e159c00c83b503d610bc317870f0e7214640e982b7098e0a1411c83a900420e44314804f00f60002007c237025e003a008c23500320ed4010839100220d8c094844f0a32149428f85210c6e1244278849d0b960e6435d8153029e082433b83090086126425682f30091) (ReplayFast.packedGroup 2 0x17c002806b01ca03ec0014005888a002c038808302620012003c1c7000d00160588004801b008400683b5055e0002006c0710245002e0058021000210a41db82ac8017008400081c7000e003c00683b70d6a004428086670656106c23e81ad00160a7a008c61b04d20b5c327801304790036006800f80ce)) (q (ReplayFast.packedGroup 1 0x52c1b6815a8007000400380030012137c1da8656800700040038003004200340358573000210a400583b50cae111c317835b025e112c2b740038016) (ReplayFast.packedGroup 0 0x680210002001c035800b000611f401c843702620e6c00080070016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295014 : (runProg 5 (evenMask 217) (s2295014,get4 s2295014 0) p2295014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h44 h48 h50 h56 h58 h64 h84 h92 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u48 (R u44 (R u36 Z2228 36) 44) 48)
  have u42 := (R u48 (R u44 (R u36 Z2234 36) 44) 48)
  have u12 := (R u48 (R u44 (R u36 Z2241 36) 44) 48)
  have u112 := (R u48 Z2435 48)
  have u114 := (R u50 Z2541 50)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2295014 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1277 121),(R u121 Z2938 121),(R Z4115 u42 42)⟩,⟨(R u65 Z421 65),Z1555,Z3317,(R u65 Z421 65)⟩,⟨Z704,(R u101 Z1898 101),Z3826,Z704⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u48 Z2385 48),Z3966,(R u116 (R u84 Z1012 84) 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1364,(R u121 Z3041 121),(R Z4161 u115 115)⟩,⟨Z480,Z1591,Z3388,Z480⟩,⟨Z758,(R u37 (R u7 Z1974 7) 37),Z3877,Z758⟩,⟨(R Z1098 u30 30),(R Z2616 u52 52),Z4015,(R Z1098 u30 30)⟩⟩,⟨⟨Z261,Z1489,(R u121 Z3149 121),Z261⟩,⟨Z538,(R (R Z1630 u30 30) u64 64),Z3574,Z538⟩,⟨(R u65 Z843 65),(R Z2217 u108 108),Z3908,(R u65 Z843 65)⟩,⟨(R u71 Z1158 71),Z2788,(R Z4042 u43 43),(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z332 71),Z1535,Z3211,(R u71 Z332 71)⟩,⟨Z631,Z1712,Z3750,Z631⟩,⟨(R u84 Z904 84),(R u48 Z2343 48),(R Z3943 u12 12),(R u84 Z904 84)⟩,⟨(R u84 Z1220 84),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z4069,(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1302,(R u121 Z2942 121),Z4128⟩,⟨Z446,Z1559,Z3325,Z446⟩,⟨(R u7 Z719 7),(R u37 Z1912 37),Z3830,(R u7 Z719 7)⟩,⟨Z1025,Z2427,(R Z3972 u43 43),Z1025⟩⟩,⟨⟨Z87,Z1384,(R u57 Z3106 57),Z87⟩,⟨Z484,Z1597,Z3458,Z484⟩,⟨(R u48 Z774 48),Z2064,Z3881,(R u48 Z774 48)⟩,⟨Z1107,(R u37 Z2716 37),Z4019,Z1107⟩⟩,⟨⟨Z289,Z1496,(R (R (R Z3180 u30 30) u58 58) u64 64),Z289⟩,⟨Z574,(R Z1653 u92 92),Z3591,Z574⟩,⟨(R u65 Z853 65),(R u37 Z2281 37),Z3920,(R u65 Z853 65)⟩,⟨(R u71 Z1171 71),(R (R Z2802 u114 114) u120 120),Z4050,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1539,(R Z3235 u64 64),(R u71 Z365 71)⟩,⟨(R Z649 u69 69),(R (R Z1759 u100 100) u114 114),Z3762,(R Z649 u69 69)⟩,⟨Z935,Z2362,(R Z3947 u12 12),Z935⟩,⟨(R u57 Z1239 57),(R u57 Z2919 57),Z4077,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1314 u30 30) u58 58),Z2999,(R (R Z4132 u42 42) u43 43)⟩,⟨Z469,Z1580,Z3339,Z469⟩,⟨(R u71 Z736 71),(R u101 Z1937 101),Z3854,(R u71 Z736 71)⟩,⟨Z1054,(R u57 (R u50 Z2490 50) 57),Z3999,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1391 u92 92),(R u57 Z3118 57),(R u71 (R u65 Z115 65) 71)⟩,⟨Z493,Z1603,Z3524,Z493⟩,⟨Z790,(R u121 Z2102 121),(R Z3896 u12 12),Z790⟩,⟨Z1124,Z2753,(R Z4026 u43 43),Z1124⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1527,Z3186,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z595 u92 92) u108 108),(R Z1658 u92 92),Z3615,(R (R Z595 u92 92) u108 108)⟩,⟨(R u50 Z882 50),(R u101 Z2304 101),(R Z3929 u115 115),(R u50 Z882 50)⟩,⟨Z1182,(R u56 Z2811 56),Z4055,Z1182⟩⟩,⟨⟨Z387,Z1544,Z3258,Z387⟩,⟨Z679,(R (R Z1814 u100 100) u115 115),Z3778,Z679⟩,⟨(R u84 Z945 84),Z2374,(R (R Z3955 u12 12) u115 115),(R u84 Z945 84)⟩,⟨(R u57 Z1248 57),(R u57 Z2924 57),(R Z4086 u42 42),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1339 u122 122),(R u124 (R u121 Z3026 121) 124),(R (R Z4142 u43 43) u115 115)⟩,⟨Z476,Z1585,Z3375,Z476⟩,⟨(R u71 Z746 71),(R u101 Z1941 101),Z3873,(R u71 Z746 71)⟩,⟨Z1067,(R (R (R u50 Z2562 50) u52 52) u58 58),Z4004,Z1067⟩⟩,⟨⟨(R u84 Z179 84),(R Z1469 u30 30),(R u121 Z3138 121),(R u84 Z179 84)⟩,⟨Z523,Z1614,Z3566,Z523⟩,⟨Z801,(R (R Z2166 u108 108) u122 122),Z3902,Z801⟩,⟨Z1128,(R u56 Z2767 56),Z4034,Z1128⟩⟩,⟨⟨(R u71 Z327 71),Z1531,(R Z3206 u122 122),(R u71 Z327 71)⟩,⟨Z602,(R u101 (R u65 Z1692 65) 101),Z3620,Z602⟩,⟨(R u84 Z892 84),(R u101 Z2317 101),Z3938,(R u84 Z892 84)⟩,⟨(R u84 Z1209 84),(R (R Z2853 u115 115) u120 120),Z4063,(R u84 Z1209 84)⟩⟩,⟨⟨(R u1 Z398 1),Z1551,Z3294,(R u1 Z398 1)⟩,⟨Z694,(R u101 Z1890 101),Z3786,Z694⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z2378 u112 112),Z3962,(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z1270 121),(R (R u57 Z2929 57) u58 58),(R Z4094 u115 115),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1279 121),(R u121 Z2939 121),(R Z4116 u43 43)⟩,⟨(R u65 Z424 65),Z1556,Z3319,(R u65 Z424 65)⟩,⟨Z705,(R u101 Z1899 101),Z3827,Z705⟩,⟨(R u116 (R u84 Z1015 84) 116),(R u48 Z2392 48),Z3967,(R u116 (R u84 Z1015 84) 116)⟩⟩,⟨⟨(R u65 Z69 65),Z1365,(R u124 (R u116 Z3083 116) 124),Z4167⟩,⟨Z481,Z1592,Z3412,Z481⟩,⟨Z761,(R u101 (R u71 Z1997 71) 101),Z3878,Z761⟩,⟨(R Z1102 u30 30),(R Z2618 u52 52),Z4016,(R Z1102 u30 30)⟩⟩,⟨⟨(R Z270 u5 5),Z1493,(R u121 Z3150 121),(R Z270 u5 5)⟩,⟨Z540,(R (R Z1632 u30 30) u64 64),Z3575,Z540⟩,⟨(R u65 Z847 65),(R Z2218 u108 108),Z3910,(R u65 Z847 65)⟩,⟨(R u71 Z1163 71),Z2799,(R Z4045 u115 115),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1536,(R Z3232 u64 64),(R u71 (R Z333 u69 69) 71)⟩,⟨Z635,(R u50 (R u36 Z1724 36) 50),Z3754,Z635⟩,⟨Z907,(R u48 Z2345 48),(R Z3944 u12 12),Z907⟩,⟨Z1222,(R u56 (R (R Z2882 u40 40) u52 52) 56),(R Z4070 u42 42),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1310 u30 30) u58 58),(R u121 Z2943 121),Z4129⟩,⟨Z457,Z1560,Z3327,Z457⟩,⟨(R u7 Z720 7),(R u37 Z1913 37),Z3832,(R u7 Z720 7)⟩,⟨Z1032,(R Z2430 u112 112),(R Z3975 u115 115),Z1032⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1388 u92 92),(R u57 Z3110 57),(R u7 (R u1 Z99 1) 7)⟩,⟨Z485,Z1598,Z3496,Z485⟩,⟨(R u48 Z778 48),(R u121 Z2093 121),Z3883,(R u48 Z778 48)⟩,⟨Z1109,(R u101 Z2736 101),Z4020,Z1109⟩⟩,⟨⟨Z290,Z1497,(R (R (R Z3181 u30 30) u58 58) u64 64),Z290⟩,⟨Z577,(R Z1654 u92 92),Z3593,Z577⟩,⟨Z859,(R u37 Z2285 37),(R Z3921 u42 42),Z859⟩,⟨(R u71 Z1172 71),(R (R Z2805 u114 114) u120 120),Z4051,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1540,(R Z3236 u64 64),(R u71 Z368 71)⟩,⟨Z652,(R (R Z1761 u100 100) u114 114),Z3763,Z652⟩,⟨(R Z938 u20 20),Z2365,(R Z3949 u12 12),(R Z938 u20 20)⟩,⟨(R u57 Z1242 57),(R u57 Z2920 57),Z4078,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1336 u92 92) u122 122),(R u57 Z3010 57),(R (R Z4135 u42 42) u115 115)⟩,⟨Z470,Z1581,Z3341,Z470⟩,⟨(R u71 Z739 71),(R u101 Z1938 101),Z3861,(R u71 Z739 71)⟩,⟨Z1058,(R u57 (R u50 Z2493 50) 57),Z4000,Z1058⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1392 u92 92),(R u121 Z3132 121),(R u71 (R u65 Z125 65) 71)⟩,⟨Z505,Z1604,Z3534,Z505⟩,⟨Z795,(R u121 Z2106 121),Z3897,Z795⟩,⟨Z1125,(R u56 Z2755 56),(R Z4029 u115 115),Z1125⟩⟩,⟨⟨(R u71 Z319 71),Z1528,Z3187,(R u71 Z319 71)⟩,⟨(R (R Z596 u92 92) u108 108),(R u37 (R u1 Z1666 1) 37),Z3616,(R (R Z596 u92 92) u108 108)⟩,⟨(R u50 Z884 50),(R u101 Z2307 101),(R Z3930 u115 115),(R u50 Z884 50)⟩,⟨(R u56 Z1191 56),(R u56 Z2813 56),(R Z4056 u42 42),(R u56 Z1191 56)⟩⟩,⟨⟨(R u1 Z389 1),Z1545,Z3259,(R u1 Z389 1)⟩,⟨Z680,(R u44 (R u36 Z1820 36) 44),Z3780,Z680⟩,⟨(R u84 Z948 84),Z2375,(R Z3958 u12 12),(R u84 Z948 84)⟩,⟨(R u57 Z1251 57),(R u57 Z2925 57),(R Z4087 u43 43),(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1340 u92 92) u122 122),(R u124 (R u121 Z3028 121) 124),(R Z4145 u43 43)⟩,⟨Z477,Z1588,Z3384,Z477⟩,⟨(R u71 Z748 71),Z1957,Z3874,(R u71 Z748 71)⟩,⟨(R Z1072 u69 69),(R (R (R u50 Z2563 50) u52 52) u58 58),(R Z4008 u42 42),(R Z1072 u69 69)⟩⟩,⟨⟨(R u84 Z181 84),(R Z1470 u30 30),(R u121 Z3142 121),(R u84 Z181 84)⟩,⟨Z525,Z1623,Z3568,Z525⟩,⟨(R Z808 u112 112),(R (R Z2167 u108 108) u122 122),Z3905,(R Z808 u112 112)⟩,⟨(R u7 Z1139 7),(R u56 Z2768 56),Z4035,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z328 71),Z1532,(R Z3207 u122 122),(R u71 Z328 71)⟩,⟨Z609,(R u101 (R u65 Z1698 65) 101),Z3663,Z609⟩,⟨Z895,Z2329,(R Z3939 u12 12),Z895⟩,⟨Z1210,(R (R Z2855 u115 115) u120 120),Z4064,Z1210⟩⟩,⟨⟨(R u1 Z405 1),Z1552,(R u124 Z3297 124),(R u1 Z405 1)⟩,⟨Z699,(R u101 Z1891 101),Z3787,Z699⟩,⟨(R u84 Z1002 84),(R Z2379 u112 112),Z3963,(R u84 Z1002 84)⟩,⟨(R u121 Z1271 121),(R u121 Z2935 121),Z4099,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1280 121),(R u121 Z2940 121),(R Z4117 u43 43)⟩,⟨Z436,Z1557,Z3321,Z436⟩,⟨(R u7 Z707 7),(R u101 Z1901 101),Z3828,(R u7 Z707 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2408 u43 43),Z3969,(R (R u84 Z1017 84) u92 92)⟩⟩,⟨⟨(R u65 Z70 65),Z1367,(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),(R u65 Z70 65)⟩,⟨Z482,Z1594,Z3424,Z482⟩,⟨(R u48 Z768 48),(R u101 (R u71 Z1999 71) 101),Z3879,(R u48 Z768 48)⟩,⟨Z1103,(R u37 Z2712 37),Z4017,Z1103⟩⟩,⟨⟨Z285,Z1494,Z3158,Z285⟩,⟨Z541,Z1634,Z3579,Z541⟩,⟨(R u65 Z849 65),(R Z2220 u108 108),Z3914,(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),(R (R Z2800 u114 114) u120 120),Z4048,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z361 71),Z1537,(R Z3233 u64 64),(R u71 Z361 71)⟩,⟨Z644,(R u50 (R u36 Z1728 36) 50),Z3756,Z644⟩,⟨(R Z915 u114 114),Z2349,(R Z3945 u12 12),(R Z915 u114 114)⟩,⟨(R u84 Z1225 84),(R (R u56 (R (R Z2884 u40 40) u52 52) 56) u64 64),(R Z4071 u43 43),(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1311 u30 30) u58 58),(R u121 Z2944 121),Z4130⟩,⟨(R (R Z462 u12 12) u42 42),Z1566,Z3331,(R (R Z462 u12 12) u42 42)⟩,⟨(R u7 Z725 7),(R u101 Z1932 101),Z3833,(R u7 Z725 7)⟩,⟨(R Z1046 u5 5),(R Z2432 u112 112),Z3978,(R Z1046 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1389 u92 92),(R u57 Z3111 57),(R u7 (R u1 Z100 1) 7)⟩,⟨Z486,Z1601,Z3501,Z486⟩,⟨Z785,(R u121 Z2096 121),Z3886,Z785⟩,⟨Z1121,(R u101 Z2742 101),Z4023,Z1121⟩⟩,⟨⟨Z293,Z1498,(R (R Z3183 u30 30) u58 58),Z293⟩,⟨Z583,(R Z1655 u92 92),Z3613,Z583⟩,⟨Z864,(R u37 Z2291 37),(R Z3922 u42 42),Z864⟩,⟨(R u71 Z1175 71),Z2806,Z4052,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1541,Z3240,(R u71 Z369 71)⟩,⟨(R Z675 u30 30),(R (R Z1762 u100 100) u114 114),Z3764,(R Z675 u30 30)⟩,⟨(R Z940 u20 20),Z2372,(R (R Z3951 u12 12) u42 42),(R Z940 u20 20)⟩,⟨(R u57 Z1244 57),(R u57 Z2922 57),Z4083,(R u57 Z1244 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1337 u92 92) u122 122),(R u57 Z3012 57),(R Z4138 u42 42)⟩,⟨Z472,Z1582,Z3372,Z472⟩,⟨(R u71 Z742 71),(R u101 Z1939 101),Z3866,(R u71 Z742 71)⟩,⟨Z1060,(R u121 Z2532 121),Z4001,Z1060⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1395,(R u121 Z3136 121),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z515 u12 12) u43 43),Z1606,Z3563,(R (R Z515 u12 12) u43 43)⟩,⟨Z796,Z2148,Z3898,Z796⟩,⟨Z1126,(R u56 (R u50 Z2764 50) 56),Z4032,Z1126⟩⟩,⟨⟨(R u71 Z320 71),Z1529,Z3188,(R u71 Z320 71)⟩,⟨(R (R Z597 u92 92) u108 108),(R u37 (R u1 Z1677 1) 37),Z3617,(R (R Z597 u92 92) u108 108)⟩,⟨(R Z885 u20 20),(R u101 Z2311 101),Z3935,(R Z885 u20 20)⟩,⟨(R u56 Z1197 56),Z2832,(R Z4057 u43 43),(R u56 Z1197 56)⟩⟩,⟨⟨(R u1 Z392 1),Z1546,Z3263,(R u1 Z392 1)⟩,⟨Z682,(R u37 (R Z1888 u5 5) 37),Z3783,Z682⟩,⟨(R Z969 u115 115),(R Z2376 u112 112),(R Z3959 u12 12),(R Z969 u115 115)⟩,⟨(R u121 Z1265 121),(R u57 Z2927 57),(R Z4088 u43 43),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1341,(R u124 (R u121 Z3029 121) 124),(R Z4146 u43 43)⟩,⟨Z478,Z1589,Z3385,Z478⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1971 7) 37),Z3875,(R u71 Z749 71)⟩,⟨(R Z1075 u69 69),(R (R (R u50 Z2567 50) u52 52) u58 58),(R Z4009 u43 43),(R Z1075 u69 69)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1472 u30 30),(R u121 Z3143 121),(R u84 Z184 84)⟩,⟨Z526,(R (R Z1628 u30 30) u64 64),Z3570,Z526⟩,⟨(R u1 Z814 1),(R Z2168 u122 122),Z3906,(R u1 Z814 1)⟩,⟨(R u7 Z1148 7),(R u50 Z2771 50),Z4037,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z330 71),Z1533,(R Z3209 u122 122),(R u71 Z330 71)⟩,⟨(R Z621 u5 5),(R u101 (R u65 Z1703 65) 101),Z3665,(R Z621 u5 5)⟩,⟨(R u84 Z901 84),(R u48 Z2332 48),(R Z3941 u12 12),(R u84 Z901 84)⟩,⟨(R u84 Z1213 84),(R (R Z2857 u115 115) u120 120),Z4066,(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z415 65),Z1553,(R u124 Z3303 124),(R u65 Z415 65)⟩,⟨Z701,(R u101 Z1892 101),Z3823,Z701⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z2381 u112 112),Z3964,(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u121 Z1274 121),(R u121 Z2936 121),Z4100,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1288,(R u121 Z2941 121),(R Z4122 u115 115)⟩,⟨Z440,Z1558,Z3322,Z440⟩,⟨(R u7 Z716 7),(R u101 (R Z1904 u69 69) 101),Z3829,(R u7 Z716 7)⟩,⟨Z1023,Z2420,(R Z3971 u42 42),Z1023⟩⟩,⟨⟨(R u65 Z71 65),Z1381,Z3105,(R u65 Z71 65)⟩,⟨Z483,Z1595,Z3443,Z483⟩,⟨Z772,(R u101 (R u71 Z2000 71) 101),Z3880,Z772⟩,⟨Z1104,(R u37 Z2714 37),Z4018,Z1104⟩⟩,⟨⟨Z287,Z1495,(R (R Z3179 u58 58) u64 64),Z287⟩,⟨Z545,Z1641,Z3589,Z545⟩,⟨(R u65 Z851 65),(R Z2221 u108 108),Z3919,(R u65 Z851 65)⟩,⟨(R u71 Z1169 71),(R (R Z2801 u114 114) u120 120),Z4049,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1538,(R Z3234 u64 64),(R u71 Z362 71)⟩,⟨(R Z647 u69 69),Z1756,Z3759,(R Z647 u69 69)⟩,⟨Z917,Z2361,(R Z3946 u12 12),Z917⟩,⟨Z1235,(R (R u56 (R (R Z2885 u40 40) u52 52) 56) u64 64),(R Z4074 u115 115),Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1313 u30 30) u58 58),(R (R u121 Z2945 121) u122 122),Z4131⟩,⟨Z467,Z1569,Z3333,Z467⟩,⟨(R u71 Z733 71),(R u101 Z1936 101),Z3837,(R u71 Z733 71)⟩,⟨Z1051,(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3979,Z1051⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1390 u92 92),(R u57 Z3112 57),(R u7 (R u1 Z101 1) 7)⟩,⟨Z487,Z1602,Z3519,Z487⟩,⟨Z787,(R u121 Z2100 121),(R Z3895 u12 12),Z787⟩,⟨Z1123,Z2748,(R Z4025 u42 42),Z1123⟩⟩,⟨⟨(R Z295 u69 69),Z1499,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z295 u69 69)⟩,⟨(R Z593 u92 92),(R Z1657 u92 92),Z3614,(R Z593 u92 92)⟩,⟨(R u50 Z873 50),(R u37 Z2294 37),(R Z3924 u43 43),(R u50 Z873 50)⟩,⟨Z1177,(R u56 Z2807 56),Z4054,Z1177⟩⟩,⟨⟨Z386,Z1543,Z3247,Z386⟩,⟨(R Z678 u30 30),Z1765,Z3776,(R Z678 u30 30)⟩,⟨(R u84 Z944 84),Z2373,(R (R Z3952 u12 12) u43 43),(R u84 Z944 84)⟩,⟨(R u57 Z1245 57),(R u57 Z2923 57),(R Z4085 u42 42),(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1338 u92 92) u122 122),(R u57 Z3014 57),(R Z4139 u42 42)⟩,⟨Z473,Z1584,Z3373,Z473⟩,⟨(R u71 Z745 71),(R u101 Z1940 101),Z3868,(R u71 Z745 71)⟩,⟨Z1064,(R (R Z2537 u114 114) u115 115),Z4002,Z1064⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1447,(R u121 Z3137 121),(R u71 (R u65 Z127 65) 71)⟩,⟨Z522,Z1611,Z3564,Z522⟩,⟨Z798,(R (R Z2164 u108 108) u122 122),Z3901,Z798⟩,⟨Z1127,(R u56 (R u50 Z2766 50) 56),Z4033,Z1127⟩⟩,⟨⟨(R u71 Z321 71),Z1530,Z3200,(R u71 Z321 71)⟩,⟨(R (R Z598 u92 92) u108 108),(R u37 (R u1 Z1678 1) 37),Z3619,(R (R Z598 u92 92) u108 108)⟩,⟨(R u84 Z891 84),(R u101 Z2313 101),Z3936,(R u84 Z891 84)⟩,⟨(R u56 Z1202 56),Z2847,(R Z4060 u115 115),(R u56 Z1202 56)⟩⟩,⟨⟨(R u1 Z396 1),Z1550,(R u124 Z3291 124),(R u1 Z396 1)⟩,⟨Z685,(R u101 Z1889 101),Z3784,Z685⟩,⟨(R u84 Z999 84),(R Z2377 u112 112),Z3961,(R u84 Z999 84)⟩,⟨(R u121 Z1268 121),(R u57 Z2928 57),(R Z4093 u115 115),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1363,(R u121 Z3038 121),(R Z4160 u115 115)⟩,⟨Z479,Z1590,Z3386,Z479⟩,⟨(R u71 Z751 71),(R u37 (R u7 Z1973 7) 37),Z3876,(R u71 Z751 71)⟩,⟨Z1076,(R Z2615 u52 52),(R Z4012 u115 115),Z1076⟩⟩,⟨⟨(R Z189 u100 100),Z1487,(R u121 Z3144 121),(R Z189 u100 100)⟩,⟨Z529,(R (R Z1629 u30 30) u64 64),Z3572,Z529⟩,⟨(R u1 Z817 1),(R (R Z2169 u108 108) u122 122),Z3907,(R u1 Z817 1)⟩,⟨(R u7 Z1149 7),(R u50 Z2772 50),(R Z4041 u42 42),(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z331 71),Z1534,(R Z3210 u122 122),(R u71 Z331 71)⟩,⟨Z628,(R u101 (R u65 Z1704 65) 101),Z3670,Z628⟩,⟨(R u84 Z902 84),Z2339,(R Z3942 u12 12),(R u84 Z902 84)⟩,⟨(R u84 Z1219 84),(R (R u56 (R (R Z2880 u40 40) u52 52) 56) u64 64),Z4068,(R u84 Z1219 84)⟩⟩,⟨⟨(R u65 Z418 65),Z1554,(R (R Z3314 u112 112) u120 120),(R u65 Z418 65)⟩,⟨Z702,(R u101 Z1896 101),Z3824,Z702⟩,⟨(R u116 (R u84 Z1006 84) 116),Z2382,Z3965,(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u121 Z1276 121),(R u121 Z2937 121),Z4102,(R u121 Z1276 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2295014 ok2295014)
