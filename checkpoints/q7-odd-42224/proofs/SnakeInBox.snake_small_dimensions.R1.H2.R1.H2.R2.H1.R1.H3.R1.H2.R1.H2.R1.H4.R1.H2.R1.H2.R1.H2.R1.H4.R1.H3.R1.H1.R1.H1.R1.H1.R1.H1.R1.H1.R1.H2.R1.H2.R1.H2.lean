import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2469965 : Store4 := (node (node (node (node (node (lf 1204357) (lf 140200686117051) (lf 2072701) (lf 1204357)) (node (lf 270363) (lf 1794259) (lf 117659958689846) (lf 270363)) (node (lf 26391030841380) (lf 15101305041) (lf 26391030841380) (lf 26391030841380)) (node (lf 132503030833321) (lf 139104127590605) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 13490069641) (lf 4362584096) (lf 9408965512754617893054) (lf 13490069641)) (node (lf 53330676293663) (lf 51682952798230) (lf 1867876) (lf 53330676293663)) (node (lf 96218878664867) (lf 130307497435301) (lf 96218878664867) (lf 96218878664867)) (node (lf 34088551858214) (lf 1144046262788341934) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 11879587985) (lf 14362935495) (lf 3211535) (lf 11879587985)) (node (lf 8338730055520019054755) (lf 15101272279) (lf 139654083887216) (lf 8338730055520019054755)) (node (lf 8707709976289488486564) (lf 9076870067985174806694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12953526441) (lf 2023651) (lf 12953526441) (lf 12953526441))) (node (node (lf 10805764233) (lf 14832771277) (lf 102265856147496) (lf 10805764233)) (node (lf 1026915284316102788) (lf 16980386013) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 8781505959783715651750) (lf 16040943787) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 105565801365676) (lf 16577781975) (lf 105565801365676) (lf 105565801365676)))) (node (node (node (lf 11074084997) (lf 140200686117039) (lf 8389492828) (lf 11074084997)) (node (lf 4228128799) (lf 14698569875) (lf 109963645616186) (lf 4228128799)) (node (lf 97318121824393) (lf 15772459235) (lf 97318121824393) (lf 97318121824393)) (node (lf 1466419) (lf 9298240007368015970476) (lf 1466419) (lf 1466419))) (node (node (lf 112159850864772) (lf 12953575609) (lf 17114734817) (lf 112159850864772)) (node (lf 12953329823) (lf 9076798002144061571270) (lf 2080894) (lf 12953329823)) (node (lf 129205167038635) (lf 9003074083391570215076) (lf 129205167038635) (lf 129205167038635)) (node (lf 100617327796375) (lf 16175194349) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 12013756563) (lf 5369307144) (lf 3227943) (lf 12013756563)) (node (lf 6778363941) (lf 1777865) (lf 6778363941) (lf 6778363941)) (node (lf 4228259887) (lf 132506789404873) (lf 4228259887) (lf 4228259887)) (node (lf 549473243359494186) (lf 2056403) (lf 549473243359494186) (lf 549473243359494186))) (node (node (lf 101165808402568) (lf 15906611405) (lf 117659019165736) (lf 101165808402568)) (node (lf 1324087980348211239) (lf 69825498701911) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 62125695672361) (lf 62129722662957) (lf 62125695672361) (lf 62125695672361)) (node (lf 35738356244535) (lf 8389615675) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 13221798021) (lf 140200551866551) (lf 16980353213) (lf 13221798021)) (node (lf 14966595743) (lf 1098999269854691524) (lf 1572928) (lf 14966595743)) (node (lf 128104447385737) (lf 15772442787) (lf 128104447385737) (lf 128104447385737)) (node (lf 12550856883) (lf 132507192090855) (lf 12550856883) (lf 12550856883))) (node (node (lf 1433745) (lf 7121298999747529801888) (lf 16980517057) (lf 1433745)) (node (lf 15101075617) (lf 9076798002144061472918) (lf 138551887888456) (lf 15101075617)) (node (lf 129205167022243) (lf 843814) (lf 129205167022243) (lf 129205167022243)) (node (lf 9076653869361651925158) (lf 1007667) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 12282159251) (lf 8560262138234951729288) (lf 3318163) (lf 12282159251)) (node (lf 125905692565667) (lf 16846151899) (lf 125905692565667) (lf 125905692565667)) (node (lf 11879702695) (lf 132506789388457) (lf 11879702695) (lf 11879702695)) (node (lf 9224227824150620029082) (lf 1728691) (lf 9224227824150620029082) (lf 9224227824150620029082))) (node (node (lf 972878685320429704) (lf 53331750363153) (lf 1409068) (lf 972878685320429704)) (node (lf 100617059377319) (lf 140202699612319) (lf 100617059377319) (lf 100617059377319)) (node (lf 62126769446929) (lf 132507057873125) (lf 62126769446929) (lf 62126769446929)) (node (lf 35738356211759) (lf 16980599019) (lf 35738356211759) (lf 35738356211759)))) (node (node (node (lf 92918464454789) (lf 9371810785588751483038) (lf 69827176546366) (lf 92918464454789)) (node (lf 14966579351) (lf 134155184259268) (lf 139650862661696) (lf 14966579351)) (node (lf 8560118005452542083208) (lf 827428) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12550824083) (lf 140203773485287) (lf 12550824083) (lf 12550824083))) (node (node (lf 5436219409) (lf 15369609413) (lf 139654084690112) (lf 5436219409)) (node (lf 12013838499) (lf 5973401673) (lf 138552827412566) (lf 12013838499)) (node (lf 1417261) (lf 9076870068535266394278) (lf 1417261) (lf 1417261)) (node (lf 9076653868811560468630) (lf 2007267) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 14429905047) (lf 1925325) (lf 3187075) (lf 14429905047)) (node (lf 125905692565637) (lf 8389402717) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040452267) (lf 1080992019110232232) (lf 16040452267) (lf 16040452267)) (node (lf 106115557187757) (lf 2007269) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 120409073868947) (lf 1008921229187940496) (lf 102266795671606) (lf 120409073868947)) (node (lf 127005875364007) (lf 1843297) (lf 127005875364007) (lf 127005875364007)) (node (lf 106114751783081) (lf 139104127639725) (lf 106114751783081) (lf 106114751783081)) (node (lf 96114251522628260181950494) (lf 17114816731) (lf 96114251522628260181950494) (lf 96114251522628260181950494))))) (node (node (node (node (lf 1335429) (lf 106115691372719) (lf 8389607532) (lf 1335429)) (node (lf 761883) (lf 1728659) (lf 138550679928886) (lf 761883)) (node (lf 26391030824968) (lf 15101272273) (lf 26391030824968) (lf 26391030824968)) (node (lf 106114751766673) (lf 139104127590573) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 13490266249) (lf 35738289045536) (lf 17114833137) (lf 13490266249)) (node (lf 4362346513) (lf 5906292758) (lf 1884262) (lf 4362346513)) (node (lf 102816082665643) (lf 9003074085041039229124) (lf 102816082665643) (lf 102816082665643)) (node (lf 34088551858198) (lf 1974385) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 7674638256168252833928) (lf 15436677319) (lf 3244303) (lf 7674638256168252833928)) (node (lf 1351717) (lf 14564384969) (lf 139654889193596) (lf 1351717)) (node (lf 8707655931444491223180) (lf 132506789404901) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 105565532897448) (lf 2023635) (lf 105565532897448) (lf 105565532897448))) (node (node (lf 12416458903) (lf 14832738501) (lf 105564391079976) (lf 12416458903)) (node (lf 1368103) (lf 16980353229) (lf 1368103) (lf 1368103)) (node (lf 1450033) (lf 9224444023324234498218) (lf 1450033) (lf 1450033)) (node (lf 138551150198956) (lf 16577781943) (lf 138551150198956) (lf 138551150198956)))) (node (node (node (lf 13221568645) (lf 140200686117023) (lf 16980599005) (lf 13221568645)) (node (lf 6375858207) (lf 14832836819) (lf 117660227125306) (lf 6375858207)) (node (lf 101716168335497) (lf 15369789603) (lf 101716168335497) (lf 101716168335497)) (node (lf 450611) (lf 1957999) (lf 450611) (lf 450611))) (node (node (lf 112161729912964) (lf 12953575601) (lf 17114734785) (lf 112161729912964)) (node (lf 15100813471) (lf 8191327264458147414166) (lf 117661166649416) (lf 15100813471)) (node (lf 102816082649251) (lf 1892455) (lf 102816082649251) (lf 102816082649251)) (node (lf 105015642742935) (lf 16175194345) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 945853788618670227) (lf 5906178056) (lf 3309863) (lf 945853788618670227)) (node (lf 1315106069726691365) (lf 14967087323) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 4228243495) (lf 132506789404841) (lf 4228243495) (lf 4228243495)) (node (lf 549473243359494170) (lf 2056371) (lf 549473243359494170) (lf 549473243359494170))) (node (node (lf 118757994446984) (lf 14832738445) (lf 131952670539816) (lf 118757994446984)) (node (lf 96218610196643) (lf 123710025195735) (lf 96218610196643) (lf 96218610196643)) (node (lf 62126769446957) (lf 68727060930605) (lf 62126769446957) (lf 62126769446957)) (node (lf 35738356244527) (lf 8523833403) (lf 35738356244527) (lf 35738356244527)))) (node (node (node (lf 1122313) (lf 140200551866543) (lf 9335178535360133824700) (lf 1122313)) (node (lf 10671579287) (lf 120960776290500) (lf 109964048269376) (lf 10671579287)) (node (lf 6789194545579406164104) (lf 1876069) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12282388643) (lf 132507192090799) (lf 12282388643) (lf 12282388643))) (node (node (lf 1433759) (lf 125907840344261) (lf 16980385985) (lf 1433759)) (node (lf 1008911880453079184) (lf 9076798001593970114710) (lf 139651399532616) (lf 1008911880453079184)) (node (lf 837765199746654370) (lf 7382818854) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9076653869361651925142) (lf 999474) (lf 9076653869361651925142) (lf 9076653869361651925142))) (node (node (lf 14429642899) (lf 8560262142083443769480) (lf 3195245) (lf 14429642899)) (node (lf 95119098552453) (lf 14967070875) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819243183) (lf 128108474212521) (lf 12819243183) (lf 12819243183)) (node (lf 9224227824150619963546) (lf 9224480056518695862450) (lf 9224227824150619963546) (lf 9224227824150619963546))) (node (node (lf 118759605141640) (lf 132506252353737) (lf 109962706092076) (lf 118759605141640)) (node (lf 127005338443943) (lf 1008928926708973726) (lf 127005338443943) (lf 127005338443943)) (node (lf 91882494582086001678942224) (lf 132507057873069) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 35738356211743) (lf 16980599003) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 11342520453) (lf 9371810785588483047582) (lf 69827176415294) (lf 11342520453)) (node (lf 14966841503) (lf 134155184308420) (lf 1638472) (lf 14966841503)) (node (lf 8560118009301034123400) (lf 130307766132963) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 837769598262853778) (lf 1144046262788374758) (lf 837769598262853778) (lf 837769598262853778))) (node (node (lf 9731940489) (lf 15369543813) (lf 3227913) (lf 9731940489)) (node (lf 11476983971) (lf 6510288969) (lf 139652339056726) (lf 11476983971)) (node (lf 59926672416805) (lf 8781695141208057757862) (lf 59926672416805) (lf 59926672416805)) (node (lf 106115288719529) (lf 2007251) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 118209782145171) (lf 1925339) (lf 3195259) (lf 118209782145171)) (node (lf 774711505958748292) (lf 15101305051) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12819226791) (lf 1080992018976014504) (lf 12819226791) (lf 12819226791)) (node (lf 139101174472891) (lf 17114783975) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 102265185853586) (lf 1080978823225868432) (lf 105565330604086) (lf 102265185853586)) (node (lf 819750800968704162) (lf 436900847076180000) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 132503030849705) (lf 139104396091621) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115691405495) (lf 17114816699) (lf 106115691405495) (lf 106115691405495))))) (node (node (node (node (lf 1335443) (lf 106115691372703) (lf 8389607516) (lf 1335443)) (node (lf 761889) (lf 14698602707) (lf 105565599039546) (lf 761889)) (node (lf 92919941079177) (lf 8302034753247350751392) (lf 92919941079177) (lf 92919941079177)) (node (lf 106114751733905) (lf 130307497500845) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 900812294115631236) (lf 4362469408) (lf 17114833121) (lf 900812294115631236)) (node (lf 6510092321) (lf 51682952798230) (lf 1966192) (lf 6510092321)) (node (lf 102815948431523) (lf 9003074085041039229092) (lf 102815948431523) (lf 102815948431523)) (node (lf 30239925518358) (lf 62129722499121) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 10403111059) (lf 15436792007) (lf 3260687) (lf 10403111059)) (node (lf 3020234789) (lf 15101272265) (lf 3020234789) (lf 3020234789)) (node (lf 8707709976289488486540) (lf 128108608659657) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1531963) (lf 2023603) (lf 1531963) (lf 1531963))) (node (node (lf 14563942551) (lf 15906480325) (lf 1376296) (lf 14563942551)) (node (lf 56628003282983) (lf 1135030266232520908) (lf 56628003282983) (lf 56628003282983)) (node (lf 62126769446959) (lf 1941613) (lf 62126769446959) (lf 62126769446959)) (node (lf 138551351550124) (lf 16577650871) (lf 138551351550124) (lf 138551351550124)))) (node (node (node (lf 11074117765) (lf 105015911309487) (lf 16980484317) (lf 11074117765)) (node (lf 10805829783) (lf 14832787653) (lf 125356808634426) (lf 10805829783)) (node (lf 128104447402121) (lf 15772475619) (lf 128104447402121) (lf 128104447402121)) (node (lf 483379) (lf 69826572574823) (lf 483379) (lf 483379))) (node (node (lf 148437157003280) (lf 12953575585) (lf 17114603713) (lf 148437157003280)) (node (lf 12953329809) (lf 9076798002144061571222) (lf 125357748158536) (lf 12953329809)) (node (lf 129204361715875) (lf 901223) (lf 129204361715875) (lf 129204361715875)) (node (lf 135801968320663) (lf 16175177961) (lf 135801968320663) (lf 135801968320663))) (node (node (lf 1237015) (lf 48383880929288) (lf 3178801) (lf 1237015)) (node (lf 95119098552483) (lf 14832853203) (lf 95119098552483) (lf 95119098552483)) (node (lf 7449468967) (lf 128108608430249) (lf 7449468967) (lf 7449468967)) (node (lf 7010609527555859234970) (lf 1859795) (lf 7010609527555859234970) (lf 7010609527555859234970))) (node (node (lf 118759605141654) (lf 1712209) (lf 138549740404776) (lf 118759605141654)) (node (lf 100616656707747) (lf 140202833862871) (lf 100616656707747) (lf 100616656707747)) (node (lf 35737416572945) (lf 68726792429613) (lf 35737416572945) (lf 35737416572945)) (node (lf 35738356244511) (lf 1702429936701104186) (lf 35738356244511) (lf 35738356244511)))) (node (node (node (lf 145138219352073) (lf 140200551833775) (lf 2089087) (lf 145138219352073)) (node (lf 12819095707) (lf 134155184308434) (lf 131954281152576) (lf 12819095707)) (node (lf 8560118009301034123428) (lf 884837) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12282388627) (lf 140203907735783) (lf 12282388627) (lf 12282388627))) (node (node (lf 11678236816) (lf 15369576645) (lf 16175079617) (lf 11678236816)) (node (lf 11208532131) (lf 1777753) (lf 125358687682646) (lf 11208532131)) (node (lf 1053937981860438178) (lf 127008828350631) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 9076626847213796245654) (lf 2023669) (lf 9076626847213796245654) (lf 9076626847213796245654))) (node (node (lf 12282224791) (lf 8560262142083443753096) (lf 3285391) (lf 12282224791)) (node (lf 125905692598437) (lf 9224371956933029675162) (lf 125905692598437) (lf 125905692598437)) (node (lf 11745452199) (lf 132506789159081) (lf 11745452199) (lf 11745452199)) (node (lf 9224218816401005428890) (lf 16980549861) (lf 9224218816401005428890) (lf 9224218816401005428890))) (node (node (lf 102815008776339) (lf 123709085524113) (lf 117659287601196) (lf 102815008776339)) (node (lf 127005875314855) (lf 1144037465621479582) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318524526761) (lf 139104127639781) (lf 97318524526761) (lf 97318524526761)) (node (lf 69823350956087) (lf 16980598971) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 13490004101) (lf 1581121) (lf 17114718431) (lf 13490004101)) (node (lf 8191210140627843104918) (lf 1761367) (lf 1753174) (lf 8191210140627843104918)) (node (lf 8560118009301034107016) (lf 134706081112293) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 409636) (lf 1080995317913796782) (lf 409636) (lf 409636))) (node (node (lf 10805715081) (lf 1026932878649892996) (lf 3293449) (lf 10805715081)) (node (lf 12013854883) (lf 14564384969) (lf 139653278580836) (lf 12013854883)) (node (lf 103915460010125) (lf 9076843046387410583718) (lf 103915460010125) (lf 103915460010125)) (node (lf 12953526455) (lf 2007219) (lf 12953526455) (lf 12953526455))) (node (node (lf 118209782210711) (lf 15705260236) (lf 3219847) (lf 118209782210711)) (node (lf 1026915284316102818) (lf 16980353243) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 16040452263) (lf 16040960235) (lf 16040452263) (lf 16040452263)) (node (lf 139100906021037) (lf 17114783959) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 119857371898002) (lf 1080987069898653840) (lf 1490998) (lf 119857371898002)) (node (lf 1035923583082487970) (lf 436900846807679008) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 106114751766697) (lf 132507057823949) (lf 106114751766697) (lf 106114751766697)) (node (lf 106115691405487) (lf 16846250171) (lf 106115691405487) (lf 106115691405487))))) (node (node (node (node (lf 10872832132) (lf 140200686117047) (lf 68727664902236) (lf 10872832132)) (node (lf 50579682574348) (lf 14430134419) (lf 1523770) (lf 50579682574348)) (node (lf 128104447402149) (lf 15504023779) (lf 128104447402149) (lf 128104447402149)) (node (lf 132504104607913) (lf 139104127393965) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1155085) (lf 12953575613) (lf 17114833089) (lf 1155085)) (node (lf 53330676293649) (lf 122610110881991) (lf 2064508) (lf 53330676293649)) (node (lf 129204227498147) (lf 9003056068993060733092) (lf 129204227498147) (lf 129204227498147)) (node (lf 105015642841239) (lf 62129789599792) (lf 105015642841239) (lf 105015642841239))) (node (node (lf 12013723795) (lf 5906235465) (lf 3309861) (lf 12013723795)) (node (lf 6778331173) (lf 1843417) (lf 6778331173) (lf 6778331173)) (node (lf 8707709976289488437388) (lf 128108608659625) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 67624193450011) (lf 2056419) (lf 67624193450011) (lf 67624193450011))) (node (node (lf 14563860617) (lf 13758931085) (lf 109962437656616) (lf 14563860617)) (node (lf 56628540153895) (lf 1826911) (lf 56628540153895) (lf 56628540153895)) (node (lf 35737416605737) (lf 68727060930661) (lf 35737416605737) (lf 35737416605737)) (node (lf 1564735) (lf 8523849851) (lf 1564735) (lf 1564735)))) (node (node (node (lf 13221601413) (lf 105015911309471) (lf 16980484285) (lf 13221601413)) (node (lf 12819112095) (lf 14832836805) (lf 138550948364346) (lf 12819112095)) (node (lf 128104984289445) (lf 15504007331) (lf 128104984289445) (lf 128104984289445)) (node (lf 3959873587) (lf 62129856897071) (lf 3959873587) (lf 3959873587))) (node (node (lf 1302673) (lf 12953559217) (lf 16980517089) (lf 1302673)) (node (lf 15100813457) (lf 9076770979996205891734) (lf 131954818023496) (lf 15100813457)) (node (lf 129205167055019) (lf 7382818854) (lf 129205167055019) (lf 129205167055019)) (node (lf 7010591510958326464662) (lf 8892402629997261095088) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 10671546515) (lf 7969930299079227113608) (lf 3277119) (lf 10671546515)) (node (lf 125905424130211) (lf 14967070931) (lf 125905424130211) (lf 125905424130211)) (node (lf 7449600047) (lf 132506789388489) (lf 7449600047) (lf 7449600047)) (node (lf 9224227824150620029098) (lf 1859763) (lf 9224227824150620029098) (lf 9224227824150620029098))) (node (node (lf 118759605059720) (lf 62128917192777) (lf 105564659515436) (lf 118759605059720)) (node (lf 127004935774371) (lf 140202699612375) (lf 127004935774371) (lf 127004935774371)) (node (lf 62126769446953) (lf 1639371844329701420) (lf 62126769446953) (lf 62126769446953)) (node (lf 69823350956091) (lf 17114833147) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 9731907717) (lf 140200551833759) (lf 69827176546398) (lf 9731907717)) (node (lf 12819095703) (lf 134154915823812) (lf 138551351017536) (lf 12819095703)) (node (lf 8560081976655523119240) (lf 7248584740) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12550824099) (lf 132507192058031) (lf 12550824099) (lf 12550824099))) (node (node (lf 5435957257) (lf 13490495621) (lf 139654890127584) (lf 5435957257)) (node (lf 11476967587) (lf 6510288983) (lf 131955757547606) (lf 11476967587)) (node (lf 1053944579064422562) (lf 9076870068535266394310) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 9076653869361651826838) (lf 2056437) (lf 9076653869361651826838) (lf 9076653869361651826838))) (node (node (lf 14429708439) (lf 1794253) (lf 3252619) (lf 14429708439)) (node (lf 125905424130181) (lf 1810525) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226795) (lf 1080992019110461640) (lf 12819226795) (lf 12819226795)) (node (lf 9224227823600260169882) (lf 2072821) (lf 9224227823600260169882) (lf 9224227823600260169882))) (node (node (lf 120407194820755) (lf 1080987069898653896) (lf 139649520484396) (lf 120407194820755)) (node (lf 127005875298467) (lf 1144036915530088606) (lf 127005875298467) (lf 127005875298467)) (node (lf 106114751783085) (lf 130307900350637) (lf 106114751783085) (lf 106114751783085)) (node (lf 69823216705591) (lf 17114816747) (lf 69823216705591) (lf 69823216705591)))) (node (node (node (lf 11342585993) (lf 4362584112) (lf 17114718399) (lf 11342585993)) (node (lf 1318945) (lf 6308954199) (lf 1835104) (lf 1318945)) (node (lf 1400875) (lf 130307766132933) (lf 1400875) (lf 1400875)) (node (lf 1499191) (lf 1144046262788374702) (lf 1499191) (lf 1499191))) (node (node (lf 14026940553) (lf 127008023060679) (lf 3162383) (lf 14026940553)) (node (lf 12013887651) (lf 1777879) (lf 138554572243056) (lf 12013887651)) (node (lf 6936768500368374268044) (lf 9076870068535266164902) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12416639145) (lf 2056439) (lf 12416639145) (lf 12416639145))) (node (node (lf 963870386419851410) (lf 14027432133) (lf 100066832859176) (lf 963870386419851410)) (node (lf 1026915284114751620) (lf 15101305037) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040583343) (lf 16846282987) (lf 16040583343) (lf 16040583343)) (node (lf 139101174472877) (lf 17114783927) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 119859250970779) (lf 1761491) (lf 109963377180726) (lf 119859250970779)) (node (lf 1384489) (lf 436899747296051232) (lf 1384489) (lf 1384489)) (node (lf 97318390276241) (lf 132507057823917) (lf 97318390276241) (lf 97318390276241)) (node (lf 106115691405471) (lf 16846119099) (lf 106115691405471) (lf 106115691405471))))))
set_option maxRecDepth 524288 in
private def p2469965 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x9722ddc1f7034115ae1fa85650ad6104a0fec23b067d04be0fe812f039d166e1b8832489fb0a1c27e4579837a06ca2a3c197061e03342a3437382520dcc1c883628adb08d416484e48acf0c442b3420d837e0832021c3ff008514ce18385328acf065c2bc4531860e159a119c37d04650d261f2853080b70f9402d41538692054a1bdc37b0b3515961ea856483af0de42b6408d811a017a09ac03d0049024e137824680fb08d414b407983ae024c03e404380f20664002800104b6010c09a81d48b730f041da83248b6f03d41f1836883f707ec0c881b08b0f0b74171825c86d30d1c2c3431781920da418b42b3861e03bc19c405b850e016c159427184e2029c17f45b585d20a7a2d9c00b0225098e14b829504c608f22d8c1150012046a2d7c0d3023914a60c985288b5b0f3414c415781ae047209ac157026916ae011811c8b53064c07b81b48a63065429843c581ae06de0678006835f0f140d74179838206140bc8205006a01540db44e380a2138a2d3c05907ca0afc26f45a586ce10222d1c03500aa01b21b6c0c906da100e0ce83b10805031e06383188afb0f8c2be45a186ce14422cfc50b033904660df811880e306fc02a8070811b01cc046806e8b3b064c00d80068b370d0c2ccc3070b2f0f54191415387220c340a9457b847e15ea287c3d90a1d16561f3854083a7027c0e94593846a0a4a126c26f0499107e20f815f04310bf61c6832c855709bc17e409b818a040a02ec2ab055e15141e8809b00b90a4613f82908b230c341e9458f852e002c037458d85ba0a522c5c237052d162606880d9000d161e183833c898f013417384c68b0b0b2414b407d80fa075a0f9c1f3014208822c1c1550b0515760cb855c8b0702ec09a44ff832213fa2c0c3d1077a0a522bfc04700bd15f60de8205036206cc07c851e8af70f9402c84de8af304c4060457783260654003457587b208d419384e58772139220bc2e9082d05760ae80fa8ae707dc20c4509840e1422286c3e10a1915c618583288adf05bc10f456d870e09722b5c38104b915a61d9818f08f91266260849908461252260c427086213022a6c38307aa104a119c2330a99159e1198345064515961f883750825158e1ae839c8a0f0fac28340458126011402f43b7876e0f2414a41a581c60694026810b80d6042c03645038772140a106c191024a033407680c1078206d40d88055041a00d400f817f0225158600f803482ef07ec0ec81bd0ac608c40bb853b00aa15822b1c17d038208c22b0c191035e06cc1df83e3039e049407e45558332155412e44c785560ab41f0824288bb0f6418483d288a30664228445b87b2131a229c26904ca0a62021c3ff08a6074200cc0190085115e1ec8328809f0664141804f00ea012a19fc3bd07a20a6219dc33b07820cfa229c079000d11460cb800685370aec14d42d587e60b5221ec4510879112622b844887db11741f6444388ba114a1f6c45b07d900b6221802c89d306fc27442d585020b52091c1910245068e0c781a28a470f64291454982b215220a9c3e1047e0cda020c04102a5157e02d81b28abb04940e7455b824e03022acc01f00e501761f2805d0365155e01180728aab0ff409481ce880f0f9c20340bd817a0f4a158c38d06650aae15583c30561074e009806a839b074c1e581cc89fb014c15644e9836606c402a84fc859b0b3416582a8840b08141018034842f06142744215842a085c01a455380b201c22a8c01f0085153e28584d28a9b0d3c191454b87ce10122a4c361026904fe0668125027d151e09280c08a2b0ed41dc851485470134151443b88ae10ea275c1bb09d5151615782b1050a0bd2135c26b0051150e1f4854185b2101229fc27f052d13b61e1829085ab0b7416a415b836a06cc0ad84ec8a7b0f4414b429b84de0bfa149c29307760a6a29dc18302ee00d2220c441005914e60b382248a6f03d40d84535814a0892299c343064914c602d81b48a5f05bc112452d80b206ca295c3470649018603081128a5303b40d8452784720ca228cc155017604da22ac18d09a5113e18383470a31111602c81b481c30dac21f40dd868e0452001c0dd000603820fcc02d03f2111422a844e8a4b08e41484523860e08d41a283268a430f6406b823b064d0bae17582850551147e02a80348a3b027c110451b85020a4228cc0cf0649145e1b883090645145607a833c8a2709141a682408a230f9c2014037849600dc12341a383ee068a285c3b10809048e091850a8a1f08d4191450d847e0aca285c20d039d14261ef81b283ff07f40ff450785d2106a282c2110365140e1e682948a03046c05a811c89ff07ec0d944fd81e200d227dc3830649046607a811889f308fc1f082ae89ef0f9c1b6840289eb0fa420244f381da064c0da44f181da044a0ffc1ff006913ae07884eb04060f161e281b689df03b40c981ae82a7054c276c08f006913ae10181ae89d305e401a44e785020a52272c3cd052d138e164806e89c307dc20d44df84fe0aba26ec307068e0ce226dc27f05511366141829489af02a401a42fb85b20bea26ac0c30339134e062819c89a30dfc19244cf818e0672144c28907a513360c6819c8997062c0ce4459814a0882226c1c1015a007c034443f87d2100a0b9c02d02e610fc22c844c8993039c19744c7846a0a42262c16b043d) (ReplayFast.packedGroup 6 0x106e20d84a28bd317ac251408f811e128a07ec0fd0945147628e84a28b5316a425145918b22128a29bc5370945137626e84a28b6316c425144d189a2128a2f3c5e90945099e13384a28af715ec25145458a8a128a289c513094513ee27d84a286e70dcc251450d8a1a128a2a3c54709450da61b484a28b331664251415382a6128a299c53309450dee1bd84a28afb15f425145318a62128a28ac5150945113e22784a28a47148c25140dd81ba128a27cc4f9094503e607c84a281e703cc25140ef81de128a07bc0f7094508fe11f84a2872f0e5c25143998732128a1c8c39109450c3e18784a281eb03d425143db87b6128a1f0c3e109450d2e1a584a2868f0d1c251434d869a128a1f1c3e309450d161a284a2873b0cac1ce43418682128a19dc33b09450ce619c84a2867b0cf42514337866e128a1cdc32b07350e561ca84a287430cac1d0430d861a128a183c30709450916195824486af0cac1ab42438656090a1a1c34309450d6619583588bcb0fa40c683b28bb702a42ed4553804601642a984eb09ad0a9615b82a48bc30a3c03944f585ae13d21b3c3670bbf0b6420444f1819e13c2032c4d700ca13aa035c2c900d515360ef854c8aa70b0c2a945dd87ae172209ec1ab00d1037e09e800d01bd176e02a806882af006c0ab458381da160a2d6c27f057e0a52270c3eb09c1166e2de85708aeb0dfc0f1452b86ce0c52201c0c506d6100a175c3070a550a1614282a905d60bbc00e4573869616c419742af850e014c15744ed85b20682237c3b509d90e3e23c819c836f15d41a98521036d000e00180b50a25075e0eb846e8667074c12e42a387a20a8c0da40e5871e0394199415d83ee05721e2c3eb0ae50a9e153824083930ff42cd41a186d610220c7c191078901760c781a10392038c02e41b18b5a115a098c131039d0236046806e8247059c09140b9816a02e40d8428986ee0a222afc1950abd0df62eb837c8b07033c08a40938126126a23cc18b031a11e2235c3df0a510d861b0858282d703ac060412382d611aa05dc1230176174e0cc800686fb0df419145d187fe0f4a2cdc3ff0bad05761f5815d03450996184859a801f003c11e8265028515d61a985748b930fd42e445cb87ea17ca0b6c23b0525028e0b680a28b830c1c1a185330646099c2c7c011000d16360eb8412823f008c08f458b80b212e22b4c48707d615a220dc347083515ee1f1857a8a8b0f8c2a2421587be085226fc3d909bd15ee0dd85e48ad709fc2c74545868e177a29cc3d50ad514de1f185e68543077415045278592162a28ec2bd0af514161dd85d289a30d0c26844fb8686174226fc30b0a4d07d61ea81f4898f0f7c282426787c61782007c267001d11160aa85c088370c1c27d43e782e2028e0518224878b0f8c0d8433587ca1112197c3e30a6d0ba60a5832e85430de4094814085130c241924219870e104a00ec01d0951083e1f3818b0765007600e849e83eb0c242ed41d387ae0a042c6401d892207d400e847c82ff034c066800682bb131c20d415b894e0f9c1d94123861e065c05d411983320a22007c00f047903f619e8337016a0572010c26300220a5a00ec4a9093e008400e408f868e0f1408c402181fa0084091849d056e0ba407e8021037e0f8c07a82a1009a023a091c0f507c606fc02c834909e61774003411f8036098a035c023046a0d4c128401d80d600840df80fd0039023e03681af0b96023a010c49f0042124202ec11f018100862f6802101fa17bc02e8103853a0adc2f8405d814a08840f384a3093a0f8c0c880590372137c13f833501750086010849e803b0f9402c805d007a01bc121801d0aed00f61f2805900de01b401e815a8043124401085ec81770fd41eb83d280430084232407d87b201f2010c02100b201aa010c5ef01fa040c010806b8be20adc24e402187ea0cac1f2847103ba048c05d81e7041e151412180210a3a01aa081c167018a14e40e9810281770fd40ee8191017505d60668113016705d40bf8034811f023c05982188b9b038c19842a585d20a9207ec49f0b9a12a205dc0bb01f9173615f82b50be102ee0dc80bb039d03f60dc81cf02aa03f20f7c18d07d607bc2e68081039517ce0ee854c8be316d424e45ef8b2a129a2f6c0a50b9a121a2f5c3d705ba0b8c145859104b916a61f185a88b230fc42c845e1861e178201bc24b006e00522c7c059057e163c00345e387b2178a2efc1bf01ea177c2bb81b48bd306fc07a81ae8bcf03d40bc45e581ea05e408d45e384760a5a06cc23b01b2115a26bc0ad09ad13ee1ea80d509f51586036807300ae15822f0c0f70679085610a84e8816700c4059445d88ba175a00bc01700e5008601080348bbf006c0df80f5035e06d42d8804100d1177600d806e8a270d0428983388bb70dd419445b181ea16c42bb45d9864e175e11c825c8a0b06442824237846e0a4a2eac0b501f5174e1e6828d0651134606a830709a1173e13f85ce8ba30c1c1bf850e85a30b441e94373861a0ff41b945cf857a116a2e6c1ef0441172e0c881b48b93077420940a7814e05c411245c785ae101a2e2c16f0a69170e16b854a8b8302ec07d454f85b2153a2dfc051036914b61f2852c83d307a422c41f583ea1162080c0c50201086e20a821a8b77063c2dd454781de151a293c0d1070a149a2dec377070a)) (q (ReplayFast.packedGroup 6 0x11d41ab84b509ee10c425c40d3837e102c03b408f803206fc03080770006003406b835708560e8c069808f015f12f423b84c106da130a047c003001a035c1ab80d30486169c20584b508ea13dc218858a80ef02c40d34019801a019403b800701ae006203bc00d019e0062032c05100c1006600182430b4e12ac0068357085612cc03283b507860184010804d058e165400c406580060d5c21584b30486169c255800d020e06fc0fd84890b7e0194003852903ce141c1024065801a000c1ab842b096612b4069847309ee10c42584061837e13ac26b8068801f00340df8105003e08140d7400d801e003407884d7037e0f142d1400d800600340df83350456044c011801b003e085410284e9078206bc02880610462015401a800f0026019420080070256030409081e280cb087403284bb0966130c15c8433049a1262032c3b5009a0f0c00c858b05160a5200cc01909620a9421940198032102c21a808e8033102c219400f80ca06fc0078217045601540848068801f003c03281bf0462081400f813d0225003e16481bf045e000c00780670b9a044a007c0af00320b1c11381bf035e038c00681b307860ed428484ef09d608bc0018065056a01a422680130036001c0078431049612bc15884b2801f00d402781e300ee0a6411e800f04b204da03bc03500ee09ac12c81428033089c00681bf03660f0c1da84ef09d602bc117840f003210d41d6811d0036007c01a8453047a0a640038077809601dc17240af844e08bc00681bf015e04542c1811d02ae03c400f8067006a13a42dc840f000e00640278574815f06fc1138065015e06bc0868068815f03741a8800d037e089c296822f00ca000c028805500ce044c27880f1035a0b1c1ec80af0bc20ca406f828b078e0c2417c839d0841037e16582f2815f02bc00340dd86a200340df82270a5a08bc001840f063a0c6c00c805500ce044c07881ad06560b1c17c80dd07920fdc1fc84a281bb0f4c210828105e5006628482f9058d00360df800d0032044c03081a900d1023e25f82fd0985006600681bf0bb6085a006c1950b39000e0df80f50a6e000c08980dd003e15f410283bd07a2179c033811e800714dc0df8003003e04442d8857c800706ac0568031011e14dc0c380f507c606fc06f816b066a081c00680cd061e000c1cf835d06be006429b8187037e0be40d3c2c700e500660b583e307ae16440db82270825003607a81bf01be0cd40b5820707c606d402881ab015a00c429b8187069a163c003800d003201cc0d3839f04b20c0a0d3c0ad037e01cc29b818701ea0f8c1a68513034e0c0e13b8302834f0f341dc82610531037e0d580ad037e069c0ca81930b1e06ac056808f0a6e061c1a681bf0462037c2a88073060609dc130833e835714dc0d581bf0afa08141de83d1032a064c2c785590462163c00380d303c60a2c19f455980ca0a5a283c507058e0f120d3c1a700d106c617083d70b5902be1ec80d7047606c2055c0af015600d22abc283000d078609c81e08aa70b1c17084d88a8b0b142ab433b860e0d1c290833b000d143e21884a48377008c1648072835706ec07a857a80eb06640d58075006909ce00e843884ab0d5413982548193032418c408f8a8a0144047445b83fe073a205c2b90b690b361f0823f059909e6018827887e70c1c1c882650a2e0dc41fe836306e6001405b858e87e30b4c17a43cb87b209942ec43bf85020b6c22d425387c209fc129437d899a122a002c001000a036a101c3bf0796080a168c3f107e6175c1e483d508160a62167c2cf05a10aa6058806c84bf0d14183850e84a708fc154425184a6094412f825c84af095c1be4061838201820c3c1c1030d01ae164806a878b07041e242238586088a0c2c0ad0309127e0de8552886f0b142ac4237859208da00ec43100390be617c843685cb0be4172443985f210e213cc2f904f109f617c827c84ef0be413b42f585f20bd2179c2f905e50c16182849e815f02bc24f40ab8156127a16dc2db093d02c6058849e85830b0424f43018602127a181c303093d09d613a849e84e709cc24f42ed85da127a16fc2df093d10d621a849e858f0b1c24f42e185c2127a217c42f093d1096212849e885b10b424f44338866127a162c2c5093d0076211842f003916ae1ba850e8a630f541c085308ab30f241f88558885310a424f429f85720a7a02ec1f700b9018626b80f100c213aa28cc3550b55050e28c81428b7f06542df457b87c607ea2b1c38b068105460a885d48a7f02b42be434d869a008c2bd406b846a0f64035853f04890abe18383d2844708fc15741f182ca07c411144f9857a13e20c3c34b030e158a2acc3d70b0e0a521e2c0ad0ab10a2e2088230836f07041e883c3051606dc039801f0407081427441b787860f4426b80ad040613a20bcc2c9036d00fe0e080ed0a5205e410182050a02135c01d803f0aa1074618783e303260f4a0d5c1ff03a1061e0c38205003e070408d81ab089904060b4810084570704115821700aa06ba197c38d078905ae0df832e8257065c095816a830b06142a845eb84fe0f841e9457386ca177a251c45304b90cee077833a85530af4154418f831e128a001c00309450bae17584a28ac715cc251432b8656158a05dc0bb094517062e084a285670acc251432f865e128a2dbc5b70945) (ReplayFast.packedGroup 6 0x94e10583670941093e280858e842b085423242238536119a10ac2150922088c11dc24d0949088e2e2820a807b0abc01e421588ca08542534019879a09fc00c42158416128416c850b099d082e128820a8423126c083c2b9020d082e25384a1046614ac252418f8482074a0b3c211031d02160b38225010a167a104c28d047615dc22e414b8612034406c814b036d074e14382af0506065c1a04137894e04dc21782e1058e1294250831703de0fd41eb816103a608520f7c1ef090d03b613f852701da094c11183e108a204ac16740d3859a03b2009c01301a504be0978301075d04be097842f094d04be11983650b8d043e097827d021d06be23684c9090505d610582090069044e142828304b902f618780bc81db093c165825280e312542178496808303b4164802302ea044c02a8071008206ba109c2e7009a143207dc213042203ea16dc2db09cd0b9613a821105790b2e04c82ca85a7105421c42cb882a0bd2161c41507410b0620a839e857b108425442b1885a12a2157c39909510aa617884a88427084c254420b841612a2104c20909510a8e17784a8840308042544207840e12a2150c39509510a6620e84a884230844254428b885612a2144c42709510a1e1ed84a8850b0fe4254428387ee12a213ec3dd095109e61ef84a884eb0fec254427387de12a20aac3c3054500060008154815b0f34056426b86860fca0a0c0d1028100be0df802e8273034409c411987fe046201ec3fd007909a618485aa83930c240e4414385a2050a132c3d70aa5088e1f0822280bf15b402f4259801a16dc14e824084330f5c171821884af0f6412c825684c70d0c18483910671094621284a8849b108c254400982ae0d2c004403d825200f2119c429095107361ec8077058a08d41a7851704ba095c1e68178825f0bb4254408f884a023a034c281058e0b6c14a403b807601a203ac12f00e907260d380d882a3054412685d4832f11141b1414d80a601ba07cc1910ba102b611a83bb04660a0428b825c802f0f0c1e683eb0299002e1f180030016135c05680f90afa0f3c1e88341067a178c1cb835a801706f400b80730afa002c1de853c82f30f6416f85248137026c236415580a201ba0a9c27f057a01f204bc10308d101b6161802306aa054c1f0823f050a0942022c04503aa073404b857e80bf0f6411a817905061612017c0ab00e601b400f851e804b0094017805e828304841ec8571024a065c0e4845b02aa0502130c1350a65093e13f84f882ef05dc0c8853e849b09e41d7414f81a2053a099c3d70265092e0068480824f0c440938362848b0d44132423d8aae098a09cc1d9064900260048470823704e408d401b803611c210cc21908e1036606c8470816702cc238400582720012118c54708e108be1b98470845713ec238421d8bba11c210ac58d08e103ae0758470841b0a24238420582720d82101c5cb08e107962e4847083c7106c238417f82fe11c20efc2a108e105d60ba847083bb134423841d98b7a11c20e5c55d08e106ee26f8470808704e402141b78b1211c20dac55508e106ce29d8470835b0834238417782ee11c209fc13f08e100ae09c802a825304a42384127824e11c20d5c139071106a61bc8470834f0ddc2384125824a11c20bec17d08e1036e09c80da828b05142384187870a11c20c1c38708e105060a08470828f051c2384181870611c20b0c1dd08e10336066847082af06042384155830611c2096c13903c903ae188855a81830c44075812d018102a60e08033015215820a7c59b08e105362dd841901c6158a0a5c557032a0f4a0a1c54d08e104f60a581f880970f5c0254137882a0874139413586fe11c2099c2e1082503460688470826301f42c9828104d20972095c30f000d035606a847082430764238411b8a9204cc0aa83388223077c238410584fe0412087c2c109b5043600685a708d1018622480608213053c174410780c200dc21e844a820b0b040ae406f80da04d4037405d87d60172074c18d07d607dc0e540df81e6044a06ec3fd032e04c2069c2c5016201ca02fc28304fe017a057c0ab060901fe13f82c1052901de16283be80cf0c2c0cb83d280cb110c220405b85a2016a030c32d06620534074405b87aa0aba025c2dd0a3500fe16382a8802300442d9403d861a0d8a00dc1810a3100661208340801f0f441e184e8801b12740df83e500b213cc0078007032a0d242af803d01ea0b0c121800c801f01640df801b057e01ba006c1bf007a0b0402c82870096016c04a82d307e2131c03f4009803616ba001c0030046003c0068009019e044401f83c300ce0ed40104009801a000c00780510012001a001c019000606fc0308055042e173408d4019800600340df8019093e0d5412280650592138c03b824f015e0f14102827d000e09842378528815f000c24f82450592093c0df84e304ea0814180846f0a52001a03bc1bf09c60d4c1aa800d020e043c2c78577016e01dc057820708d502be0df84e3093e000c00680c3015e02b426b8203040a13ac0b0838b0736096c03c8319097a12d424683eb082d02be0df81ba80ef06fc03b408f85ee0c12032c24500220b2411b8077078a093c130827c803301940478019000e000c00680cd019e0d5c1d1842b015d006604780650006090c2d38019001a034c00380cd019e))) (q (q (ReplayFast.packedGroup 6 0x11e01f818d035203e406a8231008e0532008c03f03ba05ac008401f803e0ac2039c5e5090d007e00f847907660fa4243401f806a00fc0c68275040204840e5801f0ae6090406c80238ba617aa00fc01f050e00fc0c68275040204840e5857301b2008c2ab80c307a606240ce4023850e00fc0c680d90046011e08c8006806b0b240b9817100e60a0403e401f850e00fc0c681c1035203e406a817d029a047408a8281050a007c07980ef07a605d401a84d7000e012402382a90139036e08f815701b6129a0adc03f031a05940fb819681b7036c10182c702b20f8c01f818d02ca073402c8241066e0ea400240db8406056401f815b038e06ac02cc165031a07dc0ac83e3007e016413f82ad026e15dc16781d304ba036c07b81f2838f056401f82bf0357144412083650009056e0ec82d906ca101a0acc05f03e1055e253811f007e06342ca82c70a220d9406c85770b86034414a412b88aa123a002c159000a055a08fc47d0316056a075c0b3025503461408557023e03dc06880eb04b9065e0e3825c831f076403b81ad0257038c12e405d80ba129204cc1a9050e063411980df066d01ce06a818d007e054404c813105060abc0cb807281db03f4076825c81af063401f8293052a04c406b827f031d034e069812a81bf06a40c6803f0346037c1ae80b1035507f606a81fc840714441b584a483fb063401f81a900d2053601f80df029a04c2033c3ff00cd000e10480028297052c00141f784ae000a0bcc179000507260e48002839b073400140ad815a000a0fac1fd000507ce131800283e3096400141418282000a0f4c2450005017e02f800282a7054c00140d581aa000a0f2c56d000506de0db80028303060400141e383c6000a06cc0d9000504e609c800281a3034400141df8406000a0a1c143000501f603e800283bb0774001406780ce000a02dc05b0005076612f800283af0b44001407780ee000a0eac33b0005074e1e58002838f09ac00141bb84d2000a035c06b000506b6298800283530d1c00141a789ba000a0d1c2eb000506361838002830f16640014183889e000a0bfc369000505ce1a2800282e3148c001416d8b26000a0b5c22b000505961a18002829f053c00141638b2e000a0acc5330005055e2e0800282a30764001414d841a000a0a3c16d000504fe0fa8002826f178c00141358a0a000a098c5d7000504ae2e78002824b14e4001411f8376000a08bc37b000504162b2800281fb115c00140f98a42000a07ac371000503b60d3800281c70dd400140df864e000a06bc31f0005033e0678002819b035c00140cb869e000a004c00901950326004836e818f061c00140b38702000a058c239000502a6190800281330c8c0014095864a000a038c32900050186184800280bb0d440014041846a000a01fc3d9000500a6001834307b208d412f82c90a2e04c2013c00307b20a0407c402380060c1c1ec832903a6175a00dc2bf029900460018287060e0f641a181350542098412b81510671002618980038942008c24880090006031c23240098046124400884a108fa062c06384650012056c17e850e8013008c23e849100220024081849d0b2a129c1eb801a804700240088595026d008600181bd057e147402c80010b5215aa00dc1c104fe0084004801101da01c42434017803a0b4a004c009018e1282007c051007d00262328009001e004425085a1002202641628027026e125c1708265086e08dc00380cd002e121400d81bf0081006e003847b065e04ac2c0805c802f0f5c013801103ca05842288125039606b40c181d5012a02cc10d813f006200a2007c0090046128400d8011058e009c09b849707ae0b84054821d090a005c0088137092e0b8401382c7015208741eb82fd005e0a541f180f5006200cc007841f0031005e008847b00c207dc0828241002e0a52054c3d7004e139c0eb40238012128400d802280c30bf400840238866129a00dc5a100210026232800900c20044107847c80130b1c01384a502ae06fc00483550046006c271824f04a90026006829d037e009c16384a5048202a41a580090a2a099c11e40a9801a067c1084099816207042a2409182b20b02038c23f03ee13840d18017042501b611f80fc80c3004409b8071086a10cc25f401180da004410584a105b21694030406d80da129a039c287061a0abc19c4021857e008408f80a900e6085c06f84d6810f0bcc10282e480db0a24008406185161292008c011004f0324250401180da08ec248806d042a082c25080e3014a03fc112822102c605940b881e7004e058424381ed00c2021c2c3847d037e05ac07a833f002215da043c28707ae09cc12d830d055e0af420885ad05ce0bcc12585130122026415b80f502160aac164847e80c301840164027804e09cc1eb858708260d9418a402784e60864052822103ce08940b183d70352104c16b8117090e063426680c3028e009c04381c70765045e12d81df036a05fa071c491041601b420081e9014a07c40c583e703e611041f683b280db129c24882150416094c13882d9094a142c0ce80c300da126c146847c80db0b64285819d018602941128459029212940ab80ff03e605cc24d803900460d5417f8117056e038c24e833100d90a360df801a84e303fc15d82d9014a14d422c82fb04e2052413ec08b02e5) (ReplayFast.packedGroup 6 0xcb42f2833101ca0e3407381f8801f006c00b800f05b202942ef8535074a0bfa007c0090002118c00c806b001d005e00b82b5094a007c03e80cb0159007e15d849a802f005c2a78001002e004c05282210146177c17d8109011601940644017802e006e15b82bb0036119c0a984688037000415d806b09350066004800108c601ac24940178026005c2a085350762067409d85de802f004c16c80a508b2089417f8039029209f417d401580020fa408481f880270024248400b82621392004c0090562005425284350013002c004800f0012126a007c2bb0125002e252828b002a143c2f740098026002c14480088017002c007801585fa0002007c153001d004e2198008801f040c25b400b8862002600a8001002e002c03581cd08da12fc1c681af037a003c00882df001205a4009809a801301dc12e80410011005e00a85c30021005600582b080130184004400b8016129a008c2c902d9002e0f2804105b210241b280fd0186167a004c1b701d900160048037087a111a000c0150022075c01f801707c6056400f80050056000417082c704ca10bc0a38433094a12440918007032603dc0e880190716089404f821f074e079c13681b900aa023a002c03f031a0afc13f85eb026e15da000c017002a0004014802702b200b2000c011002e075c00f83e3000a000c08b8001094a0b5c01581590922171405282228003005c00881d7003e0f8c002800305c600040c4825d09aa04fa000c02b007e005c0108241037a0564008801f07c600142f4805b01d600040058135000e030c03780f7009a07ec152837c800b005c0028193003500160088017003e00fc00a81590056075c01a8241000a008c0ed822704820f8c2bc804d054a043422a848a800b03ac00282d2806b00fc0c682bf0b0217aa00fc3e303ae00fc14082dd03a2016c00dc19503ea001a00bc011002e094400b8011049a006c00f8015005b124409185348047075c20981050059006e00b80110056006c1208287031a06a419b82af004604c40c3802d81660972011c017050e00440c681a901f2006c015824102fe03bc2ab805b066e001c024829905a9006e008818d002e0a1c0168023057e09fc09b803f03ae17ac00f801508a2078401a82e304ba038c1578363007602fc0e1801b000d00ee0c681a90306046a01ac03f05220414098402d84fe0afc01f82dd0546011c26c802d05a9008e02f8022802f004400b818f003e00d401d8265058e0b840e18025828e00fc14a808d004a01ba01dc265007e06340d4803b01d6068c0c1858f02c500ee163803f05b500d60d88010805b0ab402b807a802f004400b801f8022007c144402b802201041648173035a06ec025825c804f0a240084023831a05cc0368170803f0044219801f002a008c013809708f2134a013c2bf01a6008c008801f002a075c01f818d057e09fc2f5818909a6117c0ae84608047007c008843100be129401180b301c6009c23e81030956122c074808101060a6a013c2bf0665008e01f81a301860e3a00fc011002a10cc00f8023012e134c0c5847c804700440ed8433003e10c400a818d00be06a407c8241004602cc071840d04ee00ac0c281ff024a06340d480f9002a00440eb804308a2075404881ce804706340d480f903b6075c01f81830826058c16e828f000e04c41e2819900e9007e15f827f026e007a00ac011004600ec24881e30302076400e84a507ce00d412880270b8a1164230846703d607b4137802d0876005412440358076124401a81ee807700440c0802307c6075c01f818d02860b7400180710296161a011c011004600ec126825103c60274252403b804615a401ac0110302075c0b081df043204cc16982dd045e0972011c011051215a40a182e305ba06040eb8111031a03640a08557003e001c02781b504ba06cc0ff8229045a04a40a280450075007e0c683e10175004606d8011003e00d40ac84910052048c0cf84a50046071411284c5011200f423680a3027a0402011c4a50046014a014c287031a0a840b2833700a200a41204051857e016201ac4a701b600440398027850e00fc0c68191004e09d41e980d103920364063825c803f036c15880db0022056400f803500a2014e095846c80a3036c008801f006a0a2c0ac8023094900d6103803f004206f4143818d0322009c13a816709fe014402a808700f1007e253801102ee150c243401181b6004400f8233006a0354253403581b6007c008847d04660a1c2658035018602ac06f80f3034d00d60c681a901f2017c11982c7050e132c06180df0132069c1598241000e014c08540238806038200fc01101b6129c01180d7006a12941b5801e806b0a1c01f818d054205940fb83370672044c12082bf04fe17ac05e811b033613f414b82a303a609740548362804700d413a8287007e06341508165066e0ce4011815b0502019c02380fb05920a9c15e4023831a0cdc01f805f01f20acc011824081c3038423040d78ae6076206ac4a5007b100c232403589da1292008c4a701b600fc0c68011058e07f401a803d071e030c034814d01ae13d4243403d858e0a1c0c6804702a2063414382c7008e00fc06c803d0262053c2ab817904b9011e01f82810232019c09b80068023036c0088072803f10fc2434011803e00442528287008e027624885c508c9)) (q (ReplayFast.packedGroup 4 0xf9c16b85c3080a0cc40738014800b00240098003001a05bc1d180ff001e00fc03482c709b2051c1498005000e04c410f81e70806014c09680dc801b0034253800f00321292006c00f094a000c01f806900260b1c26c8147076e0a4c28180070262003425380c50109003607a803f02720eac093400b8012070c00b40038002003c001842f094a0bf4128400380061192002c001001e00fc03482c7002213640a3850306b204e400340038002002c007803f00d20b1c03580050936006c16f801d04ba120c006802f037e0ae407882fd02aa0a0c13c8003052d0076000800f00d6126c12185c3021e041c125401b800201ac24d800f007e01a416384d9028e01fc1498581000e092c09880cf0572091c14f80c104da0b9c0574005894e000400584cb018601ac121800f00360b5c2e181a1021e126c24e82b90009006e0c5800f007e01a416384d9028e0a4c2c080070262030405581a50ace01ca005c465001e129401f8069058e017400580c3019e03342ab8295052e0b5c09884cb0b3e120c017817b072604ba00cc2d70a9608ca00bc00f058e00fc26c807f0049002e252805d001e00fc03482c703d2002c0e9400f801e005c2e28012802f1194000800f00d6007c000806b0125003e252801d094e000400b800f002615bc053852f0142) (ReplayFast.packedGroup 2 0x800f058e00fc034800301fe00140eb842f04ca0b84008814700fe0a4c14a85810a06002c1288359000e02c409883c301d6025405b80b506c60b0c0af8031006602e40dc827b00c6023a002c003001a00142538001002605bc10f82250112))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469965 : (runProg 5 (evenMask 217) (s2469965,get4 s2469965 0) p2469965).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h10 h14 h26 h28 h30 h33 h52 h58 h59 h60 h64 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u33 Z3913 33)
  have u76 := (R u33 (R Z3946 u12 12) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u106 := (R (R u33 Z4085 33) u42 42)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2469965 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1583,Z3158,(R u65 Z21 65)⟩,⟨(R u14 (R u10 Z653 10) 14),(R u121 (R u106 Z2096 106) 121),Z4042,(R u14 (R u10 Z653 10) 14)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),(R u128 Z2475 128),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z992 u28 28) u52 52) u148 148)⟩,⟨Z1221,Z2796,Z1221,Z1221⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3263,(R u76 Z185 76)⟩,⟨Z768,(R (R (R Z2193 u41 41) u59 59) u171 171),(R u33 Z4091 33),Z768⟩,⟨Z1050,Z2586,Z1050,Z1050⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2857 u103 103),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z1813 u67 67) u97 97) u103 103),Z3384,(R u71 Z368 71)⟩,⟨Z859,(R u76 Z2256 76),Z4164,Z859⟩,⟨Z1124,Z2646,Z1124,Z1124⟩,⟨(R u76 Z1437 76),(R u121 Z2936 121),(R u76 Z1437 76),(R u76 Z1437 76)⟩⟩,⟨⟨(R u76 Z577 76),(R u101 Z1933 101),Z3983,(R u76 Z577 76)⟩,⟨(R Z916 u90 90),(R u106 Z2367 106),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1177,(R u101 Z2742 101),Z1177,Z1177⟩,⟨(R (R Z1547 u78 78) u90 90),(R u121 Z3039 121),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1588,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),(R u65 Z64 65)⟩,⟨(R u7 Z713 7),(R u121 Z2109 121),Z4053,(R u7 Z713 7)⟩,⟨Z1002,(R u121 Z2519 121),Z1002,Z1002⟩,⟨Z1235,Z2803,Z1235,Z1235⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u128 Z1639 128),(R u128 Z3298 128),(R (R Z295 u69 69) u78 78)⟩,⟨(R u76 Z790 76),Z2217,(R u33 Z4101 33),(R u76 Z790 76)⟩,⟨Z1058,Z2592,Z1058,Z1058⟩,⟨Z1381,(R u128 Z2887 128),Z1381,Z1381⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z1841 u34 34) u35 35) u52 52) u164 164),Z3501,(R u65 Z430 65)⟩,⟨(R u26 Z882 26),(R u106 (R u76 Z2264 76) 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1137 7),Z2679,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1469 u30 30) u157 157),(R u121 Z2940 121),(R (R Z1469 u30 30) u157 157),(R (R Z1469 u30 30) u157 157)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),(R u101 Z1939 101),Z3991,(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R Z938 u3 3) u17 17),Z2388,(R (R Z938 u3 3) u17 17),(R (R Z938 u3 3) u17 17)⟩,⟨Z1195,Z2766,Z1195,Z1195⟩,⟨Z1554,(R u57 Z3112 57),Z1554,Z1554⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1592,(R u128 Z3200 128),(R u65 Z71 65)⟩,⟨(R u71 Z740 71),(R u106 Z2164 106),(R u33 Z4065 33),(R u71 Z740 71)⟩,⟨Z1012,(R u121 Z2532 121),Z1012,Z1012⟩,⟨(R u121 Z1274 121),Z2833,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u71 Z321 71),Z1653,(R u128 Z3305 128),(R u71 Z321 71)⟩,⟨(R u76 Z803 76),Z2221,Z4112,(R u76 Z803 76)⟩,⟨Z1067,(R (R (R (R (R Z2618 u35 35) u49 49) u52 52) u59 59) u179 179),Z1067,Z1067⟩,⟨Z1389,(R u57 Z2925 57),Z1389,Z1389⟩⟩,⟨⟨(R u76 Z522 76),Z1868,Z3756,(R u76 Z522 76)⟩,⟨Z897,(R u101 Z2316 101),Z897,Z897⟩,⟨(R u71 Z1161 71),Z2686,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1496,(R u121 Z2944 121),Z1496,Z1496⟩⟩,⟨⟨(R u76 Z597 76),Z2029,(R u33 Z4003 33),(R u76 Z597 76)⟩,⟨Z948,Z2424,Z948,Z948⟩,⟨Z1202,Z2780,Z1202,Z1202⟩,⟨Z1558,(R u121 Z3136 121),Z1558,Z1558⟩⟩⟩,⟨⟨⟨Z179,Z1603,(R (R (R Z3233 u59 59) u64 64) u191 191),Z179⟩,⟨(R u71 Z749 71),(R u106 (R Z2168 u74 74) 106),Z4078,(R u71 Z749 71)⟩,⟨Z1020,(R (R (R (R (R Z2565 u34 34) u49 49) u52 52) u58 58) u178 178),Z1020,Z1020⟩,⟨(R u121 Z1280 121),Z2843,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u7 Z344 7),(R u106 Z1755 106),(R u128 (R Z3315 u124 124) 128),(R u7 Z344 7)⟩,⟨(R u65 Z845 65),(R u60 Z2231 60),Z4145,(R u65 Z845 65)⟩,⟨Z1076,Z2642,Z1076,Z1076⟩,⟨Z1393,(R u121 Z2932 121),Z1393,Z1393⟩⟩,⟨⟨(R u76 Z529 76),(R u101 Z1892 101),Z3866,(R u76 Z529 76)⟩,⟨Z909,(R u14 Z2345 14),Z909,Z909⟩,⟨(R u71 Z1171 71),(R Z2698 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1528,(R u121 (R u106 Z2980 106) 121),Z1528,Z1528⟩⟩,⟨⟨Z644,(R Z2059 u103 103),Z4034,Z644⟩,⟨Z961,Z2435,Z961,Z961⟩,⟨Z1213,Z2788,Z1213,Z1213⟩,⟨Z1579,(R u121 Z3143 121),Z1579,Z1579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1584,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),(R u65 Z22 65)⟩,⟨(R u14 (R u10 Z659 10) 14),(R u121 (R u106 Z2100 106) 121),Z4048,(R u14 (R u10 Z659 10) 14)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),(R u128 Z2478 128),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z996 u28 28) u52 52) u148 148)⟩,⟨Z1222,Z2797,Z1222,Z1222⟩⟩,⟨⟨(R u76 Z187 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u128 Z3292 128),(R u76 Z187 76)⟩,⟨(R u14 Z772 14),(R (R (R (R Z2194 u35 35) u41 41) u59 59) u171 171),(R u33 Z4093 33),(R u14 Z772 14)⟩,⟨Z1051,Z2588,Z1051,Z1051⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2859,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z386,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3385,Z386⟩,⟨Z864,(R u76 Z2258 76),Z4167,Z864⟩,⟨Z1125,Z2674,Z1125,Z1125⟩,⟨(R (R Z1442 u90 90) u124 124),(R u121 Z2937 121),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩⟩,⟨⟨(R u76 Z578 76),(R u101 Z1936 101),Z3984,(R u76 Z578 76)⟩,⟨Z917,(R u106 Z2372 106),Z917,Z917⟩,⟨Z1182,Z2748,Z1182,Z1182⟩,⟨(R (R Z1551 u78 78) u90 90),(R u121 Z3040 121),(R (R Z1551 u78 78) u90 90),(R (R Z1551 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1589,(R u128 Z3187 128),(R u65 Z65 65)⟩,⟨(R u7 Z725 7),(R u106 Z2144 106),Z4057,(R u7 Z725 7)⟩,⟨Z1004,(R u121 Z2523 121),Z1004,Z1004⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2806,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u128 Z1641 128),(R u128 Z3299 128),(R (R Z298 u69 69) u78 78)⟩,⟨(R u76 Z791 76),Z2218,Z4106,(R u76 Z791 76)⟩,⟨Z1060,Z2594,Z1060,Z1060⟩,⟨Z1384,(R u128 Z2890 128),Z1384,Z1384⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R (R Z1842 u34 34) u35 35) u52 52) u164 164),Z3505,(R Z436 u74 74)⟩,⟨(R (R Z887 u2 2) u17 17),(R u101 Z2304 101),(R (R Z887 u2 2) u17 17),(R (R Z887 u2 2) u17 17)⟩,⟨(R u7 Z1146 7),Z2680,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1470 u30 30) u157 157),(R u121 Z2941 121),(R (R Z1470 u30 30) u157 157),(R (R Z1470 u30 30) u157 157)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R u101 Z1940 101),Z3995,(R u76 (R Z594 u74 74) 76)⟩,⟨Z944,Z2409,Z944,Z944⟩,⟨Z1197,Z2768,Z1197,Z1197⟩,⟨Z1555,(R u57 Z3118 57),Z1555,Z1555⟩⟩⟩,⟨⟨⟨Z141,Z1594,Z3209,Z141⟩,⟨(R u71 Z742 71),(R u106 (R Z2165 u74 74) 106),Z4067,(R u71 Z742 71)⟩,⟨Z1017,Z2541,Z1017,Z1017⟩,⟨(R u121 Z1276 121),Z2836,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u71 Z330 71),Z1750,(R u128 Z3306 128),(R u71 Z330 71)⟩,⟨(R Z808 u78 78),Z2222,Z4113,(R Z808 u78 78)⟩,⟨(R Z1070 u69 69),(R (R (R (R Z2619 u35 35) u52 52) u59 59) u179 179),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1390,(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),Z1390,Z1390⟩⟩,⟨⟨(R u76 Z523 76),Z1869,Z3811,(R u76 Z523 76)⟩,⟨Z902,(R u101 Z2317 101),Z902,Z902⟩,⟨(R u71 Z1163 71),Z2689,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1497,(R u121 Z2945 121),Z1497,Z1497⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),Z2054,Z4005,(R u76 (R Z598 u74 74) 76)⟩,⟨Z950,(R Z2430 u103 103),Z950,Z950⟩,⟨Z1205,Z2783,Z1205,Z1205⟩,⟨Z1559,(R u121 Z3137 121),Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z1604,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u76 Z181 76)⟩,⟨(R u71 Z751 71),(R u106 (R Z2169 u74 74) 106),(R u33 Z4079 33),(R u71 Z751 71)⟩,⟨Z1021,Z2568,Z1021,Z1021⟩,⟨(R Z1282 u90 90),(R Z2853 u103 103),(R Z1282 u90 90),(R Z1282 u90 90)⟩⟩,⟨⟨(R u71 Z361 71),(R u106 Z1758 106),Z3353,(R u71 Z361 71)⟩,⟨(R u65 Z849 65),(R u60 Z2240 60),Z4146,(R u65 Z849 65)⟩,⟨Z1089,Z2643,Z1089,Z1089⟩,⟨Z1425,(R u121 Z2933 121),Z1425,Z1425⟩⟩,⟨⟨Z535,(R u101 Z1901 101),Z3867,Z535⟩,⟨(R Z911 u90 90),(R u106 Z2356 106),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u71 Z1172 71),(R Z2699 u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1530,(R u121 Z3036 121),Z1530,Z1530⟩⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z2060 u103 103),Z4035,(R (R Z646 u69 69) u78 78)⟩,⟨(R Z964 u67 67),(R (R Z2458 u64 64) u176 176),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1215,Z2790,Z1215,Z1215⟩,⟨Z1580,(R u121 Z3144 121),Z1580,Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1585,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),(R u65 Z31 65)⟩,⟨(R u14 (R u10 Z665 10) 14),(R u121 Z2102 121),Z4050,(R u14 (R u10 Z665 10) 14)⟩,⟨Z999,Z2483,Z999,Z999⟩,⟨Z1225,Z2798,Z1225,Z1225⟩⟩,⟨⟨(R Z190 u67 67),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u128 Z3293 128),(R Z190 u67 67)⟩,⟨(R u14 Z774 14),(R (R (R Z2195 u35 35) u59 59) u171 171),(R u33 Z4095 33),(R u14 Z774 14)⟩,⟨Z1054,Z2589,Z1054,Z1054⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2875,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3386,(R u65 Z424 65)⟩,⟨(R u26 Z875 26),(R u106 Z2260 106),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1126,Z2676,Z1126,Z1126⟩,⟨Z1447,(R u121 Z2938 121),Z1447,Z1447⟩⟩,⟨⟨(R u76 Z579 76),(R u101 Z1937 101),(R u33 Z3985 33),(R u76 Z579 76)⟩,⟨Z924,(R Z2379 u78 78),Z924,Z924⟩,⟨Z1191,Z2753,Z1191,Z1191⟩,⟨(R (R Z1552 u78 78) u90 90),(R u121 Z3041 121),(R (R Z1552 u78 78) u90 90),(R (R Z1552 u78 78) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1590,(R u128 Z3198 128),(R u65 Z67 65)⟩,⟨(R u71 Z736 71),(R u106 Z2148 106),Z4059,(R u71 Z736 71)⟩,⟨Z1006,(R u121 Z2525 121),Z1006,Z1006⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2811,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u128 Z1642 128),(R u128 Z3300 128),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R u76 Z801 76),Z2219,Z4108,(R u76 Z801 76)⟩,⟨Z1062,(R (R (R (R (R Z2615 u35 35) u49 49) u52 52) u59 59) u179 179),Z1062,Z1062⟩,⟨Z1387,(R u128 Z2896 128),Z1387,Z1387⟩⟩,⟨⟨Z493,(R (R (R Z1843 u35 35) u52 52) u164 164),Z3545,Z493⟩,⟨Z891,(R u101 Z2307 101),Z891,Z891⟩,⟨(R u7 Z1148 7),Z2683,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1494,(R u121 Z2942 121),Z1494,Z1494⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z2011,Z3997,(R u76 (R Z595 u74 74) 76)⟩,⟨Z945,Z2414,Z945,Z945⟩,⟨Z1199,Z2771,Z1199,Z1199⟩,⟨Z1556,(R (R Z3129 u45 45) u53 53),Z1556,Z1556⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u12 12),Z1597,Z3211,(R (R (R Z162 u2 2) u3 3) u12 12)⟩,⟨(R u71 Z745 71),(R u106 (R Z2166 u74 74) 106),Z4075,(R u71 Z745 71)⟩,⟨Z1018,(R (R (R (R (R Z2562 u34 34) u49 49) u52 52) u58 58) u178 178),Z1018,Z1018⟩,⟨(R u121 Z1277 121),Z2837,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u106 Z1752 106),(R u128 Z3310 128),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R u65 Z840 65),Z2223,Z4141,(R u65 Z840 65)⟩,⟨(R Z1072 u69 69),Z2636,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1391,(R u121 Z2930 121),Z1391,Z1391⟩⟩,⟨⟨(R u76 Z525 76),Z1870,Z3823,(R u76 Z525 76)⟩,⟨Z903,Z2325,Z903,Z903⟩,⟨(R u71 Z1167 71),Z2692,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1498,(R u121 Z2977 121),Z1498,Z1498⟩⟩,⟨⟨Z637,Z2055,Z4009,Z637⟩,⟨Z952,(R Z2432 u103 103),Z952,Z952⟩,⟨Z1209,Z2784,Z1209,Z1209⟩,⟨Z1560,(R u121 Z3138 121),Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z1606,(R u128 Z3245 128),(R u76 Z182 76)⟩,⟨Z754,Z2170,(R u33 Z4087 33),Z754⟩,⟨Z1022,Z2578,Z1022,Z1022⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2855 u103 103),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1761 u97 97),Z3357,(R u71 Z365 71)⟩,⟨(R u65 Z851 65),(R u106 Z2251 106),Z4157,(R u65 Z851 65)⟩,⟨Z1119,Z2644,Z1119,Z1119⟩,⟨(R u76 Z1426 76),(R u121 Z2934 121),(R u76 Z1426 76),(R u76 Z1426 76)⟩⟩,⟨⟨Z538,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3868,Z538⟩,⟨(R Z912 u90 90),(R u106 Z2361 106),(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u71 Z1174 71),(R u101 Z2729 101),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1535,(R u121 Z3037 121),Z1535,Z1535⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z2061 u103 103),(R u33 Z4036 33),(R (R Z647 u69 69) u78 78)⟩,⟨(R Z966 u67 67),(R (R Z2460 u64 64) u176 176),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1219,Z2791,Z1219,Z1219⟩,⟨Z1581,(R u121 Z3149 121),Z1581,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1586,(R (R (R Z3183 u30 30) u58 58) u190 190),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u121 Z2106 121),(R u33 Z4051 33),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,⟨Z1000,(R u121 Z2516 121),Z1000,Z1000⟩,⟨Z1226,Z2799,Z1226,Z1226⟩⟩,⟨⟨Z247,(R u128 Z1636 128),(R u128 Z3294 128),Z247⟩,⟨Z778,Z2201,(R u33 Z4099 33),Z778⟩,⟨Z1056,Z2591,Z1056,Z1056⟩,⟨Z1379,(R (R (R Z2884 u52 52) u64 64) u184 184),Z1379,Z1379⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z1839 u34 34) u35 35) u52 52) u164 164),Z3495,(R u65 Z427 65)⟩,⟨(R u26 Z879 26),(R u106 (R u76 Z2262 76) 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1128,Z2677,Z1128,Z1128⟩,⟨Z1463,(R u121 Z2939 121),Z1463,Z1463⟩⟩,⟨⟨(R u76 Z581 76),(R u101 Z1938 101),Z3987,(R u76 Z581 76)⟩,⟨Z926,Z2382,Z926,Z926⟩,⟨Z1193,Z2764,Z1193,Z1193⟩,⟨Z1553,(R u57 Z3106 57),Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1591,(R u128 Z3199 128),(R u65 Z68 65)⟩,⟨(R u71 Z739 71),(R u106 Z2154 106),Z4063,(R u71 Z739 71)⟩,⟨Z1009,(R u121 Z2529 121),Z1009,Z1009⟩,⟨(R u57 Z1248 57),Z2813,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u71 Z320 71),(R u128 Z1647 128),(R u128 Z3304 128),(R u71 Z320 71)⟩,⟨(R u76 Z802 76),Z2220,Z4110,(R u76 Z802 76)⟩,⟨Z1064,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z1064,Z1064⟩,⟨Z1388,Z2908,Z1388,Z1388⟩⟩,⟨⟨(R u76 Z520 76),Z1866,Z3610,(R u76 Z520 76)⟩,⟨Z894,(R u101 Z2313 101),Z894,Z894⟩,⟨(R u7 Z1149 7),Z2685,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1495,(R u121 Z2943 121),Z1495,Z1495⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z2028,Z4002,(R u76 (R Z596 u74 74) 76)⟩,⟨Z947,Z2420,Z947,Z947⟩,⟨Z1200,(R (R Z2776 u38 38) u53 53),Z1200,Z1200⟩,⟨Z1557,(R u121 Z3132 121),Z1557,Z1557⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z1598,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u76 Z178 76)⟩,⟨(R u71 Z748 71),(R u106 (R Z2167 u74 74) 106),Z4077,(R u71 Z748 71)⟩,⟨Z1019,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178),Z1019,Z1019⟩,⟨(R u121 Z1279 121),Z2839,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u7 Z341 7),(R u106 Z1753 106),(R u128 (R Z3311 u124 124) 128),(R u7 Z341 7)⟩,⟨(R u65 Z843 65),(R u60 Z2229 60),Z4143,(R u65 Z843 65)⟩,⟨(R Z1075 u69 69),Z2641,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1392,(R u121 Z2931 121),Z1392,Z1392⟩⟩,⟨⟨(R u76 Z526 76),(R u101 Z1891 101),Z3854,(R u76 Z526 76)⟩,⟨Z906,Z2329,Z906,Z906⟩,⟨(R u71 Z1169 71),(R Z2694 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1499,(R u121 (R u106 Z2978 106) 121),Z1499,Z1499⟩⟩,⟨⟨Z638,(R Z2058 u103 103),Z4016,Z638⟩,⟨Z958,(R Z2434 u103 103),Z958,Z958⟩,⟨Z1210,Z2786,Z1210,Z1210⟩,⟨Z1566,(R u121 Z3142 121),Z1566,Z1566⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u128 Z3246 128),(R u76 Z184 76)⟩,⟨Z758,(R (R (R (R Z2191 u35 35) u41 41) u59 59) u171 171),(R u33 Z4089 33),Z758⟩,⟨Z1023,Z2579,Z1023,Z1023⟩,⟨Z1341,(R Z2856 u103 103),Z1341,Z1341⟩⟩,⟨⟨(R u71 Z367 71),Z1799,Z3382,(R u71 Z367 71)⟩,⟨(R u65 Z854 65),(R u106 (R u76 Z2253 76) 106),Z4163,(R u65 Z854 65)⟩,⟨Z1123,Z2645,Z1123,Z1123⟩,⟨(R u76 Z1428 76),(R u121 Z2935 121),(R u76 Z1428 76),(R u76 Z1428 76)⟩⟩,⟨⟨(R Z545 u67 67),(R u101 Z1932 101),Z3982,(R Z545 u67 67)⟩,⟨(R Z915 u90 90),(R u106 Z2366 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z1175 71),(R u101 Z2740 101),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1541,(R u121 Z3038 121),Z1541,Z1541⟩⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R u121 (R u106 Z2093 106) 121),Z4038,(R (R Z649 u69 69) u78 78)⟩,⟨Z970,(R (R Z2461 u64 64) u176 176),Z970,Z970⟩,⟨Z1220,Z2792,Z1220,Z1220⟩,⟨Z1582,(R u121 Z3150 121),Z1582,Z1582⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2469965 ok2469965)
