import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105563585773596) (lf 155653) (lf 155653)) (lf 6644080675) (lf 55530505183301) (lf 811091)) (node (node (lf 385041) (lf 12885450816) (lf 385041) (lf 385041)) (lf 128104984289417) (lf 5436448841) (lf 3260687)) (node (lf 117108525670533) (lf 4362477609) (lf 1826971) (lf 3457353)) (node (lf 1286173) (lf 106115557187757) (lf 130857454854342) (lf 3539321))) (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 3020201989) (lf 125358554259588) (lf 25233924184)) (node (node (lf 3288473609) (lf 16643981379) (lf 3288473609) (lf 3288473609)) (lf 102266259734699) (lf 12544200348022960848916) (lf 3522845)) (node (lf 84023517546408279781031942) (lf 417811) (lf 1135030266232471708) (lf 3490133)) (node (lf 2214846487) (lf 35738356244527) (lf 1049465172316979368) (lf 11275395112))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 56628540137507) (lf 12101424440460528091144) (lf 139104060407996)) (node (node (lf 1204243) (lf 16912449615) (lf 1204243) (lf 1204243)) (lf 8707709976289488486540) (lf 122060220711062) (lf 3391789)) (node (lf 48930482233365) (lf 104465954168998) (lf 8302034753247350751392) (lf 3342691)) (node (lf 8191210140627843104918) (lf 140200686117023) (lf 8389501029) (lf 14362001415))) (node (node (node (lf 110511187370117) (lf 126456051843126) (lf 110511187370117) (lf 110511187370117)) (lf 1384489) (lf 8560262142083443753096) (lf 3350935)) (node (node (lf 15944596496389) (lf 16644833400) (lf 15944596496389) (lf 15944596496389)) (lf 16040468655) (lf 136904298930391) (lf 3350935)) (node (lf 7969822190145161576584) (lf 1116998273120780440) (lf 1603340847750594628) (lf 3342703)) (node (lf 88521223381137) (lf 106115691421881) (lf 13503516619794991923246) (lf 102264782405656)))) (node (node (node (node (lf 1106053) (lf 116558702215196) (lf 1106053) (lf 1106053)) (lf 93469629776035) (lf 55531042086981) (lf 2072825)) (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8560118005452542083208) (lf 14027391120) (lf 3178773)) (node (lf 954848893111279748) (lf 106114751783085) (lf 68725718556701) (lf 3244363)) (node (lf 88521223397517) (lf 139100906021037) (lf 136904835916005) (lf 3391869))) (node (node (node (lf 13221568645) (lf 117659019165736) (lf 13221568645) (lf 13221568645)) (lf 95119098552483) (lf 98531217785703672605851654) (lf 8389615723)) (node (node (lf 5436219409) (lf 116561655005256) (lf 5436219409) (lf 5436219409)) (lf 11068532859376786292748) (lf 990910679573102740) (lf 3178789)) (node (lf 100615985504407) (lf 409636) (lf 17114603743) (lf 3473751)) (node (lf 4228112407) (lf 34638576148527) (lf 7315742819) (lf 12214919222))) (node (node (node (lf 1122313) (lf 136350985551916) (lf 1122313) (lf 1122313)) (lf 88859811120685952352403462) (lf 114912455614661) (lf 17114579134)) (node (node (lf 5570207763) (lf 125358553464916) (lf 5570207763) (lf 5570207763)) (lf 3288719403) (lf 48934106603545) (lf 3359031)) (node (lf 10330573011789929414664) (lf 104465886920854) (lf 1013430876934635680) (lf 3457381)) (node (lf 18143888220177) (lf 140200551866543) (lf 8389500973) (lf 15301640199))) (node (node (node (lf 110512261177481) (lf 105565599039546) (lf 110512261177481) (lf 110512261177481)) (lf 1333091880732508196) (lf 5436448837) (lf 3514795)) (node (node (lf 46730922074117) (lf 138553766936676) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 123709622493385) (lf 3473729)) (node (lf 32437539397651) (lf 11584834533905444192282) (lf 130307766132933) (lf 3457393)) (node (lf 123705863938193) (lf 7121298999747529801888) (lf 7449976913) (lf 10201194520)))) (node (node (node (node (lf 1335431) (lf 126454307012636) (lf 1335431) (lf 1335431)) (lf 3020202019) (lf 97926681115943859833552900) (lf 2072789)) (node (node (lf 1302663) (lf 138551351017536) (lf 1302663) (lf 1302663)) (lf 32438747504683) (lf 1744981) (lf 3375385)) (node (lf 30238650343447) (lf 106114751766673) (lf 15101305045) (lf 3178833)) (node (lf 6936696433977169445004) (lf 139101174472861) (lf 136904835915945) (lf 3506557))) (node (node (node (lf 13221666949) (lf 138549740404776) (lf 13221666949) (lf 13221666949)) (lf 125905692598437) (lf 126458200121478) (lf 68727732019293)) (node (node (lf 14026940557) (lf 136352864600136) (lf 14026940557) (lf 14026940557)) (lf 130304007577771) (lf 12617996333166656897046) (lf 3227943)) (node (lf 118209782145171) (lf 294932) (lf 140202833862815) (lf 3277149)) (node (lf 10805829783) (lf 106115691405495) (lf 109412288176133265261609002) (lf 12886007872))) (node (node (node (lf 40133852274697) (lf 105565330604086) (lf 40133852274697) (lf 40133852274697)) (lf 127005338443943) (lf 128107668906181) (lf 3187075)) (node (node (lf 10403094675) (lf 17047388244) (lf 10403094675) (lf 10403094675)) (lf 3154468903) (lf 66526426865737) (lf 3522871)) (node (lf 119307280507029) (lf 101717107875993) (lf 7181492323) (lf 3408231)) (node (lf 10625473221738958618640) (lf 7084410014100092207262) (lf 68726792233005) (lf 16912449543))) (node (node (node (lf 9887797112474236461060) (lf 116560715481146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 97318121824421) (lf 7315497029) (lf 3227913)) (node (node (lf 5704425477) (lf 138555109113976) (lf 5704425477) (lf 5704425477)) (lf 35737416622125) (lf 136903762026649) (lf 3227973)) (node (lf 102815008792731) (lf 11585104749883086422042) (lf 61029808136231) (lf 3424627)) (node (lf 123708011454617) (lf 869299194036617376) (lf 202317522370608) (lf 125354526933016)))) (node (node (node (node (lf 1409359877) (lf 94569274638376) (lf 1409359877) (lf 1409359877)) (lf 55528357437477) (lf 125908377182341) (lf 25233924184)) (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 96218878664867) (lf 51132995510293) (lf 3522841)) (node (lf 47832446984211) (lf 864788446778294416) (lf 16980353181) (lf 3375445)) (node (lf 8117414155484147122316) (lf 1135011022429847708) (lf 128108474212521) (lf 10201653272))) (node (node (node (lf 73735) (lf 105564659515436) (lf 73735) (lf 73735)) (lf 1368103) (lf 48933703852101) (lf 1711436586065690716)) (node (node (lf 11879587985) (lf 14362001487) (lf 11879587985) (lf 11879587985)) (lf 130304007577741) (lf 122060287959238) (lf 3457321)) (node (lf 1253401) (lf 1396146124410372118) (lf 123710025212121) (lf 3277151)) (node (lf 12819095707) (lf 106115691372719) (lf 7315742765) (lf 647175))) (node (node (node (lf 79791760605864921497911300) (lf 116560447045686) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005875364007) (lf 7969930299079227113608) (lf 3260675)) (node (node (lf 1677893651) (lf 138552827412566) (lf 1677893651) (lf 1677893651)) (lf 7449600047) (lf 123709622509781) (lf 3522875)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 59930162520133) (lf 3178861)) (node (lf 123705863954589) (lf 175926223028272) (lf 15906668716) (lf 85772107743256))) (node (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (lf 101716168335497) (lf 647239) (lf 3244301)) (node (lf 117108525670547) (lf 35737416605737) (lf 136903761928345) (lf 3342663)) (node (lf 12550643867) (lf 104466222637210) (lf 1612349146650951718) (lf 3424633)) (node (lf 1335331) (lf 680003) (lf 202317387923504) (lf 92369446043676))))) (node (node (node (node (node (lf 286725) (lf 10469531676) (lf 286725) (lf 286725)) (lf 11208532131) (lf 55531042054213) (lf 811059)) (node (node (lf 647185) (lf 109964048269376) (lf 647185) (lf 647185)) (lf 6789194545579406164104) (lf 5436416017) (lf 3293455)) (node (lf 954848893111279762) (lf 3288670225) (lf 14899970202) (lf 3490121)) (node (lf 15944730714125) (lf 106115557187741) (lf 130857454854310) (lf 3187075))) (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 6778363941) (lf 1630279) (lf 25233924184)) (node (node (lf 5435957257) (lf 16912449603) (lf 5435957257) (lf 5435957257)) (lf 102266259726498) (lf 12544200349672429617172) (lf 3178785)) (node (lf 87421443301523) (lf 3959873587) (lf 1826911) (lf 3539285)) (node (lf 4228128799) (lf 35738356244511) (lf 1117020816129196200) (lf 11543085063))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 56628540203047) (lf 12101460469257547055112) (lf 140203773386943)) (node (node (lf 1543675923) (lf 2080847) (lf 1543675923) (lf 1543675923)) (lf 8707709974640019669132) (lf 1777753) (lf 3440941)) (node (lf 48930482233353) (lf 104465954168982) (lf 1013431976714764448) (lf 3375461)) (node (lf 1318945) (lf 105015911309487) (lf 7315693645) (lf 14362402902))) (node (node (node (lf 110512261111941) (lf 136351656640566) (lf 110512261111941) (lf 110512261111941)) (lf 26940786663461) (lf 647245) (lf 3416479)) (node (node (lf 1946361877) (lf 16913268860) (lf 1946361877) (lf 1946361877)) (lf 11745452199) (lf 123709622509721) (lf 3375425)) (node (lf 7969822190145161560200) (lf 1116994424628641944) (lf 1603340847750594596) (lf 3375473)) (node (lf 106113677893785) (lf 106115691421873) (lf 140203773452463) (lf 105563317338136)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 1351717) (lf 55531042021381) (lf 2040037)) (node (node (lf 1187975) (lf 15033958464) (lf 1187975) (lf 1187975)) (lf 8560118009301034123400) (lf 5839167571) (lf 3211543)) (node (lf 1237015) (lf 106114751783081) (lf 68725718491165) (lf 3260747)) (node (lf 103914386186389) (lf 139100906021021) (lf 128108608659657) (lf 3416479))) (node (node (node (lf 11074117765) (lf 15033761832) (lf 11074117765) (lf 11074117765)) (lf 125905424130211) (lf 127008023060679) (lf 8389615675)) (node (node (lf 9731940489) (lf 117661166649416) (lf 9731940489) (lf 9731940489)) (lf 11068532859376786243596) (lf 1761367) (lf 3227941)) (node (lf 118208171548823) (lf 409620) (lf 15101321375) (lf 3490135)) (node (lf 6375596055) (lf 34638576148511) (lf 7315742763) (lf 12482723847))) (node (node (node (lf 22541666164741) (lf 138550008840236) (lf 22541666164741) (lf 22541666164741)) (lf 100616656707747) (lf 110514274869385) (lf 140203706269886)) (node (node (lf 1812127763) (lf 126458065109076) (lf 1812127763) (lf 1812127763)) (lf 3288719399) (lf 66526426882121) (lf 3408183)) (node (lf 10330573015638421454856) (lf 106115288719529) (lf 6913040483) (lf 3506533)) (node (lf 35736342732825) (lf 140200551866527) (lf 7315497005) (lf 15301927012))) (node (node (node (lf 110512261243017) (lf 12482797626) (lf 110512261243017) (lf 110512261243017)) (lf 1333088032240467976) (lf 6241787981) (lf 3547567)) (node (node (lf 5704458261) (lf 17047519332) (lf 5704458261) (lf 5704458261)) (lf 16040452263) (lf 136904298930389) (lf 3522881)) (node (lf 1270031589472165906) (lf 11585104751532957909034) (lf 15638241477) (lf 3482023)) (node (lf 123708011454621) (lf 869299194305118384) (lf 7449976881) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 136349911810076) (lf 1335443) (lf 1335443)) (lf 6778298403) (lf 125908377215173) (lf 1876181)) (node (node (lf 1433735) (lf 17047224384) (lf 1433735) (lf 1433735)) (lf 58827831877675) (lf 51132995624981) (lf 3408153)) (node (lf 47830836387863) (lf 106114751733905) (lf 16980386013) (lf 3211601)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 128108608430249) (lf 3539325))) (node (node (node (lf 13221798021) (lf 17047027752) (lf 13221798021) (lf 13221798021)) (lf 125905424130181) (lf 1646665) (lf 1711436586065690716)) (node (node (lf 10805715081) (lf 138551887888456) (lf 10805715081) (lf 10805715081)) (lf 95119232770189) (lf 12617969311018801217558) (lf 3309863)) (node (lf 118209782210711) (lf 1499191) (lf 17114587351) (lf 3342685)) (node (lf 12819112095) (lf 106115691405487) (lf 1941613) (lf 1105987))) (node (node (node (lf 40134926082057) (lf 12214362166) (lf 40134926082057) (lf 40134926082057)) (lf 127005875314855) (lf 128106595131529) (lf 3195139)) (node (node (lf 10403111059) (lf 15034138710) (lf 10403111059) (lf 10403111059)) (lf 4228243499) (lf 48933972287513) (lf 3359035)) (node (lf 88520954929289) (lf 136901614297257) (lf 6913024035) (lf 3457383)) (node (lf 10625612834976808796176) (lf 9371810785588751483038) (lf 110016824868412175078228012) (lf 16912539772))) (node (node (node (lf 86321394720901) (lf 117660227125306) (lf 86321394720901) (lf 86321394720901)) (lf 92919941079177) (lf 7315628109) (lf 3293449)) (node (node (lf 83418980732527781374738436) (lf 17047683192) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737416622121) (lf 136904298930377) (lf 3342661)) (node (lf 10671595675) (lf 105016045559963) (lf 1612349146651181126) (lf 3252619)) (node (lf 123708011454609) (lf 869298094524989600) (lf 1657385143260282928) (lf 136349643374616)))) (node (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 2751766533) (lf 125358554284229) (lf 3080313)) (node (node (lf 2214731789) (lf 14362001475) (lf 2214731789) (lf 2214731789)) (lf 102816082665643) (lf 12544200349672429731908) (lf 3244315)) (node (lf 47832447049751) (lf 450611) (lf 139103322218709) (lf 3391829)) (node (lf 8117414157133615890572) (lf 1135012671898615964) (lf 136904835670185) (lf 10469212167))) (node (node (node (lf 188423) (lf 11543273516) (lf 188423) (lf 188423)) (lf 30239321546787) (lf 44535120437257) (lf 208915598770268)) (node (node (lf 14027071633) (lf 1835087) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 122060287959190) (lf 3522857)) (node (lf 18143619768341) (lf 105015777091735) (lf 123710025212113) (lf 3318163)) (node (lf 14966579355) (lf 106115691372703) (lf 68726792478821) (lf 1105999))) (node (node (node (lf 84122371432581) (lf 117659958689846) (lf 84122371432581) (lf 84122371432581)) (lf 6715398561535624495238) (lf 8560226109437932765320) (lf 3285391)) (node (node (lf 46730922074131) (lf 17047404630) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 119311441764553) (lf 3211583)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 59930162520101) (lf 3211631)) (node (lf 106113677910169) (lf 175926223028256) (lf 1957999) (lf 92369177608216))) (node (node (node (lf 94567664820356) (lf 136351925076026) (lf 94567664820356) (lf 94567664820356)) (lf 128104447402121) (lf 778319) (lf 3162383)) (node (lf 86321931657349) (lf 3288703017) (lf 9150562459341049888920) (lf 3375433)) (node (lf 102815008776339) (lf 855787295844155546) (lf 131407277777095) (lf 3449251)) (node (lf 2617548835) (lf 811075) (lf 1007715) (lf 94568469331996))))) (node (node (node (node (node (lf 548899) (lf 109961632350236) (lf 548899) (lf 548899)) (lf 11476967587) (lf 46734143692805) (lf 679987)) (node (node (lf 647199) (lf 12885549120) (lf 647199) (lf 647199)) (lf 8560118009301034123428) (lf 12396576851988690042896) (lf 3326223)) (node (lf 954846693886673028) (lf 4362477585) (lf 1810525) (lf 3162443)) (node (lf 51129237069845) (lf 139101174472891) (lf 127558852591782) (lf 3219847))) (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 6778298373) (lf 56630687899719) (lf 16712016089)) (node (node (lf 3288604689) (lf 2080835) (lf 3288604689) (lf 3288604689)) (lf 1417261) (lf 121510599237829) (lf 3244321)) (node (lf 100615582834835) (lf 3691405331) (lf 192420910841886) (lf 3359063)) (node (lf 6375612447) (lf 35738356211759) (lf 1117020815994978472) (lf 11543830572))) (node (node (node (lf 1368199) (lf 15033794604) (lf 1368199) (lf 1368199)) (lf 88858040197222780681601030) (lf 12101460473106039095304) (lf 17114710238)) (node (node (lf 1812111379) (lf 117661971955796) (lf 1812111379) (lf 1812111379)) (lf 8707709976289488437388) (lf 48934106603593) (lf 3457325)) (node (lf 10330320810210796666888) (lf 101167352037526) (lf 1013431976714698912) (lf 3391845)) (node (lf 35736342749213) (lf 105015911309471) (lf 7315693613) (lf 1835015))) (node (node (node (lf 92919001391241) (lf 138550679928886) (lf 92919001391241) (lf 92919001391241)) (lf 22542605918217) (lf 876623) (lf 3449251)) (node (node (lf 46731190542357) (lf 2080992) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 119311441666201) (lf 3408193)) (node (lf 1269787) (lf 1116998273120665752) (lf 1603336999258325028) (lf 3408241)) (node (lf 123705863938201) (lf 106115691389105) (lf 16040902830) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 15033663516) (lf 1335429) (lf 1335429)) (lf 2751766563) (lf 97926090784102505085681668) (lf 2040021)) (node (node (lf 1302673) (lf 125357211287616) (lf 1302673) (lf 1302673)) (lf 8560118009301034107016) (lf 5704933395) (lf 3227927)) (node (lf 30238247673875) (lf 106114751766697) (lf 1567303803253391388) (lf 3293515)) (node (lf 121506572181645) (lf 106115557073053) (lf 128108608659625) (lf 3441021))) (node (node (node (lf 13221601413) (lf 125355600674856) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 117661167575174) (lf 8255266875)) (node (node (lf 10805715085) (lf 15034024008) (lf 10805715085) (lf 10805715085)) (lf 97318390292645) (lf 48934106488855) (lf 3309861)) (node (lf 118209782161559) (lf 3355738132) (lf 140202833862871) (lf 3539287)) (node (lf 6375858207) (lf 11732417495893935505438) (lf 7449960491) (lf 12483354682))) (node (node (node (lf 40134925950981) (lf 17047060524) (lf 40134925950981) (lf 40134925950981)) (lf 127004935774371) (lf 128107132035269) (lf 140203706269886)) (node (node (lf 82814444134824463330082835) (lf 136353669906516) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 4228259887) (lf 48934106505241) (lf 3424567)) (node (lf 10330573015638421438472) (lf 106115288719513) (lf 7181475939) (lf 3539301)) (node (lf 35736342732817) (lf 140200551833775) (lf 68726792429645) (lf 16643981319))) (node (node (node (lf 1155085) (lf 109963645616186) (lf 1155085) (lf 1155085)) (lf 1333091880732508168) (lf 7315529805) (lf 3178761)) (node (node (lf 1946329093) (lf 136354877866086) (lf 1946329093) (lf 1946329093)) (lf 16040583343) (lf 123709622493337) (lf 3547567)) (node (lf 1270046982769172498) (lf 11585104751532957909018) (lf 1062977070777794724) (lf 3359091)) (node (lf 106113677861009) (lf 869299194305118368) (lf 7315529777) (lf 117657945423896)))) (node (node (node (node (lf 89070240841860) (lf 138548935098396) (lf 89070240841860) (lf 89070240841860)) (lf 3020234789) (lf 117111478853765) (lf 138555109966036)) (node (node (lf 1433759) (lf 13422362691) (lf 1433759) (lf 1433759)) (lf 10994736874783114616866) (lf 46734814781461) (lf 3424537)) (node (lf 47832447000599) (lf 864788446912544936) (lf 15101304989) (lf 3244369)) (node (lf 8117414157133615939732) (lf 1135012671898730668) (lf 136904835899593) (lf 3383707))) (node (node (node (lf 7231862348606289805445) (lf 100067101294636) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 125905692565637) (lf 40136939708425) (lf 208915598884972)) (node (node (lf 11879456905) (lf 17047289928) (lf 11879456905) (lf 11879456905)) (lf 130303739125925) (lf 12617996333166656798742) (lf 3326247)) (node (lf 7895918115861830975622) (lf 1396149973036711974) (lf 17114587295) (lf 3211615)) (node (lf 14966595743) (lf 106115691405471) (lf 7315742821) (lf 13422362631))) (node (node (node (lf 79790579942186610048679940) (lf 109963377180726) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 100617059360931) (lf 128107132035209) (lf 3227907)) (node (node (lf 84672462880915) (lf 125358687682646) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 66526426865689) (lf 3391803)) (node (lf 119307280507017) (lf 136901614297241) (lf 106993846205060452603936802) (lf 3506535)) (node (lf 88521357631641) (lf 1581121) (lf 139104127590573) (lf 2080775))) (node (node (node (lf 95117487743109) (lf 15033909306) (lf 95117487743109) (lf 95117487743109)) (lf 128104447402149) (lf 6241755149) (lf 3326217)) (node (node (lf 86321931657363) (lf 17047715964) (lf 86321931657363) (lf 86321931657363)) (lf 3288719401) (lf 123709622395033) (lf 3211591)) (node (lf 102814874558611) (lf 105015911211163) (lf 1612349146651181094) (lf 3375481)) (node (lf 7084274890716363292816) (lf 565315) (lf 1657385143260282928) (lf 138548666662936)))) (node (node (node (node (lf 4630585349) (lf 102265856147496) (lf 4630585349) (lf 4630585349)) (lf 6778331173) (lf 116561655931012) (lf 25233924184)) (node (node (lf 3288473613) (lf 1835075) (lf 3288473613) (lf 3288473613)) (lf 102815948431523) (lf 12544200349672429731860) (lf 3277083)) (node (lf 84022336846697872777953286) (lf 483379) (lf 123709890928797) (lf 3424597)) (node (lf 1302559) (lf 1564735) (lf 1117020816129425608) (lf 10470088732))) (node (node (node (lf 319495) (lf 109962706092076) (lf 319495) (lf 319495)) (lf 30239724216359) (lf 48933703852041) (lf 16980484317)) (node (node (lf 14027202705) (lf 15301640271) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 118761685827734) (lf 3244331)) (node (lf 13745439023113) (lf 105015642742935) (lf 123710025179345) (lf 3514795)) (node (lf 12819095703) (lf 140200686117047) (lf 59930565189677) (lf 14227767303))) (node (node (node (lf 92918464454789) (lf 15033876534) (lf 92918464454789) (lf 92918464454789)) (lf 8486285992611741450374) (lf 8560262138234951729288) (lf 3293443)) (node (node (lf 1946329107) (lf 15302656100) (lf 1946329107) (lf 1946329107)) (lf 11879702695) (lf 119311441764505) (lf 3244351)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 55531981545509) (lf 3285391)) (node (lf 123705863954585) (lf 1441187619047604256) (lf 7449960551) (lf 94568200896536))) (node (node (node (lf 139271) (lf 138550948364346) (lf 139271) (lf 139271)) (lf 97318121808009) (lf 909391) (lf 3211535)) (node (lf 117108525703317) (lf 4362477613) (lf 1827037) (lf 3408201)) (node (lf 12550660251) (lf 103366643761306) (lf 131407277777063) (lf 3473785)) (node (lf 2885984291) (lf 1613893) (lf 1007699) (lf 100066027552796))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469629980) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11476983971) (lf 55530236715013) (lf 1666398938913718322)) (node (node (lf 647215) (lf 116561118134336) (lf 647215) (lf 647215)) (lf 8560081976655523119240) (lf 123709085524113) (lf 3522835)) (node (lf 954848892909928580) (lf 97318524526761) (lf 68725718556749) (lf 3195211)) (node (lf 10477894764999764770828) (lf 103916399599773) (lf 130857387475110) (lf 3375485))) (node (node (node (lf 10000343173) (lf 116559507521576) (lf 10000343173) (lf 10000343173)) (lf 88255274378863047984037892) (lf 98530627489893313900199942) (lf 136904768684216)) (node (node (lf 5436088337) (lf 13422420040) (lf 5436088337) (lf 5436088337)) (lf 11068532859376786292772) (lf 121510330671253) (lf 3277089)) (node (lf 118207768879251) (lf 3422855189) (lf 15101321431) (lf 3408215)) (node (lf 2080595991) (lf 35738356211743) (lf 7449976939) (lf 12214255623))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (lf 88859811084653856798556166) (lf 12101460473106039078920) (lf 17114710206)) (node (node (lf 3422724115) (lf 15034122324) (lf 3422724115) (lf 3422724115)) (lf 1433647) (lf 66526426882133) (lf 3522861)) (node (lf 10330573015638421454868) (lf 855785096552431766) (lf 1013431976446263456) (lf 3424613)) (node (lf 35736342749209) (lf 140200551866551) (lf 8389501005) (lf 1835143))) (node (node (node (lf 110511187435657) (lf 17047142454) (lf 110511187435657) (lf 110511187435657)) (lf 26940786647049) (lf 1486246156383649858) (lf 3482023)) (node (node (lf 1677893637) (lf 136354743648356) (lf 1677893637) (lf 1677893637)) (lf 16040452267) (lf 136903762043033) (lf 3440961)) (node (lf 32437673631771) (lf 1531963) (lf 1603340847750348836) (lf 3441009)) (node (lf 106113677893777) (lf 106115691389089) (lf 17047609518) (lf 109961363914776)))) (node (node (node (node (lf 1204359) (lf 125354795368476) (lf 1204359) (lf 1204359)) (lf 55528088969251) (lf 97926681079912863791333380) (lf 2072805)) (node (node (lf 1433745) (lf 136352327729216) (lf 1433745) (lf 1433745)) (lf 1400875) (lf 5839151123) (lf 3277079)) (node (lf 47830433718291) (lf 97318390276241) (lf 1567320846287601692) (lf 3342667)) (node (lf 121508719730837) (lf 139101174472877) (lf 136904835915977) (lf 3473789))) (node (node (node (lf 11074183301) (lf 136350717116456) (lf 11074183301) (lf 11074183301)) (lf 95119098552453) (lf 126457260597382) (lf 2072701)) (node (node (lf 11879456909) (lf 125357748158536) (lf 11879456909) (lf 11879456909)) (lf 97318390292621) (lf 12617996333166656897094) (lf 3211559)) (node (lf 100615985488019) (lf 3355738132) (lf 123710025162911) (lf 3244381)) (node (lf 10805829787) (lf 11732412989545260630046) (lf 7181459499) (lf 12885426183))) (node (node (node (lf 22541666230281) (lf 102266795671606) (lf 22541666230281) (lf 22541666230281)) (lf 100617059377319) (lf 114912455598217) (lf 3162371)) (node (node (lf 10134659219) (lf 138552693194836) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 66526426882073) (lf 3473719)) (node (lf 84122774184073) (lf 136902151184567) (lf 6778806307) (lf 3359079)) (node (lf 35736342700049) (lf 140200551833759) (lf 68726792429613) (lf 16644104312))) (node (node (node (lf 42334217805837) (lf 12482895930) (lf 42334217805837) (lf 42334217805837)) (lf 1333091880732491784) (lf 6241755205) (lf 3211529)) (node (node (lf 5704491029) (lf 17047535718) (lf 5704491029) (lf 5704491029)) (lf 1450033) (lf 119311307448473) (lf 3178821)) (node (lf 87421711769747) (lf 11585104751532957843482) (lf 1892455) (lf 3391859)) (node (lf 123705863905425) (lf 869299194305052832) (lf 202317522370640) (lf 15033630744)))) (node (node (node (node (lf 1089541) (lf 17046929436) (lf 1089541) (lf 1089541)) (lf 24741763391493) (lf 125907571875973) (lf 2039929)) (node (node (lf 95668115996806) (lf 647235) (lf 95668115996806) (lf 95668115996806)) (lf 10994736881380318601250) (lf 51133264076821) (lf 3490073)) (node (lf 47830836371475) (lf 797232803100295312) (lf 14832803997) (lf 3342673)) (node (lf 8117414157133615939724) (lf 1135012671898730652) (lf 136904835899561) (lf 10200743943))) (node (node (node (lf 1105927) (lf 102266124582956) (lf 1105927) (lf 1105927)) (lf 1026915284114751620) (lf 44535120453641) (lf 208915598884956)) (node (node (lf 14026940553) (lf 14227767375) (lf 14026940553) (lf 14026940553)) (lf 130303739125901) (lf 119311441649815) (lf 3408169)) (node (lf 7896026205551422750854) (lf 1396149973036711958) (lf 140202699579551) (lf 3244383)) (node (lf 10671579287) (lf 140200686117051) (lf 8389501035) (lf 13422878792))) (node (node (node (lf 79791760533807327459983364) (lf 12214460470) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127005875298467) (lf 8560262142083443769540) (lf 3252619)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 66526426767385) (lf 3440955)) (node (lf 119309428007061) (lf 106115288604825) (lf 1876069) (lf 3359083)) (node (lf 106113677910173) (lf 35738356162593) (lf 16913375460) (lf 2080903))) (node (node (node (lf 95118293082253) (lf 125356808634426) (lf 95118293082253) (lf 95118293082253)) (lf 97318121824393) (lf 663631) (lf 3178765)) (node (lf 117108257235091) (lf 4362477615) (lf 136904298930329) (lf 3227975)) (node (lf 10537361555) (lf 104466222637226) (lf 1612345298024710182) (lf 3408249)) (node (lf 8264866511433774596240) (lf 581699) (lf 202317522141232) (lf 17046896664)))) (node (node (node (node (lf 2483134469) (lf 105564391079976) (lf 2483134469) (lf 2483134469)) (lf 55528088969221) (lf 125357748953220) (lf 25233924184)) (node (node (lf 2214731785) (lf 15301640259) (lf 2214731785) (lf 2214731785)) (lf 95669055742114) (lf 12544182333624451366932) (lf 3326235)) (node (lf 84023517438318590189256710) (lf 417827) (lf 139103322218653) (lf 3473749)) (node (lf 2214846491) (lf 35738356244535) (lf 1117020816129425576) (lf 11274616839))) (node (node (node (lf 581639) (lf 11543371820) (lf 581639) (lf 581639)) (lf 56628540153895) (lf 12101460473106039095364) (lf 16980484285)) (node (node (lf 7674638256168252833928) (lf 16643981391) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 999917878962077846) (lf 3326251)) (node (lf 18143619751945) (lf 855785096552431766) (lf 1013431976714764496) (lf 3309923)) (node (lf 14966841503) (lf 140200686117039) (lf 68726792478765) (lf 14228185172))) (node (node (node (lf 92919001325701) (lf 125356540198966) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707295297670) (lf 8560262142083443769480) (lf 3326211)) (node (node (lf 5704425491) (lf 15436873830) (lf 5704425491) (lf 5704425491)) (lf 12819243183) (lf 123709622509769) (lf 3277119)) (node (lf 7969822186296669536392) (lf 1116998273120780456) (lf 59930162274341) (lf 3309935)) (node (lf 123708011454623) (lf 175926222913568) (lf 7449927727) (lf 100065759117336))) (node (node (node (lf 253969) (lf 17047175226) (lf 253969) (lf 253969)) (lf 101716168319113) (lf 1712209) (lf 3244303)) (node (lf 117108257235077) (lf 35737416572945) (lf 1810587) (lf 3424585)) (node (lf 12550627475) (lf 104466155389082) (lf 128108608413863) (lf 3506553)) (node (lf 3422855203) (lf 46734412161093) (lf 1007667) (lf 102265050841116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcda47bc2fd07b1 0x15d247cc4b10c0a 0x126a47dc2430bbe 0x21b443b88710806) (w 0xe340f583ee91fb 0x7a40ec809691ff 0xe1c1ba82c09203 0x24163c587769207)) (q (w 0x242630d89078f12 0x18ac31a490b8c6a 0x19543b98708921b 0x1c6a487c00708ce) (w 0x19ac37549118f16 0x245618d832a9227 0x195248bc76b0e91 0x246600386578cae))) (q (q (w 0xc6c43683c710a9 0x1e1433e491b863a 0x247600380890ca6 0x1de448fc77b0dcd) (w 0x1b22491c3db1243 0x249e37189258f2a 0x1d0c494c7950e9d 0x24b649287749257)) (q (w 0x1b94497c78b0f11 0xa8a499c3db1263 0x81616282c1040a 0x1c8249ac31d0655) (w 0x87419446698cd2 0x24e61fe849e926f 0x25a49dc66b0f01 0x97a49ec1df03e6)))) (q (q (q (w 0x88c194493f840e 0x250e03b80be9283 0x25a4a2c2150651 0x1a124a3c1db03da) (w 0xb12342c0890cc2 0x180c19c494980ee 0x1e0c336494b8aea 0x253604480590cf6)) (q (w 0x25a4a7c76d0c0d 0x142431b495183de 0x25563ca878692a7 0x15d24abc4cf1155) (w 0x1dec3664959847e 0x256e49487748d9b 0x1de24aec58d0b05 0x19ac368495f8ef6))) (q (q (w 0x258649787648da3 0xf7a4b1c6e507bd 0x6f409a49659262 0x1c1a4b3c341068a) (w 0x224233867d0f0a 0x25ae3ca876292d3 0x25b627a81f102c1 0x25be44681f111b9)) (q (w 0x1d1a4b8c7ad0029 0x1efc04b47478ef6 0xd741ab888e92e7 0x13e427788cc92eb) (w 0x25e6263861c92ef 0x127c4bdc9110eed 0x13bc07b815e92fb 0x26063bb861e92ff))))) (q (q (q (q (w 0x1612360c78b0d81 0x142431c49838856 0x261e2828640930b 0x1bae375893b0c35) (w 0x18ea49dc52d0975 0x122c24f49898a12 0x56a4c6c4c71317 0x108422e498f83e2)) (q (w 0x264e3c587449323 0xc2c04b49958eca 0x24164828744932f 0x1b163c7876b0d89) (w 0xa2a350c66b0d41 0xd124ccc30b049e 0x6cc04b499b8496 0x1e424cfc2df133b))) (q (q (w 0xee41a347918e7a 0x1dac38f49a1849e 0xed404b49a38e92 0x26961de8646876b) (w 0x269e0f884f702c1 0xcb24d4c54b0ac9 0x1dac3c749ab8636 0xaac3628634935b)) (q (w 0x26be31586368d8b 0x21d24d8c6eb07bd 0x24ac2bb49b3873e 0x26de49083de936b) (w 0x26024dcc42b0979 0x199c3be46638cc6 0x26f63a4861b1377 0x6d432449bf9352)))) (q (q (q (w 0x270e12982889383 0xa224e2c3cf0685 0xb9404b49c78456 0x272e29485429393) (w 0x273627c859b0c4d 0x1d3a4e7c24f012d 0x80c146496b92d6 0xf0404b49d18516)) (q (w 0x27561f689d3877e 0xf724ebc1e51115 0xd744e643dd873a 0x93c1e1833e939b) (w 0x276e1e3834293b3 0x27224eec307012d 0x27261bc837d0366 0x277e14d83b306ed))) (q (q (w 0x1c3a1dac3b30769 0x278623386618cc2 0x56a4f1c3c50685 0xa741be49e583ca) (w 0x27a6296854293cf 0x25a4f5c2290505 0x27be1bc89ed82e2 0x224a4f8c52d0c91)) (q (w 0xf2c04b49f38a5a 0xc7419749f58792 0x27e60b881c093ef 0x6d40d9864911c9) (w 0x26dc30e49fb83ba 0x275e0f189d6936f 0xdda4fec5310c91 0xe7c1b649ff8786)))))) (q (q (q (q (q (w 0x1c1c2334a018646 0x27b614d89ec9407 0xde24ffc29b13fd 0x27fc04b8171078a) (w 0x14de29b8096940b 0xdda503c5ff0c6d 0x1de430e4a09853a 0xfca332c6e70cca)) (q (w 0xc344f54a0b83e2 0x1c763bd871c941b 0x8744734a0f8f1a 0x284e2ff83289423) (w 0x28561958605093d 0x25a50bc0eb09a6 0x286e0f08a1983aa 0x287622180a3087d))) (q (q (w 0x1e3250fc48b0961 0x164c2164a218ef6 0x1e143294a238862 0x289e2a58562944b) (w 0x26e2514c31d0651 0x1c142334a2b825a 0xb8404b46518ca2 0x10ac25c47058172)) (q (w 0x28be1de8648945b 0x1b4a518c2530b09 0x70c1ed495592aa 0x28d609480969467) (w 0x205251bc5270971 0x4ac25d4a398c1e 0x8d411680149477 0x193c3c18688845b)))) (q (q (q (w 0x25a079c00701e6 0x6d60da86898172 0x170430c89070c69 0x1a043ae86de947b) (w 0x290604483af147f 0x7b4189835707e1 0x29161d883789487 0xcc2392c7950e49)) (q (w 0x8fc1354a4781d6 0x292e11f82689493 0x29362b185fb0c69 0x293e01d803d0671) (w 0x294631a893107b1 0xa12529c62b073e 0x17245294a558b1a 0x8fc19a4a5785fa))) (q (q (w 0x10ac2c5858494b3 0x297626b862294b7 0x254252fc12d0689 0xc744a241dd83ba) (w 0x247e48f869492a3 0x1dfc34bc73d0d2d 0x298e311814714c3 0x135c52e8a610291)) (q (w 0x196c3854a6180a6 0x1c2e398865b88ce 0xd0210bc21704dd 0x54c1414a658496) (w 0x29a6291854494cf 0x127a535c4d10c3d 0x35c0cd4a6d81d6 0x4b41a8834294df))))) (q (q (q (q (w 0x29ce029814c94e3 0x4b41a14a7589a6 0x29e61aa834094ef 0x262a53dc2fd07bd) (w 0x180424f4a7d8806 0x17142b14a7f8aca 0x100c2b34a818a96 0x2a1609684bc9507)) (q (w 0x1ada543c54b0ac1 0x1d1453f4a899326 0x1c242334a8b8e36 0x2a2e3318a8a951b) (w 0x122c30f897b0939 0x2a461298340951f 0x187a549c2db0541 0x199c35c4a95925a))) (q (q (w 0x1ae64dd86b88ccf 0x2224ddc54b0ae5 0x19ac34c467d8cfa 0x1a563bd86948cd7) (w 0x1d2254bc5c10c69 0x18d42b08749935a 0xc441848096935b 0x2a6e21285769533)) (q (w 0x259a54ec115066d 0x8e413649678496 0x2a86507849c953f 0x181424e4aa38c72) (w 0x2a9e38d832d154b 0xd12543c403150d 0x8744d54aa98472 0x444086891c9557)))) (q (q (q (w 0x2abe18d8328955b 0x189a558c5fd0939 0x154c4874ab389e6 0x17744874ab58aa2) (w 0x2ad42bb85730482 0x1ac22e4ab7880a 0x2aee27c859b1573 0x100c24f89a30ac1)) (q (w 0x158a55ec48b098a 0x180c31c87498e92 0x3d400a4abf8bfe 0x3ac0a64ac181f6) (w 0x2b161ce83489587 0x1e22491c9230c39 0xba44ce47898cc6 0x12a24cec3450686))) (q (q (w 0xce2563c51d09d2 0x2a242b14ac98636 0x9ba544c54b1496 0x1c3c2334acb843a) (w 0x2a96552832a959b 0x1ddc3c5871b01de 0x138425d4acf8c3a 0x2b4e18683ea95a3)) (q (w 0x126a4d0c34b1341 0x1ac230497b92f6 0x19c256ac4f90b36 0x1dcc37846718ee6) (w 0x1e0c32780068de3 0x1dc0f0819a95af 0x2b6e503832a95b3 0x65256ec0690515))))))) (q (q (q (q (q (q (w 0xa741044adf82ea 0x2b8e14e82ba95c3 0x1eb404b4ae58452 0x2ba63c4863695cf) (w 0x2bae30e890715b5 0x160a576c7770c35 0x12ca577c2510bc6 0x17f424d4af18916)) (q (w 0x1e3438d8af38c6e 0x1de43bb877b0f16 0x1c843c8863a95eb 0x1e461c183788e43) (w 0x26ba57bc065017d 0x18ea57cc61d120e 0x2bf62e48afb9212 0x14b429887c3012d))) (q (q (w 0x2bfe26184c70a8e 0x25c021804102c1 0x2452580c5470a62 0x1e2431d4b0381ae) (w 0x2c1e3928774960b 0x2bf2584c9d30c91 0x121c5844afd8a0a 0x2c2e06b832a9613)) (q (w 0x25a586c12d02c1 0xa0a587c3cd079e 0xc4c4cb4b11867a 0xdfc006829e932f) (w 0x33c1cc84ff020e 0x2d40b18161031e 0x14ec29c82e11602 0xfb41f886490c8e)))) (q (q (q (w 0x14e61de834d03e2 0x1fe2580c215155d 0x8544164b138a2a 0x2afc1944b158446) (w 0x14ee29d8648962f 0x2c262968b090a8d 0x2c661dd83b9012d 0x12e258dc10b068d)) (q (w 0x6f404b4b1d89fa 0x2c860178106963f 0x2c8e0f181f10a41 0xd0c1a08129139d) (w 0x2c9e245849c964b 0x15b2594c2310ad9 0x14544004b2b8b66 0x222c48a80ef165b))) (q (q (w 0x25ec30e4b2f90a2 0xfba4bdc48b098e 0x2cc64e980970612 0xfca599c31b126d) (w 0x137c5844b3586ae 0x2cde28a87fe9613 0x2ce61c083b707dd 0x1fda59dc39d07dd)) (q (w 0x2cfe5758b3d89aa 0xde25a0c0770321 0x27b41604b4389fe 0x288651089ae968b) (w 0x29625a3c4c711a5 0x8744234b498636 0x2d3626a87ee9697 0x17f416285b30c65))))) (q (q (q (q (w 0x634553849d0416 0x1dec3c6850501ae 0x1ddc3c5871b0ef2 0x14841c68b42831b) (w 0x1e344d78875169f 0x141430e87790ef6 0x2d463178491169a 0x283415d8593127d)) (q (w 0x24fe1ab822913a2 0x237a0c6c18d0c39 0x237452c820714b6 0x82c10e86c90576) (w 0x186c3ba89ab0f2a 0x2d1c42e882b0636 0x18bc2488521031a 0x3ec00a893f01ae))) (q (q (w 0x1dc27f819101ea 0x22c047831100ce 0x1244290838d1646 0x26bc43a493f8c5e) (w 0x1de43bd878d16a7 0x14141da861b16ab 0x24fe1ce893f0f8e 0xe34591831107dd)) (q (w 0x24fc31784910a42 0x1a063ae868096af 0x28fe1d68a3f0111 0xfba5acc2f50606) (w 0x14841c68b5b9646 0x2cbc3178491127e 0xabc560819096bb 0x2d540b8837b053a)))) (q (q (q (w 0x14143e380970c36 0xc2431784910a42 0xe3449f8b5716ba 0x12445978b230a42) (w 0x24fe57e88450c5e 0x1dc0c684ff0321 0x14841c681e70622 0xed20c6c62f0922)) (q (w 0x14140c68b530f8e 0x18743bc877b0f1a 0xfb2560cb51169a 0x21125a8c30d06c6) (w 0x2bf4597893f1582 0x121c27e8546927f 0x57227ec4f51646 0x10ac25f4ac18216))) (q (q (w 0x14144d7887e96a7 0xed45abc90916ab 0x41c0ad4b5d93a6 0x3c02180090082) (w 0x2c8c27e851516ba 0x2d7e27a862f0922 0x3bc19548ff91fe 0x2d6a5b1c81716c3)) (q (w 0x1ffa5adc62f0922 0x187456787791442 0x2d9658488729443 0x26ba5b3c0ef1269) (w 0x1eb45b24b699212 0x28842638b5716d2 0x2d7c47f8b5b0702 0x18bc2488b230a0a)))))) (q (q (q (q (q (w 0x10c020896c91ff 0x1e344d78b3692db 0x186c28287790ef6 0x2d6e1f2896d076a) (w 0x2d8a5afc5db0bed 0x2d6c04b831b13fa 0xc24567879d0ffa 0x145428288ff0622)) (q (w 0xf944b68b5c96b7 0x2d7618d8b6292db 0x219a29dc53b15fd 0x2d6c29d8aff96ba) (w 0x18bc2488b230612 0x23fc188851512da 0x210c584884c8a77 0x14543fd8acf098e))) (q (q (w 0x18bc591853b0f4a 0x15b229dc5050922 0xd8c1f948ff8b32 0x170447f880e92db) (w 0x17f41fe86330b66 0x2a9c24e84a30416 0x1e2c075878d0e36 0x1de43bb87d90ef6)) (q (w 0x27c247fc61d159e 0x3bc59f8b09876e 0x131c26a87ed0fb2 0x16dc2e389e0967f) (w 0x123400386330cbe 0x127410d820d0bfa 0x3ac3c6871b154e 0x201c3fc877b0f16)))) (q (q (q (w 0x1ddc3ec879b1006 0x187456788ff0ef2 0x135459f87e091ff 0x141428a8b6911fe) (w 0x2bf4597893f0a76 0x19ec3c186a28a77 0x6360c683b491ff 0x2d3a49fc4d11159)) (q (w 0x1f1c3178491031a 0x63629d893f1116 0x2224f0c0d702b5 0x63443a48ff91fe) (w 0x1de43bd878d135e 0x14ec49f85050c3a 0x2cb20c6cafd108a 0x141444184d1159e))) (q (q (w 0x2cc2596c18d0a76 0x2cbe1db838113fa 0x86c106848d121d 0x2cc638d8aa7093a) (w 0xedc1f78311165d 0x12445918515102e 0xe042828acf0c5e 0x2cbc28a879c965f)) (q (w 0x63459b8505159e 0x1e344d78acf165a 0x141430e87790ef6 0x22ac58488b4965f) (w 0x21b259bc4d1098e 0x2cbc2688b3716d2 0x2cb40c6853b0a0a 0xcd40d083ac965f))))) (q (q (q (q (w 0x10d41208ac30292 0x1b6c47d8ab7000e 0x1dcc3c288110caa 0x2c4c38487070b1a) (w 0xc6c2db8b3108ce 0x9440388030f36 0xffc24e848d0c02 0x100c40785b30ada)) (q (w 0x82c38d84a307fa 0x18cc28280eb154e 0x1a6438d849d0bfa 0x3ac364874f0f1a) (w 0x1e543bd86ed0f16 0x1e043bb87d9100a 0x187456787750ef2 0x2cb428a8b69167e))) (q (q (w 0x1414597853b031a 0x2884268886c8d33 0x141428a8b690d32 0x2baa34cc18d0a76) (w 0x1f7c268870781d6 0x1414597869910aa 0x14540c6453b8a76 0x1a660778914831b)) (q (w 0x20d40c687098ff6 0x520c6cafd0a76 0xe1c502453b853a 0xe341d88b428e9f) (w 0x23ee1de88e49023 0xc74510c0eb0655 0xd3443a87ef154f 0x204447d83eb156f)))) (q (q (q (w 0x2046445838d031a 0x2c4e3ed821d0fe1 0x2816188838d1409 0x75c1c68ab707d9) (w 0xc2404b8b19140a 0x222c40887c70622 0x241c3194811831a 0x28160358162920f)) (q (w 0x204255bcb0f1125 0xd341f948118a2a 0xef43eb8b18965b 0x10c022833e965f) (w 0x12fa598c097067f 0xf1c4494b37825a 0x21a25adc18d169f 0x20444008b5b16ce))) (q (q (w 0x2d765a7886896b7 0x2baa550caa10c6d 0xbac2f24b6389aa 0x12fc1a4842b16cb) (w 0x2224296812d0c9a 0x130c26884c71106 0x1244290889315d6 0x20040778b5b0c5e)) (q (w 0x12fe282818d1022 0x141425f8b630fc5 0x12fe408880101de 0x1e225adc52d0c99) (w 0x2d5445a8b6b89a2 0x18bc248852109fa 0x56227ec3b1077a 0x10c0048041020e)))))))) (q (q (q (q (q (q (q (w 0x13f458c4b55801e 0x18bc591834d16aa 0x49408344fd8922 0x2dbe5b4887e96db) (w 0x2c8c1a684fd07e1 0x2dba27ec62f0922 0x2dbe28283bd0762 0x2dbe5b783811685)) (q (w 0x1ffc3f080ef16c5 0x14145b1cb6f16d2 0x1c6c55244fd89fa 0x2dbe3bb871b8f16) (w 0x2dc61a0824f1279 0x2dce1a6838107d9 0x25c5b989fd16ad 0xc44597834d16aa))) (q (q (w 0x148427e83091646 0xd0a27ec4910c5e 0x13543f645218266 0x13f45b14b23898e) (w 0x6342828811097e 0x211429c884c897f 0x1c1a27ec62f0922 0x141427e87dd09aa)) (q (w 0x2bf40c684bf1072 0x12fe4fa8892831b 0x1afa27ec1790329 0x16ac14a84670cc2) (w 0xca431a81fd05a2 0xaea14ac62b06d6 0x14e61c3819706ea 0x14e406b820b1355)))) (q (q (q (w 0x19861c3807715b2 0x275c3d8818d097e 0x150c4f988888d7f 0xcd2383c4c3098e) (w 0x1b24369878d052a 0x1de443487950ef6 0x1c1c30e86bf0eea 0x634283888b13ae)) (q (w 0xc6c4428881054a 0x275c3834295873a 0x1afc4348af91116 0xa56428818d052a) (w 0x5ac00386570d35 0x32c0d380f10caf 0xdb449a832903fa 0x1b24369833706d6))) (q (q (w 0x18ac18d87750f2a 0x65c157837c834f 0xdf61c381b30372 0x2e435fc179032d) (w 0xdf61be809700ee 0x1c1e16f87b1070e 0x150a408c1a70c39 0x6fc44588110986)) (q (w 0x1c1c43483d10366 0x214444087af031a 0xa5416f839d0302 0x1c1e1fe849a852b) (w 0x5c407a812301a9 0xa6c14e8097002a 0xe1c16282bd00f2 0x27ce06b84fc9023))))) (q (q (q (q (w 0xe1c16280771021 0x541058ae29023 0x35c07a80fb1356 0x2b8e1c3807715b2) (w 0xe1c0cb89ed0575 0xade15b837693db 0x27b61c3881113da 0x2b8e3d8818d15c5)) (q (w 0x27b410589f30659 0xc6c3d8818d15c6 0x3ec29d49ed870e 0x1dc56c82c101ea) (w 0x2d140cb453b870e 0xacc1bb49f3870e 0xe1c408853b13e6 0x3ec50480148a77))) (q (q (w 0x27b2408c38701ea 0x121c44149ed93ae 0x27ce26184d10a92 0x155432f86e10e81) (w 0x80455a85b7000e 0x1e3430386350652 0x124c3ca877b0eda 0x1de428380f101be)) (q (w 0x2be41958a3d0eea 0x2b8e315831b0c3a 0x2b8c57ec4971269 0x2da43d78881110a) (w 0x27b64f68ae390d2 0xeac2d7816b06e1 0x1b4c28381a708ce 0x1c3c31587750f2a)))) (q (q (q (w 0x1dcc34d865f0dc2 0xca410080070caa 0x24d406f80f10636 0x634408819a834f) (w 0xdda2d7c7b1070e 0x16ba157c387055e 0x16be4f682af13ae 0x69c32ac795129d)) (q (w 0xcac57c87750926 0x69e315831b0c3a 0x214414a85af15c5 0x14e403b84be852b) (w 0x1ec40c689ab0416 0x224a25fc7e301d6 0x12fc44589010792 0xb7c1be44bf8f62))) (q (q (w 0xe1c3d8818d097e 0x12fe0ba837886fb 0xb1414e8079002a 0x1afa15ec387057a) (w 0xe1c15b45af870e 0xa6c480888a856f 0xadc15d85af0e1f 0x6344d5820b057a)) (q (w 0xe1c3f180eb0f62 0x253e0bc837a9023 0xb0a4f6c3870562 0x26ac10589ed0e1e) (w 0x1ec4157838701d6 0xdf440882af0b5e 0x21a2161c7e3031a 0x1f8c26a82c3034e)))))) (q (q (q (q (q (w 0x22043d78181052a 0x200214ac851110a 0xa5642882950d32 0xadc35f42c3969e) (w 0x1ec40c682c30a76 0x24ec449437d870e 0x131c4458889025a 0x14240778aeb0986)) (q (w 0xa541be853b9002 0xbac5ad889286fb 0x77409683c30692 0x2bac263888b1112) (w 0x275c400850901de 0xdf61be82950f62 0x5941b686630da9 0xcac06b81930cc7))) (q (q (w 0x21a403b89f3063a 0x16a4487470f873a 0x181c31a83290402 0x1e543bd876d0f1a) (w 0xc7430e87750ef2 0x138c49d476d8c56 0x37c249876c8ef3 0x141c18e832b01e2)) (q (w 0x221444087af15fa 0xdf43b6c86916d2 0x20042848b6886fb 0x193c3c186a89023) (w 0x2042327c007044e 0x5d4082481193ae 0x27b60cd8197005e 0x25c4f9c0770a72)))) (q (q (q (w 0xf161e183c5070e 0xf14571c93510d1 0xa543d8818d0922 0xf161be87e301d6) (w 0x3ac26a850915d5 0xaf415b85ae95f3 0x27b4159894e856f 0xf145718387056e)) (q (w 0x6342488af91002 0xdf43f180eb0f62 0x222c0f48ab68567 0x200415982950f62) (w 0xace1be87e315f2 0xe1c15bc17906f1 0x2be440082b3057b 0x158a159c37d0fc6))) (q (q (w 0xacc57143c58c06 0xace1be87e301d6 0x224c3d8870f161d 0x21a43158295031a) (w 0xa52161c88b0586 0x200457c87e30a76 0xabc35f42c38586 0xb0c0c683870566)) (q (w 0x9dc0ac42af8eda 0x2be429d87e28587 0xabe14a82af1002 0x1ec4408874f10d1) (w 0xacc15780b9052a 0x14ee05c899e86fb 0x3ac57180b90e9d 0xa543d8837d0fc6))))) (q (q (q (q (w 0xd221bec2af0566 0x22240ee812d05ba 0x14ec57584c71116 0x1f8c07785090f62) (w 0xabc1be880115f2 0x217a14ac2b3052a 0xcb4301822d0ac6 0x1ddc3c587450cc2)) (q (w 0x186c03b85390416 0x35c07a89030b66 0xed403b8ad9032e 0x1e54369422d871a) (w 0xace49a8874855f 0xacc1f981570a85 0x2b640cb80d70a02 0xace116838d00ee))) (q (q (w 0x1e4c1b686ed0db1 0x6541bec9af02ca 0x159a29cc0d7092e 0x6522d7c77d122e) (w 0x14e606b85390cc6 0x8b415989d310fd 0x18ac29c8934845b 0x6341ce822d063a)) (q (w 0x21fa116c295071a 0xace46188a5034e 0xa541c6822d07dd 0x8b614a838d165a) (w 0x14e61c689f30769 0xaea330c05d0505 0x14e41f746638546 0xa541c6818d0922)))) (q (q (q (w 0x293c1594539845a 0x18743ba87950d92 0xace0c08b3d0636 0x414006822f0cc5) (w 0x1dc0cb819b01a2 0x124415989d3077e 0x194c00342b3871a 0x63415983ee8ca7)) (q (w 0x14e41168295071a 0xa541c6861712da 0x2a9c42742b3845a 0x8b429c82b30fbe) (w 0x3401786628567 0x65c0cd80d1020a 0xe341dc8b1900ee 0xc7c10d89188cc7))) (q (q (w 0x198c1f746c98642 0xe340c684910a72 0x8b6159822d052a 0x2bfa159c509159d) (w 0x14e614a822d1672 0x198e0038a250d15 0x2ae2340c6810111 0xec41f446d38856)) (q (w 0xa541c08539069a 0x1b6621585808a73 0x2ce4159822d102d 0x142459f470f852a) (w 0x1c3c26a8b4d0fb2 0x14e629c822d052a 0xfc4075834d0fb1 0x1ff440b83bd126a))))))) (q (q (q (q (q (q (w 0x200c40387ff034e 0x2da20d3c2b30f36 0x1d163ff870f95fa 0x21d443989e910fd) (w 0x131c3a2850916d2 0xfc20d3c1a70986 0x2ac431b4745877a 0x201e2a585748edb)) (q (w 0x69a408c487012d 0xa540c6822d0a72 0x8b65a388c6834f 0x96a12fc04504bd) (w 0x11412e425b808a 0x4de021813684bb 0x193209ac0430269 0xec08f4295878e))) (q (q (w 0x48601d8120823f 0x109a242c4770909 0xfc2144427807e 0x15601c80548853) (w 0x16202bc03900ad 0xfd420640598072 0x10461fa8410881b 0x1782292c47b0a49)) (q (w 0xfd4207453988fa 0x15561fd8554881f 0x472123c03d048d 0xf4122411d8076) (w 0x92601e8248848b 0x26622f0c35b134d 0x163459449038696 0x1e461d8879092db)))) (q (q (q (w 0x27f24ccc4d51585 0xe44a6499f879e 0x269e2638a8e929b 0x2ab24f6c3fb1569) (w 0xd4459249f38076 0x2a3e1808b58944b 0x1a32fc65f000d 0x197400346598cb2)) (q (w 0x197633f8088800f 0x22233dc67b0111 0x1a1c06640898d06 0x119e3868466819b) (w 0x155233fc7410aa9 0x1d5c2d845558e7e 0x1a0e3b786068b63 0x16c2303c7710c0d))) (q (q (w 0x1dac38045b18f2a 0x1c063b587528d0f 0x1c0a386c76b0ed1 0x1cf439547038e7a) (w 0x1b563c586d48e57 0x1bfa341c78b0d05 0x1dec30346ff8ef6 0x1b1e37686c68c0f)) (q (w 0x33235dc6ed0d75 0x1e0c33d40cd8dda 0x194e3c286528cf7 0x1bda376c7851405) (w 0x1dcc34646f78ee6 0x1aae3b986aa8d1b 0x1962358c7730d61 0x1cec33946598eba))))) (q (q (q (q (w 0x1e39d80068ce7 0x119a044c73b0111 0x1b8433a44678e76 0x1a7e370869e8ceb) (w 0x197a35ac6e10d69 0xfdc213465f8dc2 0x10a61fb8428884f 0x10a2213c479084d)) (q (w 0x11c00a442988f2 0x1cee3db80148dc3 0x5239ec7a50029 0x1f5c00a473f8f42) (w 0x1d4e3e580148e83 0x523abc79d0029 0x1efc00a475d8f86 0x1dae3d880148ed3))) (q (q (w 0x523b7c7cf0029 0x1f4c00a47718f32 0x1dee3e380148ee7 0x89a3c1c3871685) (w 0x24643548a8d0b9a 0x5fc00a478595ae 0x1e2e18d833482ff 0x203a3cac31b066d)) (q (w 0x2a323cec7f9043a 0x18ec31a850b0c52 0x25c0b8837a8f7f 0x5ec06a4a03876a) (w 0x170441641238246 0xc241888a0282f7 0x17405f4a038702 0xc7c1908918955b)))) (q (q (q (w 0x1e460bc8790956b 0x22b255bc3c706fd 0x1fb255cc7ef09ae 0x1f9a561c4cb09ae) (w 0x22d24abcac312ae 0x1d72561c7f709ae 0xb1257ec771099e 0x2bfe20c80330bae)) (q (w 0x2764592c065012d 0x3dc092812302b2 0x19418782828247 0xd0409483c3012e) (w 0x2ca6114824b068a 0x2cb618783071661 0x1e54195810b13c1 0x278618d8775124a))) (q (q (w 0x42c0ad827902b9 0x25a213cc2390672 0xaea59ec2f70b6e 0x4da59fc38700ee) (w 0xcd25a1c1b701a6 0x9ba5a2c323047a 0x23418b4b478432 0x247e48f814c862f)) (q (w 0x2d3e45886091165 0x27ca5aac2191501 0xea45a24b578476 0x2d5e11e8b56968b) (w 0x2a0a5acc2f907b1 0xc041ec4b5b8b8a 0x2da6071832a96c7 0x233c3fa8aa710f9)))))) (q (q (q (q (q (w 0x2dd627089e896e7 0x2dde42189f11089 0x19025bcc04b04d5 0x183c4734b7b8b66) (w 0x197437b842896fb 0x2e06201856496ff 0x2032348c7250d21 0x15f45b24b838396)) (q (w 0x2e1610c856296cb 0x21d25c3c5290c91 0x13cc43a4b8989c2 0x264c37e4b8b90da) (w 0xec01c81488dfb 0x2d2e10a8b4a971b 0x8e45c7c10b0691 0x12de25b83449723))) (q (q (w 0x2e4e2c7854b10f1 0xfcc1f683bb1531 0xa4c3288676972b 0x2e5e15582a700e2) (w 0x19a4196860514d9 0x191a5ccc5650e96 0x17c41ce8b9b8bb6 0x2e7e0858146973b)) (q (w 0x2e862da854d0ac5 0x2332082c0d10209 0x8e41a04ba3954e 0x2e9e30588e8974b) (w 0x2a325cac38f1729 0x18244174ba98b86 0x10243764bab9062 0x19525d6cba10ace)))) (q (q (q (w 0x51a5d7c3f907f6 0xf625d8c1c70356 0xf6a179c2f30742 0x127a5d9c1c70746) (w 0x143a5dac3f907ea 0x127a398c65b0e62 0x26da5dbc49d08de 0x11f42fb4bb98602)) (q (w 0xc8c4294bbb88ee 0x14c1354bbd975e 0x9a400d826c977f 0x2f0e5db87309783) (w 0x2a32107c20f0ac5 0xc0441c4bc5956a 0x42c1a14bc785f6 0x2f2e11c85749793))) (q (q (w 0x2aa25e6c4df13d1 0x183c43b4aa98216 0x2f3e5538a47043a 0x155c18e8b130651) (w 0x2f4430787f097a3 0x12125e7cbcf0fc2 0x8745144bd188d2 0x21c430788c917a7)) (q (w 0x36c24f4bcf979e 0x157c566865f091a 0xd0a5eac5c30b6a 0x1d6c29c4bd7877a) (w 0x2eb42e186ec97b3 0xeac19b4bad9742 0x2f76124826c97b7 0x2f7e13781fb04d9))))) (q (q (q (q (w 0xd25f0c1c707b5 0x109c2bb4be380f2 0x2f9e0e7865c97cb 0x191a5e7cbcf16e5) (w 0x2d5c19b4be985c2 0x12c10b4b57866a 0x2fae2ee8572842f 0x20744138aa70fb5)) (q (w 0x35c49c4bcf979e 0x83e2a7820e9273 0x2fb623b847d0bdd 0x126a5f7ca4f0f4d) (w 0x14325f8c3f907ea 0x135c454470b8e16 0xbfc0e783de97e7 0x1f1444e896897eb))) (q (q (w 0x1f54452896897ef 0x2fee1918a5897f3 0x364073820d0ca5 0x2fd449a83290cfa) (w 0xc7448982f31766 0x834239890e97fb 0x26bc31a80d901ce 0x1ddc49789350652)) (q (w 0x2a325ffc31d0c56 0x141c31a8c018b6e 0x2bac10d85ff156a 0x2462601c3311442) (w 0x15da2a7ca8d0a9e 0x4445ed4c058c02 0x15342b04bdb8646 0x1ddc497890c980f)))) (q (q (q (w 0x6840a44c098c46 0x303629c85f69817 0x9a2607c19f06d9 0x103a608c2d7059e) (w 0x14b44684c138de6 0x133c46388c50a86 0x11ac3854c158986 0x27c260cc5f9182f)) (q (w 0x303c1ed4c1b873a 0x16dc31a4c0f8746 0x18ac3bb8bff125e 0x2ffc60a862297ff) (w 0x2a9c45b88990f7a 0x24646004bff979e 0x37c078820d0a0e 0x24d419489af0c6a))) (q (q (w 0xc7430d8777125e 0x1fac3f287970fd2 0x2ffe5e7862b17fe 0x2e12600c52910fd) (w 0x123424f4c158a9a 0x25261888948983b 0x21bc43587ab1805 0x1ddc49780eb09aa)) (q (w 0x21c43f084d50c46 0x2fda5ffcbcf17fe 0x16fc5664bf79176 0xea432e4c038ba2) (w 0x1bfc3c643a98756 0x2c9e2648b268dff 0x96a4c5c4c91315 0x1e3c31a425b85d6))))))))) (q (q (q (q (q (q (q (q (w 0x176c2b94c1f922e 0x308e38685f89843 0x291a612c52d10fd 0x25842f84c27843a) (w 0x25964b2863a92c3 0x13b4614c52d0971 0xbec2e28a889857 0x43c48e4c2d8432)) (q (w 0x123c48741138226 0x3052618c4b3185f 0x96451a45bd8b7a 0xd3458c83410686) (w 0x12c070814c946b 0x272e28889ca81c3 0x150c2a485311021 0x2e6610e8b989023))) (q (q (w 0x151a60ac21d0661 0x180c1964c338a46 0x285a5ccc21d1732 0x17a421f4c359222) (w 0x24a434385730bd3 0x2af44c587190e3e 0x100c2a584d3084a 0x30e62708c28986f)) (q (w 0xcb25b8cb7107e1 0x6c48f4c3b844a 0x247e073833107be 0x1bd632986f5084d) (w 0x47a374c70d0dd1 0xcd432c81a90d1e 0x181c3c64c3d8672 0x213c3158864987f)))) (q (q (q (w 0x310e28884a89883 0x1d52610cc210c89 0x1a440a34c458e56 0x10944394c478962) (w 0x3fc07b89709893 0xe744f8887e9897 0x2e660758b98989b 0x2a0c2b18b9310d9)) (q (w 0x14fc27b87e09727 0x110c291847f027a 0x1c0c25984af087e 0x15843a1874b0e4a) (w 0x122c2a58403157a 0x126a09ec4c5084a 0x100c28285611346 0x152c24584c5027a))) (q (q (w 0x313e0758914827b 0x192432282ed0bc9 0x24443934c518a52 0x122c24e84af18a7) (w 0x315e18983f298ab 0x2c0844c5983ce 0x25ac2b941038206 0x25ae2e285f08213)) (q (w 0x289a62dc65f0de5 0x24a42b94c5d843a 0x3186300857298bf 0x12ba5d4c5b51751) (w 0x33c09b4c638916 0x95c1a44c6582c6 0x9ec03385a098cf 0xd1458c81ed02c2))))) (q (q (q (q (w 0xd3c30586250686 0x191c0e183dc84f7 0x21fc31d85050a92 0x17c42fc85db08fe) (w 0xf76373878d0ece 0xf743a3821d0ac5 0xf76279854b0602 0x1862634c3fd0ac1)) (q (w 0x472483c5fb120e 0xbc1444c6b8186 0x1b241954c6d804e 0x18a431a46c98662) (w 0xbdc59e896918df 0x31be2db8c6e98e3 0x307a639c21d04d1 0x31d610e85671426))) (q (q (w 0x21b409ec13d10f1 0x287a63bc59b0b22 0x58c08584551866 0x1ffc3f081e304f6) (w 0x163c06b80ef01d6 0x1c9433488fd093a 0x8745c987430e96 0x1eb42e08c77103a)) (q (w 0x189c248860910fa 0x9ee245860b10ee 0x1ffc0f58c010a85 0x1414304887d0a12) (w 0x9ee434887504f6 0xd0447ec5db1795 0x24a443f83bd134a 0x152c10e85630e86)))) (q (q (q (w 0x166c43c881d0b82 0x9ec262886d0b1e 0x21dc313860910fa 0x116213dc8690c16) (w 0x27c443a4b938176 0x9ec439887f077a 0x30a4439427b90d2 0x21d443f8c771797)) (q (w 0x189c3d6859b085e 0x21f430588770b82 0xf7443a4c018c12 0x1704600881d0b42) (w 0x21dc313860910fa 0x9ee43c827b0c16 0x21b42e0840318e9 0x9ec2c8858f103a))) (q (q (w 0x21f4313860b10ee 0x182c43b427b8c12 0x182c613887687bb 0xd4c1aa881d0fc2) (w 0x100c5cc427b84f6 0x30062dd8a8c9733 0x2a92614ca071441 0x3ac614878d0e3a)) (q (w 0x30a62c88a30954b 0x1f845cc881d027a 0x21cc216887509ee 0x170413d84c30f5a) (w 0x2e24219860910fa 0xf7413d8b8b04f6 0x9ee3068870827b 0xca21eec5c118b9)))))) (q (q (q (q (q (w 0x1adc4c98b89878a 0x2e2e2e0821d1596 0x194c55a80d90655 0x150a619c67d0cba) (w 0x39c55a4c5d8a3a 0x9ea63ac3310652 0x17ec2b0413d827a 0x30862918c2098f3)) (q (w 0x21da63dc7010e3d 0x4f4427860b1666 0x292421a857698fb 0x98c1944435847e) (w 0x2f2a640c33518ff 0x189c2c88c77085e 0x1eb42e0887509ee 0x21c4219860910fa))) (q (q (w 0x182c43b835d0c1a 0x1bf637e843e9797 0x2f2c43f4c778ac2 0x2f2e3f08c7d103a) (w 0x1f845e589cd10d9 0x2a2610e8a889797 0x2072641c0fd0951 0xf625e5cbcb18fa)) (q (w 0xc6c48986d11902 0x32062ff863498fb 0x2bc25ccc4d31731 0x3ac5554c85884a) (w 0x32261328148990f 0x8ee11e823b1239 0x189a11ec7350a49 0x171c59e473586b2)))) (q (q (q (w 0x6d43244b3d860a 0xc2c1ac89d307da 0x313c4274c8b8626 0x4f613d8bcb027a) (w 0x9ee31485bf0c69 0xa225e5c2111865 0x241430f4c8d8472 0x15d2648ca27191f)) (q (w 0x324e52c823f0c06 0x325609e861b10f5 0x1c1264bcc790c69 0xef41f683eb1382) (w 0x326e0f18b349933 0x327605080a30bf1 0x96e52d825b0db1 0x1b660f381d7012d))) (q (q (w 0x263264fc21d0acd 0x2462650c0ef0806 0x180c2b24ca38426 0x3741954ca58652) (w 0x89455a8653194f 0x156c64b4ca98426 0x1ddc4c9892f0652 0x186a64bc603192a)) (q (w 0x156464b4cab92be 0x4f443d89090c6a 0x184443845598bf6 0xcac656c0ef192f) (w 0x15662ac887d0c06 0xd02657c603126d 0x213c658c25306a2 0x328464b4cb38636))))) (q (q (q (q (w 0x24441ec8c4d10e6 0x186c3c087771226 0x313609e887b10ea 0x24bc3df85bb0f09) (w 0x37448c8c950eee 0x84c3d5886b10de 0x325e10e8223044a 0xe740e58cb30fc1)) (q (w 0x244c1ec83df0656 0x32d43c0861a996b 0x21ec626887d192e 0x313610e881d027a) (w 0x73457382c70cb9 0xf6c0948065038a 0xd441ce83450506 0x94c3d5886f1966))) (q (q (w 0x2b1264bc31b109e 0x135c53183db0216 0x94c64b87e10396 0xcac18d8ab5109e) (w 0x1e0448987ab10d6 0x298e09e887b192a 0x213c1d383050cb9 0x1f843d5886f1962)) (q (w 0x21e440e82cd073a 0x73417b867c958b 0x194c56283db038a 0x298c06e80e31232) (w 0xbbc64a87811226 0x21ac4378879189a 0x84c105886d0f56 0x298e10e881d044a)))) (q (q (q (w 0x2b1616782cb0ae9 0x197448c8ab5194d 0xf6c0e281cd158a 0x1dd43c089291226) (w 0x244450a4c4d8c36 0x100c2688c978eee 0x1582658ca6b01de 0x5b40c34cb58bd6)) (q (w 0x1fe03f81cd013a 0x32d420085dd1519 0x1c35982450aea 0xcac18d8321156a) (w 0x264c1128213043a 0x30ac624409d958a 0x21fc12288750aee 0x21bc33e8c4d074e))) (q (q (w 0x84c10e87ab10d6 0x2b146588871044a 0x21ec30f87751252 0x21f20b6c559027a) (w 0x111c2af86110f7e 0x1acc0b680a90142 0x1c48c86530fc2 0x1c0c04e80dd01c6)) (q (w 0x187c3ba877f1252 0x15643d5886b10de 0x32c443882250426 0x276497813d10f6) (w 0x2a63f08c2b10fd 0x132c26b887310ea 0x1dda0b6c13d10f6 0x21c40b6861f013a))))))) (q (q (q (q (q (q (w 0x27609e887b1962 0x7140e683a50cb9 0x24620b6c9b707b2 0xc6c0b6832b01ba) (w 0x914358865c82db 0x10942b9857705b2 0x5b44278a8510e6 0x72c0e687e109da)) (q (w 0x244c4db83d9038a 0x187c3ba87811252 0x21d43d5886b10de 0x21ca0b6c13d10f6) (w 0x5b426584d70152 0x32c4438809d10ea 0x894531856f085e 0x15643d6821d0426))) (q (q (w 0x27609e887b10da 0x213c0968c250975 0x21d404e83290636 0x21cc26b87e10986) (w 0x4f443d886d0996 0x4f4310887a8153 0x146c503887c82db 0x61e27684a90a0a)) (q (w 0x38c1fe88710fc2 0xcc42b280d701de 0x1ddc4c9892f0652 0x156443a80a902da) (w 0xff40c3409d813a 0x1ddc4c9892f0aca 0x21d409e887b0c36 0xcc406b80e30fc2)))) (q (q (q (w 0x58a054c5590652 0xd44129828b0a76 0x1eb418d8cb3109e 0x58c0d8815e82db) (w 0xd440948160830f 0x298e0508a408c43 0x734612c30507bd 0x37448c865d1893)) (q (w 0xc6c1d383a50656 0x32c63d5886b10de 0x92c0ee8c4b02c5 0x312e1a887ad049e) (w 0xc1c59681dd0c41 0x213c1a88c4b0506 0x13a43d6839d1962 0x31341ec4b2d80d6))) (q (q (w 0x312e30d87811226 0x16461981a90289 0x194c34d866f00fe 0xf7c1908ab5158a) (w 0x1f8407181cb0656 0x19ac3508c4b165a 0x1dd43c089291226 0x21ac43788750c36)) (q (w 0x156409e887b0f56 0x84c105809d0866 0x20dc10e881d044a 0x186a03fc0a90446) (w 0x1240a286970efe 0x94c1a482870216 0x164c105831b109e 0xbbc1ce80e3013a))))) (q (q (q (q (w 0x21ec0e583db07be 0x207403f8879027a 0x38c19580a9043a 0x1a5e09e887b0dd6) (w 0x278234dc3511385 0x1e044898b2d1466 0x88c41b84ef0c36 0x1f84035869b109e)) (q (w 0x21e404e85930d2e 0x82c10e881d00fe 0x84c112813d10f6 0x2db203fc8750152) (w 0xd44129834518da 0xcac18d816d109e 0x3bc0c0887509ea 0x1ac2c9807f10e2))) (q (q (w 0x2e7c1a440a9813a 0x213c1ce866b04a6 0x187418d83db0f02 0x72c26a832b0cca) (w 0x4f443d80a90fc2 0x2a603f887101de 0x3bc0548c151039 0x1f82054c07f10e2)) (q (w 0x131c26a887314e2 0x20420b6c13d10f6 0x21fc512808f03de 0x1a5e1ce87ad09ea) (w 0x5341ef80a100b1 0x141434b87e10396 0xe74337816d159e 0x2074625884f0ca6)))) (q (q (q (w 0x84c112831b0642 0x19ac198832b043a 0x21bc30d87811226 0x10cc2ac87ab10d6) (w 0x21e443a80ef013a 0x21ec03f88710152 0xefc323407f827a 0x32b460a409d8bc6)) (q (w 0x5b648285628153 0x21f42e08c95195e 0x1032054c21d0152 0x20722accad70dde) (w 0x16cc4c340a98152 0x2e541dc893c8d2f 0xc6c427834b16e2 0x88c41b830d0656))) (q (q (w 0x2a43d680e30662 0x282a350c07f10d2 0x1eb61ab838f061a 0x20dc1118cad0661) (w 0x1fc43480a90f5a 0x1fc35087e080ff 0x173c640832880ff 0x142c60040a98446)) (q (w 0x281c48c86a18c6a 0x37407685ff063e 0x1a8243cc3310652 0x1a862ff8a07156a) (w 0x24643df85cd1801 0x894350832b01ba 0x1fc43e88790426 0x21ac4378777125e)))))) (q (q (q (q (q (w 0x12f203fcc950f56 0x25fa350c12d09ba 0x4a41a34987824a 0xc2c58c80971387) (w 0x153a4f0c3570626 0x5441a2454d8a9a 0x282e11c82828a9f 0x21d2596c31b1281)) (q (w 0x5b430f407f80fe 0x18042b0416d8c06 0x18d25b8c49f16db 0xce25cfc6290b76) (w 0x85440d4c019912 0xb9417482089897 0x6be0d7868885d3 0x8cc11586e10b09))) (q (q (w 0x3bc07187ea8d13 0xa1405a8288989b 0x32262bf842e98db 0x9e0ae802702c1) (w 0x325607e84ef0951 0xdb209ac1b70269 0x1a744b4816b0c5a 0x1a414641b78d02)) (q (w 0x32c626488d2995b 0xfaa659c5c1144d 0xbf44204cb58762 0xbf44214cb7910e) (w 0x1c8424e4cb99112 0x32ee07285090e43 0x32f62cd84f30e69 0x18c65fc2330519)))) (q (q (q (w 0x34e06981349983 0x116a09ac2530689 0x12ca031c063082e 0x8bc146445b980a) (w 0x32ca602c30f00ba 0x12ca60fc5c1183e 0x24bc39586350bfa 0x152c2bb87510eaa)) (q (w 0xf341a04cc38b82 0x1141a24cc5849e 0x24bc5794cc78086 0x4242f74af39222) (w 0x202c1c688428213 0x332e111832e9993 0x191a666c39d0c91 0x39461b4ccf8bca))) (q (q (w 0x334e395874a99a3 0x122c28480e51545 0xfac1df86d899ab 0xf1c3234cd787e6) (w 0x11c25b842c99b3 0xd0225bcc2904a6 0x243a66dc345037a 0x2a6a66ec401080e)) (q (w 0x24bc31d4cdf8a96 0x259e009896699c3 0xfac1f6830b0db1 0x2b4e1c78ad299c7) (w 0xd02540c2231501 0x10b21e1c24f0786 0x84c5ea442d808e 0x33962e488e897ab))))) (q (q (q (q (w 0x2c62673c58d0b09 0x260a58ccce318b2 0x31a24c1c2530b26 0x8bc3304c698b66) (w 0x33a61d883408cc3 0x32b2675c1010edd 0x94c6734cad8626 0x24a463084b299db)) (q (w 0x2942fa4c618e4a 0x8942b24cef814e 0x4dc0b04407880e 0xf6a678c08d00ca) (w 0x35c0af4cf3873e 0x110c24f810b0092 0x1c9438186690966 0x100c2b287430e96))) (q (q (w 0x1314212848b0a96 0x15dc63d849e99eb 0x122c21284c50806 0xa6c1bb4c7b8a96) (w 0x33e6075832c99ef 0x109c5f54cfb8636 0x9725f5c6f9159a 0x197c5f54cfd840e)) (q (w 0x5d43a04beb891a 0xe1c0cd819500f2 0x21ee09e887a99ff 0x10c2217c047085d) (w 0x11c5114431808e 0x32260228c889447 0x252250fc4c7143d 0x16646604949871a)))) (q (q (q (w 0x18e2cc80629983 0x2da2330c30f0cc1 0x162c12d4b69863a 0x259e008896684b7) (w 0x28aa344c58d0d11 0x331c4ce4a2b89ca 0x2ca61a88b28933b 0x30ba5fcc8c317f1)) (q (w 0xfd42ac4c2f87f2 0x2c661a58b188ab3 0x44a091c3510245 0xf411d41138076) (w 0x33761fa8cdc8477 0x31c257fc02d15fd 0x23c18c4c71860a 0x445944315862a))) (q (q (w 0x48e00781228633 0x140a594c08f0bc9 0x5e40cc4d0182f2 0x1b46368874c9a07) (w 0x199c38084350ac9 0xce436586cf1326 0x8742a5831b047e 0x1b3e1148ae0886b)) (q (w 0xd0a47fc8ff03a1 0x323c5c24ae1869a 0x83448c4b858a96 0x13145504c8f8436) (w 0x189a682c5090916 0x8743c244b7896e 0xb7c05a8b1e9a0f 0xb7e02083f307da)))))))) (q (q (q (q (q (q (q (w 0x52a58fc29b0575 0x1e41624d09809e 0x343618e8cca9a17 0x343e20184d116e1) (w 0x9221d9c3b306f5 0xcb2688c6530d5e 0x2f560758c3b17aa 0x279a689c16d0659)) (q (w 0x2ad24f3c38702f2 0x24bc56d4d1581da 0xc6c3688a5895b7 0x345e18d8a9c8da3) (w 0xf7268cc3011055 0x1b4644688510da2 0x346e47385c111e1 0x1b3a4d4c9051351))) (q (q (w 0x24bc52646cf849a 0x34765b186e51326 0x3c406f866318d5 0x31ae07587f28cc7) (w 0x33a268fc35514bd 0x6344434d21869e 0x2e846088bd89a47 0x1fc25ecc5f10ca6)) (q (w 0x51a692c8c901d6 0xf0c04b4d278352 0xed46714d2999b6 0x14fa62cc38318b2) (w 0x43419c4d2b8a0a 0xd4c1424d2d864a 0x72c26789b69a5f 0x34ce4de8a269a63)))) (q (q (q (w 0x2a1a69ac0c30671 0x26d62a58425136a 0x187a69bc21d04d5 0x16be26884030b5e) (w 0x1972685c22f1a15 0x190269cc0570ce2 0xd1269dc51f0716 0x283c3194d3d824a)) (q (w 0x34fe20185c10936 0xcc26a0cc8f1519 0x78c1f44d159a2a 0x172431a4d43869a) (w 0x8ee11d83389a8b 0x351e2e3850b0c75 0x18ea6a4c20d121d 0x7ec48e4d4b8b8e))) (q (q (w 0x2e965d28806923b 0x12ba59ecb3d07b1 0x303c6384d4d884a 0xabc489892f07b2) (w 0x354618681a69a9f 0x17da6a9c65f0df1 0x130c24d4d558146 0x35661cf83d89aaf)) (q (w 0x356e54389950bdd 0x12da6aec40314d9 0x104c25444b786a6 0x22c452d88e69abf) (w 0x1072476c8ed11ae 0x1454680441d805a 0x16442c7882294b7 0x16442c4882c9ac3))))) (q (q (q (q (w 0x2dc05e828a9ac7 0x359e26988ac9acb 0x2952014c029083d 0x14644064a558d12) (w 0x14cc3244d698a26 0x64427f819a9ad7 0x35b62e3870a89ff 0x35be31a863718de)) (q (w 0x35c658a8b4b1031 0x12a26b9c39d170d 0xd3c42e4d758a0a 0x14cc25c4d779116) (w 0x35ee30788ce9af3 0xdaa6bec4d31ab9 0xde20dbc1b705a2 0xff422342d181a6))) (q (q (w 0x35d61fe8d749aff 0x205a6c0c1a90295 0x20226c1c8e50a3e 0x237a6c2c8c70a3e) (w 0x26926c3c8dd150e 0x268c6be4c999932 0x166c4194d89950e 0x2c3c5c34d8b916a)) (q (w 0x363e48088109b1b 0x12f26c8c60911c5 0x23326c9c043008e 0x184c4734d958c26) (w 0x143e397850e9b2f 0x2232397c4df1459 0x279c3b74a2d8c1e 0x366e48285649b33)))) (q (q (q (w 0x23d26cec3bd1ad5 0xe2c1bc4d9f8c1e 0x368e1e383489b43 0x36861e381791b41) (w 0x33626d2c61111c5 0xd2c1a04da78bb6 0x33ae07c8cea9b53 0x160a6d5c60f11a9)) (q (w 0x2fca6d6c5871446 0x18444684bf389aa 0x36c656c874e9b5f 0x15fe68f857f1509) (w 0x2a162c8859b085d 0x18d209ac3510269 0x7840b14d1f92c2 0x36d603380969b67))) (q (q (w 0x58a6d9c0671b65 0x1cc01a4db780b6 0x92c4e34db98466 0x331c5878a24938f) (w 0x25c58785209b77 0x1a4187828c9b7b 0x36c61c38db09b7f 0x198418789eb0edd)) (q (w 0x37062f18dac93d7 0x1dba6ddc3511b75 0x5646e1c0fb01ea 0x16242c24dc583c2) (w 0x371e30688268b13 0x37261d282f707b1 0x5740b1812b1649 0x2c962998d008257)))))) (q (q (q (q (q (w 0x372e119822b0edd 0x19125f1c0fb17c5 0x13dc4724dcd8a66 0x374623f84469b9f) (w 0xd026e9c60b11b9 0x18d212bc76f04ae 0x1bc15547498e92 0x26542f9406f8b96)) (q (w 0x233427688e08b97 0x375629984ba932b 0x13fa6ebcd6b11ad 0x94c4f04dd980ee) (w 0x271609489c49bb7 0xd1a6eecb8711c1 0x23426efc35104a6 0x11fc21f4de18c26))) (q (q (w 0x379630988c69bc7 0x2902383c5050e0d 0xcfc64c4de785b2 0x205264cc3bd069a) (w 0x19226f4c84b071a 0x287402a45378a6e 0x5d406a4a1d8886 0xef45218dba9bd7)) (q (w 0x37be28c81949bdb 0x37c607a80fb0ed1 0x37ce07a80fb0eb9 0x1da26f8c0fd1be1) (w 0x34541944df580f2 0xfc57887c09a2b 0x11e45bf4df78076 0x329e1908ca696ff)))) (q (q (q (w 0x19726fccc8f1a29 0x3ca6fdc1c5039a 0x1fc43b4dfd8186 0x380617c83de9bff) (w 0xd241bb82e304b9 0xd24103837684bb 0x5d45a08096840f 0x1046da4b41801e)) (q (w 0xec01f84b49b6b 0x381621288049c07 0x23fa103c20704b9 0x7540c8425d813e) (w 0xb8e1718cfc83ab 0xd1a67ec3770682 0xf6219fc33f139e 0x2c1c30e49cf8cca))) (q (q (w 0x562704ca1f1c0f 0x2462705c06503c2 0x28640ac4e0d8442 0x286602f80fb1c16) (w 0x912707c0f50ef5 0x383a708c6530d5e 0x93c1414e0f81f6 0xcfc1ce83da9c27)) (q (w 0xc1c18780969c2b 0x12ca70bc2290506 0x338270cc48f0186 0x1972670c7770b82) (w 0x11c42ac42ff85fe 0x267270ec31f1c37 0x4b40af815d0166 0x37e66538df89c3f))))) (q (q (q (q (w 0x1ea0eac17103a9 0x2ec4ce407b8156 0x105c00a812502c2 0x16644e3845f08ba) (w 0x1dba4e3c06b06a2 0x10944544e2181fe 0x3896020815e9c47 0x1ac209859908b9)) (q (w 0x1634344869a9c4f 0x3fc3b5469b84a6 0x25fc07f86e09c53 0x25fe49789ae8dc3) (w 0x2f8a715c6870ef9 0x38b620b8be3846a 0x26da717c2230661 0x100c4d44e3185fa))) (q (q (w 0x100c41e49a994d6 0x1e427f4e33908e 0x38de05388fe9c6b 0x10a26f7c1791bdd) (w 0x49c6f54d539aa6 0xb6016841e9bd7 0x38b26f5c0f51bd5 0x2f0402b4e2d80c2)) (q (w 0x2644019845c9c73 0x38f611f88069c77 0x38fe245848d023d 0x2d22720c4170ad9) (w 0x3dc7144e43925a 0x390e721861a9c53 0x37ba722c307163d 0x37c60e4def8716)))) (q (q (q (w 0x391e0788c3a983b 0x91a724c0df0655 0x32a468a4e4b83f6 0x1952654c67d0cba) (w 0x7146544e4d8a96 0xf7c6fc82fe9c9f 0xb2c48e42ff9226 0xf641ed878b014a)) (q (w 0x247601087950186 0x1f92595c20b1655 0xfe41fa889914da 0x394e55a83289ca3) (w 0x162724c3211c91 0xc846ae86530cde 0xcba02cc605063e 0x94c6974d5d8bfe))) (q (q (w 0x146435f4d2f8b22 0x3956378840c8d7f 0xcaa25bc591096d 0x19d438b4bc5978a) (w 0x396616a85749caf 0x12ea558cbc31561 0x8043414bc38262 0x3976191887a9cb7)) (q (w 0x15e272fc1cf0cf9 0x13142128af1188a 0x122c2628d4c988b 0xfdc1fd85729cc3) (w 0x39962718b369cc7 0x399e2178b371155 0x58a4b5c2fd12d5 0x2db42504e6980ca))))))) (q (q (q (q (q (q (w 0x1c743a38b7096db 0x170420186350f1a 0x4bc0b780d49cd7 0x24c649889529cdb) (w 0x254e4978c6f1789 0x141c0758c35080a 0x27225e2c4d3154a 0x2ad2737c19500ee)) (q (w 0x14c1364e71804a 0x5d428a81949ce7 0xfd41fd85609ceb 0x2f765ef8bdc9cef) (w 0x23fa5f3c1c717cd 0xdd40c84e79834a 0x29f62628a7c86eb 0xf6c18282f71c9d))) (q (q (w 0x3092727c91307b2 0x309655a8c3317ce 0x153272fc1c71cbd 0x2dc42b080db01d2) (w 0x18ca06dc4d30806 0x1dba319c5070b9a 0x39f60cd8e7b80f2 0x187212ec03904b9)) (q (w 0x17f45584e7f89aa 0x3a060858af09563 0x23b2612c31f1849 0x8940128a171316) (w 0x1c745108a47184a 0x22843c9878d1226 0x23b607588bf0f9a 0x18146128025093d)))) (q (q (q (w 0x1e04489832b148e 0x135430e87771222 0x72c4914a1781d6 0x30960e683de9247) (w 0x4ce0218133012d 0x17c42fb846d0909 0x1e7c180826c9d07 0xcaa742c039007a)) (q (w 0x1941414e878642 0x2dfe01f8b7e9d13 0x1b4a35fc38b0d7d 0x1746dc46d389ca) (w 0x385e0088e169b73 0x39d250cc0091431 0x9845ff4e75870e 0x33fe4f38cfe97ff))) (q (q (w 0x15fa663ccc71a51 0xe1c5a044e789ce 0x15361fd854c8aff 0x1625a0c4771c6d) (w 0x164c36940398072 0x1b4e10e8d1c80b3 0x39e25f5c48b17d5 0x34761ed83d9014a)) (q (w 0x34a61c583890ff5 0x2db620485c316d9 0x17e271bcdc31cf9 0x36d422c4e799682) (w 0x34fc28380da9cfb 0x10ba06dc5c109a6 0x94c1a44e8b89be 0x1d8635a87609d1b))))) (q (q (q (q (w 0x3a3e01f803d0aed 0x3a4607c81010ee1 0x526dbc0ff1b6d 0x3dc7104e938066) (w 0x3e4080877a9c43 0x3a5e080819a9d2b 0x1b2274cc0e31229 0x31d474dcc8f01b2)) (q (w 0x3a7e2a885729d3b 0x173422186ff0c69 0xdd459f46ff8802 0x39d473d437580ee) (w 0x2cfe4f383870336 0x2cfa73ac4730e15 0x24bc54b4b3f99d6 0x291c012898a99d7))) (q (q (w 0x3a86125876e9cf7 0xcdc121824113e5 0x317c3ba4ea3866a 0x874657856498bf) (w 0x3a96302832a8acb 0x13442018c970c35 0x3a9e0e183de992f 0x1dc26cdc6031b35)) (q (w 0xcc2754c00f0012 0x11cc24d4eab81de 0x132c30c4ead8ac2 0x2ad410883289d5f) (w 0x8841984eb19232 0x3ad67588eb381e2 0x291a737ce6f0331 0xc144db4e719ce2)))) (q (q (q (w 0x352e2838d4a9d6f 0x2bca75cc5c10ac1 0x31c275dc5070812 0x174431d4ebd9a96) (w 0x3b064f888d69d7f 0x1922761c2d90be1 0x7c0384ec58a02 0x3b0a00fc2a9054e)) (q (w 0x19dc00f86c10eca 0x1c342f8401f8ca2 0xb642e489608cef 0x7e169801e8d83) (w 0x25a24b0c5071d7d 0x1d7275fc89b0f82 0x3b1e480800913e2 0xde2764c5db0529))) (q (q (w 0x381c6314ecb9d8a 0xe7c5c3885c9d9b 0x11e463188b89d9f 0x3afe45c8ebe9da3) (w 0x247c1ef89530dc9 0x141c07581cf060a 0x6a4623491f954a 0x180c5104ed38346)) (q (w 0x31bc2db87870b62 0x2884738898a8b63 0x262e075878d0e3a 0x262c54b860b10bd) (w 0x290416985b1151a 0x2a94283891f1da6 0x148c2ed848b0992 0x27c4324864710b6)))))) (q (q (q (q (q (w 0x215c42987a701d6 0x16c61ce8c4f10c6 0x16c62d885ff1441 0x16c476acc4f10b9) (w 0x254a2d8c39d1d9e 0x24445238a15004a 0x2bac30e85070eee 0x214c3d380eb1d9f)) (q (w 0x16c426a8c4f10ae 0x3b5e2cd8ab28b63 0x3b6653e8c531cc1 0x3312693c1a31a4d) (w 0x17f47354edb86a6 0x12da76ec4d31b12 0x290276fc3531dae 0x1c9c7304ee1954e))) (q (q (w 0x6b47694ee3978a 0x1b04637801e9da7 0x247c770401f8b92 0x37dc3488b8c8d83) (w 0x3b42348c4c90956 0x13547674ee188f6 0x227445d80eb1d9f 0x8545234ee58f8a)) (q (w 0x1424592880c9dcf 0x21ec4698aa50a0a 0x291a592cd731dca 0x30145bb8ee98446) (w 0x2cc446e81310ef6 0x166c53285210686 0x20ac1a983c30c16 0x254a775c87b11a6)))) (q (q (q (w 0x1b9410d892f1a96 0xc041ef83311ddb 0x3bbc15e8b829ddf 0x22b47758ee7108a) (w 0xe7443d8b2509a6 0x1f1444e88bb01d6 0x35cc2d88ee511c2 0xe1c14f4b25954e)) (q (w 0x276c0698ab706f2 0xa7e09c835314ca 0x20ac77382bd1089 0xb1c284880d053e) (w 0xe7443a86c1154a 0x227445d84ab0666 0x13240758ed30f8a 0x3b944708b250916))) (q (q (w 0x16c65538d730b62 0x229446187d51d9d 0x313c4334ab781d6 0x379a5c1c5b1164b) (w 0x1d4434985751a4e 0x152c3a0801712a6 0x23ac47781310472 0x299454883430682)) (q (w 0x1f541ce83530c16 0xccc07588a51186 0x21326b9caa50a0e 0x20cc7738de7857a) (w 0x2a9428488171ae6 0x230c3ea8b83123e 0x21fc55b88f3114a 0x15826b9c5b1073a))))) (q (q (q (q (w 0x108c1fe85771256 0x121c034845f08c2 0x2cc411c85c10a96 0x14841a088eb11de) (w 0xf0c30589830b36 0x148643f84e106a6 0x21340e582bd102d 0x14844198ee71dde)) (q (w 0x35cc26988b51706 0x229446187d511b6 0x2adc47988e501d6 0x14862d8839d10fe) (w 0x205c6f382cd003d 0x2a9436085070a12 0x13247698c4f123e 0x230c3ea85210916))) (q (q (w 0xe7443f80eb114a 0xafa00fcaa70b62 0x86413442bf80ea 0x16c60e78eb68a43) (w 0x2172173c2e70bc9 0xe7c43246c19366 0x349c5318998923f 0x1e0418e82cd0cd6)) (q (w 0x2edc738850e9333 0xd941a1450f942a 0x7c5c388e29367 0x27c476a4a63873a) (w 0x26641ef4ab7873a 0x3ac30e832b0cca 0x238445d87c51333 0x2adc199839d13e2)))) (q (q (q (w 0xe745c388d2956f 0x13546eb4ab7956e 0x2e0e30788dc9663 0x29045238ec30abe) (w 0xc74488870d14da 0x1ddc3be86050636 0x1f1445d861d0656 0x73c0e380eb11c2)) (q (w 0x298c5988ab707ae 0xf5e1ce8b87073a 0x3b322afc39d1bb9 0x13244cc847908f6) (w 0x29b662780eb0d22 0x88c55bc16d0651 0xf5c536855e9663 0x2444728850e94db))) (q (q (w 0xcac30e877716de 0x1a4453681cb0abe 0x4e41eb848b0992 0xf5e075801f0922) (w 0xf5e1eb860914c5 0x2414687450f964a 0x72c4cc4a638c3e 0x34ec49a887e9333)) (q (w 0x3ac00f83d711ea 0x26664cc881694db 0xccc46187d514da 0x23941eb88f309aa) (w 0xadc43f4a6d87ae 0x3ac1ce832b063a 0x29b431f899907ae 0x135419988c30faa)))))))))) (q (q (q (q (q (w 0x7c47a860911e6 0x296a00fc50f07ae 0xbf44e743d78a5a 0xf640e38ebc8a1f) (w 0x1354470463f87b6 0x296e18089ce9333 0xd02499c9330c69 0x6ac2924a6d878e)) (q (w 0x343e3a68566964b 0x218a69dcc4f10c1 0xbdc50b4d73989e 0x313c42987a710ae) (w 0x71c00f83d91ae6 0x18743c0891307b6 0x35ce00f8d7309aa 0x1494638898b0e6d))) (q (q (w 0x1a4c5d8850707b2 0x2f147718aa50dca 0x218442d80eb09a6 0x214c3d3885710aa) (w 0x10bc00f8c39189e 0x48453082268d27 0x3af44c58be68e6f 0x1a440e388bf05ee)) (q (w 0x22fc4a9498b81d6 0x30d43328b8d004a 0x291c373869509a6 0x3ac3728adb0a0e) (w 0x21ec00b8d988d2b 0x288455381ff1232 0x21245f38c751c92 0xf6c1ec88f705ee)))) (q (q (q (w 0x1f3445088bf003e 0x8846cc8b769763 0x21ec4a983c7002e 0x24bc5238aa71a96) (w 0x137c5e18bb10dca 0x22fc07588d70a5a 0xf625bbc7cd1142 0x228400f83db1316)) (q (w 0x244473d89529317 0x2a94283898b0dca 0x1f344098b770992 0x2dde07588bf1142) (w 0x20bc638825311d9 0x2d8c28381c705ee 0x1a5455283db07b2 0x1f345bb88b109a6))) (q (q (w 0x15bc00f88bf1142 0x14d629a864891db 0xbdc1ed81c7142d 0x1354332c9cf0cca) (w 0x23043e8801f142f 0x6cc1e84bc59146 0xc6c18e884e8367 0x375e1118a829b33)) (q (w 0x143a558c62d1561 0x7c43d883709aa 0x39c648a885c9bcf 0x22ec3e2866511c1) (w 0x26664cc801f113a 0x39fa498c93107b5 0x248600f83db1242 0x39ee2608e8b0975))))) (q (q (q (w 0xa2a482c905150d 0x3b02745c53b0166 0x244443d8b27078e 0xf6c49886e50c56) (w 0x72c00f88f10a12 0x24c60e5892101ca 0x187a593c5c112c9 0x17fc54b495b92b6)) (q (w 0x244c3c6863e9d6f 0x18fe00f874d0e8e 0x180454b8a0f01b5 0x36e20185610bf6) (w 0x2ec434ac6951161 0x283e450881316ee 0x23b450781311cf5 0x14b43178d731262))) (q (q (w 0x100c63c8e6a8263 0x215431f85c109a6 0x214c3d3885710be 0x189c19d80eb122a) (w 0x25c594872f0af6 0x6f4023864505da 0x27c461c84e115a2 0x4c629681310c16)) (q (w 0x82c422859b1b7d 0x361c6598a81115a 0x12da19dc5c111be 0x33146de833b1306) (w 0x1b4c31f882b06a6 0x227445d87c50f8e 0x182c46e85c11daa 0x4c600f813111c2))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14942159955973048942596),(15,46733606772761),(19,7969822190145161576581),(20,125357748953225),(22,125357748953229),(28,462800802300985609750268160320061592117252),(42,9740061028098951421956),(43,9740205143287027277828),(44,8523364146487770816665),(49,8449545644995675234437),(55,11068393247788337758237),(61,94567463460996),(63,102261359853597),(68,14942214005766452543494),(78,140203236270255),(84,208915598712877),(102,130869245464505973024653331),(105,117658147291287),(109,59153181381054789801907629791920726022),(112,84628054184646193965113349),(121,1703885825068828578298268649308164),(129,116558702772373),(130,954848343355465860),(132,4058770141607283523654),(137,1764762774112797123438590556241924),(142,10256632915856673923090),(143,10256777031044749778962),(144,10256777044239291965458),(145,64382199801014222205427859),(149,4381532844222661455497714086346886),(152,77076953663400234818478105),(153,968374536876777616),(154,1040432130579177622),(155,963870386419851410),(158,16711630906),(182,4464598510128710705188),(189,1026913082406707240),(191,842262201163104388),(195,7969822189595405746312),(198,995364245246484544),(211,435807185773713844141019537472),(215,797232802361991302),(217,7084410014100092207265),(218,1004400035360940166),(219,234973840050231768038148194808786731099924608034406406),(234,56826413320329801267052684),(238,1013405584475758726),(258,71333560170801135491588236),(259,69520245237368733740368022),(263,1603340847750127651),(267,10920688689159931633669),(278,1008923978503233625),(285,421963096293697819982762478461981328277508),(286,26307452958),(290,10846928735012546469922),(291,10847144907794660253730),(292,10847144912193109418018),(299,614088081962222872140983599224),(301,69823915659915026832359586),(302,23575750731575332442406921),(303,1035927981531652258),(316,6288081818312266927601168893272114),(317,208915598762029),(330,1148548761762881719),(335,42374193215531270405225403422665318425),(343,3383611),(345,563016479781068829),(347,104466222637213),(350,104466155413661),(351,71333117390393272100331653),(353,455615435660289574526656888980),(360,7896062250843532099735),(367,7121289990347640987785),(369,126455314186407),(371,16040902827),(372,105015105847459),(377,1441187618846269481),(383,71946047463235388378735678994247819270),(394,105564995944616),(395,797232803100295327),(396,6899906537418279641241),(413,484603467382303954682822964317229861871701),(415,57430765657765662059315344),(442,31739131955413126791725489957255676049),(446,46850487745575044143079474),(468,119686534117683002794442758),(473,7121289991997915218074),(474,869299743993495686),(481,842274297670394025),(482,1603340847750209572),(491,1148541614467539101),(494,1603350193733673001),(515,1603336999258365957),(518,11953868503918762827780),(519,11953940561512800755716),(520,11953940565911115702276),(526,116561655931021),(531,179226167279687),(532,179227241021511),(534,14362935495),(535,15436677319),(536,15436792007),(538,3800484182882397790230),(557,886468435086334971407040299030),(563,1824016128436437058),(578,1513254010118275088),(603,1121523314231533737),(607,855787295844049043),(627,9187528014428556943513),(638,8117414171977224265876),(639,846764701413179532),(647,544983937786036269),(656,10920927381589718278182),(658,23488880670),(666,17114316959),(667,9408807855977038741638),(668,1648378493627318318),(669,105015240040582),(678,30529029751918534737313796),(679,8006715690937836839061),(682,14905446649199623692322),(684,207996898847158477818741964804),(687,140204376522815),(690,195719848296489),(703,463042169349179571497212215443),(708,1121523316177813670),(727,4464598510128509558820),(728,544983937785733137),(734,1603340297994346537),(741,1607845547359207472),(752,9187491964736656031880),(756,99136012876524698640891972),(771,1896082519909613618),(784,65288746528717261757423752),(793,14020088513049668526157),(799,883926970117922283029488934918),(807,2028404381750012634529708617285636),(808,1751958534398509122),(809,14499438098204019703812),(810,1860053722890649650),(811,163418362162067680691423854596),(812,14794586003383372529668),(813,1806001729926955074),(814,14610172612439680614406),(815,15089733908562725355524),(816,6789181034780523896965),(817,1724168240717330734747493656076294),(818,2454389465181318004385681999339526),(819,3481897),(820,3514709),(821,3547417),(824,3252489),(825,3318025),(826,3350793),(827,233653603762224),(829,14351918195407746891782),(830,14462598659850004201478),(831,15053020601789300105250),(832,14794640053176776130566),(833,1878068121400131634),(834,15089787958356128956422),(835,3481929),(836,8523427179288354660498),(838,3252503),(840,391859898503299079),(841,42374193255155930242890015597864165401),(842,794832466001290888907713953817),(843,139100838273117),(844,5704704029),(845,69823915515782244624121992),(847,3350811),(848,968391031162069145),(853,3252517),(856,3252519),(858,3350823),(860,3088681),(861,3547433),(863,1139513520800637068),(864,1008908583326720063),(866,37783433354926297895436300),(867,3547437),(868,1787965338701430790),(870,3449143),(871,1040434329870999715),(872,564558693068652756967228948521),(873,4612172462716843704361),(874,3416379),(876,869290396399935622),(880,4320650957624447180485462869581960),(884,3023169),(885,2629753),(886,1769972932907991106),(888,3252549),(890,212947450041573385342862540804),(891,3252551),(894,13171371629381193089092),(895,309521885785481976907244814344),(896,3481959),(897,3514697),(898,1076457628526428294),(899,12544781373947945590866),(900,774704903519395884),(901,32039965692530637859733532),(902,3481969),(903,563016479848177723),(909,1878051628054650900),(910,3449173),(912,37782916774056632907350036),(914,3383639),(917,3514711),(919,1040455223880638665),(920,37480611536674782240587804),(922,1121523865061171369),(923,1790162827082130604604459139091791257863869503110362841092),(925,900808995714924616),(926,774708206148550700),(927,756693807639068712),(928,139648849559684),(930,9408708773487305949344),(931,3449189),(932,4612235516962333802532),(935,6899906537417474179206),(937,1026909785281298532),(939,729668911339962396),(942,963859390498111574),(944,3006759),(948,954852191243370580),(949,864780198695960640),(950,114860497212360430954651668),(951,1116981777828708472),(952,729666712316706840),(953,1134996176338190460),(956,1148541614467260566),(957,123156175143044),(961,995399983804293277),(962,1393944955633994611036657415230009262867529732),(964,25569468504),(965,170428463505446),(968,106115422937245),(970,170428463505430),(974,1026913084486492188),(982,9335065917327674777753),(991,119697676230353639839383581),(1027,1612349146651205670),(1032,631417430230437543553942159494),(1084,940872212515345586031608176646),(1085,12483231802),(1147,175926223028269),(1148,846844682090604492249562013718),(1149,123158255886519),(1150,1612420069446180962),(1151,193132549993065123368197554182),(1152,1013405584475791494),(1153,8560158545546373832840),(1154,13909331476968385454153),(1155,4612231013362572165208),(1156,3121273),(1157,68727665008748),(1158,208915598770235),(1159,262466865186185459019685085188),(1160,3416405),(1161,3547457),(1162,450580),(1163,3481957),(1164,14647012050793696116740),(1165,1148527868960636979),(1166,435612938825829275540542696021608016027654),(1167,9297978736455878959163),(1168,544982288518348825),(1169,4464508418343208984601),(1170,3383607),(1171,2629943),(1172,3383655),(1173,2941285),(1174,3088695),(1175,3416445),(1176,5172638445672678464910741781848089),(1177,4612235516959917588512),(1178,483348),(1179,6778404905),(1180,12544673261168609632338),(1181,1148541614534877334),(1182,1013416030708703366),(1183,1008916275814670421),(1184,6778404909),(1185,62870636653085369849487496),(1186,3355811881),(1187,869290396399902854),(1188,8707732492637753811089),(1189,108210298332287598609088534),(1190,193140408490553001469529890820),(1191,855787295844155549),(1192,3959791657),(1193,1032479774573904491783175323652),(1194,3121467),(1195,963880281621602393),(1196,13208364209366475661353),(1197,24093073496),(1198,1071983720276500646),(1199,3449209),(1200,1711436583582408749),(1201,228702781046816),(1202,4612172457769041264672),(1203,7896035226495780937880),(1204,262466865186185465617560240134),(1205,1657385142790397997),(1206,8707903660212067082409),(1207,1026909235994984512),(1208,837758600931737658),(1209,954858789118541908),(1210,833258850064728128),(1211,977391630326628436),(1212,206716306907221),(1213,544986138285875268),(1214,13909241395078958186516),(1215,229256563753019),(1216,27918278744),(1217,1040449724912951465),(1218,14020088513050138288157),(1219,64382716314359581811826824),(1220,1711436585125978141),(1221,792356583155685981161404243993),(1222,12544330953511867547668),(1223,68010047216041584393093256),(1224,574473094970082794893887996036),(1225,3416421),(1226,1117012014868136020),(1227,869292046204256390),(1228,1117015858594979865),(1229,828762948092846230),(1230,828762947555868816),(1231,140202833535135),(1232,869295345141883030),(1233,2924885),(1234,140203706032311),(1235,544986138285875220),(1236,4464575992130372706340),(1237,3691282452),(1238,4612235516962333802564),(1239,208915598639163),(1240,66524815949856),(1241,74960485221615859089473686),(1242,32644797613785568709779494),(1243,544983937785921568),(1244,1040450275608436886),(1245,1612349146651205702),(1246,2924665),(1247,544992186539212836),(1248,140200484544671),(1249,7010591510957521100953),(1250,1148519072331456665),(1251,567041827403446286853348728966),(1252,6936818033366131671174),(1253,1148541614534860960),(1254,136902687924377),(1255,544983937786036272),(1256,8560118009301034098824),(1257,1148524020670529670),(1258,77076142290422957528449158),(1259,88521223381056),(1260,6899911046515867852950),(1261,1148520721666203798),(1262,6530926617748053295238),(1263,869298094726308013),(1264,58337423101966889293914246),(1265,842274297670262934),(1266,68010047053911997807755400),(1267,102815948365981),(1268,9408852908468806017184),(1269,5030493195932348730587519055364216),(1270,31133492661725849324666884),(1271,57430913249735398957121670),(1272,140202833797310),(1273,1582191373794443236556237485244420),(1274,1148522920890466438),(1275,3959717908),(1276,67102393593621030745907350),(1277,10805829785),(1278,140202833592479),(1279,846779546565206189),(1280,11585104753182225391642),(1281,58337570675921678262050950),(1282,65289410679062857581273236),(1283,208915598639155),(1284,855787295844180131),(1285,6789194545579271716903),(1286,58337459977440638203617416),(1288,1117018059966849061),(1289,1007652),(1290,1531272257522401300),(1291,299607182058718186207935930374),(1292,55617007930405251917725829),(1293,783714856385847430),(1294,6653284008937552151285808593305604),(1295,12618117933655130808342),(1296,5704663065),(1297,128107467563177),(1298,7010586999660439797894),(1299,1603340847884836900),(1300,483364),(1301,1040449724912951449),(1302,139101106634816),(1303,140202632290487),(1304,1044962120432017577),(1305,175932665503806),(1306,8523265057397478129798),(1307,123709555400902),(1308,125904551378972),(1309,999917878961758361),(1310,563017031751606360),(1311,193137991266184144307630505990),(1312,193137688850243785514731831302),(1313,869299193029795985),(1314,869298094726373530),(1315,5704548377),(1316,10920936392636995239944),(1317,10920936392637465042980),(1318,14021128846213328445476),(1319,170427993702407),(1320,4612235516959917588528),(1321,4612172442925231693872),(1322,69823915520289693616095378),(1323,562985691509088301),(1324,11437445230550093021225),(1325,544983937786036265),(1326,206716306792473),(1327,968375087236694169),(1328,4464440851152175808532),(1329,841835800705053561331783376916),(1330,855785096552456355),(1331,455615133428830169469295992983),(1332,1013430876397371487),(1333,206716306890825),(1334,1148520721666203814),(1335,8117414157133615824917),(1336,968378385771602073),(1337,84628054328766330044620820),(1338,84627943648301887787311124),(1339,968378385838825625),(1340,1121500773102174361),(1341,175926222888992),(1342,12544240881519320178708),(1343,881516070392496665598372380692),(1344,195719982784557),(1345,13134568224771998818340),(1346,136904835653801),(1347,13134568225872584286281),(1348,3984960646211910893609),(1349,36573732682008922880770068),(1350,1783483731790102594),(1351,23576378033474275484352518),(1352,1040435979876753577),(1353,102266461061291),(1354,20871848024),(1355,208915598884965),(1356,869292046472691846),(1357,13208332681419566948390),(1358,11437373172956055093273),(1359,1333157302144147464),(1360,37783433282890696774795284),(1361,309521886043754414385807376404),(1362,563000536862466073),(1363,5704736793),(1364,101167350997015),(1365,55529028526100),(1366,62870636635070970534658181),(1367,450596),(1368,56494705144209626574077248577504247828),(1369,1121523865665216696),(1370,1787965339372404740),(1371,544994935318446116),(1372,1008916277895307353),(1373,9187383881097264046233),(1374,32644723813298474989461524),(1375,4612172462718655553572),(1376,7969822190145161560087),(1377,1144024266716422233),(1378,1612345298024538159),(1379,8301994210404001357972),(1380,170427993604118),(1381,1333121018260430856),(1382,1837526927318548546),(1383,544986138352984093),(1385,9334921800491069710505),(1386,9187415407943923081369),(1387,14351864145614343290884),(1388,66497856833785376866992273),(1389,229256563752980),(1390,70125113957525223174881425),(1391,66497856896837421186056339),(1392,869299193969320086),(1393,105565599039508),(1394,56826413396899792099238028),(1395,837765198806908986),(1396,563017031751532632),(1397,563016480049528852),(1398,3407993),(1399,1148545463831879849),(1400,12617969311019002544150),(1401,15385147558010628513860),(1402,13909408032113864384580),(1403,62870636635070971071570060),(1404,563016479579283481),(1405,68727597793372),(1406,64683508779089959310008409),(1407,76170185836009530773053573),(1408,3691356201),(1409,1220663),(1410,563016481123303512),(1411,3088727),(1412,1148541614467588283),(1413,1220658),(1414,65289927187904618030112904),(1415,1148522920622030982),(1416,472948712347018595385354674312),(1417,1026913084218056728),(1418,125355600224293),(1419,563009333827960868),(1420,7121289989798489202822),(1421,855785096552431639),(1422,121510532145350),(1423,56826413396900891879309452),(1424,954853841182040210),(1425,963853891261898837),(1426,23488880663),(1427,4612140932571649671200),(1429,1044961020785565733),(1430,6778445869),(1431,106115691372688),(1432,544994935318446125),(1433,6778445865),(1434,7121289985950198530201),(1435,8191327264457341984921),(1436,9408708775136103604384),(1437,869298093987987519),(1438,6490680591124462454579302588727302),(1439,41210631956251213171186702333485752440),(1440,24482445096286304323436550),(1441,117659959255191),(1442,1396148323769245737),(1443,10920927381589718278152),(1444,1396172513494884393),(1445,125355868626981),(1446,1008889887535603797),(1447,109959485259848),(1448,5030515483991691649144080542466200),(1449,8523395679932774949014),(1450,1603338098971090985),(1451,51509167028041400470556865141441429508),(1452,1441187619047579689),(1453,13134536690777708666916),(1454,864796144097034298),(1455,202326179184688),(1456,5704663069),(1457,175926223028265),(1458,16040927399),(1459,5704736797),(1460,3959660569),(1461,209465085960265),(1462,107606942186586264648130580),(1463,1697907642959831060),(1464,881516070650809631075870474260),(1465,1135023666813403260),(1466,9408960997608910413984),(1467,347129224891266433155089159724314275315737),(1468,10920657160113913798661),(1469,139102986403949),(1470,139104864895076),(1471,3763460089245669244944),(1472,13134536697925339783204),(1473,16980377700),(1474,36573991003988746660323369),(1475,17114603710),(1476,195720318328868),(1477,563005481980076040),(1478,1261056275853246471),(1479,104465886920727),(1480,104465885880343),(1481,65289410742128095838478472),(1482,76471679362600695548346502),(1483,3345258794723617902105299819091628498043928580),(1484,454910296507883545),(1485,17114316911),(1486,1657464857853157424),(1487,208915598762085),(1488,195720251220004),(1489,1117009263873974297),(1490,108205871447020264898748517),(1491,138555176222820),(1492,1783485382601064514),(1493,92367299215400),(1494,118790096313828094459265060),(1495,227057338966066),(1497,1441187618846138393),(1498,1531272257522393108),(1499,12544182333624451440660),(1500,544983937785864224),(1501,24696709168),(1502,1860086709849972795),(1503,10920801276951391404057),(1504,1333091880732508165),(1505,999917878961954963),(1506,9297717526029566222361),(1507,105564659392553),(1508,104465954168855),(1509,12961311711840856165979932413550182404),(1510,9408852908468738793632),(1511,954865386859462780),(1512,1513254009849815056),(1513,6778478633),(1514,56494400853596210070464157272569487366),(1515,1148524020201087126),(1516,275402814211427325140943216842341607448140408678301700),(1517,1396148323769114649),(1518,732949363068065809792615391240),(1519,1333091880732483592),(1520,1441187619047464985),(1521,69218235075823471862808709),(1522,108210888596570013224730662),(1523,119686534126683053747281926),(1524,140200484675759),(1525,3991973603156920127684993695284996168216526852),(1526,24696946767),(1527,170436516528135),(1528,1531274456747122755),(1529,954873080286224409),(1530,1441187617638129681),(1531,8264618768366909505552),(1532,9371423412789482602512),(1533,11437445230550361497641),(1534,1072079650509884787475332931590),(1535,66498742336049359281397801),(1536,51513264129248584031846933647941877780),(1537,15053106174029034176557),(1538,8560118007651766509701),(1539,1603340848153272388),(1540,563016481123270715),(1541,84628054148616846921859080),(1542,111234678898645480428142638),(1543,96725650673923516201844767),(1544,1333126515751460900),(1545,15052993565896005427204),(1546,6778331156),(1547,32039965692532287261392924),(1548,7464194161232266050682603872583708),(1549,140202833797183),(1550,1531272257522401299),(1551,563017030543646756),(1552,13209017231312444710982),(1553,233653469315120),(1554,1441187618107924497),(1555,55531041792025),(1556,1121523314097316009),(1557,9408852905719825481881),(1558,463926290647719977),(1559,262469585527588075253608267780),(1560,3813571723295583751522326894658609387690573828),(1561,1582191371073917402551153833590788),(1562,1878047778757181465),(1563,31133566489239492302675988),(1564,1148554809278390470),(1565,55528692809733),(1566,421964425521693604898524719820097372340228),(1567,1715938534814793778),(1568,1135009372893569078),(1569,1013428677709955220),(1570,33249260460541388196724758),(1571,232759326963785795111649198100),(1572,175926222757905),(1573,819747494782410789),(1574,116558433329173),(1575,5704704025),(1576,17114644705),(1577,2810197),(1578,28413151358217949832331284),(1579,7121289990348245041297),(1580,7121285486748617646214),(1581,11990680904179520684036),(1582,8302034751048125776029),(1583,1697917539571220550),(1584,124825649622825824359596054),(1585,12617996333166656921670),(1586,4381530368342877992108847482986632),(1587,1040435979809480854),(1588,1603411772693061730),(1589,1116976278525354005),(1590,8560118005452542083217),(1591,25502392427),(1592,7707625157974313791026465851293702),(1593,1333121018260430886),(1594,1787965338365927430),(1595,267425577478545607964517515332),(1596,1603349094557589572),(1597,31133566489239492302782484),(1598,1950094376940527657),(1599,27491079364647),(1600,208915598770227),(1601,8117540287062857719961),(1602,103366958002694580274274326),(1603,454910295299923993),(1604,128106528039079),(1605,77078208348279411299393670),(1606,8560118005452407636007),(1607,14647012054643261980678),(1608,4464598511229095051300),(1609,108210298332287599078989865),(1610,8117526769666905841817),(1611,544991085953884180),(1612,1148524020469522585),(1613,7121289985950198505625),(1614,202317387407369),(1615,1603340847750348841),(1616,102763159234220714386595869),(1617,119989614136312752498589700),(1618,195719848296484),(1619,237587),(1620,250087464424306700605670424582),(1621,3448953),(1622,70125113998062017867710609),(1623,6778806313),(1624,1008923970248548377),(1625,1603350193733672996),(1626,7121289991998519304368),(1627,954868685662224433),(1628,963875884916981809),(1629,37782916756040584928665625),(1630,1121520015763841193),(1631,70126146975193350909526149),(1632,8449514110450958409861),(1633,309516143387838812916021510166),(1634,1148519072331587753),(1635,6899911046515465175184),(1636,7896075762185391144988),(1637,55528693014548),(1638,17114579007),(1639,140203169136814),(1640,31133566489239492302708761),(1641,2924887),(1642,309521886043736399437541646361),(1643,77076142290422958602297478),(1644,140203705983159),(1645,101167352037535),(1646,262473816583466763872196771846),(1647,13208332683068834390054),(1648,207266331271260),(1649,58337681405931763667280006),(1650,1135032457738616877),(1651,1040457421292904614),(1652,869297544769233062),(1653,229256563998821),(1654,1040457421293019305),(1655,1657385143259897873),(1656,4381530368342878032642343640907921),(1657,1441187618846335008),(1658,4381456082568430915963916080717860),(1659,855787295844196525),(1660,46732599918617),(1661,46732935462937),(1662,69520245237368733807599784),(1663,76774906955189633609343124),(1664,122060556165277),(1665,8117414171977022865548),(1666,37783433260371048564760596),(1667,1393944955634461136174751586080719697363386372),(1668,84628054184646193696653329),(1669,71333560125763489614766213),(1670,55529296994324),(1671,1945614419430506532),(1672,2068969203979851894350259825983492),(1673,4464598510128710582292),(1674,1787965338365960198),(1675,1396163717401862169),(1676,123156577132593),(1677,1135043460841013357),(1678,6490606305352450596378669937262598),(1679,563017031013466160),(1680,1121502422638190758),(1681,8154415749262130225216),(1682,1026937273474383893),(1683,10330573032681254363156),(1684,1139514622123278364),(1685,1013431976446263389),(1686,1396146123604959251),(1687,9187518980838405775524),(1688,4464503914742642090009),(1689,544994935452770340),(1690,11437229051169768382483),(1691,1333121017790644232),(1692,1582206226354241226135316910358532),(1693,1035927976699142169),(1694,828762947891437715),(1695,309521885785499997353873653833),(1696,262466865186185462869250949126),(1697,58337681405931214381228185),(1698,208915598884909),(1699,208915598516253),(1700,2150128559605231311824903775240196),(1701,208915598581837),(1702,103366958029716727928602697),(1703,39556538327808695674283825198311376573608136949766),(1704,3914933431841384573769681948287040),(1705,252561531298705554139634515972),(1706,1657385139233234953),(1707,12544763301824874299460),(1708,1441187618846335024),(1709,33249445000048516228841545),(1710,8254685204),(1711,8449599696438547783828),(1712,1121524415822626856),(1713,1121524415822856232),(1714,8560230603689764896913),(1715,1008916273667153945),(1716,16980353052),(1717,17114521790),(1718,309517956961058191946285596700),(1719,114852565098893538247589916),(1720,125355869667365),(1721,1116992768850796569),(1722,972894627433259077),(1723,1121519464933228598),(1724,140202229817542),(1725,125908309475412),(1726,12544240880419607224345),(1727,12101951369863938777096),(1728,84628054283725385901481992),(1729,139654957080604),(1730,1139532215987372060),(1732,32644797613784468996825113),(1733,1144051210186719272),(1734,1148541612319703174),(1735,631417430230437543553942134918),(1736,16711942268),(1737,14497276039),(1738,136354810757204),(1739,136353737015396),(1740,12483739699),(1741,1697912589419700260),(1742,140202162528439),(1743,17047527548),(1744,1148557005751247005),(1745,1148520721598955670),(1746,15034130556),(1747,140200283398255),(1748,869299193969451174),(1749,139102583029846),(1750,1071983719269867686),(1751,17047724116),(1752,544750141319921844904694808710),(1753,65289410679056260041703569),(1754,905319193217540233),(1755,65289853400915678338359429),(1756,69218235057809073017856133),(1757,1148518521636069520),(1760,9408879926765283516582),(1761,9150314730021503279224),(1762,5030493192607359946244923663122552),(1763,136900472635432),(1764,175926222970927),(1765,9150616477794412150904),(1766,17114710231),(1767,139654688612505),(1768,12102005413058997420040),(1769,16711942244),(1770,140202229817494),(1771,13134568224771998818349),(1772,6936754982421794029713),(1773,69822587350213336656715910),(1774,140204377096312),(1775,8523251546599669833878),(1776,17047527508),(1777,12102005413058997436484),(1778,15369764948),(1779,6862963461289467658265),(1780,9298028311789867204636),(1781,968376734759198867),(1782,1148524020133863577),(1783,1139513520800637076),(1784,729669461565677652),(1785,7895936133009253769302),(1786,64079451742694310860136532),(1787,1540348726211158023),(1788,1787965338701504518),(1789,119686534126683053747314694),(1790,1703885825068828578299368362262532),(1791,125356808290333),(1792,1441187617906696224),(1793,1540282755513507847),(1794,7379400247656378327068),(1795,23019331672),(1796,4464535452587035107350),(1797,55616823408919120069165201),(1798,119988322769652001729036294),(1799,1008895387510186133),(1800,1338772745269375909803418336673796),(1801,55617340003333672759754888),(1802,6490826690417583514121696021323808),(1803,55616971036922052972101768),(1804,12617969311017995509779),(1805,269896318663066720822047588356),(1806,269896318663066730167896424452),(1807,7969961814929762885780),(1808,9150544416351278243960),(1809,7822320263809011974215),(1810,7969822186296669536391),(1811,69218973125754597615673497),(1812,7859177755599434850368),(1813,3088713),(1814,8449514104402369257605),(1815,6778363924),(1816,544983937785896992),(1817,8412616112100734443564),(1818,6936754982421794029701),(1819,41210530464962942217978345482055991416),(1820,6004246896784072951436411433779209),(1821,574473094970082794893888233608),(1822,13208364209366676987945),(1823,10256772556582583205911),(1824,8707908163812029923461),(1825,544992183921860649),(1826,56826413392396192471875724),(1827,55531041865733),(1828,696339),(1829,10847144907794660253733),(1830,15237560100670256332850),(1831,1072086602276073936261688303622),(1832,1531340431739781187),(1833,1787965338365771780),(1834,14647093138680357363716),(1835,2760969),(1836,13208364209366475726895),(1837,15385134041711637733411),(1838,102262634897459),(1839,118477608307068424572575750),(1840,12618036868861838139465),(1841,196819964190787),(1842,8302034750497363517593),(1843,569519521424157798756376035400),(1844,65288783422205408773832849),(1845,37783433323423093421056020),(1846,824246153520513171),(1847,544750443698950701151732007046),(1848,15033876500),(1849,10920801280799883444249),(1850,32947139713123221504540700),(1851,195720318328899),(1852,7464194143701107442617580316196870),(1853,1035951624253268118),(1854,534852968530387177594783252633),(1855,206716306890777),(1856,12618253038345417039942),(1857,13578316908202998235152),(1858,162738995732487),(1859,163859),(1860,55617081717386495296479377),(1861,574461911225466064828697288838),(1862,1040435979809530006),(1863,196819494387719),(1864,7859042644861767557144),(1865,887299847174111366),(1866,1008923425392271509),(1867,66498779238544706290942085),(1868,3691225113),(1869,14647012054643262038022),(1870,1787965338701471750),(1871,1612349146919657542),(1872,74960153085638142573183096),(1873,51509674117993261889263145027350167556),(1874,679956),(1875,175932665503792),(1876,89070643503128),(1877,5704548381),(1878,7221379648655701632983488552083524),(1879,206716306907209),(1880,14647012056841010069508),(1881,5704622085),(1882,14647097636780614238214),(1883,208915598712883),(1884,1603350193599430724),(1885,15385147562958430838861),(1886,7707625160090007762328361745235974),(1887,64681442446477639754694672),(1889,1657384040728494127),(1890,17114316955),(1891,5172571579379251007534451263684694),(1892,1148539963321016431),(1893,140200484765883),(1894,4464535452587035107398),(1896,12618536768420543373391),(1898,123157516820505),(1899,1121520015763767465),(1900,31133566520765790011596820),(1901,1148554806459490473),(1902,309517654618958853193173508116),(1903,1121523315909255337),(1904,1540348726211158095),(1908,55531041824793),(1910,6510962993474559207302278974439430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c3568737081d 0x197c32c80070de6 0x2e3450a8e51004a 0x19ac48882fd148e) (w 0x141c3c08777038e 0x1874490831f0642 0x3ac51089cf154a 0x18546b985570666)) (q (w 0x18bc098861709aa 0x12ac00f84910272 0x52411280388263 0x398c60a8a21148e) (w 0x1ddc494866b1222 0x135430f87750f02 0x1824432403981d6 0x23c230acc4f10c6))) (q (q (w 0x18245be4659974e 0x21ea32cc6590e6f 0x283e1e388ed954e 0x2b46098861513e2) (w 0x2ca6471860911c1 0x1992568c13115a2 0x7c3e4889f117a 0x26401c4b7d89aa)) (q (w 0x6f448a809710c2 0x3ac73d810b0086 0x18146be891a8073 0x187c3bb89111442) (w 0x34ac5b741bd89aa 0xe4099861f090e 0x6f426f872f0976 0x27c432285db05da)))) (q (q (q (w 0x183c5be80eb0a5a 0x2b4409884d5178a 0xe656886171332 0x217a098c6e907b1) (w 0x2e442ba4133989e 0x1ba639289290962 0x24c44c58b770d29 0xe44508d7311ae)) (q (w 0x313c42d46958c5e 0x1d9423f85ee8e5f 0x8941fe895308ae 0x32cc279859b0ac2) (w 0x10c469d86930a96 0x4cc2e086d31036 0x132455285070c16 0x3ac34888570c7e))) (q (q (w 0xe43978c4f10a6 0x17ec7354457803e 0x21ea349c5c1157a 0x176c49a86470792) (w 0x166c6c78aef08ae 0x1414349885509e6 0x2a943d4881b0ffa 0x122c2648c4f1976)) (q (w 0x4cc2e086d30e5e 0x182c0758039003e 0x2a9c09e41338d2a 0x1a540998b87078e) (w 0x24d414f887a8267 0x1f1c075833b161e 0x2374613882b06a6 0x82c4fb429f91c2))))) (q (q (q (q (w 0xf1c5878c6d027a 0x331414f8a9104a6 0x20ac406859b06a6 0x18fc6138509115a) (w 0x182c46e8aa50d26 0x227445d87c50f8e 0x32c476a88e111a6 0x4ce07580390266)) (q (w 0x191c29185db0dd1 0x283c5c3429f8c92 0x4cc59481330c2a 0x115e01c872e8267) (w 0x1a4442988570cc9 0x7c0758457189e 0x199222bc13309aa 0x7c3e088b91136))) (q (q (w 0x185609984d50072 0x24bc7708e511d79 0x1ddc0e387251222 0x273c30e89210eea) (w 0x7c2488139178a 0x7a44a1466589aa 0x207418787ff00d2 0x379c573848700fe)) (q (w 0xf1c0de8aa7182a 0x1dd414f83cf079a 0x122c26a854b0c3e 0x1a44332860f16fa) (w 0x4cc22b80eb0c2a 0x71c5bf429f8072 0x248464b8ecd05ee 0x3ac26a801f139e)))) (q (q (q (w 0xf3c49a8ae68d2b 0x29a2374c3c7079a 0x1ffc34a851f03d2 0x121c553809900fe) (w 0x2e1c1e381bd0dd2 0x19943078b7d053e 0x115c07586150d22 0x185c4cc81330072)) (q (w 0x15bc2f240398266 0x2d8c7768a468267 0x229446187d5003e 0x36a0dec0eb0072) (w 0x362c55940db8b82 0x20cc1a980db116a 0x313c0de863f10ce 0x182c47a88eb11ca))) (q (q (w 0x230c3ea88f30c12 0x1dda06dc039114a 0x1354201861f186a 0x7c50b80da837b) (w 0xe445288c30faa 0x1741178034803f 0x1761e382bc8073 0x36e0cc80ad0329)) (q (w 0x25c480830f06e9 0x187c4968a9c8333 0xdd60bc8190853f 0x24ea22bc2251945) (w 0x42c08a88d709b2 0x249c3ca45e5919a 0x232231fc3db0c2b 0x210418d89410c16)))))) (q (q (q (q (q (w 0x33942f84665803e 0x1992348c2fd12d6 0x183442c46658c1a 0x23da332c01f0cca) (w 0x88461946158c2a 0x157c30a4695955e 0x2384424801f0bca 0x84434a46e990c6)) (q (w 0x88c5134695955e 0x1a561d286948e5f 0x218630a813b1229 0x233a48dc60d1081) (w 0x199437449218c1a 0x1ba60fd864e8ccb 0x249e19580d91d61 0x24c600f86111199))) (q (q (w 0x249a49dc01f1b29 0xbf44244927956a 0xa9c1698be69287 0x244c36383df07b2) (w 0x173c0548c750f26 0x22fc3e689430446 0x250e47888491142 0x239a4a9ca2910f5)) (q (w 0x24c6498893b1286 0x232c1118a13183d 0x7c46388c91dbe 0x233c33289310c16) (w 0x1996498860d003e 0x24c4332801f1b8d 0x7c48d89308ccb 0x88c51446658cca)))) (q (q (q (w 0x24c430486649277 0x24c630488308ccb 0x204a0fac0bb03e9 0x18fc74c81c318ba) (w 0x179426c852d199a 0xa122f2c01f119a 0x2382142cc6d13ba 0x2cfa2f2c8630bca)) (q (w 0x24044a1c51d13ce 0x8bc72288e10f9e 0x279c25f876f00f2 0x23344178665070e) (w 0xe741cf887b003e 0x262c74c88129317 0x2cf431a49998c7e 0x18ac49786e3139f))) (q (q (w 0x345c43d86cb124a 0x204c470898b1286 0x26640e181cb038e 0x228445f87cd0cca) (w 0x23c408a801f119a 0x184443185e511ae 0x1e122f2c01f119a 0x7f42d580c501ce)) (q (w 0xdb449a8a290c6a 0x1b94157892f06d6 0xc7431583db0dc6 0x16ae26c89e8818b) (w 0x31443d83c71bb9 0x228445f87cd054a 0x19942f2855f11e2 0x1b8c3c389ce9317))))) (q (q (q (q (w 0x36324ccc62b055e 0xdb40b2819300ee 0xc7449a80d71332 0x14744a1887b0c56) (w 0x72c0e3881311c2 0x23c42af898b0386 0x22fc3e787cd0cca 0x179400f88cd1142)) (q (w 0xafe11782be8abf 0x7c46686110abd 0x17962e088c88abf 0x250e00f891510b1) (w 0x3b7c61c8ed7085d 0x7c41388c706a6 0x1814623498b8abe 0x192408585230656))) (q (q (w 0x273e26683c713b6 0x273c4eec93510f5 0xd4c4638ed71152 0x262c462855f104e) (w 0xe1c16849cf803e 0x20244ee83c713b6 0x199409c89cf0396 0x262c2af882706a6)) (q (w 0x231a168c943003e 0x4e4626880907ae 0x14144bf43d7803e 0x231c19b8b750d96) (w 0xe7c06281c30276 0xa9418d83d710f6 0x1ef445b855f0cca 0x216416888cf1132)))) (q (q (q (w 0x22c4b943d7803e 0x2e1c1e483cb0332 0x7c4638aaf0416 0xe7c0624199870e) (w 0x250c0e386569287 0x2abc1b5836d03fa 0xe7c68b86cb0daa 0x20240cc887b0c56)) (q (w 0x313407380d90636 0x4e442c83d7118a 0x1ef445b8665054a 0x7c46788271132) (w 0x307a0ccc2d101ae 0x194c46588c90426 0x301433e8d2f0b2e 0x1ef445b8099061e))) (q (q (w 0xf5e11783531132 0x19f432982130651 0xd0c09789730132 0x22643de88b7198a) (w 0x157c00f882706a6 0x3b6c1eb8972825f 0x3b6c4b943d793fa 0x1da41eb88c69287)) (q (w 0x199430588c9025e 0x262c4b3831d0c56 0x4e400f882706a6 0x21ec1d183a10abe) (w 0x14144bf8750825f 0x34c11c819319be 0x232403b83430682 0x182c46588a91286))))))) (q (q (q (q (q (q (w 0x231c76f8ed713fa 0xa9409780c50386 0x231444c87bd116e 0x202402e887b1316) (w 0x7c41383530cca 0x330a097c55f0272 0x109437f8999036e 0x182c46588a91192)) (q (w 0x5044638edf1dae 0x3140e3813b027e 0x22643de88b7054a 0x262c462831d0c56) (w 0xd4c404805d10f6 0xf344b98099073a 0x39c06c812f079e 0x19942af8827189a))) (q (q (w 0x66400f80d70272 0x183400f88cf05a2 0x2bfc01a405d8abe 0x340a062c38700f2) (w 0x2362097c0790a2e 0x2a44667413b822a 0x1720a0c3c70786 0x35aa0ccc55f0c12)) (q (w 0x306c43041b7878e 0x21041ea8cb71362 0x38c2168c01f10b2 0x249c68b83a517ce) (w 0xcac3ba80e7124a 0xb4446284cf0c3a 0x22dc42c88c70636 0x7c42088990f7a)))) (q (q (q (w 0xe7452842d18332 0x14b43248cb70b92 0x21c4315884107aa 0x231c00f88cf036e) (w 0x1c2a0dbc2d1003e 0x26bc5b486350ba2 0x1ddc497827b0c56 0x34c460b863a87af)) (q (w 0x176c65b85c90bea 0xf5c43883c70c8e 0x1c3444c88b707aa 0x1ddc497827b0efa) (w 0x7c42084cf0c3a 0x233c16881b7118a 0x7d20dbc199003e 0x12ec2d5853f0362))) (q (q (w 0x24020d8c4d90a5a 0x6c44f8864505da 0x17244b285050b56 0x13642968d9305fa) (w 0x172431d41b187aa 0x6c40e185ab0a0a 0x16aa0d8c1391212 0x18fc3fd81c30a3a)) (q (w 0x14b425d810b1d32 0x6c441a8c1b09b2 0xe9417883d88363 0x17f429284b083eb) (w 0xb44601863485a3 0xb4634086850e72 0x1496191839f1539 0x186c3c0891314f5))))) (q (q (q (q (w 0xfdc1fc84b28abf 0x11e423d84b487f3 0xc6c52742d185a2 0x24bc1fc81f505a2) (w 0x1ddc49287251226 0x133c30e87750f02 0x88463a42d1822a 0x1a5443044b5924e)) (q (w 0x71c3e088b91136 0x71c0e782d1039e 0xb6433b42d18abe 0x71c3be83d71482) (w 0x38c42d8861d0a1e 0x216c17e85c9099e 0xb4442987a710ae 0x16c461942d1803e))) (q (q (w 0x2abc1d283a703f6 0x1dd44928d170672 0x133c195861d01ce 0x20d4421831b022a) (w 0xb443d1883b107e 0x6c60db81990362 0xb4646c84cf1c61 0x12ec0858c1b0c29)) (q (w 0x2f2a1ebc52d09b2 0x249468b8aaf074a 0x1874195877501ce 0xb4426781c7039e) (w 0x219418d83d711b2 0x230445187d11096 0x6c60db81990362 0x23720e3c0c90ca9)))) (q (q (q (w 0x2cb446e42d18c26 0x6c40db88450c26 0xf5e1d38be0836f 0x6c60d881b710b9) (w 0x6de265895b19bd 0x2392287c1a31b01 0x353c3bb455f83de 0x18ac30d87750f02)) (q (w 0x2e7c13d88468b57 0x185615082088bfb 0x370231fc39f17f5 0x10c712466584a2) (w 0x1a562e78a4c8cef 0x148237fc24b1c2d 0x268c53e452185f6 0x232e509890a90c3))) (q (q (w 0x292a480cd5d183d 0x170446549278bd6 0x256e2e28d329287 0xeca4b2c1990fe5) (w 0xece1c386d90536 0xf641ed81c518e1 0x25fe2ee8e9e92cf 0x2d024c5c1691231)) (q (w 0x26662f885f90bbe 0x268e18282f711fd 0x1f724e7c1a304b9 0xb9c32349e993ce) (w 0x24bc3b649fd86ee 0x1bc438a476d9222 0xc0c17a8968941f 0x98e1318338942f)))))) (q (q (q (q (q (w 0x8ea527c0d106f1 0x195211dc32317b6 0x8541344a518c56 0x29ee181826c94d3) (w 0xca450986030e91 0x9961328e4a8e93 0x2042552c60d11e5 0x13a43e7893d0a22)) (q (w 0x20ba559c60d077e 0x223c68d88e70da6 0x2acc1ce860d11e2 0xf240ee89ca8da7) (w 0xf6a0eec7cf09d2 0x244c7278c0f1346 0x2a5c3c38793055e 0x2b4618d862b14a6))) (q (q (w 0x259456881dd10f5 0x218c68d88e700ba 0x223c45087cd117e 0x2acc1ce860d11e2) (w 0x77630886d304c2 0x77427484131885 0x366419441dd970e 0x77458188628da7)) (q (w 0x25a46388c2483bb 0x259a559cc6f1a8e 0x37246a38ab3074e 0x77630681dc95ff) (w 0x187a4e5c1eb1395 0x6a408f4b29899e 0x39ba08fc339066a 0x24ac5134b3d82f2)))) (q (q (q (w 0x7b41da492b99be 0x2b8259fc3f307d6 0x12f25b7c3bd024a 0xc0c3404127824e) (w 0x1acc1324b7585ea 0x27c4a68089084a 0x349c16a8c010036 0x2bc41968149028e)) (q (w 0x1c943358d170672 0xc6c38c8723124a 0x3902044c11501d6 0x14cc47242658b32) (w 0x2a32196c4b9146e 0x57a13dc27b12c2 0x4b4350899b0dc2 0x14ce03584dd06a2))) (q (q (w 0x1e143bb80dd15b5 0x18a411282130c36 0x1b8631d85cf0c6e 0x26bc5cf8e750c69) (w 0x1c8e3bb892f0c56 0xa224a6c31d1442 0x242a4b0c06b0b26 0x17244654a378bfe)) (q (w 0x2df62638ecc96ef 0x3a1a5bfce49121d 0x35b44854b9181b2 0x2e9e4d7862b18de) (w 0x2b1a5bbc21516ed 0x16a432a4ac78826 0x12bc0878d529763 0x171c2d5410f8962))))) (q (q (q (q (w 0x2f1618e862b1216 0x24bc4c982190d29 0x68c16a825c8d2b 0x244c1ec826904de) (w 0x1ac0c34bcb8d76 0x18ea5edc4f906ba 0x24bc2e48c6f1832 0x186c3be870d0eee)) (q (w 0x2dfc2498bb097c3 0x24bc31b84730eea 0x2ec649a831d0eee 0x2fee1c383b3032d) (w 0x18d2600c0791d2d 0x36ea4aac36d12aa 0x300e1a881251c16 0x92c60bce891b75))) (q (q (w 0x1a544c04c1986a2 0x23bc62888de9303 0xfb41dd899691bf 0x21845ad48ef87e6) (w 0x7260e48d0890c3 0x2bfa10bc2fb042d 0x1ddc49787811226 0x309618e837095ff)) (q (w 0xecc14d81890581 0x17c65f42c18db2 0xe0c1d88d42986b 0x310e28b81949873) (w 0x14da623c3911935 0xd5c59f453793a6 0xed44ef89ee98bb 0xc441da49ef871a)))) (q (q (q (w 0x2c32651c3f307da 0x3ac413d4b0d89ca 0x285401283309963 0x13bc7134cbb81e2) (w 0x330e1178e44997f 0xdda666c2550681 0x129c0b14ccf8762 0x17141e244a5894a)) (q (w 0x2d8a1e2c9410446 0x26844a344a7873e 0x2c36035812d161a 0x35ba672c5ff0655) (w 0x37e45464d03925e 0x1c6e284871a9a13 0x3452695c62b1a89 0x34ee6538dfb1c1a))) (q (q (w 0x350e3bb89930789 0x34266378d471a11 0x31f663e8d4f8f26 0x2b3e28484c7159d) (w 0x2a326a9c4c50d25 0x243a6aecc6f1a8e 0x37437082130a16 0x2e7c48a8aaf01da)) (q (w 0x244c5e583de8a17 0x32c2370c61b0f02 0x1ddc07880df125e 0x15326b6c61d0656) (w 0x84c5d84d6f8a0e 0x186c48580f10652 0x35ce315831d192e 0x14e26c0c5c11215)))))))) (q (q (q (q (q (q (q (w 0x8345d847618ec2 0x24bc3158a290c6a 0x39246584d878eee 0xfb418983b49963) (w 0x36361ab8385167e 0x186c6c3821b0651 0x365611188609b1f 0x1f5a6dec62b1215)) (q (w 0x1140218ae71b46 0x1ea404980910116 0x12f426c877a95cf 0x440048043001e) (w 0xef43eb4da3808e 0x2b9a6e0c3471b7f 0x246d18769154e 0x37026e3c011001e))) (q (q (w 0x10c6e38799069a 0x39926e0c7a9008a 0x1e643a087c70a5a 0x1da46e0876b003e) (w 0x44004800f1b46 0x1e823e3c7a9008e 0x7946c3815906a2 0x18743ab80d701e2)) (q (w 0x3c2638acf0656 0xdc00880090086 0x1ea402087b30f76 0x1d5a6d1cae7063a) (w 0x79460782f305fe 0x56c15789130386 0x187406b87750f02 0x24021800f0656)))) (q (q (q (w 0x1ecc3dd80370022 0x357a6e0c31d0082 0x18dc06b87cb0a0a 0x1ddc497893517a6) (w 0x370426587b70c36 0x1e826afc4ed0c56 0x368c4b98d5f1b76 0x1f1c3e18ae70f52)) (q (w 0x22c04980910fa6 0x24007877b0fae 0xd541a247d78022 0x11402187d70f9e) (w 0x18344b947d78f52 0x1f5c754801f1abf 0x4404580930122 0x1eec01b8bfc9b47))) (q (q (w 0x169c2b94bfd8f66 0x1edc212870b13da 0x1f2c6768ac711be 0x1ecc3dd8037129a) (w 0x2444b987a9008e 0x1dd4494808b0126 0x2b9c5b4875708e6 0x1dec004800f0022)) (q (w 0x2e443d080d701ce 0x7c18e8bfd0656 0x24bc31b86350f02 0x2457e861d0eee) (w 0x1f0c0088ea9001e 0x368c573862b0f9e 0x1f1e3e387d30fae 0x1140218dbf0691))))) (q (q (q (q (w 0x1f1c3d887a90faf 0x2f4c30787ca8f8f 0x2ff630887c6958f 0x1e641a88ac70f41) (w 0x1ea45fe8769003e 0x24007876b15ce 0x10c1a287c70022 0x2bf23e3c7a9008a)) (q (w 0x1f5c3e34ac7897a 0x243bd47a98f52 0x1f0a3e3c011001e 0x12f63b484c7097a) (w 0x24021800f0c22 0x1f5e26180470022 0x24021800f0979 0x12f626180470022))) (q (q (w 0x10c0f88b0b02b5 0x1ea418d84c30082 0xd7c585867695cf 0xc6c26186170666) (w 0x1f2a573cae70f52 0x132c28587b71c4e 0x30ac0f287c30eae 0x35c497874102b6)) (q (w 0x98430d832b0eee 0x10c007831b15ce 0x1eec01b80110012 0x1ea402380410f66) (w 0x12f43eb87d30986 0x24021800f158e 0x1dec26180470022 0x12f60088009001e)))) (q (q (q (w 0x29223ebc0e71875 0x33cc3b54a4980a6 0x35c0ad81c303e2 0x2da43cc832b09da) (w 0x440048043001e 0x244c18d87c70082 0x1ea425e861d0f02 0x10402189e4958f)) (q (w 0x1ec44e5874093cb 0x1f0c4f28ea90a4a 0x18743ba89251b26 0x2b1c3ab87a9097a) (w 0x24007801112e2 0x2e1c3a045258f8e 0x3aa43e18d17073a 0x24943e384ed09b2))) (q (q (w 0x1ea425e861d0eea 0x1f0e004800f0022 0x14944e5c0d71269 0x2400789710f86) (w 0x2c0c3d445258022 0x1f2c30787d28f87 0xd5c3d08b331b0e 0x313c65d879902b2)) (q (w 0x1ecc3dd80370086 0x18743bb89110082 0x1da44b887a9097a 0x4400780090a4a) (w 0x1f0e3e187c703d6 0x1e54563c1a107b5 0x28a449a8ae7923a 0x1ecc3dd8037073e)))))) (q (q (q (q (q (w 0x1e044898775124a 0x25c43d484bd0c3a 0x2bf60088009001e 0x1ec43e186990ead) (w 0x3c292876915fa 0x14963d480110012 0x25cc3cc84ed131d 0x10402180ef01c6)) (q (w 0x35c04980910116 0x263e27689e48f87 0x7ac06b851d09f9 0xcac3e187570706) (w 0x443e387a90636 0x14943d88009001e 0x31bc6a58a8c93cb 0x1ecc3dd860f0fa6))) (q (q (w 0x4400780090ed2 0x1e845998c8f0f96 0x39243cc815906ae 0x7ac4f28769189e) (w 0xca406b87c30eae 0x24021800f0656 0x1043d980370022 0x1ddc497831b0f8e)) (q (w 0x1ec43d484bd0c3a 0x279624185f68f87 0x1f2a57ecb5107dd 0x184430987d30a16) (w 0x24bc3d987bb006e 0x19dc1af82610eee 0x187434c897309da 0x1f1c04580930122)))) (q (q (q (w 0xcac06b80e30f32 0x1f0c1ea84bd0636 0x1d5c30b87a90666 0x142e004800f0022) (w 0xa0c08a82630f41 0xd841ce82ef1d8e 0x7941ed89b71d52 0x24c02280410386)) (q (w 0x82c1ea86170666 0x142c3a0831b0652 0x1dd449287811226 0x12f430e87c30f8e) (w 0x44004800f0f52 0x13f61c384fc84c7 0x32c43cc898f12e5 0x1eec01b87d30362))) (q (q (w 0x24c048808b0f66 0xc6c3d289450666 0x25043e5860f0f52 0x1d0413184fd0f4a) (w 0xcac19480d70042 0x14943e1850b0a2a 0xc6c30e8777125e 0x2400784bd0f8e)) (q (w 0x191a0d8c7a90022 0x7940834263876e 0x1e641ae81610cee 0x1f3c0208043003e) (w 0x3c00487690362 0x3ac61b44bd8022 0x16442cb88df0f96 0x32f439a8ea90f6e))))) (q (q (q (q (w 0x10c25e87b10bc2 0x1da40d887cf0082 0x12f6008800f0012 0x1f3c02380450b11) (w 0x15bc2d140458362 0x10be2b7842e89fb 0x167a285c56f0b39 0x15bc21845258ade)) (q (w 0x16062c088de8863 0x237a2c2c58511bd 0x161c46f45838b06 0x97e2b7825e8b0f) (w 0x237a2c4c58b11bd 0x164c46f458b8b1e 0x16462c888de8b1f 0x237a2c6c58d11bd))) (q (q (w 0x15bc2d0457b8af6 0x94e12988de8b27 0x237a2cec5e311bd 0x10ac46f457d8afa) (w 0x93612688de8857 0x237a128c25111bd 0x26e446f425984b2 0x168651888de8b3f)) (q (w 0x237a2d1c96d11bd 0x28d446f45e395de 0x1cd661488de8cef 0x237a12dc25b11bd) (w 0x27446f479998ce 0x1a2634488de813b 0x237a3d0cce711bd 0x1b3c46f47a59456)))) (q (q (q (w 0x1ec64c188de8d9f 0x237a25bc4b711bd 0x2d4c46f47b394aa 0xb8e2b782e28f6f) (w 0x237a3e1cd6311bd 0x36b446f47c79ac2 0x4d609a88de8fa7 0x237a02cc05911bd)) (q (w 0x95c46f44e789ce 0x25b66ef88de84af 0x237a4c1ca9111bd 0x376c46f495d92ba) (w 0x81e2b78206931f 0x33f234dc69b11bd 0x15bc73349b98ade 0x28c669788de9457))) (q (q (w 0x237a51acced11bd 0x15bc19d4a559d1a 0x25864b088de8677 0x237a4fec56f13f9) (w 0x15bc17346658cca 0x15be2b78c5085cf 0x1163e5804511bd 0x1dca3e5c1b10f9d)) (q (w 0x141428981c3164e 0x1d04294853f0a8e 0xc04219808b0912 0x4400780090ed6) (w 0x3c2b787408f9f 0x11446fc0110012 0x18344c840458f9e 0x1cec30588df0b16))))))) (q (q (q (q (q (q (w 0x1f2c0238041008a 0x24008800f0e7e 0x87467d8972808b 0x22c30581dd0ea6) (w 0xccc0d880930122 0x17843b8873f0f52 0x1f2c0218041008a 0x1d04008800f0012)) (q (w 0x11e0048011001e 0x22c3a98b991abd 0x11c39d80930122 0x1142f087710e7e) (w 0x243e580430082 0x1f2c3058011001e 0x1d7430684bc8083 0x44004800f1b26))) (q (q (w 0x1d4a020c0410f96 0xdc0448d7d0c16 0x122c26187a90f76 0x13cc39d84e10eba) (w 0x24c04884eb12e6 0x10427b87710116 0x1f2c008800f0012 0x3c00480110ef6)) (q (w 0x17fc3028aa28013 0x460048014801f 0xca43eb82131a0d 0x2e440548a070c76) (w 0x136c25c4015973e 0x10610c85ae806f 0x1efc11080dd1d61 0x1ddc4978aaf122a)))) (q (q (q (w 0x116762837a8087 0xed2023c009012d 0x243a7408b8012 0x24e00489d48123) (w 0x24f204bc0091391 0x240da40a98012 0x6d600487048363 0x274a0eec0091449)) (q (w 0x244fa437b8012 0x12f60048b0e876b 0x69a26dc0090a75 0x2450141a78012) (w 0x17860048a988a77 0x2e520bfc00902fd 0x2433b47058012 0x1cfe00488108cef))) (q (q (w 0x322a36cc0090db1 0x2458c474f8012 0x1ea60048ce28ee3 0x6ba3ddc00913c1) (w 0x2466b41af8012 0x1f3e00489968f97 0x4aa408c00918b1 0x244a3412b8012)) (q (w 0x24f60048db091bf 0x271a4a3c009131d 0x2414249738012 0x263e0048e8a850b) (w 0x2cfa4cbc0091aa1 0x2474949c78012 0x274e0048a1a9393 0x2cf21d9c0090765))))) (q (q (q (q (w 0x245fd49d58012 0xb0600482c093c3 0x317229bc0090a6d 0x244f749f58012) (w 0x280e0048ca293df 0x363250dc0091619 0x244774a258012 0x23be1118d328013)) (q (w 0x280c4e381db0bc1 0xb340508d3883b7 0x2d240d48a4b1a6e 0x271e11f831b0672) (w 0x116e392892908b5 0x10945788cd3150d 0x3074078854c9497 0xbfc6fc8dfa9523))) (q (q (w 0xe9c1d28d4f1533 0x2b1c48e4aa398fa 0x2b1e2ef8e58923b 0x24d41958a410c06) (w 0x24a40778699039a 0xf7c47b81a30eea 0x186c3c0891305fa 0x36ec4e98dd895df)) (q (w 0x11a586c351198a 0x2c6650c8b0f8252 0x22ec42e86c115cd 0x1dd449287c5113a) (w 0x2032573c7811226 0x3bc4158ae7161a 0x24d45e98a2901ae 0x239400f87ef10ea)))) (q (q (q (w 0xd44129896095cf 0xf7c10a8bca964f 0xd444c14b3d9226 0x29a617d8a68967f) (w 0x37ba389c7131d05 0x35c077880d13ae 0xe1464c885d1356 0x28a443a49d787aa)) (q (w 0x23943f788c713ae 0x8745c149d791c6 0x275e47189d716a3 0x27d25a9cb2f07e1) (w 0x82c1974b83870a 0x268412781530506 0xfc25c3c35711be 0x231c0778b8711f6))) (q (q (w 0xc741ab8c47101a 0x217247dcb8310ea 0x311c40688fb0d32 0xf0429a48fb918e) (w 0x23ee47d87cf11ca 0x20aa5c3c1331349 0x238c3f789d711f6 0x32d416d81ae91f7)) (q (w 0xec41bb8a450012 0xc7443a81af870a 0x231c4718a210696 0x23ec4638ed511f6) (w 0x275e045837885b7 0xb6c4158b5111c5 0x23ec46380eb0662 0x238c5a8833085b7)))))) (q (q (q (q (q (w 0x183c5e988dc91f7 0x2d4628c8640948b 0x83c5ec4b958716 0x1df435d89930e1a) (w 0x186c69987810eee 0x9843e2889d1a32 0x237410e8b950b66 0x21d4307888b11c2)) (q (w 0x3bc06f880d148a 0x231c6c888fb01e2 0x186a47dc8e305b6 0x24ec422839315ce) (w 0x2752522c8c706ce 0x1764471838b0c7a 0x183c46e8a4510ea 0x222c6c888e111c6))) (q (q (w 0x3bc40680d705b6 0x1ec442e463d918e 0x2abc699822d127e 0x88c46385c5156e) (w 0x2384422860f11ba 0x8b41c98b50845b 0x238c077880d0c7a 0x23ec41588c71b22)) (q (w 0x18f61e38a70845b 0xc741a8814110e9 0x20ac116832b1ce2 0x7c3f788e511f6) (w 0x8b646382db1116 0xb6e17e8b9d11ed 0x1ec61d181c507b5 0x8b20bfc17f06f1)))) (q (q (q (w 0x2b141ec422d9b4a 0x244c3d88ca90742 0x186c3ba87811252 0x10bc35048e38a96) (w 0x237c0b046a18a66 0x2ac05b8af691f7 0xee459789d111be 0xd5c1258a650f76)) (q (w 0x6be1a581ae8157 0x24fe1bd8535008d 0x49a4bec97d0c3d 0x8645ad41278856) (w 0x2b161308198948b 0x1922573c61711ca 0x32c46f241b18362 0x8b445d889d0f8a))) (q (q (w 0x2e5630588e096b7 0x211418d89411ba5 0x2abc1108b5a973b 0x2e744708909108a) (w 0x237411188ca9213 0x17245ce88e11212 0x250a465c22d108a 0x2d6e16889098446)) (q (w 0x2e76463822d108a 0x2f2e1ab81e307e1 0x12d4497827b1739 0x22743e2861d0eee) (w 0x1fbc11688451176 0x231c5ad822c896b 0x12d642284b5169a 0x291c4634b4d972a))))) (q (q (q (q (w 0x2d3446e82230c1a 0x211425a88e10fde 0x8b42e48748896b 0x2d366e988450446) (w 0xb6c6dd8a431115 0x21d4489870d078e 0x186c31587810efa 0x2ddc41585c91216)) (q (w 0x217425a8845045a 0xb6e5a688e11196 0x12d62e782230e91 0xdea16dc2db11c9) (w 0x7b4734484583da 0x232e1918a5083db 0x29463158b6b1a89 0x25825a6c2e70c99))) (q (q (w 0x142472a4961849a 0x18ec6a387bf004a 0x264c49785610ac6 0x186c48587770bf6) (w 0x1034507848496b7 0x7f4612440d88d2 0x2dae00f8de4941f 0x84c2fd8cdd1d71)) (q (w 0x250c5c88c6f147a 0x29743bb8993125e 0x22ec3e288ad1572 0x2dac46e822d0272) (w 0x156255ccae711c2 0x2e4400a8b9d88de 0x17ec4c9892f0ac2 0x242c3bb82250426)))) (q (q (q (w 0x170400f861b1286 0x1f1455c8433002b 0x2b9c47088bb113a 0x2ae65b588dd045a) (w 0x28a2573ca970459 0x115a5b5c8750416 0x2f66195832901ba 0x1c8e6b987230c35)) (q (w 0x1f146dd86c11789 0x8b443a88bb113a 0xe845fb4bfb91ca 0x26418e8bc5181e) (w 0x22ec44e87c517f6 0x31bc31b863508e6 0x2ae43f788750c56 0x1e044898775055e))) (q (q (w 0x24bc470822d0c36 0x2f16470861b0eee 0xcea5fbc0651b75 0x2b9c518878d0e8e) (w 0x36ec46388dd061e 0x18ac16d860d0c16 0xd745b5822d10ea 0x2ae45e288e50fde)) (q (w 0x2b462e08ad09463 0x2554499819f1345 0x374a0cfc62b14a6 0x22ec44e87c515a2) (w 0x21d45e2822d1572 0x1b0651886c110ba 0xcda499c12513b5 0x1e044928913123a))))))))) (q (q (q (q (q (q (q (q (w 0x186c557832b0eea 0xd44499491d8636 0x294e670861a9463 0x2b462e084570e91) (w 0x1e471a8e4513a5 0xed425f877b15cf 0x279c1c38e0f15b2 0x18ec4c48505101a)) (q (w 0x2dae46382db045a 0x3c42498e5b044d 0x217418d8915155e 0xa942828631127a) (w 0xb6c4f38e0f045a 0x103c54d85a2927b 0x21725e2c97b07fa 0x2f14469811f0c7a))) (q (q (w 0x17ec194890f03f6 0x2b6c31b8a0701e2 0x1fbc47286c105b6 0x237434686f11572) (w 0x31bc6a58a8d15a2 0x8b472488bb125e 0x203231ec7c5113a 0x16cc31e8509127a)) (q (w 0x2b4446e823116d6 0x31bc6a58a8d0d56 0x2494494892f1c92 0x1f1430d87750eee) (w 0x98416d88bb113a 0x1fbc472822d0d82 0x374a31ec8c71572 0x18f4470822d0b82)))) (q (q (q (w 0x126c6b78eb8927b 0x2dac3c6871d0e8e 0x3c406f87490416 0x22ec3e286930806) (w 0x1fbc472822d0d82 0x1314245893d1572 0x18f44708dd3118e 0x11c1da8cf68d27)) (q (w 0xd7427c8bdb1b66 0x8bc5734b6b870e 0x1a4c4698deb0ef6 0xe1c7078b6b115a) (w 0x239436082db13ce 0x18f44708ab90fde 0x36ec19d88dc8d27 0x21743058a6d04a6))) (q (q (w 0x26243c687470d32 0xd7449e8693101a 0x1b04463863d11c2 0x2ae43f788e5045a) (w 0x50231ec60d0677 0x186c57f885d06a2 0x1f14406863d11c2 0x8b436088bb113a)) (q (w 0x50655c87ef11ca 0x65231ec3c713f9 0x145c04bc0db012e 0xe1c4f3877b02ea) (w 0xc3c02340db85b6 0x1e406281d51c8a 0xe1c06d822f00be 0x1b0419d814101fa))))) (q (q (q (q (w 0x8b43178ab90fde 0x14141be40c585b6 0xc74315819b0322 0x1dc1bd88e48283) (w 0xb6c1c681410323 0x326a0a0c22d073a 0x314445838d061a 0x64415d433b85b6)) (q (w 0x24d406b81408323 0x31444582e50db2 0xe3418681908283 0x504062888b05b6) (w 0x8c44a188dc8283 0xb6c0a0822d0416 0xd643e588e48283 0xe34186814111c2))) (q (q (w 0x506062888b05b6 0xcac49780eb174d 0xd64470861b0eee 0x217419181410f52) (w 0x8b445d889d0ee2 0x314445838d0302 0x50619d87ef05b6 0x30020c8c1751885)) (q (w 0xcee3bd82e58a2e 0x69c4638e950322 0x279c445838d061a 0x1dea0c8c22d05b6) (w 0xecc0ba81891986 0xb6c4f3838d0db2 0x23841ac83f28313 0x50443a81890322)))) (q (q (q (w 0x314445830d071a 0x3a643f7414185b6 0x27d442e8141101a 0x222c16d8381061a) (w 0xc3465a4189818a 0x222c16d83810696 0x89a062c189018a 0x24d40768185141e)) (q (w 0x2a34355862b1452 0x16dc157892f0c6e 0x1dd43bb85c10b8e 0x22ec44e861b1216) (w 0x18ac13082db054a 0x50440680c510ea 0x17045ad4189845a 0x18345b088c68323))) (q (q (w 0x238418e8141101a 0x31606288750312 0x100c25086011d71 0x17ec48b8eb88283) (w 0x299c4d041898e3e 0x2d4a1bec8df049e 0xc1c02343b380ca 0x2cbc1f54693861e)) (q (w 0x1c7e55f832e8d83 0x8b42848adb15d9 0xc746c7477181de 0x1f2e3158d808f53) (w 0x22b63bb861b1729 0x31441589371ba5 0x1f143d488e1063a 0x31441588bb113a)))))) (q (q (q (q (q (w 0x253a48bc22d118e 0xb6c48b8875056a 0xab6156853a856b 0x1e41c082c106e9) (w 0xad416d802f055a 0xedc50484bf0ef6 0x21d447282db0702 0x178458f42ad922e)) (q (w 0xad61c081d70db2 0xb061c0853b0575 0xb0415a82b11671 0x12fc3bd8079055a) (w 0x23941c083b71412 0xac648b887505b6 0xab4158894913dd 0xab648b887505b6))) (q (q (w 0x20341ea86991aed 0x2382158c8c7055a 0x14dc46982b1134e 0xb6c1c088e51406) (w 0x8b4284891710ea 0xab440688c701de 0x23941db83110362 0x245c43a82db0536)) (q (w 0x359c007832a8363 0xb142d985d7082e 0x14241c0862f006a 0x6c416d891710ea) (w 0x203446380ef045a 0x82c523400f855a 0x7dc05980ad001e 0x237c3f781031382)))) (q (q (q (w 0x231c47283b71672 0x245c43a82db0536 0xe0402282ad0362 0x21d447283b705b6) (w 0xedc504817f122e 0x21d447282db0702 0x1dc4463400f922e 0x1b840788d48808b)) (q (w 0x2b6c7248d4b18de 0x1f1430d8777125e 0x346411688bb113a 0x7c02280c51056) (w 0x116463800f1116 0x244c059cea70335 0x186c3bd878100f2 0x383c56c83b5097e))) (q (q (w 0x142440689e7070e 0x239416d80450a0a 0x3464116891710ea 0x222c00f87ef018a) (w 0x374a022c8c7001e 0x346441586bb18e6 0xd541a08239018a 0x3c445801f0fde)) (q (w 0x245c43a83c7118e 0x116472804511c2 0x1b2464780f11ca5 0x31bc5468e490207) (w 0x217402287931a96 0x20ac45d889d0f8a 0x11611688c7018a 0x2abc6a58c6f1a81))))) (q (q (q (q (w 0x66a0bfc92f1c92 0x12fc3bd80790f06 0x2d8c1ef839d0386 0xe1c707817f0dca) (w 0x114551880d13ce 0x222c00f8d190fde 0x231c48b8875001e 0x8b445d889d0f8a)) (q (w 0x3e062882b05b6 0x279c1c384bf0675 0xf7c43a839d0386 0x3c16d84a716c6) (w 0x8b4551880d1a32 0x22743e280c51056 0xb9406d40459176 0x6c600782db070e))) (q (q (w 0x2ccc30d8b9511b9 0x20ac02286e712be 0x3a540594045818a 0x279c1c3851700ee) (w 0x24600782db0122 0x37e43bb892f1ab9 0x1f14048880d0c36 0x217468c88bb113a)) (q (w 0x314415822d008a 0x3422022c8e10dd6 0x18340224091925e 0x1e4c5594045801e) (w 0x1b9417987b11532 0x22743e2880d0122 0x21d4062882b1176 0x58a059c22d008a)))) (q (q (q (w 0x124468141f786aa 0x2cc007862b0302 0x11443a889d1176 0x24dc46e88ad045a) (w 0x20ac0228875063a 0x24dc1684045818a 0x3c062882b063a 0xab621185848167)) (q (w 0x1e411a82b50361 0xb6c4f38e9501b6 0x8743a4400f801e 0x24445640db8b82) (w 0x36c46e800f101a 0x22743e280b310ea 0x314415822d1176 0x21e2007c0451116))) (q (q (w 0xe040ed4045843a 0x1ddc49780448123 0x2ce06d88f4808b 0x3532062c0db11d5) (w 0x267c00741b18996 0xca4010822683b7 0x2c1c757422d922a 0x15bc46141b18362)) (q (w 0x32f400742b1801e 0xb0627b800e856b 0xb6e2c882d18c4e 0x314c53e42e58562) (w 0x138445388b91dc2 0x22dc075800f09e6 0x22f431384c30c1a 0x164417287e90c16))))))) (q (q (q (q (q (q (w 0x17446142e58562 0xd741ac87e9110a 0x98430b862f05ca 0xb9430488c085cb) (w 0xb9406d882485cb 0xb9430588bc85cb 0x3a172c6091182 0x316c208433b89e6)) (q (w 0x1114715861e8823 0x230a253c4d700a6 0x13ce09684bb0a5a 0x12ec0858c1b0f29) (w 0x13cc42b88c30a5a 0x130c265800f1172 0x1c0c492877f0c46 0x22fc25387e90df6))) (q (q (w 0x13ce23b847905ca 0xc6c19c8c7f1775 0x12ec085812d10ae 0x1dd449288b90a5a) (w 0x22fc30d877d0e1a 0x3c46184f785ca 0x129c3f484c30996 0x11dc23c82e5117e)) (q (w 0x87410684108a6f 0x12bc302848f0652 0x230c00784ed09ee 0x1ee423d84790922) (w 0x1dd4392889708c6 0x104617288bf0c3e 0x42c096879510ad 0x230c4f8839d0ef2)))) (q (q (q (w 0x104445b8ee1001e 0x1343ba89250e4a 0x14dc222861f087e 0x11dc25387e909e6) (w 0x13617288bf08f2 0xff420185a31179 0x11e423b84d1087e 0x170430888c08823)) (q (w 0x104445b8613117a 0x2eec2d982fd107e 0x1df4381870d17da 0x2094158861b0efe) (w 0x104617288bf009a 0x23041c7851b0c81 0x129e2e285c1107e 0x129e25386131179))) (q (q (w 0x21bc2658b091171 0x24bc4af890d0c32 0x2fb446187650ece 0x3c25386111182) (w 0x104444282e5117e 0x12be6558766894f 0x13ce17288bf17da 0x21ba253c4a70b66)) (q (w 0x3b4449a88c31612 0x3ac73f87750e4a 0x1044442800f08f6 0x22fc25388b709a2) (w 0x172441f44f785ca 0xb9445f84f3132e 0x129c45b804d104a 0x3c27b87e903e2))))) (q (q (q (q (w 0x22f2279c411110a 0x230229bc5c50c1e 0x1bf229dc4f30c1e 0x14ec45e8dd70806) (w 0x23043d6883f0a6e 0x134427b87e909e6 0x104444284a7116e 0x11dc0268825001e)) (q (w 0x13617288bf08f2 0x1612208c42b0659 0x144c00744a78856 0x13de30888b689e7) (w 0x2f342618e071dc1 0x27405485130e7e 0x229c00784f71186 0xac417288bf009a))) (q (q (w 0x13a6274800e8153 0x3a0f5c1eb001d 0x138400744eb89d6 0x144e28d800e89c3) (w 0x3a276c4ed001d 0x7a4007451b8a3e 0x7960f2800e83d3 0x3a28ec51d001d)) (q (w 0x14a4007451f8a5a 0x14ae295800e8a53 0x3a296c531001d 0x121c007452f8a5e) (w 0x14c629e800e890f 0x3a27ac4f5001d 0x138c00744df89be 0x136626c800e89c7)))) (q (q (q (w 0x3a0f8c1f1001d 0x145400745118a22 0x149e293800e8a2b 0x3a0efc1df001d) (w 0x7cc00741d983b2 0x7be0f7800e83e7 0x3a29bc549001d 0x150c007453b8a7e)) (q (w 0x14fe2a2800e8a7b 0x3a2a0c541001d 0x144c6c2400f8a8e 0x261a580088a27) (w 0x49a2a1c34d1435 0xd5c0f6412789ca 0x15161a7874483db 0xdf22a3c5c51bad))) (q (q (w 0x1714598437d86ae 0x15be01e8e108a93 0x25522c2c3d5132d 0xb3476146238c56) (w 0x1bae3158ab08dcf 0x2df237ec609117d 0x35e223cc47b08f2 0x147c59b447b8856)) (q (w 0x10ac272832c8e7f 0x11e43f48ebf09cb 0x221437e84f7003e 0x21c04280830152) (w 0x229a054c46508c6 0xac4054804d809a 0x13de17681328153 0x14ee29e80bb0a75)))))) (q (q (q (q (q (w 0x22fc2e084af0bdd 0x11dc309860d117a 0x2a605488c108fa 0x22dc1728479117d) (w 0x137c6bc40a98152 0x118c0548ebf0856 0x11940418087010a 0x136158804d1186)) (q (w 0x20e24381f3001d 0x11a042c4f512e5 0x7c41c408783be 0x2a7c1a240a98fba) (w 0x5240a6810b014a 0x52635d866b009e 0xfb41f983bb0bc1 0xb9624384588563))) (q (q (w 0x1f6218bc095062d 0x1ffa231c8091442 0x118a232c87101de 0x7c429e4477989a) (w 0xcc418e846488f3 0x31ac46644658652 0x12be0268a4088fb 0x27b237ec04d13e5)) (q (w 0x1345474745809a 0x1de602687be8ee3 0x19723bdc04d0f09 0x134546465d809a) (w 0x19ee026867a8f07 0x1a0233ec04d0cf9 0x1343424681809a 0x1e160268acc8d0b)))) (q (q (q (w 0x196a376c04d0dd9 0x134328465b809a 0x119e02684668ca3 0x2eb23d6c04d172d) (w 0x13438547b9809a 0x1efe02689688e17 0xea23e2c04d16ad 0x13408943a9809a)) (q (w 0x1fa60268a3e8227 0x30ba3f7c04d1861 0x134619480d809a 0x20ae0268c70904b) (w 0x337241fc04d10f1 0x1345ea4857809a 0x21be0268bea90bb 0x37ea43ac04d11fd))) (q (q (w 0x1342a64879809a 0xbfe02682fe8a9b 0x972442c04d1951 0x13468e425d809a) (w 0x225e0268be69117 0x393a44ec04d1cbd 0x13475148a7809a 0x22de026890e915b)) (q (w 0x16aa375c04d0dd5 0x13439845ab809a 0x22e602689668e63 0x273a45dc04d1565) (w 0x1344a648bd809a 0x8ee026823a917f 0x2ea2460c04d142d 0x13413d48c3809a))))) (q (q (q (q (w 0x231e02689a284f7 0x222469c04d16e9 0x1345bf4089809a 0x1b8602686e091bb) (w 0x2f82021c04d0085 0x1345d848e1809a 0x23fe0268d3a91cb 0x271a487c04d15fd)) (q (w 0x1345484917809a 0x25260268aee927b 0x238a4a6c04d1679 0x1346b648e3809a) (w 0x6460268190929f 0x1c8a00ac04d0029 0x1340cf4723809a 0x2476026891c833f))) (q (q (w 0x5fa3d4c04d0f51 0x134022417f809a 0x122c262849c808b 0x255648c865c809b) (w 0x22ea4afc30107bd 0x1c342f888e105b2 0x17243bb877d125e 0x1e0a470c3df0346)) (q (w 0x321446d49678de2 0x25a61a18a770216 0x265e2158527006d 0x32524cfc1ef1339) (w 0x25a4d1c4130a3a 0x133c462409782f2 0x27061258208934f 0x6540cd81751be9)))) (q (q (q (w 0x15540e349c793ce 0x1b2455a8467116e 0x138421641c78f06 0x7cc04545558676) (w 0x273e1c08a0307d6 0xfba143c069050d 0x243c30d49ed83d6 0x77c0f9804693df)) (q (w 0x27ce2158b1c93e3 0x21c24fac1f306f5 0x27d41f54a039b7a 0x22ec1d088b893eb) (w 0x1ddc489892f0f62 0x103245dc61b0f02 0x17e464e801d0876 0x86417d826f0ace))) (q (q (w 0x1d9c35d89930b8a 0x186c65587810eee 0x5a60b488b6881b 0x283e59781f30011) (w 0x189a50bc7cf07e1 0x22b250dc59b0676 0x7a40234a3f8132 0x244c47083d89483)) (q (w 0x1c2a470c61b0f02 0x26bc23988bb18de 0x186c3bb892f121a 0x22ee43887bd1132) (w 0x30941b682d30cf9 0x1a0c06486570ca6 0x17e2169c31d181e 0x2ecc412846905ee)))))))) (q (q (q (q (q (q (q (w 0x1e52234c0f3116e 0x1fac5868859073e 0x18b42348b910186 0x19042d9856105a6) (w 0x226447188090726 0xabc49280d70f7a 0x1c343bb89931226 0xc7419580210efa)) (q (w 0x1dd446888bb119e 0x88c42082130a96 0x1e04514821d104e 0x1faa169c8710c36) (w 0xe4c0e78859161a 0xc1440489b11ab2 0xc7419580d71892 0x144c169446990e2))) (q (q (w 0x2104413846911c6 0x1ef444c8223043a 0x233c3c08a291226 0x21c430d88d11176) (w 0x8441d0895485a7 0x35ec464446991ee 0x2472169c8bb05a6 0x109462f4513873e)) (q (w 0x49434d48bb9d5e 0x8448c4135826a 0x2e4416481fd112e 0xf641ed8a29126a) (w 0x1e04157891306d6 0x232234dc31d0eea 0x35ec17b889708ae 0x1a6c31583d907b6)))) (q (q (q (w 0x28a448987bd1132 0x26c234dc7811722 0x115c44b865d060a 0x26bc2e3870a92ab) (w 0x35ec6378a67921a 0x2da41d089551192 0x2ecc5148b910d36 0x1e043bb8913125e)) (q (w 0x1a6e3de88990c36 0x2a363de88991239 0x21641298351182d 0x28a4177820b151a) (w 0x186c3c0891307b2 0xe7c59f8858951b 0x1a6c3f58a8d073a 0x19746fc88748d37))) (q (q (w 0x2a3e3de8899151b 0x32435a867f0ca9 0x3cc5ee862b18de 0x2a3c624809f1af6) (w 0x24d44d887bd1132 0x1ddc49786bb0eea 0xe8c18e8d5905e6 0x86c180891307b2)) (q (w 0x2f4c4648a29041a 0x1a6c413861b0f02 0x3240e788248193 0x28a41d1821b041a) (w 0x1e0448982f307b2 0x209c18089b10c36 0x226416988d10d36 0x160a064c8710f7a))))) (q (q (q (q (w 0x23f469042d38472 0x138425c467f99b2 0x329247ec51f0d37 0x3d43a04a8f8446) (w 0x392475a4a9181f6 0x9401183309533 0x382c7368046953f 0x58a551c12501ea)) (q (w 0x13b40c34ab183e2 0x123624688b69567 0x1c0c2b985e9150d 0x1ddc3bf89291326) (w 0x10942a584030eea 0x2ae630488f28bd3 0x18d42d485a71175 0x24bc41f45a98c52))) (q (q (w 0x215c2ac4abf8eee 0x18ec4c480dd08de 0x264c497832b0ac2 0x1ddc2ff85fb0c52) (w 0x8942acc61b1216 0x2b362e089430426 0x13c53d4ae78faa 0x2bfe10f8b7895df)) (q (w 0x275a583c4bf0e81 0x14540bc89e100ee 0x102445b49d78702 0x2c2629c85f293c3) (w 0x2c361a5825319d1 0x320a58ec6510cd9 0x100c46884ed0a3a 0x1f3c1f54b1f87fa)))) (q (q (q (w 0xd2c0048a0f03be 0x2cc61268010941f 0x382259cc30b11bd 0x27a47484b3d822a) (w 0x12c24f4c7e10fb2 0x25ea5a9c48f0232 0x1a5e20185af0d2e 0x167a502c4f51409)) (q (w 0x42c5644b5789be 0x1ede25387b70472 0x25a126c24d094d 0x7842bf4b5b8a2e) (w 0x12fc1da83c90796 0x425b5c38701ea 0x15625bac0f90202 0x21e417f4b798b82))) (q (q (w 0x4be1c3812e85ff 0x14da5bfc5290a79 0x121c0074b95890e 0x12f46b54b9783de) (w 0x6ca5d3c51f172e 0x6ce25e83b505da 0x11a5d4c6450c92 0x17643204bad83de)) (q (w 0x19225d8c2a509e6 0x14f25ddc529078e 0x35ac322853b0366 0x2a6413d41b389c6) (w 0x2f163bb8a99925e 0x20fc112821316f1 0x32fc2188134907f 0x11a299c06b0a66)))))) (q (q (q (q (q (w 0x9e45bcc1ef13f6 0x2f5626c8d78979b 0x12ea5edc2a50bb1 0xdf41d94be18a4e) (w 0xfc25f3c3510506 0x251e4a3835103e2 0xcbe10580d7065d 0x1f4a4a3cb2f128d)) (q (w 0x3bc4304beb84a6 0x2334424881310c3 0x2fb645888e711ae 0x251c04785e717d5) (w 0xd4452f8b3f077a 0xdf41f8494784a6 0x2fae0328b2f06a2 0x9de5f582770f75))) (q (q (w 0x1f3a3ddc07f0ffd 0x13d42854beb8a6a 0x233c07f877297f7 0x300671088cc97fb) (w 0x109422d87750c31 0x18843e74c178996 0xdf260dc35107e2 0x290c023437d9672)) (q (w 0x270a60ec129067a 0xd445f387cf07c6 0x30721f1c37d0012 0x5825f3c3e3049e) (w 0x2fe260ec06b09ea 0x15e45db81ab0bbe 0x24a44888d4d12fe 0x305c3ba87770e4a)))) (q (q (q (w 0x22d4212848b0c32 0x2cbc04c80d70472 0x5640b084c30686 0x9dc4a38ded07c6) (w 0xd441be8be7183a 0x2f9c0b082c111e6 0x9dc1a8837d1bda 0x2f9c0b084ed11a2)) (q (w 0x9dc1a8837d1bda 0x2fe627688d087c7 0x5846f684e311b5 0xdf45f3835104ee) (w 0x3fc3ae427787c6 0x138c0b0437d81ee 0x194597834687c7 0x2f9e13b835104e6))) (q (q (w 0xd441608bd711e5 0x268446f8be702c2 0x8ac2854c2986a2 0x23aa617c76f1857) (w 0x148c46d88d11db2 0x24083818f0a7a 0x251c617860d0c16 0x35c61481250866)) (q (w 0xcf41458277005e 0x4a43e78c1b077a 0x30be1a881631852 0x772618cb2f1835) (w 0x30ba619c065165e 0x2e02617cc3303e2 0x10945788cd30a96 0x30ee1608c2e9703))))) (q (q (q (q (w 0x372c4738b811329 0x30bc2618c3b11ae 0x251c614810b024a 0xf8a5c0c2770416) (w 0x4b44d08be711be 0x306a1f1c3511702 0x5625c0c1f109ea 0x30a61a889a111be)) (q (w 0x1ac47983bd1701 0x23ca5c0c3e31162 0x10c471d4c2f877a 0x166c306860b09f2) (w 0x9dc4a3806b0a86 0xfac33f839889f3 0x22d449483bd1796 0x152c1a88a810e86))) (q (q (w 0x13e41f1883d128e 0x4a43e786091702 0x9dc017822f1852 0x2dbc45a467f9702) (w 0x2dbe5c084f907c6 0x299405583bd1b15 0x98433f8b6f0e76 0x2e0427c83e306a2)) (q (w 0x2ac30588ae8157 0x2ae5c084f907c6 0x2aa1f1c9a111f5 0x185c28540ab9866) (w 0x30a227cc0ab128e 0x13e233fc12501ee 0x58a27cc2770456 0x26860f888fb89da)))) (q (q (q (w 0x9dc5b7c2330a15 0x2e064a380ab0c2e 0x19fc5c084f90021 0x4945eb88d089f3) (w 0x1da25c0c3510cff 0x2ac30b89471856 0x13e45c08b6f04ee 0x9dc0558617128e)) (q (w 0xbc0f88a0489f3 0x2e066dd88d096df 0x10c427a8459090e 0x10844a384f90a86) (w 0x9dc27c859916de 0x129429b4b6f86a2 0x13bc226835103e2 0xf8e1a883e2894b))) (q (q (w 0x11640f884871861 0x251c2a1843109de 0x129627c8b6f094a 0x11c145833d1485) (w 0xf8c31084f98f9e 0x13b448188df06a2 0x290e1dd89c28a87 0xd4410189d10f9e)) (q (w 0x4a427c420384ee 0x9dc1a8802f1852 0xfc227cc4a51206 0x1da2481c27106a2) (w 0x80c2a184f90cfe 0x240a101c351094a 0x129613b824f11be 0x35c10589f710fd))))))) (q (q (w 0x9dc25283b1077a 0xcf41f844a59852 0x93c13888df094a 0x2fea138c27706a2) (w 0x185c13b80110466 0x1f3c14580ab128e 0x129613883511486 0x235442180ef1a19)) (w 0x2fea27cc8731016 0xa2c05589470c2e 0x9c41a88a430f9e 0x2a1c2770456)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14942159955973048942596),(4,869298094457823392),(7,122060287901856),(8,10872832132),(10,309521583553955009608062017542),(15,5704785945),(19,7969822190145161576581),(20,125357748953225),(22,125357748953229),(27,999917329072070854),(28,59243748495756043683463301),(32,36573990994972750305927209),(33,933444572537833672171908734982),(34,113945870639597076103798790),(35,11678236816),(38,12544200349122673844244),(42,9740061028098951421956),(43,9740205143287027277828),(44,7933005282983690838118),(46,9408974450673028759577),(49,8449545644995675234437),(55,11068393247788337758237),(61,94567463460996),(63,102261359853597),(65,999917878022512785),(66,8449514118148009566361),(67,106114550341776),(68,103064173140964010541391878),(69,106115691405456),(72,869297544769151129),(73,9408708775686396182672),(75,990895284665163924),(78,140200685985894),(84,864785696656367660),(85,869295344739098744),(89,139654888988713),(98,139653278572585),(100,954865383704789057),(102,130869245464505973024653331),(105,117658147291287),(109,8389435433),(112,84628054184646193965113349),(121,1703885825068828578298268649308164),(129,14647097636780345802758),(130,954848343355465860),(132,4058770141607283523654),(135,3813566279774654318039936206666412908846563332),(137,215421515808933400127878594564),(142,10256632915856673923090),(143,767606847874486693312988381202),(144,10256777044239291965458),(145,64382199801014222205427859),(147,968384431072108646),(149,534855083523274103454310801556),(151,7859155243648880377989),(152,202864257908784),(153,16040444007),(154,8449433037409784758374),(155,963870386419851410),(157,9298122851643283415063),(158,16711630906),(160,881516071277998931781018525716),(164,1072111691360746261291248812049),(180,2150123604822501335320604474130436),(182,4464598510128710705188),(189,1026913082406707240),(191,126035128763685774752555014),(195,7969822189595405746312),(196,1535796200665292868),(198,995364245246484544),(200,4612231009512469315613),(204,1148483880039546905),(207,20771378095327450528794760276015775750),(211,53199119357137855168815168),(215,1139516821147672745),(216,4464575988282216300617),(217,9408839397669856608409),(218,131403519107230),(219,4464575992130506924070),(222,544991085953884185),(227,562166743030514049589597609774489314312196),(228,84628054184644544429211665),(234,56826413320329801267052684),(236,10805829789),(237,17114259615),(238,855784545856987280),(239,12953329823),(242,10805813401),(244,10805813393),(245,12953329821),(246,7969862727489610219665),(247,10805780625),(248,12953329817),(249,12953329809),(250,1441187618577834029),(251,75263602088697211659649160),(257,7121267464102697042004),(258,71333560170801135491588236),(259,57430913249740347497693287),(263,1603340847750127651),(267,1333090231464960005),(278,88255274428408141913063458),(285,51508923621792879963710693824400588804),(286,26307452958),(290,10846928735012546469922),(291,10847144907794660253730),(292,10847144912193109418018),(294,8560257634633377931366),(296,96218610196582),(297,100616656707686),(299,614075690251206369365896134758),(300,100617059360870),(301,69218936178212807294337126),(302,1697249090063535636489),(303,819750800901554279),(305,140203706032315),(306,8707894637617837539461),(312,7121267464103636705416),(315,869295344739188889),(316,6288081818312266927601168893272114),(317,14611532742961547198509),(322,70124486718683272657010846),(323,70125113921492577663877265),(330,1148548761762881719),(335,36573253062146761549037593),(342,127554489729095),(343,3383611),(344,7121289990349184671904),(345,563016479781068829),(346,136902688121001),(347,104466222637213),(350,104466155413661),(351,71333117390393272435875973),(352,16711884953),(353,455615435660289574526656888980),(360,136904768422041),(361,130857453797415),(365,1121497473627660390),(367,7121289990347640987785),(369,94019519832167),(370,7969898772232433442952),(371,16040419431),(372,105015105847459),(377,1441187618846269481),(383,8783263826841961622305968398508038),(394,105564995944616),(395,97318323159199),(396,6899906537418279641241),(406,14497276102),(407,11074183218),(413,16711885001),(415,57430765657765662059315344),(442,6936818032816577216652),(445,140200686117008),(446,7896165819339028734038),(468,14610105065593773359110),(473,477900472504160116484682752137),(474,140200551866512),(481,842274297670394025),(482,23891583021),(491,1441187618577702937),(494,1603350193733673001),(497,65289115526654078131290248),(508,1540279456911351830),(515,1603336999258365957),(518,544991085886545961),(519,11953940561512800755716),(520,118761685852262),(526,116561655931021),(531,179226167279687),(532,179227241021511),(533,118210990497894),(534,14362935495),(535,13423403111),(536,14362927207),(538,3800484182882397790230),(555,14647169694374115295238),(557,124825391300854247118389270),(561,954848893110468636),(562,116560716070948),(563,222658218786882),(564,435572397108269173552845871193838275575812),(571,954848893110468629),(572,999920078052401305),(573,1148536666665328742),(574,1117009266021957653),(578,1513254010118275088),(579,14027399313),(582,262468981064669255242208034820),(594,537324314472920973549331693704),(595,1044953324540182630),(599,19042721724462630468452358),(602,8389435437),(603,1121506270660337766),(606,140200551833744),(607,855787295844049043),(620,14564384981),(621,12819243169),(623,14564384969),(624,16711885015),(625,14564384921),(626,118210990121062),(627,9187528005630316191846),(628,14564368585),(629,16711885013),(630,14564368537),(633,2072797),(634,14564270233),(635,16040583271),(636,68916667762261509806932053),(638,1117020814115668071),(639,846764701413179532),(645,1117020815994978407),(647,10330573032681254363144),(648,1810645),(649,4464409339151205720070),(650,1810589),(653,16980353181),(654,14832803997),(655,17114587351),(656,1333121018059104294),(658,1117020815994716263),(659,1827031),(660,2089183),(661,1826975),(662,17114587295),(663,14967038111),(664,14967054545),(665,8449568162992805453977),(666,17114316959),(667,120960776274080),(668,1648378493627318318),(669,122060556402833),(670,122060556402848),(671,122060556337312),(672,999920078052524192),(673,65591346981557736096080008),(674,9408960980014241022112),(675,1603336998385950765),(676,66527232196653),(678,3726688201035088969732),(679,8006715690937836839061),(682,16711884999),(684,309521583812340013434587365380),(687,139648782508177),(690,195719848296489),(695,163424407381515613989675089924),(701,131407277514854),(702,131407277252710),(703,463042169349179571497212215443),(704,130857454583910),(705,130857454321766),(706,58337054131051667529867349),(707,130855172620390),(708,128108474212454),(709,136904835670118),(710,128108473950310),(711,128106594902118),(712,136904835407974),(713,1049464070926041191),(718,140203772993638),(719,972895730502123622),(720,1044943977483411558),(721,8707894634869326946406),(724,114852565094402584681832521),(725,2535600804917991700683680578420742),(727,4464598510128509558820),(728,544983937785733137),(734,1603340297994346537),(741,1607845547359207472),(752,106114751766686),(753,1148545460073734246),(754,1026937271662518356),(756,113945058982869930598899785),(766,1711493214270103659),(771,1896082519909613618),(778,6862972516324257071267),(784,65288746528717261757423752),(785,4612172441275964211226),(793,14020088513049668526157),(798,1148521271623344231),(799,11437445232199628939305),(807,2028404381750012634529708617285636),(808,213862125764674),(809,14499438098204019703812),(810,1860053722890649650),(811,163418362162067680691423854596),(812,8322482276),(813,220459195531330),(814,1783450743219552262),(815,15089733908562725355524),(816,6789181034780523896965),(817,1724168240717330734747493656076294),(818,1148535564469084262),(819,3481897),(820,3514709),(821,3547417),(824,3252489),(825,3318025),(826,3350793),(827,869295343665283174),(829,1751925545827958790),(830,1765436344710070278),(832,1805968741356404742),(833,1878068121400131634),(834,1841997538375368710),(835,3481929),(836,8449369985366539518054),(838,3252503),(840,13577938670708035428397),(841,97318390276254),(842,1878069770868596777),(843,626454483856491283904704618532),(844,5704704029),(845,136904097587398),(847,3350811),(848,7933059319032393703527),(853,3252517),(856,3252519),(858,3350823),(860,3088681),(861,3547433),(863,1139513520800637068),(864,7121289990349184696464),(866,37783433354926297895436300),(867,3547437),(868,1787965338701430790),(870,3449143),(871,842268249416818790),(872,564558693068652756967228948521),(873,12483739684),(874,3416379),(876,106114550341789),(880,36572404336267439294873624),(883,202317387784239),(884,2028404381750012643538557139468292),(885,841836404430021536007577632788),(886,216061149020226),(888,3252549),(890,212947450041573385342862540804),(891,3252551),(894,163424709612943488351884935172),(895,55617339989819574940057736),(896,3481959),(897,3514697),(898,9334921797192467718304),(899,12544781373947945590866),(900,774704903519395884),(901,3911128624576359579676),(902,3481969),(903,563016479848177723),(905,14463904738929132568592),(909,15385147555811403472916),(910,3449173),(911,4612172462718655430676),(912,37782916774056632907350036),(913,309521583553959513207286759430),(914,3383639),(917,3514711),(919,1603340847884836909),(920,4575269962972861579292),(922,1121505171148709990),(923,16979525732),(925,900808995714924616),(926,774708206148550700),(927,9408812373322172391577),(928,139648849559684),(930,3800475177329927176196),(931,3449189),(932,68726725320740),(935,9408960980014576574633),(937,1026909785281298532),(939,729668911339962396),(942,963859390498111574),(944,1328622920084013102),(948,954852191243370580),(949,864780198695960640),(950,15385147558010628513812),(951,1116981777828708472),(952,2324550989006577582086),(953,1134996176338190460),(956,14611532742963090702365),(957,170159296342010640582378275160472550424580),(961,217710416461890),(962,224307486228546),(964,25569468504),(965,170428463505446),(968,106115422937245),(970,170428463505430),(972,855784545454309478),(974,1026913084486492188),(976,1031433177661751398),(978,968384433085423718),(980,37783396357865255591026694),(982,408356786424695808316473282158346184556548),(984,1441187618846138397),(985,69217792367483099657945190),(987,767592950245800683387132624951),(988,14500744178934093463588),(989,102265051193402),(991,32039338422149743168847878),(993,1121524407165812776),(994,6287710403957583072697317876432900),(995,1121524407165583400),(997,68727597735995),(999,106114751733918),(1001,1071974370401108070),(1003,55528692850693),(1012,19345137664821423367127046),(1015,465523892003855437813568505989940425834500),(1027,1612349146651205670),(1030,32039744327097051387052036),(1032,869297544769118365),(1042,163421989087109483268233281540),(1045,940872211592954338601718759430),(1055,114852565094399283663446022),(1058,1148524020670668953),(1067,32040260790891270690193414),(1070,6896289166698756112110608554598406),(1072,30528587061584315644411933),(1079,487301465229116226523973276949975228530692),(1082,13903864545800483934175238),(1084,14610114065644726231046),(1085,12483231802),(1090,30527812122669193801891846),(1093,792310339529215201428124139526),(1099,14610114065644726198278),(1102,14462540113055049785350),(1107,130869946512859811186712582),(1110,6287802012729674287392267459231748),(1115,32039338422143145293692932),(1116,7708107968794513469805570184945670),(1117,4464607518428148457545),(1118,2324496937014083649545),(1119,113945870639597077311750169),(1120,32039338422151393174601734),(1121,217710617993282),(1123,19646852498292229881921542),(1125,15237573608719084118071),(1129,1805970391362158598),(1134,32039670508590061599113220),(1135,106114550341785),(1136,309521582926738688953276538886),(1137,2454426608217757117887776265732102),(1138,62642404904654932919855949386424041476),(1142,102262635143193),(1143,544994935452770349),(1147,175926223028269),(1148,846844682090604492249562013718),(1149,7859141725702904250504),(1150,140204444410054),(1151,163427731927542069469196296198),(1152,563006585048432660),(1154,13909331476968385454153),(1155,4612231013362572165208),(1156,68727597735981),(1157,68727665008748),(1158,208915598770235),(1159,113945870481970540329541638),(1160,3416405),(1161,3547457),(1162,450580),(1163,421999318507146011408633734137530198048772),(1164,14647012050793696116740),(1165,136900741070892),(1166,4464409339151407046662),(1167,9297978736455878959163),(1168,138555176222804),(1169,4464508418343208984601),(1170,3383607),(1171,89464606319615910372253732),(1172,3383655),(1173,32644797613785567904186404),(1174,3088695),(1175,3416445),(1176,136900472963112),(1177,9408681751889541537939),(1178,483348),(1179,6778404905),(1180,12544673261168609632338),(1181,6778478637),(1182,6896269359053664636224394347323398),(1183,140200685977744),(1184,6778404909),(1185,68727597735972),(1186,3355811881),(1187,869295344739098726),(1188,36573806455463422177026054),(1189,108210298332287598609088534),(1190,130868618266210714280755224),(1191,309521583074398210485763022854),(1192,3959791657),(1193,12483231780),(1194,20106622123044553323888938931737214982),(1195,963880281621602393),(1196,13208364209366475661353),(1197,544992186539024420),(1198,1071982616738316390),(1199,175926222856224),(1200,60755311598652749063069798),(1201,228702781046816),(1202,9408956453870396514344),(1203,178677753675842),(1204,56829649022317313359269650183953752137),(1205,1657385142790397997),(1206,7010586999660439847014),(1207,1026909235994984512),(1208,837758600931737658),(1209,69218973071709751813152921),(1210,833258850064728128),(1211,977391630326628436),(1212,206716306907221),(1213,544986138285875268),(1214,4464508429339667759124),(1215,196819762864198),(1216,4612231009513542885417),(1217,855785096552456294),(1218,14020088513050138288157),(1219,64382716314359581811826824),(1220,1711436585125978141),(1221,982944340645484518681075564548),(1222,12544330953511867547668),(1223,70124745022639900491784337),(1224,574473094970082794893887996036),(1225,3416421),(1226,1117012014868136020),(1227,118211795820646),(1228,7464194160323911249295026306613254),(1229,828762948092846230),(1230,828762947555868816),(1231,828762947555893398),(1232,7859182271293690118280),(1233,1031441426146369689),(1234,140203706032311),(1235,7896161293195117494297),(1236,4464575992130372706340),(1237,3691282452),(1238,4612235516962333802564),(1239,208915598639163),(1240,66524815949856),(1241,74960485221615859089473686),(1242,32644797613785568709779494),(1243,544983937785921568),(1244,57430913249740898260287591),(1245,1612349146651205702),(1246,2924665),(1247,544992186539212836),(1248,824252201639903395),(1249,7010591510957521100953),(1250,1148519072331456665),(1251,4462655056206437877886798097711188),(1252,108312969625746),(1253,1220667),(1254,136902687924377),(1255,869297544769175725),(1256,8560118009301034098824),(1257,95668317429913),(1258,8117414171978096681108),(1259,106115422855325),(1260,6899911046515867852950),(1261,1148520721666203798),(1262,12483231764),(1263,869298094726308013),(1264,2150185507567232326503248452173828),(1265,842274297670262934),(1266,1657385140911210513),(1267,102815948365981),(1268,64380908375745644525223960),(1269,5030493195932348730587519055364216),(1270,869299194305052829),(1271,37783396272296312646639622),(1272,12953436321),(1273,995414279334731878),(1274,9408708775686396313761),(1275,3959717908),(1276,67102393593621030745907350),(1277,10805829785),(1278,1148522371202113639),(1279,846779546565206189),(1280,11585104753182225391642),(1281,7822257225511138590804),(1282,7416419872882147139732),(1283,208915598639155),(1284,855787295844180131),(1285,6789194545579271716903),(1286,58337459977440638203617416),(1287,106115490046121),(1288,1117018059966849061),(1289,1007652),(1290,1531272257522401300),(1291,7121298997547499782302),(1292,55617007930405251917725829),(1293,136902688047273),(1294,6653284008937552151285808593305604),(1295,12618117933655130808342),(1296,5704663065),(1297,128107467563177),(1298,9334921798840795529369),(1299,1603340847884836900),(1300,483364),(1301,549710666816489904365827178568),(1302,139101106634816),(1303,140202632290487),(1304,9408681751338846199955),(1305,175932665503806),(1306,1031433178601300070),(1307,68727597793331),(1308,125904551378972),(1309,999917878961758361),(1310,563017031751606360),(1311,6287906010875685696251216376569860),(1312,95668317438109),(1313,7121271975399778410649),(1314,13134536690777708666921),(1315,5704548377),(1316,89464311009554755215458329),(1317,267426182052135883570458206230),(1318,14021128846213328445476),(1319,855787295843983507),(1320,4612231000716443344941),(1321,68727597736028),(1322,855784545856962662),(1323,562985691509088301),(1324,11437445230550093021225),(1325,544983937786036265),(1326,206716306792473),(1327,968375087236694169),(1328,4464440851152175808532),(1329,841835800705053561331783376916),(1330,855785096552456355),(1331,114852565026835943404298268),(1332,162730741145638),(1333,206716306890825),(1334,1148520721666203814),(1335,8117414157133615824917),(1336,968378385771602073),(1337,84628054328766330044620820),(1338,84627943648301887787311124),(1339,968378385838825625),(1340,1121500773102174361),(1341,1333088032240312328),(1342,12544240881519320178708),(1343,881516070392496665598372380692),(1344,195719982784557),(1345,13134568224771998818340),(1346,136904835653801),(1347,13134568225872584286281),(1348,3984960646211910893609),(1349,36573732682008922880770068),(1350,163421989345377413848365137926),(1351,195719848296493),(1352,1144003376331301013),(1353,102266461061291),(1354,20871848024),(1355,208915598884965),(1356,15385147554160861093894),(1357,13208332681419566948390),(1358,11437373172956055093273),(1359,565253),(1360,37783433282890696774795284),(1361,55617339994323174164734099),(1362,17047396472),(1363,5704736793),(1364,101167350997015),(1365,55529028526100),(1366,62870636635070970534658181),(1367,450596),(1368,7969862735735947427976),(1369,7859141725153148436616),(1370,1787965339372404740),(1371,544994935318446116),(1372,17047724152),(1373,9187383881097264046233),(1374,32644723813298474989461524),(1375,113945870639597075768254470),(1376,7969822190145161560087),(1377,1144024266716422233),(1378,1148510821765619737),(1379,1612345298024652847),(1380,170427993604118),(1381,1333121018260430856),(1382,563016480653025286),(1383,563016479713959965),(1384,14647277800008571830278),(1385,9334921800491069710505),(1386,9187415407943923081369),(1387,14351864145614343290884),(1388,66497856833785376866992273),(1389,229256563752980),(1390,70125113957525223174881425),(1391,66497856896837421186056339),(1392,869299193969320086),(1393,105565599039508),(1394,56826413396899792099238028),(1395,1143983032949841949),(1396,563017031751532632),(1397,563016480049528852),(1398,3407993),(1399,1333088032240377873),(1400,12617969311019002544150),(1401,15385147558010628513860),(1402,13909408032113864384580),(1403,62870636635070971071570060),(1404,563016479579283481),(1405,68727597793372),(1406,614076597166954547014389727384),(1407,10920927377740957687813),(1408,3691356201),(1409,1220663),(1410,563016481123303512),(1411,76773800155056507379228804),(1412,911234489611508778457467584558),(1413,1220658),(1414,869297544702009446),(1415,824254399589310608),(1416,472948712347018595385354674312),(1417,1026913084218056728),(1418,125355600224293),(1419,563009333827960868),(1420,455617249233495442757501714565),(1421,855785096552431639),(1422,145692404842562),(1423,9371653138705367507013),(1424,954853841182040210),(1425,963853891261898837),(1426,23488880663),(1427,7416415369282788204646),(1428,206716306907161),(1429,1044961020785565733),(1430,6778445869),(1431,106115691372688),(1432,761200156045508710),(1433,6778445865),(1434,7121289985950198530201),(1435,8191327264457341984921),(1436,869292046204280985),(1437,869298093987987519),(1438,36573474427592991599681561),(1439,855784545856987238),(1440,24482445096286304323436550),(1441,117659959255191),(1442,1396148323769245737),(1443,10920927381589718278152),(1444,1396172513494884393),(1445,125355868626981),(1446,1148539963522244711),(1447,109959485259848),(1448,139104060145821),(1449,12617996333166656675859),(1450,1603338098971090985),(1451,118210990096486),(1452,1441187619047579689),(1453,959370087273570452),(1454,864796144097034298),(1455,202326179184688),(1456,5704663069),(1457,175926223028265),(1458,16040927399),(1459,5704736797),(1460,3959660569),(1461,9408681745840482754707),(1462,107606942186586264648130580),(1464,881516070650809631075870474260),(1465,1135023666813403260),(1466,117108861280405),(1467,68727597277225),(1468,11678261401),(1469,139102986403949),(1470,544987237797503046),(1471,140202498261152),(1472,7822243738903660068948),(1473,9334921798841265365145),(1474,36573991003988746660323369),(1475,1148524020133904487),(1476,195720318328868),(1477,563005481980076040),(1478,1261056275853246471),(1479,104465886920727),(1480,204819),(1481,65289410742128095838478472),(1482,990910678767501457),(1483,999917878022185105),(1484,454910296507883545),(1485,17114316911),(1486,230282237405934552025275613188),(1487,208915598762085),(1488,195720251220004),(1489,1117009263873974297),(1490,108205871447020264898748517),(1491,9408812373322373718169),(1492,1148539963656380560),(1493,92367299215400),(1494,95668317438105),(1495,227057338966066),(1496,139103523274797),(1497,1441187618846138393),(1498,1531272257522393108),(1499,12544182333624451440660),(1500,544983937785864224),(1501,17114292407),(1502,1860086709849972795),(1503,10920801276951391404057),(1504,1333091880732508165),(1505,999917878961954963),(1506,13909408028264096964614),(1507,105564659392553),(1508,104465954168855),(1510,6288081819823498020620947591454770),(1511,954865386859462780),(1512,1513254009849815056),(1513,6778478633),(1514,140202162692294),(1516,14647169694374987800582),(1517,15906668589),(1518,732949363068065809792615391240),(1519,1333091880732483592),(1520,14497276054),(1521,69218235075823471862808709),(1522,108210888596570013224730662),(1523,7121267464102697156745),(1524,140200484675759),(1525,1148524020603691177),(1526,5030602147048882068228679960297508),(1527,170436516528135),(1528,1531274456747122755),(1529,954873080286224409),(1530,1441187617638129681),(1531,1148518521636069513),(1532,139652540604500),(1534,76168304069934186304077908),(1535,66498742336049359281397801),(1536,9150314727822211350612),(1537,77075773269958246540673171),(1538,8560118007651766509701),(1539,1603340848153272388),(1540,563016481123270715),(1541,84628054148616846921859080),(1542,111234678898645480428142638),(1543,96725650673923516201844767),(1544,1333126515751460900),(1545,15052993565896005427204),(1546,6778331156),(1547,4464575984432985718806),(1548,77075773301490041740353689),(1549,534848434652667684275010871432),(1550,7416419872882147139734),(1551,563017030543646756),(1552,13209017231312444710982),(1553,233653469315120),(1554,1414197357163397146),(1555,55531041792025),(1558,463926290647719977),(1559,1116998823279255672),(1562,70126146975193350909665413),(1563,31133566489239492302675988),(1564,7121285486199331594393),(1566,421964425521693604898524719820097372340228),(1567,1715938534814793778),(1568,1135009372893569078),(1570,33249260460541388196724758),(1571,9334921792793481552025),(1572,175926222757905),(1573,819747494782410789),(1574,116558433329173),(1575,5704704025),(1578,28413151358217949832331284),(1579,7121289990348245041297),(1584,124825649622825824359596054),(1585,12617996333166656921670),(1586,4381530368342877992108847482986632),(1588,1603411772693061730),(1590,8560118005452542083217),(1591,25502392427),(1593,1333121018260430886),(1594,1787965338365927430),(1595,267425577478545607964517515332),(1596,1603349094557589572),(1597,31133566489239492302782484),(1600,208915598770227),(1603,454910295299923993),(1604,128106528039079),(1606,8560118005452407636007),(1607,14647012054643261980678),(1608,4464598511229095051300),(1609,108210298332287599078989865),(1611,544991085953884180),(1615,1603340847750348841),(1616,102763159234220714386595869),(1618,195719848296484),(1619,237587),(1621,3448953),(1622,70125113998062017867710609),(1623,6778806313),(1625,1603350193733672996),(1627,954868685662224433),(1628,963875884916981809),(1629,186922882998277),(1632,8449514110450958409861),(1634,1148519072331587753),(1635,6899911046515465175184),(1636,7896075762185391144988),(1637,55528693014548),(1638,855785096552505507),(1639,869298094726373546),(1640,31133566489239492302708761),(1642,309521886043736399437541646361),(1645,101167352037535),(1647,13208332683068834390054),(1650,1007636),(1653,229256563998821),(1655,1657385143259897873),(1656,4381530368342878032642343640907921),(1658,4381456082568430915963916080717860),(1660,46732599918617),(1663,76774906955189633609343124),(1664,122060556165277),(1666,37783433260371048564760596),(1669,71333560125763489614766213),(1670,55529296994324),(1671,1945614419430506532),(1672,2068969203979851894350259825983492),(1673,4464598510128710582292),(1674,1787965338365960198),(1677,1135043460841013357),(1679,563017031013466160),(1681,8154415749262130225216),(1682,1026937273474383893),(1683,10330573032681254363156),(1684,1139514622123278364),(1685,208915598368813),(1686,1396146123604959251),(1688,4464503914742642090009),(1689,544994935452770340),(1690,11437229051169768382483),(1694,828762947891437715),(1695,309521885785499997353873653833),(1697,25300869165),(1699,208915598516253),(1701,208915598581837),(1705,4612140929824212983828),(1706,1657385139233234953),(1707,12544763301824874299460),(1709,33249445000048516228841545),(1714,8560230603689764896913),(1716,16980353052),(1717,17114521790),(1720,125355869667365),(1722,972894627433259077),(1724,140202229817542),(1726,12544240880419607224345),(1727,12101951369863938777096),(1728,68727665008741),(1729,139654957080604),(1732,32644797613784468996825113),(1733,1144051210186719272),(1738,3726634162791054155796),(1739,136353737015396),(1740,12483739699),(1741,1697912589419700260),(1742,140202162528439),(1743,17047527548),(1744,1148557005751247005),(1747,140200283398255),(1748,869299193969451174),(1749,139102583029846),(1751,17047724116),(1753,65289410679056260041703569),(1754,905319193217540233),(1755,65289853400915678338359429),(1756,69218235057809073017856133),(1757,1148518521636069520),(1758,68727597793339),(1761,9150314730021503279224),(1762,5030493192607359946244923663122552),(1764,175926222970927),(1765,9150616477794412150904),(1766,17114710231),(1767,139654688612505),(1768,12102005413058997420040),(1770,140202229817494),(1776,17047527508),(1777,12102005413058997436484),(1780,9298028311789867204636),(1784,729669461565677652),(1785,7895936133009253769302),(1787,1540348726211158023),(1788,1787965338701504518),(1790,1703885825068828578299368362262532),(1791,125356808290333),(1792,1441187617906696224),(1793,1540282755513507847),(1794,7379400247656378327068),(1796,4464535452587035107350),(1797,55616823408919120069165201),(1801,55617340003333672759754888),(1802,6490826690417583514121696021323808),(1803,55616971036922052972101768),(1804,12617969311017995509779),(1805,269896318663066720822047588356),(1806,269896318663066730167896424452),(1807,7969961814929762885780),(1808,9150544416351278243960),(1809,7822320263809011974215),(1812,7859177755599434850368),(1814,8449514104402369257605),(1815,6778363924),(1816,544983937785896992),(1817,8412616112100734443564),(1819,41210530464962942217978345482055991416),(1820,6004246896784072951436411433779209),(1822,13208364209366676987945),(1823,10256772556582583205911),(1825,544992183921860649),(1826,56826413392396192471875724),(1827,55531041865733),(1828,696339),(1830,15237560100670256332850),(1832,1531340431739781187),(1835,2760969),(1838,102262634897459),(1840,12618036868861838139465),(1841,196819964190787),(1844,65288783422205408773832849),(1849,10920801280799883444249),(1851,195720318328899),(1852,7464194143701107442617580316196870),(1854,534852968530387177594783252633),(1855,206716306890777),(1856,12618253038345417039942),(1857,13578316908202998235152),(1858,162738995732487),(1860,55617081717386495296479377),(1863,196819494387719),(1868,3691225113),(1869,14647012054643262038022),(1870,1787965338701471750),(1872,74960153085638142573183096),(1874,679956),(1877,5704548381),(1878,7221379648655701632983488552083524),(1879,206716306907209),(1880,14647012056841010069508),(1881,5704622085),(1883,208915598712883),(1884,1603350193599430724),(1885,15385147562958430838861),(1892,1148539963321016431),(1893,140200484765883),(1901,1148554806459490473),(1902,309517654618958853193173508116),(1908,55531041824793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd442a18d3d0949 0xc7419744a584e2 0x12445908c3912e2 0x9c41a88a430f9e) (w 0x80c13b802f024a 0xd440f8816307c6 0x63c5ca432f894a 0x58c60d8009165e)) (q (w 0x1244590835103e2 0x58c1f181250406 0xd4413b84a503e2 0x251c197822b0a16) (w 0xa2c055861704ee 0x9c41a88a430f9e 0x2f9c0a983b28013 0x9dc004827d06a2))) (q (q (w 0x54e0f781588013 0x3fc0c38bad02c5 0x80e26184c71152 0x80c455851f1455) (w 0x80e02f83510986 0x276c4028b6710d9 0x4b445482719432 0x9c213bc3510d42)) (q (w 0x31c70e427186a2 0x38bc4a08a8f144e 0x186c3bb89930446 0xa24309850a818f) (w 0x2a4a13ec61706a2 0x8246dd8a6d061e 0x30141e2883c865f 0x23ea1d9c50b115e)))) (q (q (q (w 0xecc20c8035015a 0x1ddc4c980ff0c2e 0x2acc02340ad8c32 0x1cec07f8203015a) (w 0xd4413e824f0496 0x31c41e40ad916a 0x5c119822f115e 0x256c41e40c78f6a)) (q (w 0x8ac114827d915e 0x82c063873b0767 0x22d45fb8491015a 0x31e10583b2815b) (w 0x1cec119822f04f9 0x20f2063c20b018e 0x2714349427d9502 0x18643bb899304fa))) (q (q (w 0xa24146824f0406 0x185c1a8850b115e 0x9f606388b517ee 0x4cc5f18295072d) (w 0xafc15d85690baa 0x301403a833d169a 0x11c34985230cc2 0x42c09488ab1c12)) (q (w 0xd44101827104ee 0x9f406388b517ee 0x80e05688a90012 0x20f2138c3071c25) (w 0x33144598203178a 0x22543da83510c1e 0x22a413e861b116a 0x2a4c10440ad815a))))) (q (q (q (q (w 0x92c1978c188407 0x22d406380ad0e76 0x300c40240ad86a2 0x57a063c0d701de) (w 0x24d4436415f89da 0x22d41a88933018e 0x28cc0ac40c79152 0xd0c0328277873a)) (q (w 0x31c07b88b51b76 0xd4430d87811226 0x2b40048883024a 0x24d43dd8876815b) (w 0xd0a063c0d701ea 0x9de092835104ee 0x9f618f8cbb0c9d 0x21c4198832b09a2))) (q (q (w 0x24d42ab87ab10d6 0x9dc06b80f7018e 0x1e043bb89131222 0xd4413089330c36) (w 0x31e15280650182 0x32ec64b831f0c9d 0x205c13bceab0656 0x3d4261891111a2)) (q (w 0x5843bb80d701ee 0x22942af861b02b2 0x98415280c70faa 0x19409280c106a2) (w 0x23444a48816818f 0x157c0ac80f701ea 0x23fa14ac84d0faa 0x1ffc1ed83d905e2)))) (q (q (q (w 0x244c747886b106e 0x180c18f831d1252 0x186c19587750f02 0x54c1ce80d701ea) (w 0x31c14a89330686 0x494056835100ca 0x23dc1ce8968818f 0x23ac30988d109a2)) (q (w 0x1c9405683511276 0x186c3c089130eea 0x11a0a9c0c71b76 0x21fc14ac9d913c6) (w 0x36ec092835102a6 0x134413b4153818e 0x3dc07a88d1102e 0x22943ea80c101ae))) (q (q (w 0x337c2a9864e81ef 0xb1c1e942779536 0x7ec1a3856f0372 0x35446d82770472) (w 0x3bc07688d10d42 0x241a8833304c2 0x22943ea81250182 0x297c1278aa281ab)) (q (w 0x17a407942bf86a2 0xb1e13b81fb0c9e 0x205c15f88db0996 0x24d451480d50042) (w 0x54c07b829510fe 0x1dd43bb89291222 0x36ec3ea88a50c36 0x9840608125018e)))))) (q (q (q (q (q (w 0x31e05683510272 0x28a470c8021058d 0x1c9445287d5126a 0x109430d87751252) (w 0x11fc55640d58996 0x274c0238693087e 0xd413881d507fa 0x2a4402f822f00f2)) (q (w 0x21fc18c83870e82 0x4e4130884d01aa 0x186c3bf870306a2 0x3562658425102e) (w 0x58c0858af117f1 0x1942af8e0b01ef 0x3dc0ac415386a2 0x92c66340f786a2))) (q (q (w 0x54c07b805f0e82 0x132c43f81e506a2 0x3de30d87750e4a 0x22ec54d82d70add) (w 0x180c190822102a7 0x2a44195833103f2 0x1dd449488a501ae 0x6ac08e42958c36)) (q (w 0x3cc3458e6115e2 0x386401082110ca6 0xa5407b89351452 0x98421284cb01aa) (w 0x22943ea81390666 0x205c30d87750e4a 0x2540e18e1481ab 0x17c50c8e0b02b2)))) (q (q (q (w 0x4b44cd87411522 0xd4440b80d511b6 0x35630d87811226 0x1d04271899f004d) (w 0x9e1a8812d1336 0x157c1a889fb067d 0x18140fd832881ef 0x116c25982958ade)) (q (w 0xe7416680f70216 0x9840e189b707b6 0x1dd439288a50666 0x109430d87811226) (w 0xa5207bc4cb194e 0x116c63084b305ae 0xc7c0a942958e4a 0x56406b832b0c06))) (q (q (w 0x17c07b82950216 0xd441998261002e 0x186c3ba8929114a 0x3de2658ca7084a) (w 0xcaa0a9c3511335 0x12cc14a860501da 0x3dc3a081530216 0x236c21284cb194e)) (q (w 0x1dd439280d5004e 0xccc13088a50c36 0xcac0768294804f 0xfe42598605091e) (w 0x132c75787750e4a 0x9c465c40d5884a 0x70c0f789b1008e 0x13b4004835102c6))))) (q (q (q (q (w 0x1dd430d40f797ee 0x15d414ac92902a7 0x21cc53682391b4e 0xafe1a88603063a) (w 0xd44276818701ed 0x2314194820b17ee 0xafc19580d701de 0x61e271873e81ef)) (q (w 0x236207bc42f01ee 0x30144218da1178a 0x226c3e0861f0ad6 0xf0c4e981630986) (w 0x36e420c88c517ee 0x29943ae8df31b76 0x236c5188351078e 0xb1e30588d6857f))) (q (q (w 0x3dc16342bf857e 0xbc646d80091112 0x18e66080bd00c5 0x1d7415f880b05e2) (w 0x36ec59f8a650862 0x236c1a883c71462 0x36e407b880a857f 0x182c1be841911ae)) (q (w 0x28d446d80091112 0x68c47b4307885a 0xc3c42184691c62 0xcbe04c889b0f82) (w 0x2ab42988b110c91 0xca43c08913065e 0xd4446b861f1c92 0x5c46d80091112)))) (q (q (q (w 0x21cc18e823300be 0x1cc04789d3057e 0x28d446282f11016 0x58c30584c3085a) (w 0x202c4e98df31c16 0xd44047830705e2 0x1ce02f842d146a 0xa0a178c3511631)) (q (w 0x202c178824f17d2 0xd4430588d701ee 0x10b451a80091112 0x236c25e823300be) (w 0x31c163407380e6 0x2444480730eba 0xa82039c42d146a 0x331466d82091c2e))) (q (q (w 0x1cc125822b17ee 0x1ce15f88db06a2 0x1ac09a84310109 0x1172039c073010b) (w 0x1ac21880f789ea 0x130c2a488428467 0x2b54230830f11ae 0x8cc1298d650516)) (q (w 0x1ac03988d506a2 0x1682119c8db1b76 0x35c71742a1885a 0x186448288c4857f) (w 0x7bc0b184c309da 0x171416888d7057e 0x210c03288ab06a2 0xafe46d8dbb11aa))))))) (q (q (q (q (q (q (w 0xafa163c2d111ad 0xb1a15fc2a100e6 0x1bfc602875d018e 0x23403282a1057e) (w 0x22241a882331b76 0x582119c8db0012 0xb1e31282a183de 0x235c1a8875d024a)) (q (w 0x17046ad430780ca 0x191c46c847f0bb6 0x7bc19e8609155a 0xd41be88c5058e) (w 0xc1c330822f00ea 0x236c1a886ff061e 0x2aec455859111aa 0x19404688d71446))) (q (q (w 0x231431e84f8858f 0x604304860d0736 0x35c6408cca860f 0xb04304816311b2) (w 0x78439787470f1a 0x210c2e283071016 0x241a88065058e 0x164403988d511b6)) (q (w 0x236c6dd823311ae 0x11642438dba858f 0x1ac51188db09ea 0xb1c11986170a16) (w 0x1bfc3ae423380e6 0x2fdc6dd8cdb0cc2 0xcbe46d83511a7a 0x25aa119c23304a6)))) (q (q (q (w 0xe743e985db0262 0x23541298b3f0263 0x32e4421888900e6 0x171447780090466) (w 0x235416382331086 0x13b4254423380e6 0x238c0e689b0858f 0x182446b88e3060a)) (q (w 0x24444889b0f82 0x26b21bec07311aa 0xe5e2a585c10c56 0x21cc1cb837d11b1) (w 0x8cc1fe807311aa 0x369c403437d84a6 0x17042b087431252 0xdf431e838911b2))) (q (q (w 0x152c11c823307fa 0x235442188db04a6 0x13c420d437d80e6 0x58c60284510a16) (w 0xdf440589d305e2 0xd44138807304a6 0x236c5fb82330062 0x12f44e1437d9086)) (q (w 0xdf414186610d26 0xd445fb89c90022 0xdf6421823311b6 0x2c20f89870841) (w 0xdf41cdcdbb00ca 0x8cc03988db06a2 0x236c1a8839a86fb 0x235a1cdc23300e6))))) (q (q (q (q (w 0x23641118609137e 0xdf41fe807311aa 0x2f921d9c23304a6 0x1e341d9827b0dee) (w 0x15843a187471252 0x10cc20a88c50b8a 0x8e41be83fd1136 0x1cc46a82530a96)) (q (w 0x9ee119839b0022 0x202c4e982c102c5 0xc1e152850b060e 0x241a8827b057e) (w 0x93c1be82a500e6 0xc446d8bf704a6 0x9ee119839b0022 0x11440b184db0681))) (q (q (w 0x2fdc4e482890506 0x9ec69e80110062 0xafe119835111b6 0x2415f8cc5060d) (w 0xc4144837d00e6 0x2fdc11989c90022 0xd4446d827b1a7a 0xa2409883408513)) (q (w 0x2fdc4e4828305de 0xd441be827b1a7a 0x235446d80091112 0x12da098c23300e6) (w 0x24ec4214233939a 0x92c5368873065e 0x23541a888db0262 0x4c6538807380e6)))) (q (q (q (w 0x2cda13dc0650541 0x11c60e81bf085e 0x93c129827b133a 0x4b41a884e314be) (w 0xdba039c13100e6 0x4b616483690bfe 0x4c630185fb06d9 0x8f20b3c1670f7d)) (q (w 0xa265db823d8dda 0x142a150c6b50f09 0x301403a80bf090e 0xcf40998646857f) (w 0x23c39d88b50cc2 0x4941a8808d0dfe 0x121c2cd845e8593 0x31ec1058a0a860f))) (q (q (w 0x1834083432f99ea 0x17942ed810886d3 0x182423f88cf0c8e 0x1d4468833d017e) (w 0x37c41b480ff0cc2 0x1bfc187854b065e 0x109406b8125011a 0x12ac21883070592)) (q (w 0x1cc1a8827b02c6 0x191c2ed8c4486d3 0x19844648239067a 0xda447587530c1a) (w 0x23437f83070592 0xd4413d81250216 0xb2603984ab0862 0x4415fc30f057d)))))) (q (q (q (q (q (w 0x49404686ff0592 0x42164c35104f6 0x1bfc16482530cc2 0xd4413d8125011a) (w 0x1cc60b80ac8593 0x2edc58e8054860f 0x11fc37d8719088a 0x13142ee80bf08b6)) (q (w 0x311400b8075084a 0x23343b788b10916 0x165c18388a11c42 0xa0c14682390b32) (w 0x35c1648231026a 0x9ec0b1810b024a 0x264039813904c2 0xd4404686ff061e))) (q (q (w 0x2fc1fe8de28593 0x5443b780750072 0x23437f830f024a 0x33201cc4c306a2) (w 0x2edc202874502d2 0x35c43d8813093e 0xe40ac89db1b8a 0x1c042bb86030aa6)) (q (w 0x1ca42ee86fb0e32 0x2bc4622845b0e5a 0x2284261808d0dfe 0x1cc212848b0f9a) (w 0xc3c11882830472 0x142432c403986a2 0x89a0b4c557019b 0x1a3c355811d0002)))) (q (q (q (w 0x154c2ef86810cba 0x24a42bb857913ee 0x315402681ab0e32 0x35c43d881302d2) (w 0x42c0ac89db1b8a 0x8c414182390072 0x4e419982610aae 0x1bfc1878099054a)) (q (w 0x1f342618351011a 0x109447984ed119a 0x13d416088b100e6 0x8e406b8c7a8003) (w 0x1dbc0928d3d02b2 0x1cc00082bf11ce 0x23341a8808d0dfe 0xb0427a88b109da))) (q (q (w 0x94c69e89ea8003 0x616083510002 0x1dcc3ab839315b1 0x170406b80ef0a0a) (w 0x100c2d78a8b12f6 0x1d4c39d87690416 0x4d469e86610506 0x1bfc187807304a6)) (q (w 0x1d4a01cc351011a 0x8c406387691352 0xc3c33082830416 0x2b41a8808d0dfe) (w 0x42c5858158823b 0x8e42bb845b0c06 0x1dd4494811d02d3 0xe4056861f084a))))) (q (q (q (q (w 0x130c27684f50002 0x603983510592 0x2b4212835102d1 0x187c3ba892900e6) (w 0x2c6a01cc4c309ea 0x2e040138af1097a 0x1dd43928039018e 0xd44056861f084a)) (q (w 0x13b4261800100e6 0xe744b6402789ea 0x11c177812907b2 0x28a410582710506) (w 0x1e044898dbb10fe 0x9c1298cc70c3e 0x9e00083510986 0x1bfc138822f0021))) (q (q (w 0x5843108125008e 0x9e0008351004e 0x9c41178dbb0e81 0x49409480470dfe) (w 0x14d419f403986a2 0x58416088f3097a 0xd4400080270072 0x12f469e87408003)) (q (w 0x93c37f8039067e 0xd440238271045e 0x600081ef13f6 0xb940b084231d01) (w 0x9e0238db503de 0x14a401cc4f30a7d 0x36ec0328000815b 0x6055888f11e6)))) (q (q (q (w 0x31e47981ef1b75 0x36da000c001105d 0x47627784151726 0xb94018c03102c5) (w 0x10c427a8dbb03de 0x1cc2558351164e 0x2dfa0b4c05f11e6 0x1c9c488804d0a0a)) (q (w 0x109413d810b15e2 0x197215fc4c503de 0x154c09885df1316 0x116c2bb85790356) (w 0x315438c82af1252 0x3434066848b093a 0xd1443d839d0472 0xafc0a889db0686))) (q (q (w 0x370c6008813098a 0xd443e688a101ae 0x5c006884911e6 0x33603984250132) (w 0x23c401a80b10159 0x13424f850907fa 0x2c72098c48b01de 0xff421f8a1d0902)) (q (w 0x239c09888131b72 0x5c41788a11502 0x1a1c380897f084a 0x1c9c39489111326) (w 0x13b408588cd15e2 0x3340b181590986 0x212447983510272 0x22c4039842500be)))))))) (q (q (q (q (q (q (q (w 0x7bc417800102d2 0x23342768db6819b 0x35c6ca413186a2 0x4c4248841b006a) (w 0xa0c47380b9015e 0xd440668253146a 0x10b4458805f1092 0x1cc255800102d2)) (q (w 0x32344da40b9905e 0x22c4473850b0b8a 0x23cc05c8dba819b 0x4940af40b9905e) (w 0xd44125876f1802 0x23344798dbb00ca 0x54630a876e8263 0x33140988d3d14da))) (q (q (w 0x36ca098c8f306a2 0x204c20484751aae 0x35c07880ef0f5a 0x19a404c88a11a1a) (w 0x1d3436382ab0e96 0x57e2e282231502 0xd444998ea114d9 0x57c066416991e6)) (q (w 0x19417e83510aae 0x4c424588f31b76 0x2ac447816910f6 0x3062066c0731092) (w 0x5a4479824b0406 0x2a84261827a8407 0x1964245862b0a12 0x371440980ef057f)))) (q (q (q (w 0x334101876f024a 0x36ec032835100e6 0x5a443d813111e6 0x94c69e8150819b) (w 0x2e46628169019a 0x441788f306a2 0x3363088bec8173 0x2a0a098c62b1a3d)) (q (w 0x14fc466847f0b96 0xbf40f7851b0c22 0x22c442485c5111e 0x23c410580cd11ce) (w 0x223c43d82fd0262 0x33642488e70b8a 0x4c63088b211409 0x359409885190a7d))) (q (q (w 0x190c066858f131e 0x1f4c2ed835114ca 0x1cc2558dbb1b96 0x4c605588f30496) (w 0x35c0c184ff1025 0x18ac4fb86230d8a 0x2bc09888f1072a 0x3342c7828b131e)) (q (w 0x12ac3e985db0c86 0x19410582fd00e6 0x171443d831d1b76 0x92c4248dcb11ce) (w 0x23cc1a88a65073a 0x2652057c0ab111e 0x33626185c51496 0x22c44bb848b02bd))))) (q (q (q (q (w 0x58a066c2fd019a 0x343406b80cd03de 0x1cc4cd810b015e 0x36ec032887b06a2) (w 0x239c055888f11e6 0x1cc2057c8491b96 0xaac24d829308ea 0x1b1c334862f054e)) (q (w 0x13fc3a6874b072a 0x122c54184030302 0x13b445888cd17da 0x31c0b184c3140a) (w 0x2bc3b7802b005e 0x22846e588e70b8a 0xbf403984ab06a2 0x212443d80b90416))) (q (q (w 0x23cc6dd80650002 0xae41780ab111e 0x4c0058557046d 0x233406b82be8017) (w 0x7bc13d84ed02b2 0x4946e288130016 0x36ec032802b0026 0x2e4479835100e6)) (q (w 0x2e000882f10f6 0x171449580f71161 0x9d401988e70862 0x372c11c825304e6) (w 0x2c4998a6d02d2 0x12ac1a880b90416 0x212441788f300e6 0x66447940018002)))) (q (q (q (w 0x94c61783408017 0x2b72009c82f0696 0xd2c1dd8b2f0f9e 0xd2c129858f1306) (w 0x4c005888e8057 0x1fca009c0010fe6 0x644780010016 0x41858b8711e5)) (q (w 0xe62005c013105e 0x4e1f883eb03d6 0x36a2017c1f307e1 0xce4178001185e) (w 0xbe017808707e1 0x93c1a588f3077a 0x20bc00580010066 0x24a44bf88dc8003))) (q (q (w 0x33d407881fb0902 0x2af44da8c770e86 0x152c2e08eb90582 0x1e8c005c4c5084a) (w 0x2104719835d1076 0x211c4e6883d0c1a 0xce304884b0c16 0x10bc01988fd1085)) (q (w 0x21341ae82db139a 0x182c42440339092 0xcc06d8818810f 0x1f7404388471096) (w 0x246a019c8490c12 0x212401981390152 0x18345cc8840810f 0x2ae42388490066)))))) (q (q (q (q (q (w 0x182c4208c87108d 0x206401988490c1a 0x21c1ac834f106a 0x182c05540879092) (w 0x21045cc80328157 0x212419d883d09d6 0x362439a40af908e 0xcec41e85550066)) (q (w 0x210c27588410916 0x35f205cc84909c2 0x2e441a80898112 0x211c2e080af1032) (w 0x20f426180330f46 0x13ac420848b0676 0x182c42484e11086 0x2ac42440af9092))) (q (q (w 0x210c47e884c8157 0x183442080eb186e 0x211c2c88a850066 0x189c05588190b2e) (w 0x2ae4248087015e 0x18344208d71148d 0x2ac41e859b0b2a 0xcc04380af0c4e)) (q (w 0x182442540339092 0x2b22019c8490066 0x18640194087847e 0x2be536884c8157) (w 0x81a05cc58f0499 0x184c42340c7878e 0x3de30d8032819b 0x211c07b8b69117d)))) (q (q (q (w 0x3de41b883b0c26 0x4c641d87a30029 0x192207bc0f71095 0x195c09641518a52) (w 0xf6c1ec81cf104a 0xcac06c80e71246 0x2ecc3ba82af063a 0x4b630e87811226)) (q (w 0x221207bc61101ed 0x1ba413b41598742 0xca0b4ce1902bf 0x60e41b862b1b02) (w 0x1c94494802102d1 0xcac21287750652 0x10b42658a350c3a 0x60c4238533107a))) (q (q (w 0x1cc25586111096 0x20ec3d180f70fba 0x20dc18e88190066 0x3924078815e81ef) (w 0xca43ba8929126a 0x20f42168a351d5e 0x20dc18e883b0f46 0x206405480730956)) (q (w 0x211c01980f71082 0x1cc2558847010a 0x3dc42088190152 0x1e142048eac82bf) (w 0x152c32f86550c5a 0x24444c98b271c92 0x1dd43bb820b0426 0x20ec3d1861f0652))))) (q (q (q (q (w 0x131c18e848b1c8e 0x5a601980a900e6 0x26dc70481a503a1 0x26470582ef0216) (w 0x94c6dd8bf70506 0x17a410587fb0d4a 0xca406b80ef08ae 0x38cc4be8e490c3e)) (q (w 0x57c2ab8169107a 0xd4403984c70916 0x2104054801f109a 0x1e8c41b831d01ee) (w 0x206441c80331076 0x57e12980ae81ef 0x8e4057416986a2 0x3dc0198169036e))) (q (q (w 0x5a640c807306a2 0x24a42918ec90ae9 0x21043ba84c71c12 0x42c39e811d0c36) (w 0x36ec4ed8a650472 0x3dc49983c714da 0x5a441e806b06a2 0x12ac218854b0066)) (q (w 0x386a08ec81900e6 0x2e2418f8321153e 0x21320b4c329194a 0xd4407b815f023a) (w 0x1a24636411d9032 0x16341298d3d198e 0xd44057415f86a2 0xc1a057c81901ee)))) (q (q (q (w 0x276c39e810b00c6 0xd4401989331b76 0x474423815f0862 0x8e403984ab01ee) (w 0x213440c80af0496 0x2be309884080c7 0x91207bc0630152 0x4762b9857705ae)) (q (w 0x60e16c82cf07b1 0x1f7441c81310065 0x10cc07b884700c6 0x69630888408263) (w 0x18c05481311096 0x18c05481a48263 0x8e440382528153 0x84c42b8560836f))) (q (q (w 0x250c0e7c5c10bf6 0x212c5cf8b91152e 0x1ddc4c9892f0152 0x211c098883d14ba) (w 0x1e8c03187dd01ee 0xb5425740638066 0x2d8c0d1809f0153 0x2f1c5658c7312be)) (q (w 0x1e0448986bb17a6 0xcc19987a30c36 0x15a07bc0631072 0x1bcc56b86751722) (w 0x11c421d840f0dde 0x9a42f885f7041a 0x4c654f82d505b2 0x1b24351813f03a1))))))) (q (q (q (q (q (q (w 0x4c432e867b1bf2 0x68c3be870d0d76 0x244c4af809f16c6 0x22f2098c61b0f02) (w 0x1974647813f01ba 0x68c1798a29126a 0x244c4af809f16c6 0x20e4031861b0f02)) (q (w 0x3763d1883b0066 0x323c057ce49015d 0x285209fc83b0f46 0x744309884101de) (w 0x211c21e813f0d4a 0x3dc09887771222 0x1c3416c85f71076 0x12bc16a82690efa))) (q (q (w 0x68c19987a301ba 0x244c5b1895f013e 0x186c3c086bb178e 0x4c603180331072) (w 0x15c33780af0ca5 0x3dc423883b0262 0xb54134820d1782 0x1e8c06e84af0d76)) (q (w 0x257c04f81a30666 0x2f1c3c0891316c6 0xcc41c80630c36 0x14c32987128263) (w 0x2f0410681311722 0x12bc16a82d904d2 0xccc41d87a301ba 0x1df438686bb178e)))) (q (q (q (w 0x257c04f8b630346 0x20e430d87811226 0x211a06ec0630066 0x1102057c0f7015e) (w 0x16cc2b8856d07fa 0x29c4cc84fd0bee 0x1abc33e88790492 0x10cc05786531232)) (q (w 0xccc30b883b0f46 0x1c0c07b884704c2 0x68c3be870d0efe 0x9b416a8bdf12be) (w 0x86c105891316c6 0x1aec5e380dd04de 0xcc41c861b0f02 0x1ea41d740af80c6))) (q (q (w 0x194c30786db1096 0x1fec4d188411c92 0x68c41d87a3039a 0x1e044898b6312be) (w 0x20f454680330c36 0x20ec3d187dd015e 0x68c07b88470666 0x9b416a8bdf12be)) (q (w 0x9bc10d891316c6 0x1e0435d8bc701ba 0x18c01988390c36 0x3de5fa8824815f) (w 0x2f7c16a821b015e 0x68c06e826d04de 0x20ec3d1895f16c6 0x1e0435d8913178e))))) (q (q (q (q (w 0xcc41c80630c36 0x37e4637878280c7 0x14a451740af9a8e 0x28a2031c06301bb) (w 0x11b422341319d36 0x18c426413f88e2 0x9c49c816280c7 0x122c27a808f00ce)) (q (w 0x80e0d48770804f 0x81e03189151069 0x34d211bc52d13f1 0x84135424d864a) (w 0x18a43c140198032 0x186c0bf877684e7 0xcc41d87a304eb 0x26da145c063106a))) (q (q (w 0x20e44158dc91cf2 0x18ac31888370706 0x1e2c56486830352 0x31bc45b81fb0402) (w 0x244c497870d0652 0x1e043bb877d124a 0x20ec3d1861d0eea 0x18c41a80330636)) (q (w 0x1fec06f80f101d6 0x141c103849301de 0x47c54d858c857f 0x1bc4346856d081e) (w 0x22dc3c1884703f6 0x352c1fe85b30b82 0x2bd431d85fb0c52 0x24bc194820b15d2)))) (q (q (q (w 0x1dd43bb89251252 0xa2c40c82bf0156 0xcc18d883b0f46 0x37c0788063106a) (w 0x47a055c20701d6 0x7ec13982770d1a 0x1e8c3278d4b15d2 0x3c4075831b1076)) (q (w 0x24a4492820701be 0x18743bb892f0eea 0xa2e0198063106a 0x42c41e84f502b5) (w 0x1cf45648a9b00be 0x5d40fc81fb023e 0x20dc45b83290d1a 0x1a0c315862904e6))) (q (q (w 0x141c0f28745032a 0x20ec3d185050926 0x18c41a831b01ae 0x3ac3ee80df01e2) (w 0x24943bb80ef0ff6 0x103a15fc7751252 0x352c63782c992ce 0x3c441d828b15ea)) (q (w 0x18743bb892f040e 0xca431d85c10066 0x2ac103831b057e 0x20d430e8777125e) (w 0xa2e130803300c6 0x1efc04c8237008d 0x28641ab88391b92 0x18ac41b84bf0e7a)))))) (q (q (q (q (q (w 0x38fc2f1868313a6 0x16341ce81a90216 0x1a34423878b1592 0x7e410981fb0402) (w 0x352c63788b70f06 0x20d418d883b0f46 0x1f7406f80f100c6 0x24bc07787fb01d6)) (q (w 0x81c18d828b0652 0x1dd449287770156 0x20d430e87811226 0x20d2055c03300c6) (w 0x20ec3d1806302fe 0x2064019861d0eee 0x31bc46e40ab8156 0x2ac42642079a96))) (q (q (w 0x8de24986548157 0xa2e01984d10155 0x2de415fc5110a79 0x10bc28f8dcd0b3a) (w 0x130c219851f0972 0x132c42184d70fba 0xa2e14588410066 0xb3e0318b031069)) (q (w 0x212a145c28b1099 0xa2e14582db8c22 0xff475c85fb1479 0x1ddc4c982cf0952) (w 0x211c308884b0c3e 0x184c26e828b0066 0x3ae41fe82c6860f 0x9445e642c78a96)))) (q (q (q (w 0x185c2c085870b4a 0x13b40198063106a 0x16745bc8536864b 0x176c2f7847f109a) (w 0xff475c8603064a 0x170416384ed0952 0x10cc183842d108e 0x264c3ba8925059e)) (q (w 0x18643be870d0eee 0xcc14586111096 0x2e440e742c78c26 0x17042fe8a97156e) (w 0x24bc4c9828b0f46 0x184c4238a5d0eee 0x212c01982c70fba 0x105403d41cf8c22))) (q (q (w 0xb1c2548193107a 0x2d0c28e807b81fa 0x13b40ae816300c6 0xda145c1e301fa) (w 0x1ec41e844b0a02 0x13b40b182c70952 0x147414581e301fa 0x1ee4968ac8806f)) (q (w 0x5a2145c23f0c36 0x186c167c7771326 0x2d2c01984910f46 0x12a441e8413108e) (w 0x13b407e851d058e 0xde01b83571032 0x20d441d87a30a25 0x2212163c03300c6))))) (q (q (q (q (w 0x229c6248dc9074e 0x2d443fd43079226 0xcee34c8d28864b 0xcda1b4ce3904d9) (w 0x1a64192436f874e 0x20dc03188350676 0x211a0d2c1a5058e 0x183c2ec43258c1e)) (q (w 0x14a468041a5834a 0x1fec42685150677 0x20d441d87a3121e 0x212c163883700c6) (w 0x696019861b034a 0x31e2163cb970769 0x17043bb890b1326 0xe561fe837d8c36))) (q (q (w 0x3320e7c1cf1079 0x1414066c63b0b82 0x186c3bb892f039e 0x73e308884b0066) (w 0x22dc01b80d90fb9 0xdf410987fb08de 0x1e8c30988470322 0x10cc0d288391076)) (q (w 0xcac1948021039e 0x1ddc4978c6f0636 0xcc03188350c3a 0x18743bb892f019a) (w 0x35d431d40378066 0x35c49785c106fa 0x33630d89150eee 0xdc2618613108e)))) (q (q (q (w 0xb6c03188350066 0x73e27a8ab0806f 0x135428f84790fb9 0xcc0c680ab0986) (w 0xdc42081a51072 0x35ac041837a85b7 0x20e41cdc4df0a3e 0x2ccc19243b3834a)) (q (w 0x1f72192c063106a 0x183c6238847037a 0xdc42081a51072 0x1c2419288190066) (w 0x20646b583c10f9e 0x212c1d9883d064a 0x21040d2883905b6 0x21340318835006e))) (q (q (w 0xd5c51087dc837b 0xc2c18986d90126 0x2ccc40c83910636 0x20e4426860f108e) (w 0x20d4055884b034a 0x6f442184c700c6 0x24e01980371082 0x24c6238c4f0fb9)) (q (w 0x183c4238b331032 0x2ac4258063106a 0xcc0de8843098e 0x69441c80371082) (w 0x20d401b88410e12 0x2ce4512403380c6 0x18e26c8be0806f 0x244426b80eb14c5))))))))) (q (q (q (q (q (q (q (q (w 0x2174049ca5d0eee 0x120c2fc40ab89ae 0x6f60008862834b 0x290216dc6131119) (w 0x2f1473f431383b2 0x91616a8244864b 0x14422280a70295 0x1dfc38187810cd6)) (q (w 0xe041c7887c8767 0xf8e5b48dfe8777 0x24ec019838f141d 0x2b4c42283f2880b) (w 0xd5c49d8033061a 0x2ac30888088837 0x1ddc48888030f36 0xe6c405441f8c36))) (q (q (w 0x107c4028147022a 0x186c3c084d50cd6 0x163c143441f81d6 0xcd404c8239115a) (w 0x20141f7839d06f6 0x82c20f80ab0386 0xc34308880919f2 0x1e6c49d87d70066)) (q (w 0x244449283231006 0x205c20d87d90eee 0x10143fe861b0eea 0xfcc1e087ce880b) (w 0x1014407441b87da 0xe3c49d8032880b 0x10164078405083f 0x20543158d81101d)))) (q (q (q (w 0x27d420d4405880a 0x10861ac88170e9e 0x205c2a28edb13e1 0x2c6bc8cc8887b) (w 0x313c20187d90582 0x2014217860d1012 0xd64401879b1436 0x100c204886e888b)) (q (w 0x111421044098a96 0x112e62787d8888b 0x1644306880905a2 0xd6421e87fd088a) (w 0xe64152830d102e 0x10861b3862f0842 0x205221ec38f0065 0x203c21084458c12))) (q (q (w 0xfaa202c4051026 0x106c46f83bf0616 0xbac099430b86ae 0x108637b865c8837) (w 0x1922228c38113bd 0x116629482c7858e 0xc2234c3c906ed 0x117c4c8845d0176)) (q (w 0x126c0c48d3e8063 0x2ee262848b0806 0x1bf20c4c3810065 0x24a44ac894b0aa6) (w 0x39821c0c23f124a 0x109439289291842 0x11b6382803288bb 0xf7a23cc5db19dd))))) (q (q (q (q (w 0x172417e890f1cf2 0x244c0fa877d0e1a 0x2fac017448f8f02 0x12760cc87da805f) (w 0x17ca118c2310065 0x177c3888e7317a2 0x158437e8ad705ea 0x43401d85c1041e)) (q (w 0x8fc57f8aef0a96 0x1fb400f88c4821b 0x12ce00f87f0894b 0x3e608080f90ea5) (w 0xb220d9c51f0365 0x1db431484710046 0x24bc574863b15e6 0x12fc1e5857e8047))) (q (q (w 0x2a1c22e87428593 0x13760d5823c88e3 0x2ea2238c54b08e1 0x562278c53d0a76) (w 0xe3c1f741598f62 0x29a44f882ef0066 0xd2411c82eb18e6 0x1c9435d8a1f0216)) (q (w 0x1f6c30f87750f02 0xef44d2860f0fe2 0x2c8c3f68a2f0a46 0x18243f987f71b3a) (w 0xba175c6110fd6 0xef4175834b198a 0x6dc5c742eb8fee 0x176c3f68b231c12)))) (q (q (q (w 0x19243238d6b0a46 0x13e630d87751252 0x146c189807714dd 0x1f843ec89350726) (w 0x12f41e683c7114e 0x1fdc3cb87e5073a 0x1ddc4c983c50066 0x18243f9861b0f02)) (q (w 0xd945e48e0889fb 0x13e429187ed1646 0x1fdc27e86491ad6 0x18443f582eb0fc6) (w 0x18243f9860f0fe2 0x1f6428d833a85d7 0x1fdc3c087e1060e 0x1e5c3f2861b0a26))) (q (q (w 0x18243f9860f0fe2 0x13e624384fa8677 0x12ac27980ad0a76 0x27c41bd86110c12) (w 0x14a4324864505da 0xe21bdc33b0fc6 0x108c201843f08fe 0x12ec26087e70986)) (q (w 0x42c1bd87ed0736 0xbb41ce89f1066e 0x1c0c29486450c92 0x1fac3ba877f124a) (w 0xc6c30787f10c22 0x1f9a01cc33b0fc6 0x187c59184d10736 0x1fcc30887eb0072)))))) (q (q (q (q (q (w 0xe619d87e30c12 0x1fda19dc5270a79 0xe617587df0072 0x30f2175c2951c79) (w 0x974136437b849a 0x130601c87f4887f 0x64126c24d01e5 0x18dc28388dc89f7)) (q (w 0x31bc2fd855301e6 0x1aec49789590032 0x1e043bb80c31252 0x186c145832b0eea) (w 0x1e5c3f2831b047e 0x2ba00cc0390fea 0x186c3bb84fd925e 0x1e5c3f280190a37))) (q (q (w 0x1bd200cc0390fea 0x2ca2298ce731782 0x232229ac9290eea 0xe6c5f945438c22) (w 0x135430888c511a2 0x151430888868a8b 0xbd4210454589aa 0xfc29884270222)) (q (w 0x25642bc894b0aa6 0x24944948d2d1cc6 0x1efa210c23f15de 0x184c46745318902) (w 0x9429884468aab 0x39cc52482f50702 0x4442a884d700a6 0x256457784210076)))) (q (q (q (w 0x1aec381894b1cc6 0x1e043bf89251252 0x6411f861b0eea 0x14d454a894a8223) (w 0x44411f8115099e 0x251401940198032 0x86c4d54111871e 0x54e49281528703)) (q (w 0xa560a982951925 0xca448a821b06f5 0x464647437b8636 0xc0c32e826b1cc6) (w 0xa540a9894b0352 0x1e0435d826d05ea 0x1dd44948579007e 0x24521c7c23f0c36))) (q (q (w 0x1a3c1c7811f0186 0x2564301826d11a6 0x54c4a581a9007e 0x1aec3ba89290af2) (w 0x4e414a861b0f02 0x26aa1c7c019047e 0x1c3421b85f704ce 0x3552210c61b0efa)) (q (w 0x395c1b445318606 0x17dc2e38437090a 0x241a29ac5310be2 0x11ae2f6848508d6) (w 0x11ac2f785c71181 0x15447318427095a 0x1a1438b86f912b2 0x1e0435d853505ea))))) (q (q (q (q (w 0x15e401f80190272 0x6a43be870d0a62 0x186c3ba89291296 0x11ae14a8153047e) (w 0x109408f80c30841 0x14d4469868f08d6 0x180c01f81a9071e 0x1c344ac85791296)) (q (w 0x1e043be89290d76 0x186c0a982950eea 0xe3e00c8139047e 0xa52210cdab11b1) (w 0x640f882ef1676 0x11ac51483ba88d7 0x11ae17d8033071e 0x99c2358a2d1121))) (q (q (w 0x99e175838f0602 0x11ae333877d0c35 0x10dc1b48e571d05 0x1c342bc85310bee) (w 0x186c3ba877d1252 0x6409c823f04ce 0x323c32e426788d6 0x252c01f81a90232)) (q (w 0x1dd44948e630af2 0xc0c135829502a6 0x99c136842105ea 0xe3c175846b047e) (w 0x33c0b1403f8c36 0x154c1bd41a982c2 0x1dd44948e6312b2 0xccc0a9861b17de)))) (q (q (q (w 0xfc2558139047e 0xca200cc31b0032 0xfe18d837b041a 0x1ea20a9c39f1125) (w 0x2ef4191892517de 0x99e199862b0eea 0x9ae3ec81151015 0x1784135838d13d9)) (q (w 0xa56325851f0a5a 0x221c44484d91ba9 0xa546a387be85d7 0x42c08a8aef05d6) (w 0xa52175cd2b0066 0xcc17587e3015e 0x176c11f85dd1a56 0x1ddc49787810d76))) (q (q (w 0xe745f78b450c7e 0x249419c8a590756 0x1dd45de823f0646 0x23aa14ac3330c56) (w 0x234408682eb8c26 0x1aec00c82950fee 0x1c343bb89930f02 0x249411f83390efa)) (q (w 0x18ac3ba8bbd0646 0x932086c2670666 0x24d4514821b041a 0xccc3ba892517de) (w 0x43405781390646 0x24bc3158bbd04ce 0x24945f7823f0eee 0x2be19183330eea))))))) (q (q (q (q (q (q (w 0x29641ce8b9b0031 0x4361918775124a 0x29ea126cdaf11e9 0x13b41d4815b0092) (w 0x44445188cf1bf2 0x192c29685e107de 0xc8c11f81f1049a 0x1a644a88033073a)) (q (w 0x221c30888908223 0x245434c80d70222 0x1e0435d80190bb6 0xccc5f78a590c7e) (w 0x1dd449283390216 0x446057823f0646 0x9361ce864702a5 0x183c1778c7311d5))) (q (q (w 0x23d440b839107de 0x44412681f1021a 0x1e0435d80190bb6 0x1dd44928a59073a) (w 0x436057823f0646 0x23d4088c611179d 0x44409d87f4849b 0x434126864b0a3e)) (q (w 0x642ed8261015e 0xe7411f833906ce 0xc8c3ba892514b2 0x237438540af8c36) (w 0x1f5454f846f0426 0xdf40c8863b149a 0x207a086c5c1173e 0xca088c85100e6)))) (q (q (q (w 0xb643c5413b8576 0xdc5c1424d85ae 0x99e14d8032806f 0x19542dd85cd0919) (w 0x894315831d130a 0x1c743c687190426 0xa542ad8984852b 0xb04244800e852b)) (q (w 0x1e3414a89f6801f 0x18ac28484a30e3a 0xa6e2c28032852b 0x6b411e42bb929e) (w 0x13cc0d942f59116 0x39607289148367 0x22a1b4c4e30a79 0xca045c39d147e))) (q (q (w 0x10c30d40918122 0xdee3bd85588087 0x25a1c7c09d005d 0xe1c01940978a32) (w 0xe361c68032870f 0xca188c3110065 0x8d4019430f861e 0x8a61148032846b)) (q (w 0xca117c22f0065 0xa941cc43898712 0xb1616280328733 0xca102c2050065) (w 0xe4c019430d861a 0xa7614e80328727 0xca03cc0790065 0xae401943098612))))) (q (q (q (q (w 0xa6614c80328573 0xca03ac0750065 0x2834019407780ee 0xeae4ff80328753) (w 0xca210cad90065 0x69c019443795ca 0xc6618c8032834f 0x2f1a235c5e10065)) (q (w 0x30140194485854a 0xc561528314891b 0xca251c6610065 0x33fc01944ad9412) (w 0x14d64f380328a63 0xca2acc57f0065 0x38b4019455b9c2e 0x15a671b80328abf))) (q (q (w 0xca2b5cd0b0065 0x39140194285850a 0x15e637f80328ae3 0xca2bfc9d50065) (w 0x2bf4019445188a2 0x161636780328b03 0xca2cac5a30065 0x1a4c01942b18562)) (q (w 0x166e1528cb68b2f 0xc5a15ec2bd0065 0x4bc0194317854a 0x16864e38032825f) (w 0xca2d1c9cf0065 0x275c01945a596d6 0x9c613880328b77 0x4a1ddc3bb0065)))) (q (q (q (w 0xb240194013854a 0xa96259888c8067 0x3a620580e914fd 0x1f7a152c2a51191) (w 0xb264288859003e 0xa52205ca5d0fc5 0x122c044429581de 0xb0467a4089899a)) (q (w 0xde406980c68967 0x1f9c00f88a8818f 0x14741898536899b 0x1fd400f88ce8b97) (w 0xdbe08d836e8b9b 0x1f4446c808910c9 0x16ec43f45d58fea 0xcc449a82150bb3))) (q (q (w 0x21fc0d788668bbb 0x17860718b69122a 0x14d46e18adf0ad1 0x8042a6864e8ad3) (w 0x168c2e284708bc7 0x98c170880b1012 0xbc1c78d6b0c1a 0x10143ff8817076e)) (q (w 0x182c4078a1b100a 0x2c47e880a805f 0x100c40a8a850b22 0x201440486090c4e) (w 0x1e6c50d860d0582 0x1f64305880f1006 0x200430b8817158a 0x115c32e400b805e)))))) (q (q (q (q (q (w 0x20045628816805f 0x2c1ae83590fb2 0x182c407400b8c2e 0x1fe406d881484c7) (w 0xbb45bc400b8016 0x18bc0058262871f 0x1e7467c400b888a 0x205c31e87ff063a)) (q (w 0x1ddc4c98b55087a 0x204c40784d50c3e 0xfaa131c2610016 0x11b446f83b90612) (w 0x2d521dcc34d087a 0x98c3ec83b9137a 0x98e0058813101e 0x87400c8927144d))) (q (q (w 0x1e043bb86bb1326 0x204c13187fd0c36 0x112a131c80f0016 0x6bc3fe8445806e) (w 0x1fe420287f90ffe 0x2d243fe426384c6 0x1dd4492839d0762 0xec600588130c36)) (q (w 0x17e2131c60f04c5 0x26402a40a5814a 0x11fc24483ff088e 0x2b5c33680ad116e) (w 0x1fe4185881680ab 0x118c1b389510732 0x1fe2056c491063a 0x243414d88e5041a)))) (q (q (q (w 0x1ddc49788030f36 0x24d40788a290c56 0x2b400588130c36 0x124418e846303e2) (w 0xeb2056c263102a 0x2d24126803f0236 0x6600c823f010e 0x333c1a682e314d9)) (q (w 0xca464786dc807f 0xfc3fe831b0032 0xf54401879b0fb2 0x204c30d8775124a) (w 0x205c3fc87ff0016 0x1ff46b580c68033 0x392400c8139189e 0x1ffc40b87f90762))) (q (q (w 0x2b43ff8189015a 0xeac13587fc8033 0x205c1db89f11ad6 0x51c05687ff0312) (w 0x1e0433581c309aa 0x7c43ec80eb0c36 0x204c13188150536 0x186c5e280190016)) (q (w 0x2c40988030f36 0x8da00cc263102a 0x392448a803f8e8a 0x1ddc4888cbb0636) (w 0x204c3cd861d0eea 0x2b631885070016 0x287c291841b0c99 0x276c53b810b1016))))) (q (q (q (q (w 0xf1c00f87d914da 0x18743ba8725102e 0x2c40980191002 0x237445e8bde818f) (w 0x16dc5dc8301158e 0x1dd4494801f16c6 0x32ec3a286bb1226 0x392428387771222)) (q (w 0xd443fc861d0f02 0x1f64401879b018e 0x20040058813003e 0x2b605687fd0032) (w 0x1dd406f80f1007d 0x141c18e861d0656 0x18c405687ff007f 0x2b63cd800b1026))) (q (q (w 0x1ff2063cbc50c39 0x1fe454d811f00e6 0x22dc647868d03f6 0x8c13989251252) (w 0x1ddc2ff85fb0652 0x171c2db80f10eea 0x392430e8ae90b82 0x200c3cd80ad15d6)) (q (w 0x64400801f0fb2 0x1b82011c00b1026 0x2012056c301191e 0x130c28f84d1058e) (w 0x8c263880b102e 0x7c3ec800b1026 0x204a131c0191002 0x98c3ff800b0e1e)))) (q (q (q (w 0x18a411e40238046 0x18ec31a81ab0a0e 0x1c944978e6115e2 0x381430c87750eee) (w 0x131c0118803100a 0x17e211ec00b1026 0x166422f847f1056 0x8f421884f500d6)) (q (w 0x2b2408f811b0956 0x1dd4492801f0fb2 0x203c346877d0e1a 0x3c411381fb0ff2) (w 0x115c3558c8f0656 0x392431d850704e6 0xca43cd8803178a 0x1ddc49786350bfe))) (q (q (w 0x64400861b0046 0x9a131c00b1026 0x36ec5bc823d011a 0x1ff41a883c300e6) (w 0x125c64787f904c6 0x17fc139832b0652 0x18ec31a87ff0a0e 0x24444978e49121a)) (q (w 0x205c3ba87770e4a 0x200c3cd80230c36 0x7c3ec800b1026 0xa22011c0191002) (w 0x6ac2a985510cc6 0x38140d8845d15e2 0x1c94401879b100a 0x186c3bb89110eea)))))))) (q (q (q (q (w 0x2c40984c7102e 0x1f643fe80730916 0x8f600c8801003e 0xf0c138820b08c9) (w 0x9e013804684c7 0x15241318b790c42 0x13d40358973101e 0x12ac2638431047a)) (q (w 0x7c3ec835100e6 0x1dd439284910ffa 0x200430d87771222 0x8f600588130032) (w 0x24443ba8725004d 0x70c5dc40278eee 0x542131c00b1026 0x1c1c29b426b879a))) (q (q (w 0x11c6da848705ca 0x131c245826304d6 0x13d45d3880b0862 0x7c3ec800b1026) (w 0x64400881703b6 0x154c331832a83b7 0x117457881ab0c06 0x202c2458e050362)) (q (w 0x201421784d1030e 0x1e6c11e87f903b6 0x1ff400f87d91006 0x24443ba8725102e) (w 0x64400861b0eee 0xca20c3c00b1026 0x28e20d5c20d063e 0xe244fe41b18046)))) (q (q (q (w 0x144c48e87ff073a 0x2c40988030f36 0xc6c0d8880f1282 0x644008817030e) (w 0x1fe200cc023102a 0x183c4078bd3080a 0xc3c14140238ffe 0x94c1a88dbb17ee)) (q (w 0x91c16583d8830f 0x61c3fe839f066a 0x82c10980070d66 0x391c5148e490ff2) (w 0x24944898bd31276 0x205c30d87750f02 0x8c400801f0fb2 0x1e6c307880f063a))) (w 0x6400588131006 0x183c40740078ffe 0x1c22288008047 0x1878ff2)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351723749416),(3,1139512970775797788),(4,106115154387097),(5,16711385116),(7,9187478457786534404240),(8,10872832132),(9,76169447934720286024663085),(10,309521583553955009608062017542),(12,85768819875868),(15,5704785945),(17,139098690715676),(19,62643946521309023130190055091924033621),(20,125357748953225),(21,905329640255856742),(22,125357748953229),(23,250083836908937561372379709446),(24,38552236802006370351273850346902003848),(25,5172479970909649515673737965494316),(27,1139516821147558041),(28,16979787800),(31,2535603294399850927285348061372422),(32,36573990994972750305927209),(33,309521583812182398993575419910),(34,113945870639597076103798790),(35,11678236816),(38,12544200349122673844244),(42,16472678288441680178907023888631142983310676727230996620034052),(43,9740205143287027277828),(44,7933005282983690838118),(46,9408974450673028759577),(49,14430150806),(55,11068393247788337758237),(57,100616656592982),(58,79724056453164),(59,86321394720812),(60,86321126219820),(61,207261633134614),(63,102261359853597),(65,999917878022512785),(66,8449572666592432824473),(67,1396172513025007638),(68,30528587061584316315410438),(69,51511499814668610936823141330244018180),(72,869297544768987180),(73,4464598510128509558809),(75,1139514072368390292),(78,140200685985894),(82,1657384041869221905),(84,19042721724458782177755142),(85,6896318877259588226729568347824134),(86,8052416214088894505367527468711942),(87,544992183720534057),(89,139654888988713),(92,968384432145981542),(93,4612140932573126369353),(98,139653278572585),(99,37783396371386500303396870),(100,954865383704789057),(102,7969952775290753949751),(105,117658147291287),(106,299612622556979364514595315734),(109,8389435433),(110,17114341559),(112,84628054184646193965113349),(114,46732935405593),(116,881516070392496665596224806917),(121,1703885825068828578298268649308164),(123,53170458631376585193211419828059947012),(124,8412674653403164614756),(129,14647097636780345802758),(130,954848343355465860),(132,4058770141607283523654),(134,940942033626343716844988858434),(135,3813566279774654318039936206666412908846563332),(136,7084238822330750910504),(137,215421515808933400127878594564),(142,886453927976544622506294968354),(143,767606847874486693312988381202),(144,10256777044239291965458),(145,64382199801014222205427859),(147,968384431072108646),(149,534855083523274103454310801556),(150,2454389459438440727852578047729670),(151,7859155234852183253036),(152,14647012064539135123462),(153,16040444007),(154,8449433037409784758374),(155,963870386419851410),(157,6936768498718703976492),(158,16711630906),(159,12101555053096528846856),(160,881516071277998931781018525716),(164,1072111691360746261291248812049),(168,2089150),(169,1144019862696714295),(172,6490621157006144566608827722629126),(175,8449451059505949515878),(179,2150123604822501389363800002658310),(180,13134536690227885670406),(182,4464598510128710705188),(189,1026913082406707240),(191,126035128763685774752555014),(193,175929310060591),(195,76470313857617449070166044),(196,106115557187628),(198,995364245246484544),(200,4612231009512469315613),(204,1148483880039546905),(207,20771378095327450528794760276015775750),(210,1657384041399582737),(211,53198639584163750323159084),(212,7969822190145161552008),(213,335907),(215,1139516821147672745),(217,1148557007630368921),(218,131403519107230),(219,13208693008427788386405),(222,136347495350312),(227,562166743030514049589597609774489314312196),(228,84628054184644544429211665),(231,7416460413524660879496),(234,56826413320329801267052684),(236,10805829789),(238,855784545856987280),(239,12953329823),(242,10805813401),(244,10805813393),(245,12953329821),(246,7969862727489610219665),(247,10805780625),(248,12953329817),(249,12953329809),(250,1441187618577834029),(251,75263602088697211659649160),(257,2324550989006577524742),(258,71333560170801135491317804),(259,114852564932250453476950020),(263,1603340847750127651),(267,1333090231464960005),(276,92919806844972),(278,88255274428408141913063458),(279,92919806599212),(280,125905424130092),(281,1121496923871846502),(282,125905155432492),(283,124826092322168343896670229),(285,51508923621792879963710693824400588804),(290,10846969271807239315490),(292,10847144912193109418018),(294,170431751839791),(296,96218610196582),(297,100616656707686),(299,614075690251206369365896134758),(300,100617059360870),(301,69218936178212807294337126),(302,1697249090063535636489),(303,819750800901554279),(306,8707894637617837539461),(307,102816082649132),(312,55617339998826774261727276),(313,1783494180170465346),(314,37783396357865255322591238),(315,3991973601328988202465252016508808760349736964),(316,6288081818312266927601168893272114),(317,7969822195092963901585),(318,462800636147486136635784065366825313124358),(322,70124486700667224745820204),(323,70125113921492577663877265),(325,544992183451983894),(330,2535551290943898734104371005726726),(332,96218744381484),(333,58336906516547439484903468),(334,102815814148140),(335,36573253062146761549037593),(336,162185079259202),(338,1026937276159164516),(342,127554489729095),(343,3383611),(344,7121289990349184565292),(345,563016479781068829),(346,136902688121001),(347,104466222637213),(348,130304007315500),(349,32071053521712708533799066882753839110),(350,104466155282476),(351,122060287942816),(352,16711884953),(353,455615435660289574526656888980),(354,8707709976288884260908),(356,954868686333870134),(359,13909299941323686838278),(360,136904768422041),(361,130857453797415),(365,117110874079296),(367,7121289990347640987785),(369,94019519832167),(371,16040419431),(372,105015105847459),(373,17047396452),(376,55314776475501594624000133),(377,1441187618846269481),(378,53171270002046201483275128001089699846),(383,8783263826841961622305968398508038),(387,130869946512859810716950534),(388,106114751782956),(389,1148524020469407897),(390,106114751733804),(391,97318121644076),(392,106114751537196),(393,11678261405),(394,105564995911725),(395,97318054649901),(396,6899906535218853650476),(402,37783396357865254651371526),(406,14497276102),(407,2408730958509805123336892253019947327749169172),(413,120960776331424),(415,57430765657765662059315344),(436,999920077985022105),(439,11437373174605322534943),(442,6936818032816577216652),(445,11419330881028696567839028393008470222926264713220),(446,68727597736004),(448,30239321391109),(451,103916399468588),(452,139100906020908),(454,106115556941868),(455,131404458631321),(457,139100905775148),(458,108310284935269),(459,563006585048694843),(460,1135011022429716525),(461,140202162593985),(468,58337459959424590225145900),(469,846779546565206060),(473,113944505454437029980061713),(474,140200551866512),(476,1139516820878991404),(477,869298640253304876),(481,842274297670394025),(482,23891583021),(491,1441187618577702937),(494,1603350193733673001),(497,125356808052761),(508,1540279456911351830),(515,1603336999258365957),(516,59485042149653742106282959810253078532),(517,13872816318129042432064),(518,544991085886545961),(519,11953940561512800755716),(520,118761685852262),(526,116561655931021),(527,1139516821281218619),(528,66497856761725583470239788),(531,179226167279687),(532,179227241021511),(533,118210990497894),(534,14362935495),(535,13423403111),(536,14362927207),(538,3800484182882397790230),(539,56826413396897592673140780),(542,139101174472748),(543,6003712098828825571731986184372248),(552,106115422871596),(555,14647169694374115295238),(556,1148536665725690009),(557,124825391300854247118389270),(562,116560716070948),(563,222658218786882),(564,1148521271623278762),(565,106114751643692),(571,954848893110468629),(572,1657456061759889425),(573,1148536666665328742),(574,1117009266021957653),(578,105556404969513),(579,14027399313),(582,8560118005451132543020),(583,7646777925536175442990522670710790),(590,9408596165900206874664),(593,6789163018731337588780),(594,963886878691082305),(595,1044953324540182630),(598,855787295844098092),(599,19042721724462630468452358),(601,5050775599488936039954175373156388),(602,8389435437),(603,1121506270660337766),(606,140200551833744),(607,855787295844049043),(608,10201563160),(614,954873082366459969),(620,14564384981),(621,12819243169),(622,477433792404406295),(623,14564384969),(624,16711885015),(625,14564384921),(626,118210990121062),(627,9187528005630316191846),(628,14564368585),(629,16711885013),(630,14564368537),(632,1148539965535879360),(633,2072797),(634,14564270233),(635,16040583271),(636,74961407666921881294012561),(637,3457018414052913709040031856682217470492319750),(638,15385147543713822777350),(639,846764701413179532),(645,1117020815994978407),(647,10330573032681254363144),(648,1810645),(649,4464409339151205720070),(650,1810589),(653,4612230990268935151622),(654,14832803997),(655,17114587351),(656,1333121018059104294),(658,1117020815994716263),(659,1827031),(660,2089183),(661,1826975),(662,17114587295),(663,14967038111),(664,76774906955182486582362156),(665,8449568162992805453977),(666,102815277228076),(667,120960776274080),(668,1648378493627318318),(669,122060556402833),(670,122060556402848),(671,122060556337312),(672,999920078052524192),(673,139103522553940),(674,9334597485785984270361),(675,1603336998385950765),(676,66527232196653),(678,3726688201035088969732),(679,8006715690937836839061),(682,138553834045524),(684,463042168869555217831149330476),(685,55616823449457014810411052),(687,8449514095606007636012),(690,195719848296489),(692,5030582332149313157293274827784236),(693,71333560125761289786007596),(695,163424407381515613989675089924),(696,56826413392393993112879148),(700,55617339971801877559967788),(701,131407277514854),(702,131407277252710),(703,8117414171977022865452),(704,614076597166954547013517246508),(705,130857454321766),(706,842266049990410284),(707,130855172620390),(708,128108474212454),(709,136904835670118),(710,128108473950310),(711,128106594902118),(712,136904835407974),(713,1049464070926041191),(714,8707894634869057962028),(715,97318121750572),(717,954868679756357677),(718,140203772993638),(719,972895730502123622),(720,4462655056206437819338353069948972),(721,869297544769175596),(722,9408681737044121247788),(724,114852565094402584681832521),(725,2535600804917991700683680578420742),(727,4464598510128509558820),(728,544983937785733137),(733,106115422724140),(734,1603340297994346537),(741,972894631460454557),(742,1135023664531472449),(746,623986464046480499360142106697),(748,1144020418760753196),(750,1144020418760613908),(752,9372085506264390672409),(753,2008146737596386267056757635334148),(754,1026937271662518356),(756,113945058982869930598899785),(771,1896082519909613618),(784,65288746528717261757423752),(793,14020088513049668526157),(798,1148521271623344231),(807,2028404381750012634529708617285636),(808,213862125764674),(809,14499438098204019703812),(810,1860053722890649650),(813,220459195531330),(814,1783450743219552262),(815,15089733908562725355524),(818,1148535564469084262),(820,3514709),(821,3547417),(824,3252489),(825,3318025),(827,869295343665283174),(833,1878068121400131634),(838,3252503),(840,13577938670708035428397),(842,1878069770868596777),(843,626454483856491283904704618532),(844,5704704029),(845,136904097587398),(847,3350811),(853,3252517),(856,3252519),(860,3088681),(861,3547433),(863,1139513520800637068),(864,7121289990349184696464),(866,37783433354926297895436300),(867,3547437),(868,1787965338701430790),(870,3449143),(872,564558693068652756967228948521),(873,12483739684),(874,3416379),(880,36572404336267439294873624),(883,202317387784239),(884,2028404381750012643538557139468292),(885,841836404430021536007577632788),(886,216061149020226),(891,3252551),(894,163424709612943488351884935172),(897,3514697),(901,3911128624576359579676),(902,3481969),(909,15385147555811403472916),(910,3449173),(911,4612172462718655430676),(912,37782916774056632907350036),(913,309521583553959513207286759430),(914,3383639),(917,3514711),(922,1121505171148709990),(923,16979525732),(925,900808995714924616),(928,139648849559684),(931,3449189),(932,68726725320740),(937,1026909785281298532),(942,963859390498111574),(944,1328622920084013102),(948,954852191243370580),(949,864780198695960640),(951,1116981777828708472),(953,1134996176338190460),(956,14611532742963090702365),(961,217710416461890),(964,25569468504),(965,170428463505446),(968,106115422937245),(970,170428463505430),(972,855784545454309478),(976,1031433177661751398),(978,968384433085423718),(980,37783396357865255591026694),(982,408356786424695808316473282158346184556548),(985,69217792367483099657945190),(987,767592950245800683387132624951),(988,14500744178934093463588),(991,32039338422149743168847878),(993,1121524407165812776),(994,6287710403957583072697317876432900),(995,1121524407165583400),(997,68727597735995),(999,106114751733918),(1003,55528692850693),(1012,19345137664821423367127046),(1015,465523892003855437813568505989940425834500),(1030,32039744327097051387052036),(1032,869297544769118365),(1045,940872211592954338601718759430),(1055,114852565094399283663446022),(1070,6896289166698756112110608554598406),(1072,30528587061584315644411933),(1079,487301465229116226523973276949975228530692),(1082,13903864545800483934175238),(1084,14610114065644726231046),(1085,12483231802),(1099,14610114065644726198278),(1102,14462540113055049785350),(1107,130869946512859811186712582),(1115,32039338422143145293692932),(1116,7708107968794513469805570184945670),(1118,2324496937014083649545),(1119,113945870639597077311750169),(1121,217710617993282),(1123,19646852498292229881921542),(1125,15237573608719084118071),(1134,32039670508590061599113220),(1136,309521582926738688953276538886),(1137,2454426608217757117887776265732102),(1142,102262635143193),(1147,175926223028269),(1148,846844682090604492249562013718),(1150,140204444410054),(1152,563006585048432660),(1156,68727597735981),(1157,68727665008748),(1158,208915598770235),(1159,113945870481970540329541638),(1160,3416405),(1161,3547457),(1162,450580),(1163,421999318507146011408633734137530198048772),(1166,4464409339151407046662),(1167,9297978736455878959163),(1168,138555176222804),(1169,4464508418343208984601),(1170,3383607),(1172,3383655),(1174,3088695),(1175,3416445),(1176,136900472963112),(1178,483348),(1179,6778404905),(1181,6778478637),(1182,6896269359053664636224394347323398),(1183,140200685977744),(1184,6778404909),(1185,68727597735972),(1186,3355811881),(1190,130868618266210714280755224),(1191,309521583074398210485763022854),(1192,3959791657),(1193,12483231780),(1194,20106622123044553323888938931737214982),(1195,963880281621602393),(1198,1071982616738316390),(1199,175926222856224),(1200,60755311598652749063069798),(1201,228702781046816),(1202,9408956453870396514344),(1206,7010586999660439847014),(1207,1026909235994984512),(1210,833258850064728128),(1212,206716306907221),(1213,544986138285875268),(1214,4464508429339667759124),(1215,196819762864198),(1216,4612231009513542885417),(1217,855785096552456294),(1218,14020088513050138288157),(1219,64382716314359581811826824),(1220,1711436585125978141),(1222,12544330953511867547668),(1225,3416421),(1227,118211795820646),(1232,7859182271293690118280),(1235,7896161293195117494297),(1237,3691282452),(1239,208915598639163),(1240,66524815949856),(1241,74960485221615859089473686),(1242,32644797613785568709779494),(1243,544983937785921568),(1244,57430913249740898260287591),(1245,1612349146651205702),(1248,824252201639903395),(1253,1220667),(1254,136902687924377),(1256,8560118009301034098824),(1257,95668317429913),(1261,1148520721666203798),(1262,12483231764),(1264,2150185507567232326503248452173828),(1266,1657385140911210513),(1268,64380908375745644525223960),(1270,869299194305052829),(1271,37783396272296312646639622),(1272,12953436321),(1273,995414279334731878),(1275,3959717908),(1277,10805829785),(1280,11585104753182225391642),(1281,7822257225511138590804),(1282,7416419872882147139732),(1283,208915598639155),(1287,106115490046121),(1288,1117018059966849061),(1289,1007652),(1291,7121298997547499782302),(1293,136902688047273),(1294,6653284008937552151285808593305604),(1295,12618117933655130808342),(1296,5704663065),(1300,483364),(1302,139101106634816),(1304,9408681751338846199955),(1306,1031433178601300070),(1307,68727597793331),(1309,999917878961758361),(1314,13134536690777708666921),(1315,5704548377),(1317,267426182052135883570458206230),(1319,855787295843983507),(1320,4612231000716443344941),(1321,68727597736028),(1322,855784545856962662),(1323,562985691509088301),(1325,544983937786036265),(1326,206716306792473),(1328,4464440851152175808532),(1330,855785096552456355),(1331,114852565026835943404298268),(1332,162730741145638),(1333,206716306890825),(1337,84628054328766330044620820),(1338,84627943648301887787311124),(1340,1121500773102174361),(1342,12544240881519320178708),(1345,13134568224771998818340),(1346,136904835653801),(1347,13134568225872584286281),(1348,3984960646211910893609),(1352,1144003376331301013),(1356,15385147554160861093894),(1358,11437373172956055093273),(1362,17047396472),(1363,5704736793),(1364,101167350997015),(1365,55529028526100),(1366,62870636635070970534658181),(1367,450596),(1370,1787965339372404740),(1371,544994935318446116),(1372,17047724152),(1374,32644723813298474989461524),(1375,113945870639597075768254470),(1376,7969822190145161560087),(1377,1144024266716422233),(1378,1148510821765619737),(1379,1612345298024652847),(1380,170427993604118),(1381,1333121018260430856),(1382,563016480653025286),(1383,563016479713959965),(1384,14647277800008571830278),(1387,14351864145614343290884),(1389,229256563752980),(1392,869299193969320086),(1393,105565599039508),(1395,1143983032949841949),(1396,563017031751532632),(1397,563016480049528852),(1398,3407993),(1400,12617969311019002544150),(1403,62870636635070971071570060),(1404,563016479579283481),(1405,68727597793372),(1408,3691356201),(1409,1220663),(1410,563016481123303512),(1411,76773800155056507379228804),(1412,911234489611508778457467584558),(1413,1220658),(1414,869297544702009446),(1415,824254399589310608),(1417,1026913084218056728),(1418,125355600224293),(1419,563009333827960868),(1423,9371653138705367507013),(1425,963853891261898837),(1426,23488880663),(1429,1044961020785565733),(1430,6778445869),(1431,106115691372688),(1432,761200156045508710),(1433,6778445865),(1434,7121289985950198530201),(1438,36573474427592991599681561),(1439,855784545856987238),(1440,24482445096286304323436550),(1441,117659959255191),(1443,10920927381589718278152),(1447,109959485259848),(1449,12617996333166656675859),(1451,118210990096486),(1452,1441187619047579689),(1453,959370087273570452),(1454,864796144097034298),(1455,202326179184688),(1456,5704663069),(1457,175926223028265),(1458,16040927399),(1460,3959660569),(1462,107606942186586264648130580),(1464,881516070650809631075870474260),(1465,1135023666813403260),(1466,117108861280405),(1467,68727597277225),(1468,11678261401),(1469,139102986403949),(1470,544987237797503046),(1474,36573991003988746660323369),(1476,195720318328868),(1477,563005481980076040),(1478,1261056275853246471),(1479,104465886920727),(1480,204819),(1483,999917878022185105),(1486,230282237405934552025275613188),(1487,208915598762085),(1488,195720251220004),(1489,1117009263873974297),(1490,108205871447020264898748517),(1493,92367299215400),(1495,227057338966066),(1496,139103523274797),(1497,1441187618846138393),(1498,1531272257522393108),(1499,12544182333624451440660),(1500,544983937785864224),(1501,17114292407),(1503,10920801276951391404057),(1504,1333091880732508165),(1505,999917878961954963),(1506,13909408028264096964614),(1513,6778478633),(1514,140202162692294),(1516,14647169694374987800582),(1517,15906668589),(1518,732949363068065809792615391240),(1527,170436516528135),(1528,1531274456747122755),(1529,954873080286224409),(1530,1441187617638129681),(1534,76168304069934186304077908),(1535,66498742336049359281397801),(1536,9150314727822211350612),(1539,1603340848153272388),(1540,563016481123270715),(1541,84628054148616846921859080),(1542,111234678898645480428142638),(1543,96725650673923516201844767),(1544,1333126515751460900),(1545,15052993565896005427204),(1546,6778331156),(1548,77075773301490041740353689),(1550,7416419872882147139734),(1551,563017030543646756),(1553,233653469315120),(1554,1414197357163397146),(1555,55531041792025),(1558,463926290647719977),(1562,70126146975193350909665413),(1563,31133566489239492302675988),(1567,1715938534814793778),(1568,1135009372893569078),(1571,9334921792793481552025),(1572,175926222757905),(1573,819747494782410789),(1574,116558433329173),(1575,5704704025),(1578,28413151358217949832331284),(1579,7121289990348245041297),(1585,12617996333166656921670),(1586,4381530368342877992108847482986632),(1588,1603411772693061730),(1591,25502392427),(1593,1333121018260430886),(1594,1787965338365927430),(1595,267425577478545607964517515332),(1604,128106528039079),(1607,14647012054643261980678),(1608,4464598511229095051300),(1611,544991085953884180),(1615,1603340847750348841),(1616,102763159234220714386595869),(1618,195719848296484),(1619,237587),(1621,3448953),(1622,70125113998062017867710609),(1623,6778806313),(1625,1603350193733672996),(1629,186922882998277),(1638,855785096552505507),(1640,31133566489239492302708761),(1642,309521886043736399437541646361),(1645,101167352037535),(1650,1007636),(1653,229256563998821),(1655,1657385143259897873),(1656,4381530368342878032642343640907921),(1660,46732599918617),(1666,37783433260371048564760596),(1670,55529296994324),(1671,1945614419430506532),(1672,2068969203979851894350259825983492),(1673,4464598510128710582292),(1674,1787965338365960198),(1677,1135043460841013357),(1681,8154415749262130225216),(1682,1026937273474383893),(1683,10330573032681254363156),(1685,208915598368813),(1688,4464503914742642090009),(1689,544994935452770340),(1694,828762947891437715),(1697,25300869165),(1699,208915598516253),(1701,208915598581837),(1705,4612140929824212983828),(1716,16980353052),(1717,17114521790),(1727,12101951369863938777096),(1728,68727665008741),(1729,139654957080604),(1733,1144051210186719272),(1739,136353737015396),(1740,12483739699),(1741,1697912589419700260),(1743,17047527548),(1751,17047724116),(1754,905319193217540233),(1757,1148518521636069520),(1758,68727597793339),(1764,175926222970927),(1766,17114710231),(1767,139654688612505),(1768,12102005413058997420040),(1776,17047527508),(1780,9298028311789867204636),(1784,729669461565677652),(1787,1540348726211158023),(1788,1787965338701504518),(1790,1703885825068828578299368362262532),(1792,1441187617906696224),(1793,1540282755513507847),(1807,7969961814929762885780),(1809,7822320263809011974215),(1812,7859177755599434850368),(1815,6778363924),(1816,544983937785896992),(1825,544992183921860649),(1827,55531041865733),(1828,696339),(1830,15237560100670256332850),(1832,1531340431739781187),(1838,102262634897459),(1840,12618036868861838139465),(1844,65288783422205408773832849),(1849,10920801280799883444249),(1851,195720318328899),(1852,7464194143701107442617580316196870),(1854,534852968530387177594783252633),(1855,206716306890777),(1856,12618253038345417039942),(1857,13578316908202998235152),(1858,162738995732487),(1860,55617081717386495296479377),(1868,3691225113),(1870,1787965338701471750),(1874,679956),(1880,14647012056841010069508),(1881,5704622085),(1883,208915598712883),(1885,15385147562958430838861),(1893,140200484765883),(1902,309517654618958853193173508116),(1908,55531041824793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c3ec83d50365 0x2de402a41b1902e 0x16cc1098665180e 0x25ec28286410d2e) (w 0x10cc53e840301be 0x264c48888030f36 0x186c3bf87030eee 0xe2400f87f90fb2)) (q (w 0x6c4405800b1026 0x1560038019102e 0x205c00384f508b1 0xc6c7238055100a) (w 0x61c00f87d9165a 0x202c272880480ab 0x6402a84c709a2 0x7c3ec800b1026))) (q (q (w 0x8a02ac023030e 0x3b2a011c0551666 0x183c40783c50712 0x1ddc4c98817078e) (w 0x1ff400588130c36 0x8da003c0070046 0xc744d780210bc6 0x1ffc232862b126a)) (q (w 0x200c5e287750922 0x24bc6a58e490f36 0x2c409861b0eee 0x17da011c007102a) (w 0x20ac3df83df014e 0x14e40fd878b074e 0xc6c5578dc9045a 0x1fe4011815f0ffa)))) (q (q (q (w 0x1dd44928bc50032 0x1aac3be870d1226 0x2b4440784670ebe 0x24bc6378d4b0f06) (w 0x1e04724879b0eee 0x2c40988030c36 0x1e0c0568007102a 0x24bc7248d4b18de)) (q (w 0x200c3cd861b0eee 0x1c40a800b1026 0x40c3c140238272 0x1567248d4b18de) (w 0x69c324852d08d5 0x1ea43ff83b703e2 0x2054401879b16ee 0x204c0118801000e))) (q (q (w 0x2f1414d40ad8016 0x186c05687f903e2 0x200c3cd80231002 0x1c40a800b1026) (w 0x2ddc23581a68047 0x2cf43fe8b0d0ff2 0x148c29689f11016 0x64324809d1ad6)) (q (w 0x7c40083b709aa 0x205407589350ffe 0x204c01187d9000e 0x42003c8170016) (w 0x33ba00cc0b9024e 0x1d7c0e880810a72 0x196c23381a30d4e 0x352c63783d907be))))) (q (q (q (q (w 0x2552011c5c905fa 0x1c2a056c12d0742 0x2e61be863b08de 0x1c40185c1173e) (w 0x204c30d8777125e 0xd442a7400b8016 0x2054005880e8207 0x1c40486110c26)) (q (w 0x2e17e88e0800f 0x86c27d8bf50df9 0x247404383a5041a 0x21e48a8aaf047e) (w 0x49e3c0891316c5 0x8341798bb301ed 0x26ba07bca290436 0x4b63bb892f0e16))) (q (q (w 0x1e2a0c3c4d91785 0x9342f882cb059a 0x6ce5e9807e8363 0x16f410787610491) (w 0x1aec4c985211822 0x171410c87810eee 0x34cc3b385f10c36 0xbec2e282191956)) (q (w 0x8b60f5800683b7 0x224c11ec01f1bc1 0x22943ea851a847f 0xbec10a806e848f) (w 0x91e1238d9e80df 0x87465788c30ac5 0x92630d87771326 0x37e4124824711d5)))) (q (q (q (w 0x23ca123c8a50faa 0x3bc38f42498c16 0x924062424d8a12 0x92655c88f5018b) (w 0x23d2131c60b11d5 0x91c124426b8c12 0x23d406d8262848f 0x171c3c142498c12)) (q (w 0x16ec43f890d0262 0x22943ea8b7718de 0x23cc30d8777125e 0x15944754131800e) (w 0x13b425483fd0c26 0x35c3bb89930a3a 0x152144c61b0bba 0x1ddc49788a50faa))) (q (q (w 0xa2446842c78c36 0x1c09887f7058e 0x1e4443f413191e6 0x8b4449428992a2) (w 0xa2400342c7848e 0xb9643382471126 0xb942dd851917fd 0x4c447a8611058e)) (q (w 0x1c12488f31126 0xee444942c7848e 0x4c447a82c70512 0x1c43388930492) (w 0x76c55c4131848e 0x3120edc60f11d6 0x3160ed88f516ee 0x1b820edc6110165)))))) (q (q (q (q (q (w 0xa2610e82498602 0x4c405981391572 0x373c0b140b3848e 0xe4c27f42c786aa) (w 0x1064468805511ea 0x1f5411a805b006a 0x16e03b81e1114a 0x2d8c64781a30cb9)) (q (w 0x21fc51482f31362 0x22943ea80c10ab2 0x186c3c089130602 0x2d8c0d1887485cb) (w 0x14d443f82f31362 0x78402d82e50e82 0x1f5404c808f011a 0x244c1808139000e))) (q (q (w 0x186c3bb892f0f02 0x95414c820880b7 0xd2411c843e8413 0x4e410480470252) (w 0x68c1ce805b0d76 0xbcc18089b116c6 0x1e04514820b1226 0x1ea46cf405b8c36)) (q (w 0x16c3a080c101e6 0x28a449a821b041a 0x16e09c88a50faa 0x21fc1c38535160d) (w 0x1c5b1839d00b6 0x16e30d87811226 0x23d4060c05511a1 0x22943ea860f025e)))) (q (q (q (w 0x1f543d48de081e7 0x16c079887f114a 0x23d402a88d101fa 0x186c3bb892f0c1e) (w 0x1c45287d511e6 0x156497805480b7 0x2cc475860b00b5 0x4c41238867018a)) (q (w 0x2ce28b88d080b7 0x234411e81db11d5 0x4c402d87f7003e 0x31600f8dae80b7) (w 0x3b72079c0e3000d 0x22d425b85c101d6 0x183450d88eb11a2 0x20cc43383530c16))) (q (q (w 0xb1a097c8f500b6 0x48c3a0805f01fe 0x23441e1831916f2 0x152c49a8abd10fe) (w 0x1cc2c88d8b096a 0xd4c30588eb0b82 0x189c02d883310ce 0x16c41983530582)) (q (w 0x1644313412390ce 0x19544bf880c8263 0xe5c3c384011252 0x152c2e0890d0c56) (w 0x19458741db884a 0x8265bc816302ba 0xc9c14281db1b15 0x1f5410582250426))))) (q (q (q (q (w 0x18ac60f82231066 0x2541e1824f10fe 0x8cc09180d70412 0xb04039860b11d6) (w 0x219c1a9812f0fee 0x48e47a805b1066 0x1c8c0f28a051169 0x22943ea8ae7000e)) (q (w 0x1cc2558084825f 0x2ba401f8de0810b 0x22d421684cb146a 0x18ac03984ab0faa) (w 0x219c1a8812f11d6 0x20cc47a812311e6 0x2d84003403f80b6 0x14cc50288d103ca))) (q (q (w 0xc7409788eb007e 0x16c419835111ea 0xfe09188f310ce 0x13d4097c3c30411) (w 0x219c02d883306a2 0x76e06b803f10fe 0x4ba119c51d000d 0x1372097c35109da)) (q (w 0x23447308af11a96 0x57c21285a9025e 0x35c01f887f114a 0x1ddc49787750e4a) (w 0x76c45a84cb0c3a 0x16c41988f500e6 0xfe09188f310ce 0x2b9c0038b1f06f9)))) (q (q (q (w 0x76c45a803f11d6 0xfe09188f311ea 0x23440f280fd0a61 0x2b9c64b8e2f000e) (w 0x16a4150811c825f 0x4bc475815f084a 0x24bc31a887f08e6 0xc7c18e85051252)) (q (w 0x1dd43bb85ff0c06 0x132c30e832b15d6 0x1cc47a88a5116a 0x23cc433805b1066) (w 0x219a01fc03f0246 0x16c419803f010a 0x57e26380c6825f 0x3f454888d10af2))) (q (q (w 0x1c0f28a050c42 0x1ac09788eb15ce 0xd44039803f09ea 0x20cc43388a50faa) (w 0x48c47988f500b6 0x22fc11185d8807f 0x2b9c4a18893000e 0x22943ea80150c36)) (q (w 0x32b459783e8825f 0x1664118830d071a 0x204443f41db8696 0x1ddc49781db1a56) (w 0x219c1a581eb0c36 0x10cc09788eb1066 0x23cc01f87f700b6 0x23ac11f88f50246))))))) (q (q (q (q (q (q (w 0xfc3fb8433025e 0x76e47a812311e6 0x104c31a8b2b0661 0x1ddc46885ff125e) (w 0x38c30d8af90656 0x23ac2cc81db000e 0x23d44198433025e 0xfc3fb812311e6)) (q (w 0x9f452341db80b6 0x184c46883251442 0x16c45287d50aae 0x18745c887771222) (w 0x48c47981db1586 0x7ae47a803f0fee 0xdf422b84010f05 0x31bc0f588eb1286))) (q (q (w 0x18743bb892f1722 0x1fdc0ed88b51586 0x23d409188f3007e 0x48201fc8a50faa) (w 0x51c69382cd0226 0x72c2d889231362 0x20cc07185e11126 0x194c345805b007e)) (q (w 0x44e45287d51722 0xe4c50780c51125 0x1e043358113000e 0xfc41988670c36) (w 0x894111821300b6 0x182401f40c591d6 0x10ac2a5811c8227 0x2b0c46d8427065a)))) (q (q (q (w 0x31426184d7099e 0x197c32986f90d5e 0x4e445287d51722 0x1dd449482250426) (w 0x16c08988f30c36 0x1dc35f40c591d6 0x291c6d7411d83d2 0x131c2a44121807e)) (q (w 0x1cc30888d10247 0x219c11181210fee 0x23cc01f805b1066 0x360c29841478226) (w 0x76e06b80ef000e 0x13d40358621004d 0x24440ed8a7d116a 0x2de4263861d0eee))) (q (q (w 0x7c3fb835100e6 0x6bc449811311e6 0xe241d5805b1066 0x6be0a3803f10ce) (w 0x4820edc611007d 0x76c46840c5818a 0xba43a04121835e 0x2cfc69e8cdb07a6)) (q (w 0x1e445a85e904a6 0xe4c0f2819b140a 0x3bc30e80071b06 0x82c30888d1098e) (w 0x21fc49a8a2901ae 0x241a880730242 0x23cc0a380c50fee 0x16c41988670226))))) (q (q (q (q (w 0x12ba02dc8eb007e 0x248c6988d27059a 0x16a062c0e316d2 0x1a01fc03f0c1e) (w 0x24ec1868c470d32 0xde01f803710fe 0x2cb402dc535000d 0x144c3c0887f060e)) (q (w 0xfc45287d50c36 0x4865ed843c8227 0x183c47580371125 0x14c201bc61111a2) (w 0x1c6c181e51522 0x1e0443f8307165a 0xdc30d85130226 0x23ac01f88a50faa))) (q (q (w 0x27bc44940378c1e 0x1f540f281f1000e 0xdc47a803f114a 0x6420b80588227) (w 0x14c406f80b28033 0x21fc003848f0c9e 0x144c48783a703f6 0x8444983371592)) (q (w 0x56c19483570216 0x1dd406b892502c6 0x22943ea861b0656 0x23d409c803f0636) (w 0x9840898557006e 0x26c40538c0c80b3 0x20ac3df82770ebe 0x352c6e481fb08ce)))) (q (q (q (w 0x224c327836f18de 0x244c497870d155e 0x3c406f89251252 0x1ddc3be82bb178a) (w 0x234446d87750f02 0x138c30e832b116a 0x1f5426184f509da 0x23d401f831b114a)) (q (w 0x9840898557006e 0x1d041c384be814f 0x24740fc887f073a 0x224c003864f0a26) (w 0xaec5e280ef01be 0x98445287d509a2 0xcac30d83290042 0x22d46f0803f0636))) (q (q (w 0x29c02c806b00be 0xdc47a85570226 0x264c497810c80b3 0xdf40038777163e) (w 0x1644758ae70c36 0xde01b88f5114a 0x20cc01f8b3305d5 0x1f540608059806e)) (q (w 0x186c3bb892f114a 0xfa053c0371066 0xdc4198215155e 0x83c4f08c9e8167) (w 0x37c3bb89931742 0x1f544d5861b01e2 0x164468803f114a 0x16cc01b8833043a)))))) (q (q (q (q (q (w 0x183c28c88eb0c82 0x2cc05388f50726 0x20cc555803e8167 0x2cc00380ef006e) (w 0x367a01bc05911a2 0xdc4754059814e 0x3784475403780b2 0x1fdc01f831b1442)) (q (w 0x149c3db4059806e 0x36445b40a789be 0x9420086290426 0xdf448589430656) (w 0x1f5447a812f0b82 0x16401f831b114a 0x1844059c0370fee 0x10245ab40c191a2))) (q (q (w 0x1e5434188db0216 0x21fc1ce86eb153a 0x84c00385bb13da 0x2494059843d044a) (w 0x20cc18687751252 0x88c00f88931556 0x2dc42ae80ab116a 0x264c3ea88a510ba)) (q (w 0x135473f87771222 0x1640608cf901d6 0xfc18d80370fee 0x1e2c2c782d2821b) (w 0x179c2c0839d0116 0x4341f1845113e2 0x249448880ab116a 0x88c112843d1066)))) (q (q (q (w 0x224c55587750eee 0x7c0758e7f19f2 0x1642ab80b30182 0x1f5430b80370fee) (w 0xfc18d8333114a 0x166627803e806f 0x14d454885150a61 0x54c2e4808b90fe)) (q (w 0x231c5a083d90bf2 0x1c0f283d50faa 0x1b946e487650fee 0x54c04540b3807e) (w 0xfc1ef83db05fa 0x1e52045c1e507aa 0x22c05983a70342 0x1fdc01f86e50d96))) (q (q (w 0x84c131408b800e 0x352c63780f1116e 0x24bc48a83291c92 0xfc18d88a50faa) (w 0x22a059c03711e6 0x16401f80b30d32 0x2ce1c680068117 0x250418683f30d32)) (q (w 0x224c1ad803f0636 0x20ca060c03711e6 0x182c47580c11666 0xfc045889303e2) (w 0x1643fb803711e6 0xfe01b88f304d6 0xfc46880371549 0xfe07e8006806f))))) (q (q (q (q (w 0x33c202cc6091241 0x1a045c0650352 0xd6c04840c183ca 0x3f60778e2e8123) (w 0x34aa086c9db006d 0x109422d41138f12 0x51e1178570825f 0x2324180817f12c5)) (q (w 0x217c3e4889f11d2 0x165c117813a82a7 0x223421a88828277 0x54401b41af90a2) (w 0x76e294803682a3 0x22420f5c649006d 0x57c44341f99a46 0x8f644087af1112))) (q (q (w 0x3ac264848b0e41 0x1fcc30582a4847f 0x2041d7861b165a 0x196c35386df03a2) (w 0x31bc6958d4b1312 0x68c5e285c90922 0x2a6437283d907be 0x91e17e87970fca)) (q (w 0x24d430d860b08f9 0x8442d682a5052e 0x26c15582a90446 0x1724248808119de) (w 0x1b941ef8765178a 0x1af436382fd1532 0x1f943cb8e491d62 0x26e12387931d66)))) (q (q (q (w 0x172404d86e70cb9 0xf641ef81a30eca 0x3ac417e8a990dca 0x3acc3f287971c92) (w 0x1294444409b8fea 0x23340648886848f 0x98e266888284ab 0x9ae2a5840318ed)) (q (w 0x9de40f801f104d 0x9f611184cf156d 0xdac1b6829102cd 0xa460f88b3482cf) (w 0xa5e271852f1475 0xa666cc8c4b0651 0x4ae5bc84e30255 0x269a150ca551365))) (q (q (w 0x149c1b442a989aa 0x144429484f08577 0x79428a8568858f 0x22841838007070e) (w 0x7942b442d38f9a 0x2f643bc41e5870e 0x18ec28281e5000e 0x1f3445082d30f26)) (q (w 0x18bc2ab8d1b0636 0x223c01b80db12ca 0x67c453879283cb 0x67e18d839f121a) (w 0x67c43d8b2d03c9 0xdc68d80db00ba 0x1f344508557111e 0xd6450b405d8c5e)))))))) (q (q (q (q (q (q (q (w 0xb4e2e6889083cb 0xda172c0e70c9d 0x6c55a42eb97aa 0x38c63a832b028a) (w 0x135438587830396 0x22343e4889f0b8e 0x19ac6c0890b0c6e 0x25fc3bb892f0f02)) (q (w 0x108c30d87751252 0x112417485ca828b 0x1c32684150022 0x38c10585db0952) (w 0xcac194857301ae 0x108c26185ff0bf6 0x184c25d810b028a 0x10ac30d87751252))) (q (q (w 0xe6c28f84c30972 0xce412082e4828b 0x257c18d8915155e 0x1f2444f885f0386) (w 0x11241be8541111a 0x61c06784a907fa 0x42c1cd8b91028a 0x1dd449286130976)) (q (w 0x10ac30d87811226 0x33e261851f0972 0x147400380e315b5 0x186c3bb80cf0a0a) (w 0x184c00a88d4819f 0x222415487c11136 0x160a0a2c4cf09ae 0x18445f9418784b2)))) (q (q (q (w 0x22cc44a81908483 0x1f2c43642598482 0x140c12c800702f2 0x255c12088b30a4e) (w 0x2fcc3098139115e 0x1a120cbf30a22 0x142456d42598a2a 0x10ac09b42e581de)) (q (w 0x19c22f81610352 0x65209bc08d090e 0x73a0b0c007071a 0x121c23041cf869a) (w 0x18ac18e860685d3 0x66e0cd80068633 0x1a196c3c7006d 0xadc00343698b4a))) (q (q (w 0x1a5437283d8871b 0x108449f439b85f2 0x22343088d25013a 0x15fc43b80af0a26) (w 0x146418d832b01ae 0x25143e4889f0726 0x232418d8699000e 0x227c13a409d806e)) (q (w 0xc2c01b40af8f92 0xc2e2cb856a84eb 0x1b8c1ed88c707b1 0x21642158a34875b) (w 0x3a0a1d7c827118a 0x225c0c182d51ce6 0x2ee47428e9d0e2a 0x16c4130830114b6))))) (q (q (q (q (w 0x1c343c086bb1226 0x16821d8c61d0efa 0xfe444d43d3870e 0x7c2e080b887d3) (w 0x1ddc4978b9f0302 0x24bc75b40b98c3a 0x3ca1ffc61d0eee 0x2e61ff832b0172)) (q (w 0x2e4079c3f506f9 0xffe61f86348173 0x1ef43e080cf006d 0x7c4a180150446) (w 0x2e426b8241099e 0xc745d7401581e6 0x5446440b98c56 0x10061ea825481e7))) (q (q (w 0x31215bc389056d 0xadc0038e991892 0x1ef46b588c50552 0x47400342b7806e) (w 0xadc1ce83b5114e 0x186c3c089130cd6 0xdc44c87bd0192 0x3ce46480f3119e)) (q (w 0x2b1424e80db00b1 0xdc09c80f3119a 0x82c3a440f39192 0x4762cb835d0506) (w 0x12f443d819f10b1 0xdc44c87bd076a 0x33c419e811c856f 0x7bc032827b0352)))) (q (q (q (w 0x19146e681bf056e 0x36c413835d0c8e 0xb0430488cf0bca 0xdc07987eb1192) (w 0x45c3df411d919a 0x10e445b82f70fde 0x15845cf85f10426 0x1cac3b18cb3080e)) (q (w 0x1d544948993125e 0x15cc24084830ea2 0x152c46284250212 0xb44542859111fa) (w 0x179406d882706ba 0x1fac46488990f7a 0x176c466803701e6 0x4264668059023a))) (q (q (w 0x16406d89cd104d 0x1fac46481091152 0xdd202cc8cd01e6 0x1da403c814713a6) (w 0x16146f885a5070e 0x144c1838871000e 0x1e0401b88990f7a 0x15e43b441098c36)) (q (w 0x34f404680650946 0x45e1a882531b76 0x144c183836910e1 0x1e0401b88990f7a) (w 0x216208ec8590c36 0x16401b81170212 0x42607987eb1192 0x185c01b8a3104a9)))))) (q (q (q (q (q (w 0xc2a08ec11d07aa 0x1e40ea803518d2 0x1da46f8805f045e 0x21c400383870a6a) (w 0x1ddc4c98513060e 0x22643de861b0f02 0x142a0a3c11d0a96 0xc3c2468aad089a)) (q (w 0x9c401a82f113a6 0x37c402f822f00f2 0x165a02fc3510ed2 0x8a41258c1919b6) (w 0xe2431e41bf86a2 0x233c62488e310e2 0x1ddc489892f107e 0x22643de861b0f02))) (q (q (w 0x6fc02f8007006e 0x185c01b814710b2 0x1fac02c8109023a 0x31ca02fc8c901e6) (w 0x1aec45384af05aa 0x26c43c081cd038a 0xd9c10e861b155e 0x95418088990f7a)) (q (w 0xf5402c86171192 0x11a2084c05f104e 0x37c404b411d84ce 0x1fac1c980c90a6a) (w 0x25c06d88ce812f 0x17c4138109000e 0x16646480f300b2 0x232402fcd430c35)))) (q (q (q (w 0xd74168409780b2 0x16425a88ce8193 0x25c46686091192 0x169429a876880b3) (w 0x182c02c40978abe 0x426533887081e7 0x23820a3c0f30801 0x166c47041bf85f2)) (q (w 0x233444c87bd07aa 0x16430788cf01e6 0xe7415e800683ab 0x144c48e890f10e2) (w 0x186c0ea88990f7a 0x233402c860f119e 0xf1c15e41ef81e6 0xaf608b8826856f))) (q (q (w 0xadc003847709fa 0xbc644c87bd064e 0x1fac21184d70885 0x45c51a801b004a) (w 0x22643de88270c9e 0x86c0e3401b8aae 0xc8448585c70036 0xbc419585ff063e)) (q (w 0x7542ab88990f7a 0x31bc3bf87030eea 0x233c30d8777125e 0x7bc42c80590c1e) (w 0x6e01b80f3119a 0x1c27e82bd1899 0x1ef400d8331056e 0x1ddc0ea80371132))))) (q (q (q (q (w 0x16430788cf0c36 0x3cc46681ef10b2 0x22a407983d504aa 0x3cc30d88cc8037) (w 0x1fac26780c4804b 0xebc6248827022e 0x244c33584fd10b2 0x1ef43c08777121e)) (q (w 0x183c46780371132 0x233400d81d500b2 0x512012c02501e6 0x31626187eb08f6) (w 0xf54062809704a9 0x233c07988cd006e 0x16400d81d50c1e 0x1da2062c025000e))) (q (q (w 0x35c2d9803304ca 0x14d44978adb0c76 0x18d2019c231070e 0xf4c2e380d719ca) (w 0x209c01985050e16 0x4743f583130762 0xdc44c8387012e 0x94003801b03aa)) (q (w 0x18743bb892f18de 0x233c07988cd018a 0x31bc08480590c1e 0x31430e8777125e) (w 0x226430788cf004a 0x6e07988cd00b2 0x1a012c2f91299 0x2eec0a34033870e)))) (q (q (q (w 0xbfc0434097806e 0x249448986bb191e 0x1e041d383a50186 0x2abc14589150eea) (w 0x22643de861b1c86 0x216407988cd0036 0x162043c827012e 0xadc42c40978c1e)) (q (w 0x30e01b814703de 0x15dc03980851c45 0xcac0fd820108ee 0x22643de8ab5044e) (w 0x21635582610aae 0x2b1c44e85eb07bd 0x180c3f586350aea 0x9141958a310bfe))) (q (q (w 0x5c00180ed0ed2 0x1bb43588d15010a 0x1c6a388b90f06 0x9840a380590186) (w 0xdc0f78859010e 0x24a43de88990016 0x31bc3c089130eea 0x6c30d8777125e)) (q (w 0x3cc4668097119e 0x8c414e89c08007 0x22643de800b0006 0x25c467808700b2) (w 0x7bc42c80f3119a 0xe7c19a4003828e 0xf456487a6802f 0x37401b401b8076))))))) (q (q (q (q (q (q (w 0x14d45ba857e8077 0x15bc1eb8954807b 0x26ec2bb8b910306 0x1dd43c089291226) (w 0x34cc10e8213044a 0x543e888a30c36 0x225c1ef40598a96 0x5a40c185eb08ae)) (q (w 0x244c4c989bb1722 0x1dd43c087771252 0x11ec21180590c36 0x228c3e888d917aa) (w 0x235202cc491002a 0x90402c88e9019e 0x184c26184d7099e 0x2e3405084ae80b3))) (q (q (w 0x1e04335814d1a4e 0x1874166831d0636 0x72c07189230656 0x7c3088002810b) (w 0x21c02c8036810f 0xbf4042801f0006 0x2a042c1cb1362 0x2b2005c89f0f92)) (q (w 0x244c5d98a290426 0x1874195878101b2 0x16400a88a30fa2 0x7c0018037010e) (w 0xe1c01e4097863a 0xc28e809710fa 0x21c0428007003e 0x3e45ad4015802a)))) (q (q (q (w 0x7c00183870a6a 0x5ac34f8732807b 0x11cc0fe83710a1a 0x26bc48680e70c9e) (w 0x2ecc49a80f71452 0xf443b862b063a 0xabc489892f1722 0x18743ba87810eee)) (q (w 0x1f2444f88e900b2 0xc01b8087002a 0x560428007003e 0xc30888e111d1) (w 0xbf444f87c9003e 0x184c00a805f002a 0xb1a00ac01f0006 0xc1ea803709d6))) (q (q (w 0x54478803d803e 0x36c01e8d9680b3 0xdc0cc801f0006 0xc4c0034015802a) (w 0x21c00a8058807b 0x5c52b86e8802b 0x28d4255842c802f 0x32c500405980e6)) (q (w 0x24941578017066e 0x5e315839f0636 0x68436b86cd066d 0x1b8c1d683db181e) (w 0x541cf862b002e 0x37f448a40178636 0x1b944928a99066e 0x5410888f70dc6))))) (q (q (q (q (w 0x9f444440858636 0x25e0018886810f 0x902050c0b10911 0x10f46f440ad89ae) (w 0x31627a8b968187 0x292a065c0ef0e35 0x135c53940cf898a 0x3761a8820881b3)) (q (w 0xa7a073c4c919a9 0x19c01840ed899e 0x3ce26785448063 0x9207bc3fb0bc5) (w 0x18044374025802a 0x426701810e81f3 0x9a087c21d122d 0x190c01b402796f2))) (q (q (w 0x4761de8036822f 0xda0a2c3b7006d 0xf3c01b41478b3a 0x5a61e68036829b) (w 0xda0c1c3bf006d 0xf2c01b41998782 0x71e1e480368343 0xda0e5c64b006d)) (q (w 0x191401b41d58c8e 0x62e0c58006806f 0x1a0bac175000d 0x5bc003417782ee) (w 0x5c60b8800682df 0x1a0b9c173000d 0x3d4003417982f2 0x7be1c8800681eb)))) (q (q (q (w 0x1a100c383000d 0x78c00342098716 0x7860f0800683c7 0x1a0f3c1e7000d) (w 0x404003418f831e 0x3ee07d80068203 0x1a03cc079000d 0x75c003407780ee)) (q (w 0x7a60f4800683af 0x1a0ecc1d9000d 0x65400342118726 0x64e0c98006832b) (w 0x41a003c197000d 0x6041cc41078302 0x65e050819a8303 0x14f429d81d9008d))) (q (q (w 0x9060a681ea83b3 0x114653821306f5 0x24bc5cf84b5157e 0x5a402340458eee) (w 0x3d43b5424583ba 0x149c34d425581f6 0xdc27b81ea84cb 0x11c2cb828684fb)) (q (w 0xa7662787e28517 0x1dc05f429f939a 0x7a4034c069090e 0x21441a98a1a856f) (w 0x2a1425c429f853e 0x138415ec5270c4e 0x1cd2166c353058f 0xb34444842d186e)))))) (q (q (q (q (q (w 0x223414f888301d6 0x2aa44da42cd8c16 0xd4c2e08735019e 0xbc4304889085e3) (w 0x1f8c08884ab085a 0x22341308851059a 0xb3614f88830c16 0x46c1218483005d)) (q (w 0x33c4da826b0232 0xbe26284b3084a 0x22442e082c10262 0x222404487e30c12) (w 0x182c44688810f5e 0x226166829f1106 0x2242c884e10c4d 0x33c2178264819f))) (q (q (w 0x992044c29f0112 0x25d414e40cf950a 0x22630b82cd0112 0x4660448c27103d) (w 0xd5408dcb3310a1 0x4643f18089103e 0x14dc0248dd08263 0x126c06b850502c6)) (q (w 0x222424584c514fa 0x1c0c334811b09ce 0x220c2018a830e96 0xb0409886270b16) (w 0x170410e824d0182 0x22440f86091122 0x2a2208dc1190fc6 0x214436881af0406)))) (q (q (q (w 0x164c31383551452 0xb0410e85570f5e 0x46c2e081190fc6 0x18244488089103e) (w 0xc6c723810e8263 0x58a087c7af10a2 0x33320d7c06101f6 0x4a473e876b02d2)) (q (w 0x10c422a8453024a 0x80e70f816302ba 0xd040c582e306fd 0x27dc434832d1372) (w 0x189c0d7820301ae 0x4c4219810f06aa 0x1d0c3a689250d76 0x934060811b07ba))) (q (q (w 0x87430488910b82 0x1f8c1608089103e 0xcb44dc40898232 0x3c418f88b6821f) (w 0x223208cc3310652 0x29d2044c0890c16 0x46e26980531816 0x752098c5db0395)) (q (w 0xcc087418b8bb6 0xd603c8034821f 0xdda101c613012d 0x8cc254424385ce) (w 0xcb40ea4265807e 0x9f214ec5db04d7 0x183404b429f83b6 0x25a044c089059b))))) (q (q (q (q (w 0x87451642e38c22 0x1ddc02a820285e3 0x223417888910c36 0x223c44087af043a) (w 0xb6a17bc3310112 0xb6e308889101b6 0xbfe30d80550eed 0xf1402d80790ed5)) (q (w 0x66c3078175111a 0xc744348209032a 0x186c3bb89930652 0xbc61788089111e) (w 0x131c29e85271111 0xc2e044888f0986 0xbfc4488d6905e1 0xb6c04b80ef0182))) (q (q (w 0x22043d782f701ae 0x222216dc089111e 0x135410142f1932e 0x80e3f18089111e) (w 0x197c24f8bb71825 0x291c510821b0c0a 0x140a17bcb9101d6 0x32c448430f82f2)) (q (w 0x46c0a4860f03a6 0xbdc42886a514ea 0x19ac4888c4f0d92 0x6ac30f87810eee) (w 0x22043d7809701d6 0x2241b287e3111e 0x98416d82030aae 0xb2c68840cb8c26)))) (q (q (q (w 0x264c5658bbf080e 0x6ac30183210d76 0x14c3c087771666 0x22043d7840b0652) (w 0x22444782db0fc6 0x46e065888d043a 0xb3c30f84cf05e1 0x22444787af0922)) (q (w 0x291c04b41499106 0x223410e811b0292 0x32e16d87e30196 0x223a08dc077000d) (w 0x2234201808906fa 0x188426d83468293 0x1ac2ad82830252 0x15e20d5c24b09de))) (q (q (w 0x2d720a7c129029e 0x35c309888d1a1a 0x74e714835114ca 0x92c0e9814f0689) (w 0xfca0a7c3511c52 0x19020e9c35703c6 0x7aa101c1ef1ad2 0x9ec19f424b823a)) (q (w 0x6640c180468597 0xa5216dc065059f 0x10445942958806 0x106478883111d2) (w 0xbc65f984d10fcd 0xda17bc223162d 0x7c00143138a4e 0x32e065881e863f))))))))) (q (q (q (q (q (q (q (q (w 0x66a190c7471711 0xde2016c265005a 0x249413c433f82ea 0x25e4195877501ae) (w 0x137c20842798636 0x1ee03d8e7e868b 0x184c2cf88cf0216 0x219400c87f50472)) (q (w 0xd1e47484df04a6 0x233a03dc07b0fe9 0x1fd408a807b09d2 0x13d412988650472) (w 0x233c5bc827886d3 0x94c43282510c26 0x1ec2aa436986d2 0x23641b487f5022a))) (q (q (w 0x8e41298865068e 0x1ee47488311166 0x1dd439282ad15e1 0xac43281150c3e) (w 0x133c30988cf05a6 0x166425388d90fea 0x56a015c8311166 0x35c156c4231d02)) (q (w 0x1a6448a80c10f42 0x187c3ba872509ea 0x4d44678865098e 0x2364015861300d6) (w 0x23a42cc807b094e 0xdda015c8311166 0x4741f8407b84ce 0x297435c8b4684cf)))) (q (q (q (w 0xe740a8405380a6 0xda648f887c868f 0x1f3a1b8c52703d5 0x4740ea43758a56) (w 0xdfe03b804686f7 0xe0e019817106f1 0x1ea1c3c5050335 0x6841c1407b838e)) (q (w 0xe461ce818a8717 0x315a1c9c1690681 0xc244f8439983e6 0xb3a1d6c3eb07da) (w 0xec61f983af8622 0x75c0f3846b0d81 0x24b419c42b18562 0xed626781150c3e))) (q (q (w 0x7aa1dbc0790ea5 0xfbc23583bd8a56 0xf0601d885e877f 0x80c30888c90d32) (w 0xf1e0a281ea878b 0x13d41e4c1db0a79 0x13cc0f882ba8797 0x217c04e87368577)) (q (w 0xee6308882d0772 0xee469289150781 0x2f6c1e243b98c22 0xa8c09d43b98772) (w 0x349448a400d801a 0x217c13a86110277 0xf12151c3b9141e 0x66a090c2a30242))))) (q (q (q (q (w 0x28443b82a39396 0x140c29f84f502f2 0x3046b481db0a7a 0x48444680150fe2) (w 0x2dec2f843b98422 0x9ac1c485db09e6 0x24d442f870d10ee 0x186c180809d0efa)) (q (w 0x1244090888d0e6e 0xee204ec3b901de 0x4cc59f43c18d32 0xcb413583ab078b) (w 0x1fc41c483c110be 0x20b4090888d002a 0x24d443b409d813a 0x150c1dc80ef013a))) (q (q (w 0x1df45a08c22813b 0x186c4d883a5074e 0x19021dcc015123a 0x2746b4820917b6) (w 0xf0434c85428783 0x217c19681508783 0x1f2428943c18782 0x4844468737113e)) (q (w 0x1efa1e6c3c110ee 0x22bc24084830b72 0x176c50285f70be2 0xe8c41681d506a2) (w 0x23dc4a2839d0742 0x1df406b89130e1a 0x186c49a81c30f02 0x1fc444f87c91362)))) (q (q (q (w 0x1cdc04e82fd002a 0x217c1e08877063a 0x276090888d079a 0x8b4090c145077d) (w 0x1b921d0c033111a 0x421d1cb6302fe 0x10dc0b181a901f6 0x20b41ae859700ca)) (q (w 0x71c02380770746 0x227c3e4839d0342 0x304019809d11d2 0x71e00a87f10582) (w 0xd7431382430f85 0x17da121c2c1105a 0x1d941d383a51682 0xc040a9817f0746))) (q (q (w 0x71c0ea85db0486 0xcc44f87c90006 0x543f8809d11d2 0x15f20a9c3a10666) (w 0x189c1bb834105ce 0x217c1aa826b065a 0x1fc4160860d02a6 0x239c01983a1002a)) (q (w 0xd6c55387f082a7 0x66423583f3038f 0x90e46480b3045a 0x2cc12181c70759) (w 0x71e43b860d1192 0x2abc00b80f11269 0x15437240178746 0x15e4008424396c6)))))) (q (q (q (q (q (w 0x37403280fb01ea 0xb9e02383550582 0x5a417382431059 0xe7400b885f029a) (w 0x274474889f0f92 0x5a1d1c0150fe2 0x2d940ea4017873e 0x217c1aa86270682)) (q (w 0x1f2400183a3002e 0xb0404e88e9113e 0x223430680150fe2 0x239c0a98877038e) (w 0xb3c03b82a282a7 0x1ea441641c78166 0x23a444f87c90536 0xb214dc88d013a))) (q (q (w 0xb611984ed007e 0xa6c4648233038d 0x223411683a110ee 0x13a405041c782a6) (w 0x66c0dd853f03b2 0xc2419580d7032a 0x8cc0e383ef08d6 0x21dc18e829b1192)) (q (w 0x2234059822d0742 0x247442f41bb82a6 0x54c44f87c9065a 0x1f2400b41c7873a) (w 0xc04e88e9113e 0x2ba428385aa8537 0x1ea44168073098e 0x543f8889f0f92)))) (q (q (q (w 0x274474862b063a 0x71c43b829b10be 0x71e0018153073a 0x6540cd8175076d) (w 0x3ec3a943098066 0x964184439f949e 0x30401984ad073e 0x141c07b83288613)) (q (w 0xcac57480f101be 0x122c26387750caa 0x1f24416807312f2 0x543f8809d11d2) (w 0x18ac14d885f0f52 0x71c1848877063a 0x23a444f87c90006 0x543f88153013a))) (q (q (w 0x13b41e440038376 0x30400181538466 0xe0dd80150fe2 0x772093c1270c35) (w 0xfb20ddc3511cd2 0x78c1ad83f3075e 0xd3c15841c78166 0x2c0441641dd8166)) (q (w 0xa0416780128537 0xb7c100829b03da 0xb04168816302ba 0xd6c0f18003013a) (w 0x294443b415d911a 0x9d45028201115e 0x239c057882d06ae 0x274474800302ba))))) (q (q (q (q (w 0x22340f188c910be 0x39e2057c85f1606 0xf7c0fa815d874e 0x8843728765010a) (w 0x172417e8aaf1532 0x23a4001889f0f92 0x232442f8139013a 0x78c0a940af815e)) (q (w 0x23a4248800a82a7 0x1834473888d013a 0x2be00180af02a6 0x54e0a2820106ed) (w 0x8b40a2820107d9 0xfbc0b887ce84eb 0x35c0a28201032a 0x2b4089832b10ee))) (q (q (w 0x23a400a888d0006 0x302443b4113813a 0x23541f784cf0402 0x14ac29382cf0f9e) (w 0x13a429b853d090e 0x27447485c90226 0x239c119822d0006 0x44e00a888d0c1a)) (q (w 0x30242e885bf0259 0x44c14d412d8c3a 0x1fc418d80030276 0x1a42057c85f015e) (w 0x15443b8765053a 0x23a444f87c91452 0x2c5441680af013a 0x6fc47341138006)))) (q (q (q (w 0x223408988c90c1a 0x274474889f0f92 0x21da089c82d0006 0x20b41a7827512a2) (w 0x44e05781130006 0x232408982ff11cd 0x274474889f0f92 0x2ddc4734113905a)) (q (w 0x23a441681130c1a 0x39e2089c003013a 0x23dc1ef85df035a 0x1c9c3b2869118c6) (w 0x2a6426284250dca 0x273417e88af096e 0xc44f87c90b92 0x1cc00a809d11d2))) (q (q (w 0x239a09dc0af0226 0xa94039813b02be 0x23a444f87c9111a 0x44c0578003013a) (w 0xef43e740039192 0x8b408e834b07e2 0x3740b481ba8277 0x6b6060803f09da)) (q (w 0x223400180150fe2 0xe05781130276 0xd040858239025d 0x1e02057c32d021a) (w 0x73a012c61b004a 0x2d42c98537031e 0xb84023857d017a 0xdec18b83ed0682))))))) (q (q (q (q (q (q (w 0x189c0f18267023a 0x2bc43b40b58582 0xd1c12141138c56 0x227c3e4860d1192) (w 0x239a097c09d11d2 0x1f24446812f0a36 0xc04e88e9113e 0x1a64464412f905a)) (q (w 0xf1a0ddc0030c1a 0x6ec42f41bf8a4e 0x227c3e4851a839f 0x23a40e788e70006) (w 0x92a0e7c82d013a 0xec0e741e38a4e 0x1f244f7412f825e 0x2744748003113e))) (q (q (w 0xb3a0e7c1bb11ce 0x25bc27683f103da 0x3bc3f888c906ae 0x4bc00180d701c6) (w 0x4bc1868915111a 0x10a0e7c1cf111a 0x227c3e480438b92 0x239c001809d11d2)) (q (w 0x6ee42f81cf0376 0x131468281130e31 0x14241528073009a 0x2324077809d11d2) (w 0x148c125404d8006 0x2354269842518aa 0x13400481e30fe2 0x22bc25b850901de)))) (q (q (q (w 0xd4c3068a1b1192 0x4bc001809d11d2 0x42c06a404d8376 0x22e41ce89830686) (w 0xc44f87c91a8e 0x244c1a8833304c2 0x18743bb892f0f02 0x543f880730996)) (q (w 0x239c04e88e9115e 0x35602681bb025e 0xd2c18685a307c5 0x223400487f10006) (w 0x44e0dd812f01aa 0x23a42e48a370655 0x38c08988e7013a 0x35444680090fe2))) (q (q (w 0x1340dd812f0006 0x8a4117875281ab 0x1d4c07f80dc8227 0x13d408981ab04e2) (w 0x1cc56788c9130e 0x239c04e88e90006 0x1fc41a8806b009a 0x3540dd812f002a)) (q (w 0x1cc567800a81ab 0x23a400180150fe2 0x6ec09780d5013a 0xd02001c04d11ce) (w 0x4741a589f1049e 0x136295824a8017 0xd2c00582670f9e 0x6ec001888d0017))))) (q (q (q (q (w 0x9cc1ff4003825e 0x3924283854d08ae 0x8942e0848b0176 0x35612c853c813b) (w 0x1d2404e88290a4e 0x1704410879f1046 0xc6c060800301b6 0x44e2e0874881ff)) (q (w 0xf7c1ec839119dd 0xdbc6e4865d060a 0x1e3c49289130e1a 0x115c10387870f26) (w 0x84c2e0831b1c92 0x11a089c113044a 0x314097c2ed0342 0x20a4293831303d6))) (q (q (w 0x1e7c0cf881d0226 0x4e406d85c11042 0x3fe160800301fe 0xc07f80db1035) (w 0x354c193809c81ff 0x1e7c41188290e92 0xc06d85c11042 0xd54313859309ce)) (q (w 0xffc24a8ea4813b 0xc742a585c1072e 0x43c09e80030c56 0xd54313809d0b16) (w 0xb04306809701fe 0x12d4001409d8112 0x36c417409d813a 0x97204ec003013a)))) (q (q (q (w 0x9bc2f881a305ae 0x1adc3b283df0a42 0x173c34a839b0dca 0x250a07fc2f90432) (w 0xdfa087c003043a 0x4f60cd807b0716 0x14f40ad85271685 0x13b41ca82648343)) (q (w 0xa0ddc0970357 0xe2c02341cf81b6 0x18a446e41ed80f6 0x89457d890b0a0e) (w 0x1e7c41089430426 0x27400181cf02f6 0x27604e80030376 0x66a0ddc089111d))) (q (q (w 0x35c023807704b2 0xcc4019807b0716 0x87449b831d10f6 0x23c2103c0030182) (w 0x2eaa114c60d0c22 0x2192103c09d040e 0x8241b988f114f2 0x21ec11c819b0326)) (q (w 0xcc4514852101ae 0x82610c86bb165a 0x8243a68547169d 0xc8436182ab00da) (w 0x96417c82190b8a 0x1240fb42098182 0xcc4137886501ae 0xbe410c86bb165a)))))) (q (q (q (q (q (w 0x90e06083c883ef 0xc10484f504b2 0x7dc2e28d0e8413 0xff4308821911e2) (w 0x82404b84ed04ca 0x27400182070182 0x7de04e8bab0376 0x14f42d784f51105)) (q (w 0x16cc04b81db043a 0x35a410886410c22 0xca2103c0c11122 0x8742018a6b1b36) (w 0x81c09c82888413 0x81e001809d03ee 0x207427a80a10545 0x140c0bc853d0a7e))) (q (q (w 0x20c46b4821103b6 0x27604e80c1040e 0xc04e805f03ed 0xc2c2a48002813b) (w 0x1fd20fbc0c11ad2 0x6ec001801501b6 0x36c00a803881b7 0x43c06dc09d0376)) (q (w 0x32441078108840f 0x83e10388908213 0x8740b6c16d19f1 0x190430885b3012e) (w 0x83c6b4821101e6 0xc06d809d0fc6 0x87400a824881e7 0x3ce00180db01e6)))) (q (q (q (w 0x7ac26f82ed03b1 0x14c29383131106 0x35a424285c5010e 0x2743f182071122) (w 0x21e00180db01e6 0x1adc700814304dd 0x260407f86950dca 0xa07fc2f90432)) (q (w 0x3fc260801f081a 0x27400180f301b6 0x543ed4087810e 0x21e04e8087103e) (w 0x6ec44087af0a35 0x14f41c781ea813b 0x305206dc5270626 0x224417180f381de))) (q (q (w 0x28c584409d813a 0x19bc3ad80570102 0x16f42b3801d0f72 0x1aec4c9870d04de) (w 0x2e143c087770efa 0x864263861f0b5e 0x13cc06d401d8b8a 0x274043405789c6)) (q (w 0x3cc001409d8006 0x8a2051c097010e 0x21e206dc0a3039e 0x37e463989b105aa) (w 0x1aec18088a3114e 0x3a14308861b0f02 0x21c30d87810d76 0x36c04e81cf0146))))) (q (q (q (q (w 0x1f2c3f0409d8006 0xcb414e8ba48147 0x89407c8319103a 0x9345b6854b0426) (w 0x5041aa86270f8e 0xc1c38e87471036 0x1e1c3c9878d1252 0x20840bd85091312)) (q (w 0x1f6c16080030f3e 0x21c49880ef002a 0x36e166809d103e 0x1e04079c347114d) (w 0x1e7c41080870c36 0x27406d882f103e 0x9540ca40878006 0x2e7c46e409d8182))) (q (q (w 0x291c75d8213044a 0x5e404e87e309aa 0x2434434803300b6 0x7e430d8777125e) (w 0x25c31788810f5e 0x27600181bb0b82 0x5240dd88810321 0x27604b809d0006)) (q (w 0x2740dd81ab0005 0xde429380d281b7 0xcb409982a103d6 0x1daa069c26b0756) (w 0x16c019822f067e 0x1dac080819a81ff 0x11c0ba807703d2 0xeac196838b06f2)))) (q (q (q (w 0x40602d80330466 0x72c0ce857b0509 0xe743f4823901fe 0x42c1d987951592) (w 0xbac0318423085e 0x1dd449287af0a4e 0x10cc434810110a2 0x292099c1bb09ae)) (q (w 0x52c28787e90906 0x1fa40ce8596814b 0x29402480510506 0x4541ce823901fe) (w 0x4cc4448a9d076a 0x19ac0dd87af09ae 0x21440d8831b0f02 0x1df438688690202))) (q (q (w 0x2e72024c775124a 0xdf457d8b910426 0xc6c3eb80491286 0x21a4080885106c2) (w 0x186c3bb892f121a 0x6ec04487af0b82 0x21c06d87e30922 0xe4a024c09d0006)) (q (w 0x2b340014051849e 0x12602481bb0f5e 0xf440cd82530205 0x6e40a384f50142) (w 0x7ac29e853f02f2 0x76c281827d006e 0x2761088d690182 0x12444880870d32)))))))) (q (q (q (q (q (w 0x9140478026814b 0x27ec310402786a2 0x220c27a806b004e 0x131c4be861f0806) (w 0x29442881110916 0x21c130809d01de 0x12444881bb0006 0xa1c0db83d0813b)) (q (w 0x51c2ed8597008e 0x7ac0bc81b90b1e 0x9f4441820b006e 0x24c68981db0a06) (w 0x8446b486410b66 0x24e07581bb09aa 0xe2406986990591 0x1dd4494809307c6))) (q (q (w 0x2743f184d50c3e 0xc0438089012e 0x184402488910376 0xa024c0491122) (w 0x1240dd80899212 0x1240fb81ba8127 0xc049889101fa 0x7aa049c0970092)) (q (w 0x2762938313025e 0x90a052c22310c1 0x5a45bc40d39ad2 0x12c40858c1d0596) (w 0x1cc27a85230a56 0x2144596804881b7 0x25412240fd8006 0x3f40a780dd011e)))) (q (q (q (w 0x24e043809309da 0xc02484b51121 0x88c0b640958c22 0xc04b84d50b8a) (w 0x24c3f180490376 0x3a240234049812a 0x164403d859704be 0x82c019805b0716)) (q (w 0xb043a4887b0c4e 0x226c3e0819f06ba 0x24e2e0885b11ae 0x44a02ec05d10c5) (w 0x2ec3da8855112a 0x11c5a1827a812b 0x304019807b000e 0x366431583fe8177))) (q (q (w 0x14ac05080bb10f6 0x254282853d0a6e 0x273431385910a96 0x122c02e835d0582) (w 0x30400f85c10126 0x16d42e188b68127 0xbc7248e470426 0x189c5a785910966)) (q (w 0xc6c1ae82c1139a 0x228c46c886511e2 0x23c2017c0930fa2 0x2a1c42a405d80ba) (w 0x18ec3c687470d32 0x2192049c5090b82 0xbc0778093122a 0x1744e680c90b22))))) (q (q (q (w 0x352c22b8272805f 0x6c7248b891b02 0x39dc4978775124a 0x170430d87771326) (w 0x1dc2438af68127 0xe2c03d8597008e 0x9ca03dc0330182 0x2bec48584570a0e)) (q (w 0x1ddc4c98e771712 0x7b204ac61b1c92 0x2d7c0ea40bb8066 0x197418289b71682) (w 0xe741d283a70e1a 0x24743be80df08ae 0x7c4bc832b155e 0xc6c26388a30fa2))) (q (q (w 0x3fe183878081fb 0x3f445187d112f2 0xbc04988d910ca 0x24e2958240805f) (w 0xcf4494818b036d 0xb9c4c487870506 0x12dc2e089010416 0x165c06e80d7139a)) (w 0x24c023827b00ca 0x4160835100a2 0xfd84c2 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351723749416),(1,1867876),(3,8117414157133414498332),(4,106115154387097),(5,12953510057),(6,465521676242143196477459046444),(7,9187478457786534404240),(8,10872832132),(9,76169447934720286024663085),(10,532505),(11,2535548814156424808843400922234886),(12,8449577170191120539750),(13,20805238791),(14,2454421652227060588487828908089368),(15,5704785945),(17,517290348698313159603583503091792903110680),(18,544971292059967516),(19,7646966127787064431217681424375893),(20,125357748953225),(21,76166901973243554691612712),(22,68916630931832553533022236),(23,41875022778304018900007741487177015340),(24,4706083593994918255770733684924561),(25,103916398542876),(26,59243416359780526860894236),(27,1949918),(28,16979787800),(29,1581239),(30,11678261276),(31,117108257234972),(32,5111781307295857667787318436208685),(33,37783396272290814417412102),(34,933444573017606650121555066884),(35,11678236816),(36,15302393920),(38,12953510047),(40,101167352111273),(41,36573732614434585961635865),(42,15385147554160861061126),(43,16980304025),(44,8449509606301105332326),(45,102815276302364),(46,9298276011422532960357),(47,8120999981),(49,14430150806),(52,60755016450745369478135836),(55,1351122222429052957),(57,100616656592982),(58,79724056453164),(59,79724055724060),(60,77524495597596),(61,7416433383680558596124),(63,102261359853597),(65,999917878022512785),(66,20770526234124097011017958758685917188),(67,15302394024),(68,125352715165741),(69,534854781291855228594036088977),(72,1121502422637944876),(73,1499295),(74,4612231013362706325510),(75,14228652116),(77,76169410870039819441250328),(78,14429937808),(80,14027391117),(81,6862873411290911252504),(82,3726634162791054155805),(83,11438026279024461660215),(84,19042721724458782177755142),(85,6896318877259588226729568347824134),(86,109959283679257),(87,1022594996521017125468273041481),(89,106115556016156),(90,5050884550304640091444303418990620),(92,227057540292667),(93,102814001233948),(96,10805780508),(97,869298640253190172),(98,122059280818321),(99,37783396371386500303396870),(100,136904768299161),(101,105564391391296),(102,7969952775290753949751),(103,136904835784873),(105,139102717681692),(106,122060287508508),(108,84629271813875194875027476),(109,6937136266461704226298456902926418),(110,7969817694243189366932),(112,84628054184646193965113349),(114,46732935405593),(115,37783433354947741056475161),(116,881516070392496665596224806917),(118,4464503913093844582425),(121,15975335267683082149894),(122,84122639949852),(123,245135098992571615198054498308),(124,59485042110039056128000077465842139140),(125,84122639835164),(126,453137137139594601181731266604),(127,113944985038255002271064070),(130,954848343355465860),(131,954845044417789981),(132,2182529576029539434772245727333081180227116807284047683588),(134,102816686727318),(135,125352715165737),(137,309515538408406649193477103622),(139,16040845503),(140,32039670508590061733429254),(141,66497856775236931906011164),(142,12953575607),(143,767606847874486693312988381202),(144,869298094726185004),(145,544991086088200237),(147,66524816064553),(149,7932928709695397634196),(150,309521583074393706886739632156),(152,14899724399),(154,8449433037409784758374),(155,4706053878899470479831863244496998),(157,106115154386972),(158,66497856896837420581224476),(159,12101555053096528846856),(160,881516071277998931781018525716),(162,12953575611),(163,16040452198),(166,12819292319),(168,190),(169,106115422830620),(172,6490621157006144566608827722629126),(174,500913590004077135889181273322039164469254),(175,37783396366882900676026374),(176,66498041242677669202853916),(179,3501383071578177821898116451357111458084290566),(183,87421577486364),(184,102815008776220),(185,10671579164),(186,102814740275228),(187,10403078172),(188,12550627356),(189,1026913082406707240),(191,126035128763685774752555014),(192,1135011022428807197),(193,12953575599),(195,1071984266945355878),(196,106115557187628),(198,995364245246484544),(199,121508719665180),(201,8117288053044910587932),(202,8117414157133414563868),(203,66498631718650705507155996),(204,12953575583),(205,8117414157133011845148),(207,2535568626032756653386316007014406),(208,544758905995162014924124881032),(210,1657384041399582737),(211,53198639584163750323159084),(212,7969822190145161552008),(214,959367337286508572),(215,65289410679057909309022236),(217,102261359714333),(218,131403519107230),(219,13208693008427788386405),(222,136347495350312),(223,14429987003),(227,1121502420355350556),(228,84628054184644544429211665),(229,15973728446),(233,7121289985950198472732),(234,1949886),(235,106113677910044),(236,999920078052245532),(237,223),(238,1121502422368616476),(239,12953329823),(240,88520954880028),(241,14429986999),(242,9187347847900386558110),(243,106113677795356),(244,10805714972),(245,1818814),(247,139101174472732),(248,12953329817),(249,12953329809),(250,1441187618577834029),(252,9298154425228381331520),(256,106115557187612),(257,139104060186652),(258,71333560170801135491317804),(260,544991085953884201),(264,139100904849436),(267,1333090231464960005),(278,12953329692),(280,125905424130092),(281,14832803868),(282,125905155432492),(283,124826092322168343896670229),(285,51508923621792879963710693824400588804),(286,64685353633629769749233709),(287,4612172457770517962777),(290,824251651145801872),(291,963886881375977558),(292,4464404822355895091224),(293,14899749047),(294,4612172462718185668637),(296,96218610196582),(297,100616656707686),(299,614075690251206369365896134758),(300,1810460),(301,69218936178212807294337126),(302,1697249090063535636489),(305,954873085051469896),(306,972894630654976028),(307,869295895434625184),(309,15973441719),(314,106115422945308),(315,954868685393428505),(316,4381418948600595886237146562601015),(318,1818727),(325,574464933171080219927644454956),(328,869298093988061337),(330,2535551290943898756622369142579206),(331,14429708441),(332,837769597523771437),(335,103),(340,963886876610732057),(342,56828878313028040641185553082772807765),(343,3383611),(345,563016479781068829),(346,136902688121001),(347,7416383844084120649756),(348,130304007315500),(349,139102650900633),(350,1121515068900966569),(351,122060287942816),(352,16711884953),(353,455615435660289574526656888980),(354,8707709976288884260908),(355,136903627571369),(356,954868686333870134),(359,12953575568),(360,136904768422041),(361,1135023667216056444),(365,869299742785609865),(370,229256563695645),(372,8560262138234817093768),(373,14430150854),(376,7822320290749328597077),(377,1441187618846269481),(378,53171270002046201483275128001089699846),(379,563009333827960877),(383,4612231000715973435398),(387,130869946512859810716950534),(390,106114751733804),(391,122060556165148),(392,106114751537196),(394,105564995911725),(399,14227611673),(400,231454446231588),(402,37783396357865254651371526),(406,12819325111),(407,2408730958509805123336892253019947327749169172),(413,120960776331424),(418,14430052454),(436,9297996782744185086015),(439,11437373174605322534943),(440,1761470),(442,122608499957929),(446,68727597736004),(448,30239321391109),(449,855786744208261148),(451,6936696429028427145244),(453,102815007866908),(454,104466222637084),(459,563006585048694843),(460,869298094524932241),(468,58337459959424590225145900),(469,846779546565206060),(470,869299194305118252),(472,7121303503347157041196),(476,299614132939454603458536243206),(477,869298640253304876),(479,869299194304921644),(481,842274297670394025),(482,8818399451779358335129),(484,14765719712),(485,120959769247897),(497,125356808052761),(500,1540348726211010582),(508,1540279456911351830),(519,11953940561512800755716),(526,116561655931021),(527,1139516821281218619),(532,179227241021511),(534,14362935495),(536,14362927207),(542,139101174472748),(552,106115422871596),(555,14647169694374115295238),(565,106114751643692),(572,1657456061759889425),(579,14027399313),(594,963886878691082305),(598,855787295844098092),(599,19042721724462630468452358),(601,5050775599488936039954175373156388),(602,8389435437),(603,1121506270660337766),(608,10201563160),(614,954873082366459969),(620,14564384981),(623,14564384969),(624,16711885015),(625,14564384921),(629,16711885013),(630,14564368537),(633,2072797),(634,14564270233),(636,74961407666921881294012561),(649,4464409339151205720070),(653,4612230990268935151622),(658,1117020815994716263),(659,1827031),(661,1826975),(667,120960776274080),(668,1648378493627318318),(669,122060556402833),(670,122060556402848),(671,122060556337312),(676,66527232196653),(700,55617339971801877559967788),(704,614076597166954547013517246508),(707,130855172620390),(708,128108474212454),(710,128108473950310),(712,136904835407974),(714,8707894634869057962028),(715,97318121750572),(721,869297544769175596),(746,623986464046480499360142106697),(756,113945058982869930598899785),(784,65288746528717261757423752),(793,14020088513049668526157),(808,213862125764674),(809,14499438098204019703812),(810,1860053722890649650),(813,220459195531330),(814,1783450743219552262),(820,3514709),(821,3547417),(824,3252489),(825,3318025),(827,869295343665283174),(838,3252503),(844,5704704029),(861,3547433),(866,37783433354926297895436300),(867,3547437),(873,12483739684),(874,3416379),(886,216061149020226),(891,3252551),(897,3514697),(902,3481969),(910,3449173),(914,3383639),(925,900808995714924616),(931,3449189),(942,963859390498111574),(944,1328622920084013102),(951,1116981777828708472),(953,1134996176338190460),(961,217710416461890),(972,855784545454309478),(976,1031433177661751398),(978,968384433085423718),(982,408356786424695808316473282158346184556548),(985,69217792367483099657945190),(991,32039338422149743168847878),(994,6287710403957583072697317876432900),(995,1121524407165583400),(997,68727597735995),(999,106114751733918),(1003,55528692850693),(1045,940872211592954338601718759430),(1082,13903864545800483934175238),(1085,12483231802),(1107,130869946512859811186712582),(1115,32039338422143145293692932),(1118,2324496937014083649545),(1121,217710617993282),(1125,15237573608719084118071),(1134,32039670508590061599113220),(1142,102262635143193),(1147,175926223028269),(1148,846844682090604492249562013718),(1152,563006585048432660),(1156,68727597735981),(1157,68727665008748),(1158,208915598770235),(1160,3416405),(1161,3547457),(1162,450580),(1166,4464409339151407046662),(1170,3383607),(1172,3383655),(1175,3416445),(1178,483348),(1179,6778404905),(1181,6778478637),(1182,6896269359053664636224394347323398),(1184,6778404909),(1186,3355811881),(1191,309521583074398210485763022854),(1193,12483231780),(1198,1071982616738316390),(1199,175926222856224),(1200,60755311598652749063069798),(1206,7010586999660439847014),(1212,206716306907221),(1213,544986138285875268),(1218,14020088513050138288157),(1222,12544330953511867547668),(1225,3416421),(1232,7859182271293690118280),(1239,208915598639163),(1240,66524815949856),(1254,136902687924377),(1256,8560118009301034098824),(1262,12483231764),(1266,1657385140911210513),(1268,64380908375745644525223960),(1272,12953436321),(1273,995414279334731878),(1275,3959717908),(1281,7822257225511138590804),(1283,208915598639155),(1288,1117018059966849061),(1289,1007652),(1293,136902688047273),(1294,6653284008937552151285808593305604),(1295,12618117933655130808342),(1296,5704663065),(1300,483364),(1306,1031433178601300070),(1314,13134536690777708666921),(1315,5704548377),(1320,4612231000716443344941),(1321,68727597736028),(1328,4464440851152175808532),(1330,855785096552456355),(1332,162730741145638),(1333,206716306890825),(1342,12544240881519320178708),(1347,13134568225872584286281),(1356,15385147554160861093894),(1358,11437373172956055093273),(1363,5704736793),(1365,55529028526100),(1367,450596),(1370,1787965339372404740),(1376,7969822190145161560087),(1382,563016480653025286),(1383,563016479713959965),(1387,14351864145614343290884),(1392,869299193969320086),(1393,105565599039508),(1396,563017031751532632),(1398,3407993),(1400,12617969311019002544150),(1405,68727597793372),(1408,3691356201),(1409,1220663),(1410,563016481123303512),(1413,1220658),(1417,1026913084218056728),(1425,963853891261898837),(1426,23488880663),(1430,6778445869),(1432,761200156045508710),(1433,6778445865),(1440,24482445096286304323436550),(1447,109959485259848),(1449,12617996333166656675859),(1452,1441187619047579689),(1457,175926223028265),(1460,3959660569),(1462,107606942186586264648130580),(1465,1135023666813403260),(1467,68727597277225),(1468,11678261401),(1469,139102986403949),(1470,544987237797503046),(1477,563005481980076040),(1478,1261056275853246471),(1479,104465886920727),(1489,1117009263873974297),(1496,139103523274797),(1498,1531272257522393108),(1504,1333091880732508165),(1506,13909408028264096964614),(1517,15906668589),(1518,732949363068065809792615391240),(1527,170436516528135),(1528,1531274456747122755),(1534,76168304069934186304077908),(1535,66498742336049359281397801),(1536,9150314727822211350612),(1543,96725650673923516201844767),(1550,7416419872882147139734),(1554,1414197357163397146),(1558,463926290647719977),(1562,70126146975193350909665413),(1568,1135009372893569078),(1572,175926222757905),(1574,116558433329173),(1575,5704704025),(1586,4381530368342877992108847482986632),(1591,25502392427),(1604,128106528039079),(1607,14647012054643261980678),(1611,544991085953884180),(1616,102763159234220714386595869),(1618,195719848296484),(1629,186922882998277),(1640,31133566489239492302708761),(1653,229256563998821),(1660,46732599918617),(1670,55529296994324),(1677,1135043460841013357),(1685,208915598368813),(1701,208915598581837),(1716,16980353052),(1727,12101951369863938777096),(1728,68727665008741),(1740,12483739699),(1754,905319193217540233),(1758,68727597793339),(1764,175926222970927),(1787,1540348726211158023),(1788,1787965338701504518),(1792,1441187617906696224),(1816,544983937785896992),(1828,696339),(1830,15237560100670256332850),(1832,1531340431739781187),(1838,102262634897459),(1851,195720318328899),(1852,7464194143701107442617580316196870),(1857,13578316908202998235152),(1858,162738995732487),(1868,3691225113),(1908,55531041824793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2442044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x19407e832f169d 0x35c0498597008e 0x273425b805101ba 0xd4413080010582) (w 0x170404a40fd80e6 0x1dd43928df7012b 0x3f403984c70c3a 0x55408b896c8203)) (q (w 0xbbc23f82830a7e 0x51c2f885ef01ba 0x94c1a885870bb6 0x141410584571186) (w 0x29f44bd8ca501ae 0x10b445984030bd2 0x264c48888a30fa2 0x39243be870d0eee))) (q (q (w 0x40e03984c70c32 0x18840d485790ee5 0xd4427a806b035e 0x3f406081030182) (w 0xe7406d81ea8207 0xd4465088a71166 0x1e0445187d10916 0x1ddc48887750e4a)) (q (w 0x3f403984c70c32 0x25c01781010206 0x1f9408984c0805f 0x25c00f87df0f2e) (w 0x2bc43d40db894a 0x131454383970e86 0x286c26684b70806 0x98400083530b82)))) (q (q (q (w 0x287a057c01f0982 0x176c29181b7171e 0x1f84196826b03d6 0x1c94494892f121a) (w 0x18642e087750eee 0x36c05784c7003e 0x7c01784c1094a 0x230c1dc402f812e)) (q (w 0xdbc22b865d060a 0xc1c5578e491b92 0x244c3ba89250636 0xada057c9790f02) (w 0x36e1c180bb0b2e 0x294a067c0cf0191 0x406060853d0a0a 0x138c080850915f5))) (q (q (w 0x17404b85c10a4e 0xbc2558073019e 0xc1c06080d48203 0x149c271861b0f02) (w 0x1cc43288a30fa2 0x33c02e81010956 0x12401784ab00e6 0x14ea080c003010e)) (q (w 0x1a6443d809d04b2 0x1f9429387df033e 0x17043f984e10f2e 0x27604b801f0982) (w 0x138404e83530579 0x27604b801f0fe6 0x25600f87970129 0x1302081c5d70589))))) (q (q (q (q (w 0x21c017809d012a 0x12404b801f0006 0x12cc42a402f8202 0x3242c88b2d10b6) (w 0x88c02e835d139a 0x13d46328c1c812b 0x254043409d80d6 0x24045a740958006)) (q (w 0x88c06e84b301ae 0xb044e684b700a2 0x2541a880730002 0x14604382610006) (w 0x22ac3da889502bd 0xc02f8050812b 0x33c02e800280a3 0x14404384ab00e6))) (q (q (w 0xc02f8097005e 0x7c017809b005e 0xf42017c049012e 0xdc0f5827d028e) (w 0x76c281817902e6 0x1a6443140519ad2 0xe407e80510c12 0x5d43ae4051803e)) (q (w 0x66c0ca84ad00f2 0x35a406b839d10e6 0x247428982110182 0x216c44d8699122a) (w 0x249400d801f0072 0x39da064c61b0eea 0x2bc1088d6916f6 0x186c3bb89930d32)))) (q (q (q (w 0x2840ed853e815f 0x8440608d690336 0x215453e8ca101ae 0x13d407980d2819f) (w 0x3240578853019e 0x1ddc49289110036 0xe430d87750f02 0x25c0178051003e)) (q (w 0x15c00180870092 0x12404b801f0072 0x325c39d4057805e 0x66c06880d701f6) (w 0x19403b811b0af2 0x35a40498245004e 0x18641a882110182 0x9aa013c073098e))) (q (q (w 0x1fc1e1832d078a 0xd4401380ef126a 0xe4001805100ae 0xbc0248097003e) (w 0x2cb40014027810e 0x984013800110c6 0xbe01780870c12 0xc017805f004d)) (q (w 0x1834000805c804f 0x9c04382610006 0x1460f4819a805f 0xbe0138611005d) (w 0x9c27680cd0005 0xcc0164057805e 0x24741ce836901b6 0x9c01780870182)))))) (q (q (q (q (q (w 0x12445187d10666 0x17407f861a80bb 0xc02b87d11146 0xc02f802f0092) (w 0x2c2c2544057805e 0x294c1fe85ff0a0a 0xbc001837d1b02 0x2ff202ec02709da)) (q (w 0xf0c08680dd024a 0xe74532815910fa 0x1e0448988a71892 0xd4445187d10c36) (w 0x124402e8865035a 0xbc01384ed0006 0x15e024808700ae 0xcc05d807700a1))) (q (q (w 0x14611987e113d2 0x2b3402883670145 0x15c3fa805f0f2e 0x540018027005e) (w 0x9e01386110092 0x9c017c12112a5 0x8b40e3882f1422 0xba024c0270166)) (q (w 0x2cc11680491626 0x2ccc413402f804e 0xbe0178003189e 0x149c11684df01a9) (w 0x48410e89528093 0x2cc11681dd1036 0x136026846a80a3 0x218c02bc11d07de)))) (q (q (q (w 0xbc059822d00a2 0x682017c003004e 0x99429b8195089e 0x8b4276803f005a) (w 0x1602016c233004e 0x183401683630762 0xb6013822d0166 0x8b4059802f00ae)) (q (w 0x24ec43d402f804e 0xba02bc27500a3 0x17618d80031282 0x20ba02fc9370005) (w 0x35c1c340739602 0x24ec0a9887a810f 0xc8436182a7051e 0x24e17d85cf0446))) (q (q (w 0x1eb432a807d1279 0x18e40788493092e 0x19a43c68d0d0c66 0x1d2c3a380b90d8e) (w 0x100c52287430e9a 0xc7417d85cf0446 0xd3405a407d8c56 0x9c26088650147)) (q (w 0x1f6c051881a815f 0xc0578093004e 0x24e02e802f004e 0x15a051cee90005) (w 0x28c0174057869e 0x15c42c40938126 0xbc01380030126 0x1f4458405780ba))))) (q (q (q (q (w 0xd3413a887b0006 0x10c4018407d804e 0xb7412b80470a4a 0x2b841a08129024a) (w 0x1f402484f5035e 0x20bc116834d04ce 0xc6013811d119a 0x218c0188a470fe5)) (q (w 0x88c02b88f1119a 0xc602e802f0006 0x8b411984eb0791 0xa2024c0270062) (w 0x99429b89a1089e 0x8b4276803f069a 0x2ad449b40298466 0xaac23a80710cf2))) (q (q (w 0x2e2c361804f0096 0x88c17d82f70642 0x218c01487f30b9e 0x22843e688f100e6) (w 0x9c0018049105e 0xa014c031005e 0x3e4726402f9666 0x1d1c0a08b6d0f8e)) (q (w 0x1e1c3c689290e3a 0x27dc4c28213044a 0x244168887b0c56 0xc6077850906b6) (w 0x24d441481bf10f5 0x3bc01887db047e 0x1e7c413817b0a12 0xc18d802f1042)))) (q (q (q (w 0x134133403f804e 0x2164024c1f1069a 0x1704126404b8fd6 0x12e025804d843a) (w 0x87402580e30661 0xc40738b128097 0x21ec18e862b13ee 0xd3c1d688290312)) (q (w 0x5ec077811d03c6 0x20843cf88271036 0x9c001803f0096 0x20c455580028063) (w 0xeea01fc02901de 0x4741a783ad13ee 0x874077803f10ca 0xc0188831119e))) (q (q (w 0x209a018c029004e 0x173c111802f049a 0x134001403f8006 0x93401d88588097) (w 0xc2e78223004e 0xc60148031007e 0x245401fc03b10c9 0xc446780ef004e)) (q (w 0x12c41740318052 0x1364f883ee8097 0xc4478804b1199 0x20ba014c60d0052) (w 0x14ac0e0402f805e 0xbc01d88628063 0x2a72014c029004e 0xbe1ce81451cba))))))) (q (q (q (q (q (q (w 0x11ac2f8852b0261 0x14040ec404b85de 0x1dc0cd811b02ae 0x60c23583f3009f) (w 0x2cc1168199059e 0x1f6c0c683bf00af 0x8b41ea8b33104e 0xb401480030166)) (q (w 0x6ca016c0270666 0x1760018027028a 0xeb41b181f10241 0xccc30b81b30312) (w 0xb4013800300ba 0x1e7c566405d8052 0xa4016800300ba 0x13b40ed82be805b))) (q (q (w 0xefc12c805680bb 0x15e01381f10166 0x233a038c0ef1555 0x7c402b807100ba) (w 0xc01688310982 0x2ddc014402d804e 0xb4044802880af 0x1ce0f883ca80e3)) (q (w 0xdac037829302cd 0xc8450986d70d86 0x2362037c5c50432 0x7427a807313e6) (w 0x228c30b88cf0082 0x30b42e282fb0982 0x1c44188003005a 0x7c402e80270052)))) (q (q (q (w 0x7603884c1004e 0xfba016c10f0051 0x1f6a020c22d0166 0x219202ec81b0092) (w 0x17401684c10092 0x12602b801d004e 0x9c024803b1035 0x9c00e803f003a)) (q (w 0xfe08a88f8803b 0x12626180830159 0xfc2026c3ab0099 0x11444f8405786c6) (w 0xfc40d407180ae 0xfe267839d023a 0x33ac2ff87d70089 0x2494392803f0082))) (q (q (w 0x133c30c87750eee 0x14ac293846b1052 0xfe3cf88210a46 0x17040a28dbd1039) (w 0x2072022c003004e 0x1c340258071121a 0x186c3bb877d125e 0x92c2e081390c2e)) (q (w 0x9c001803f008a 0x242400e8029005a 0x8ea016c0290006 0x7240e1887d01c2) (w 0xe74020805700e2 0x1c9433588f916a6 0x187c3ba8781124a 0x11ac46c84cf022a))))) (q (q (q (q (w 0x185c291852b0a4e 0x219441888a30272 0x42c03188ce807f 0xcdc10f80e9008b) (w 0x249448889930f8a 0x3b43ba877711b2 0x26402483230c3e 0xe740a282cf10fa)) (q (w 0xfc025c1eb1146 0x20c4001802710ca 0xfe00e8029005a 0x2da41f183bb0099) (w 0x74295846b0082 0xb4013803f023a 0xfe013803f0496 0x14c2b186010211))) (q (q (w 0x86417d85c5042e 0x1e0435d87750e4a 0x133c30f87771326 0x228c291852711b2) (w 0xa401688310006 0x219201fc03f003a 0xfc12588310096 0xc014801d005a)) (q (w 0x14140b0401d804e 0x18e406b8165030a 0x1b54497893506da 0x13143f340298c56) (w 0x1fcc30682b50fd6 0xb60f984c30116 0x22843e682951161 0x22c27682c1119a)))) (q (q (q (w 0xd5c045403f813a 0x1fb41ac802c8097 0x7cc261804b0fe6 0x183462788c4805b) (w 0x2162026c8d710b6 0xa407386cb153a 0x17041cc80b31b32 0x7cc1ce860d06b2)) (q (w 0x51443d862b059e 0x1460a280508053 0x14e116820107dd 0x1f7a02bc93b0165) (w 0x15c01f8c4d122a 0x664163860d005a 0xd64167839903e6 0x2ca031c14510f6))) (q (q (w 0xb3c1cc805180a2 0xa4026407186b2 0x6040318359058e 0xd64167839900e2) (w 0xb040254029828a 0xa40f5404d83e6 0x32241d440298496 0x23344e882eb0302)) (q (w 0x1c743a381411802 0x14140c786390f1a 0x4ac29d80d71a36 0x21ec315818309c6) (w 0xa440328357028a 0x31445881990f9e 0x740ed8029059e 0x9a031c003004e)))))) (q (q (q (q (q (w 0xb401f800300a2 0x1fcc1ab829100c6 0xc0ed80290002 0x740cc87cf04c2) (w 0x51443d82cf03e6 0x8cc29d402d804e 0x6f474c8ba309b2 0xfe43d802904c2)) (q (w 0xdb411981650329 0x245436a88cd01ae 0xbc3658e99189e 0xb3c0f9839d07c2) (w 0x51443d83230c56 0x15a017c261037a 0x235c01783991d32 0xb3c43d802d007e))) (q (q (w 0x76c01481bd028a 0x741308003004e 0x77c0da402982a2 0x46a016c3ed07d6) (w 0x1f2c03f402f8a02 0x7cc276804a807f 0x1f3c2eb82048097 0x40a028c0770166)) (q (w 0x15e03b80bf04fe 0x664167818300a1 0x12d4013801d028a 0xfc00140518006) (w 0x14401381450052 0x1342ea402982a2 0x1834467811d059e 0xd6416382b51166)))) (q (q (q (w 0x7c42ea403f91e2 0x22cc1ac830d07e2 0x2a9c3fa404d856a 0x21ec046852b001e) (w 0xad4116827503ca 0x23c41ac860d119e 0x1834467804d014a 0xb1c46c82b51166)) (q (w 0x3e01f88f106b2 0x2425b8cd10fe9 0x22cc46c800f0276 0xd6415a88cf058e) (w 0x112004c8f10c1a 0x249448883370156 0x187c45987750eee 0x149c02b8049090e))) (q (q (w 0x228c3e880ed11b2 0xd5c3fa80030012 0xe74014801d0636 0xf941f083e7059e) (w 0x24ec43e4009804e 0x3c1f18008801f 0xd5c3fa8003028a 0x260148027003a)) (q (w 0x542007c30d0081 0x2601488650012 0xe644328b2d0185 0x1a64467403f859e) (w 0x3a64260804b008b 0x2c0c095404990ca 0x1361f187f48097 0x51443280490096))))) (q (q (q (q (w 0x2401f82cf0306 0xc013801d0052 0xfc40f8804c807f 0xa418680410b46) (w 0xfc0048027003a 0xc0148865165a 0x26013801d0016 0x20bc431832300bd)) (q (w 0x240a2887b0c12 0x35a4027400b804e 0x1a6449b8826803b 0x82442a40298646) (w 0xa201fc05d10b2 0x76c062803f0c22 0x514001801d00fe 0x18441f38183059e))) (q (q (w 0x4e4004800b07c2 0x2f6c101401d804e 0xfc014807e807f 0x7430881450006) (w 0x51414c80270012 0x185c1b1801d004e 0x9c01d81510016 0x14ec27c853e8017)) (q (w 0xb3c1f381db09e6 0x544308835706b2 0x46c082819a803b 0xa45b4807e8053) (w 0x13cc29f80b1001a 0x664167818307ce 0x742938371028a 0xe4001843d0c22)))) (q (q (q (w 0x24013800b06ae 0xfe0048bb1003b 0x1260f5837500a5 0x12e43180e51199) (w 0xd6402582a90a91 0x741ab80390696 0xdc4001800b03de 0x9c004803f07c2)) (q (w 0x22005c0090c22 0x3664037401d8c12 0x1fc41788a10f9a 0x2cb414c403f8006) (w 0x47401383110006 0xb3c0f9800b07e6 0x752025c027028a 0x9c025802d805a))) (q (q (w 0x7401f404b8016 0x12c1c281ef087a 0x26408e839d0012 0xca200ec027059e) (w 0x10f414c83230432 0xfe1c281ef00fe 0xfc41381231051 0xe415d8611087a)) (q (w 0x1fc08e801d16d2 0x9c025838503de 0x760a880030012 0xb61cc82cf0059) (w 0x7bc1c2841f00fd 0x2c00e8003005a 0x2fa001c0270012 0x2ea004c0471b6a)))))))) (q (q (q (q (q (q (q (w 0xe32005c13d03c2 0x3d43b7401d865a 0x79c167402781f6 0xfb2016c3eb07e6) (w 0x74a01cc2cf03ae 0x11aa01fc0b3061a 0x2cc01683110072 0xe60338676805b)) (q (w 0x66c0ba80790021 0xc0c0d2404b832a 0x1462d982c4809b 0x122029c5570005) (w 0x184c0014049828a 0xa3416d83f080af 0x1634118830d06ae 0x182c001405d8006))) (q (q (w 0x18e307800280bf 0x103a032c56d0005 0x14c2e9406780a6 0x1c6029822680df) (w 0xa03cc4170005 0x1ecc001407d8456 0x20e12d800280ff 0xa044c5890005)) (q (w 0x28d4001408b8f42 0x24e4ae80028123 0xa04ec58d0005 0x4d400140a3986a) (w 0x2ae2ca8002814b 0xa057c2310005 0x16400140b1846a 0x5e029801680b3)))) (q (q (q (w 0xa015c0530055 0x14ac0e540038032 0x5dc0c94019808e 0x1fcc00a888e80a7) (w 0x6241df40158076 0x2c0441840b5828a 0x24e1288092817f 0x2740518b3100fd)) (q (w 0x24e0a3809280ff 0x20a051c2610055 0x1f44b0408380b6 0x1ac0d481af0022) (w 0x46116835709ea 0xc340078069059d 0x1e1c49280a6801f 0x1fac0968d2b0552))) (q (q (w 0x1a602b889910e2 0x253c261833b1645 0x63451087e50f2e 0x1f4034885880fb) (w 0x28c024800f1b32 0x27402b83d50022 0x3e049803d0866 0x4618d8a21012d)) (q (w 0x19444bd86ef00cd 0x12c6a58c6f0a0a 0x1fb41958cbb01ae 0x24444978e510022) (w 0xf4219861d0eee 0xb2418d82d30126 0x16c1a28b230066 0x1f8a008c057012e))))) (q (q (q (q (w 0x16e510804b8136 0x25c164831b0022 0x42c1f4401180ae 0x24bc386815b0046) (w 0x1df406b87251226 0xcac3ba87810eee 0x62011c1390c3a 0x21d42fa80990bb6)) (q (w 0xf7c1ce83a71682 0x1b943b2808503ea 0x226c5578a990442 0xc6c01184c70f82) (w 0xbf42e48139007a 0x214c0af885a8033 0x25c11e80190f4e 0xc03d802b00ae))) (q (q (w 0x98400884f500d6 0x1f82008c0930866 0x1f8c3f28797002e 0x6602b80971442) (w 0x366402b82c905a6 0x232c07b8a2880cf 0x1dd428380f101be 0x131c4bc8ae90656)) (q (w 0x21a4444862b0916 0x5c43940698f5e 0xab203dc7c11136 0x1dd404580d70e4a) (w 0x131c4bc82790656 0x25c130806900f6 0x3dc369409b80ae 0x3c406f85070caa)))) (q (q (q (w 0x25e41958ae90eea 0x310442d848b098e 0x25c130809b0f4e 0x216a04dcd9900ae) (w 0x8f401184c700f6 0x1ac001802b0136 0x446cc806709ea 0x24c01e800f012e)) (q (w 0xe13080570866 0x21c43f580ad0259 0xae4055400f9132 0x165c0b88007083a) (w 0x253a003c057034e 0x964014401189a2 0x6641678077001a 0xf402b80b30b02))) (q (q (w 0x3a006c0490126 0x2dcc02483d500fa 0xc02b800d1b32 0x360248093007a) (w 0x225445584c7129d 0x1eac54c400f8f6a 0x29ac528877710d6 0xcac06b812b001e)) (q (w 0x36641ab85c91406 0x42c1618012801f 0x8e419a8339073a 0x35c095842d0116) (w 0x29ac3ba89250656 0x3c46788650146 0x341ab803f1b32 0xf400180570092)))))) (q (q (q (q (q (w 0xe741c6400d8126 0x25c51087e3123a 0x244472880330636 0x7e4003400f80ae) (w 0x24945f7800e800f 0xbc453587750eee 0x98c16480970636 0xc6c169801900ae)) (q (w 0xc6c02d80570592 0x3404b80030592 0x1dc028400f80ae 0xe2c05d890b0b2e) (w 0x4e01980af0bfe 0x7ec2148b7d023d 0x1e0c46e86f70d1a 0x352c63782f50042))) (q (q (w 0x37245578e49122a 0x1ddc4928913125e 0x6618d87750f02 0x15c0198007012d) (w 0x1efc29c89e4800f 0x1bb41d3875b1056 0x1ab2011cc6f123a 0xfd40388a1d0ce6)) (q (w 0x8a002c3f7000a 0xcc00540299b92 0xae06b82590017 0x165a009c0130656) (w 0x21440d38069052e 0x5a01fcd9904c2 0x21543da886d112a 0x310411b89ae8093)))) (q (q (q (w 0x1407b8029109e 0x1c0c3868bef1a96 0x37c4928913125e 0x1ddc3bf877d0042) (w 0xca419587750f02 0xfc02484d114d6 0xf413080131b32 0x15c09c80970126)) (q (w 0xcac015887c800b 0x219444885130636 0x1600287d11146 0x1ebc441831b0021) (w 0x72a009c8511102 0xe741d3887508f2 0x88404281f507be 0x2abc29386e50eca))) (q (q (w 0x1ed444a80951532 0x23da010c2fd0b92 0x1c345f781f502ba 0x1e043be89251226) (w 0x13445358e310eea 0xbf42e4831b0042 0x215426880c68043 0x4c01087a710a6)) (q (w 0x192009c057012e 0x16cc3818b411afe 0x82c1d283a7117a 0x2abc48e83b90efe) (w 0x134417e8a6b1c62 0x228c43288911166 0x4e400280130fa2 0xc0068097001e))))) (q (q (q (q (w 0x208a001c057013a 0x16410879f0022 0x102006c0f10701 0x14ac017846b059e) (w 0x65a007c0b3045a 0x3c29e853f02ae 0xb41b182590796 0x209a007c22d0166)) (q (w 0x29c414401196ee 0x253c54c84c70d96 0x20843cf881b0636 0x2ddc02b80110112) (w 0x8612c80728027 0xc6c10a8cf90fea 0x4c46788651062 0xc6c002402980ae))) (q (q (w 0x160088b771036 0x14008c0bf10c9 0xc02b800f0052 0x25e40418828800b) (w 0x206c00b8019103a 0x9dc40f88210f3e 0x3e02b8433012e 0x25c5918e5105fd)) (q (w 0xfe200cc7771222 0x226c06b84c71582 0x1c943bb817f0656 0x13d418d861b0eea) (w 0x25c05380190182 0x1dd4492808900ae 0x214c17f40198c36 0x249400d80190053)))) (q (q (q (w 0x25c007861b0eea 0x2ec1b4400f80ae 0x247406084f5026e 0x228c432889105a6) (w 0x15c044800f0fa2 0x37246a58022801f 0x207c410881b1046 0x110200cc057012e)) (q (w 0xfd444a88bd1682 0x257c6e483a707ee 0x32c00f812702fe 0x640148057012e) (w 0x24bc381870d0036 0x1dfc3be89251226 0x186c3ba87810eee 0x1ba00cc057012e))) (q (q (w 0x17dc09f87590b4e 0x2d04381870d15ae 0xe941d380df117a 0xee43bf877d041a) (w 0x1344195800d1362 0xc0430d8aaf123a 0x22cc418831b003e 0x1f4445188651122)) (q (w 0x15c04b800f0032 0x3e0098010801b 0x3400780190021 0xe001800506be) (w 0x209a002c9f10169 0x3644c87bd0a36 0x1744388c4d1269 0x25c04989f1000a))))))) (q (q (q (q (q (q (w 0x22643de804300ae 0x16cc055400580ae 0x1634c8004801f 0x134442d834510a9) (w 0x15c42c82b3159e 0x15c0224005800a 0xc002801190ca 0x3602b800c800b)) (q (w 0xbfc40d40138d32 0x3400987a710a6 0x18c00180050022 0x7ac0a288ec8007) (w 0xc02b88cd03b6 0x84002c0030fe6 0x1fc0138052801b 0xc04e835713a2))) (q (q (w 0x7ac16780b7017a 0x7c40ed82590a7e 0xb4059804e8023 0x444178b0103e2) (w 0x14fc0a382cf0142 0x76c12c803703d6 0x3400281f110c6 0x5144ee40058006)) (q (w 0x233407781db03d6 0x16001800500ae 0x1f3400b830f10f5 0x96447888631142) (w 0x2334002888f03b6 0x218c34c800300ae 0x18c02b8003119a 0x61a002c03b0007)))) (q (q (q (w 0x534145400d828e 0x2f1408580af0692 0x24446fb8af11ca2 0x25e43ba87770e4a) (w 0xd1421182471646 0x3404b82530122 0x1f6a008c0570112 0x1f9417f401384ee)) (q (w 0x1aec065801f1d0a 0x44009861b0f02 0x1404b82d30006 0x1c571401780ae) (w 0xc7c0758b8d064a 0x2c12003c057012e 0x287424c83fd001e 0x22dc0ff86710656))) (q (q (w 0x392465d81190f06 0x12c3cb8d4b18de 0x24c211803d000e 0x1e0433582610122) (w 0x39443bf8703125e 0x98c53587771222 0x15c04b82f105a6 0x2ffc085810c800f)) (q (w 0x3640fc8a610386 0x3e04b831f01d6 0x4c007879705fd 0x2444728800706ca) (w 0x29ac3c087770cd6 0xc00b826305e2 0x15c002809705a6 0x4428d8012800f))))) (q (q (q (q (w 0x135417887e50f2e 0x25c16980070566 0x1e02b8003000a 0x18407d80b10069) (w 0x1ac052400f80f2 0x2c94578401180b2 0x1ce437b842916fa 0x31bc6a5865b0f06)) (q (w 0x1dd43bb8725125e 0x208441484c712f2 0x14145bb800a8027 0x26344bd886b01ae) (w 0xbfc1fa80b91136 0x1ddc35d89111d0a 0x4c30d87750f02 0x2e00884330f4a))) (q (q (w 0x3092009c0330039 0x20743158c0f02d6 0x1c455a81fd0026 0x1344354869d1976) (w 0x194432d87830232 0x5e72488211046 0x2fc45da8077010d 0x21ac26880330176)) (q (w 0x5c17f80b9112a 0x2f1200bc2af0182 0x352c00b80251042 0x24444978e8518de) (w 0x1e043bb89130d76 0x44005861b0eea 0x20404f8bdc8017 0x194c35286af03a2)))) (q (q (q (w 0x2d8c72481a3191e 0x86c10689130d76 0xc0412487811362 0x1f4445188310c36) (w 0x4e419980cb0016 0x4402b8005012e 0x2bb2005c003000e 0x10ec24f401785ca)) (q (w 0x17dc741826d09a2 0x12bc38a82d905aa 0x7340e28b631bf2 0x244c35d89110e1a) (w 0x1ddc3be89b10c0a 0xc0449a832b0f02 0x1f4445188310c36 0x2c07780cb002e))) (q (q (w 0x1c00280970022 0x18c001833300ae 0x1c00a8002800f 0x41c03b80088017) (w 0x23c0468311090e 0x19dc0f881630352 0x13d402b834d0072 0x4a401840118006)) (q (w 0x1c743c68a06802b 0x2200bc4a10656 0x234188848700ea 0x19dc0f88011011e) (w 0x5bc3b740118006 0x11c09480150f32 0x21ec17988750132 0x1c00087cd0026)))))) (q (q (q (q (w 0x3c5bc81390006 0xc041ef8089001a 0x3e00180070002 0x13d46da82e9008d) (w 0x560be80148033 0x21ec00b83fd0032 0x3c0778509126a 0x2d8c1ef839d0346)) (q (w 0x2de418080550dca 0x122c008888f001a 0x22843e687a511ae 0x15c0018001119a) (w 0x2c044800711e2 0x1b142ff8944801f 0x11c243800900da 0x545bc82f9042a))) (q (q (w 0x28a42e4887b065a 0x223c006831516f2 0x2c0078215000a 0xc00082610112) (w 0x1d82004c00711e2 0x39e45ee85f70b6e 0x21ec179825d1682 0x7c3e683330026)) (q (w 0xc041ef8057119a 0x2e00180070002 0x16dc2e3820d11b9 0xb542f88bc104d2) (w 0x312449a84af05b2 0x2d8c0d1800b01de 0x1b9435b876507be 0x14447830100aa)))) (q (q (w 0x233445087cd0666 0x23c4001800100ae 0x68c054400b800e 0x38045ac8a69009a) (w 0x2a6437286b70eca 0x1444785c91452 0x24458800b042a 0x22843e6833311e2)) (w 0xc0008057119a 0xa7c02f8063000e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h48 h52 h56 h58 h59 h63 h64 h109 h120 h122 h123 h125 h128 h154
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u154 := negOk (f:=f) (i:=154) (fun eq => h154 ((endpointIff z 25 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3965,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z821 1),Z1724,(R u57 Z2926 57)⟩,⟨⟨(R u7 Z305 7),Z4065,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1015,(R u56 Z2023 56),Z3386⟩,⟨Z484,(R u56 Z1200 56),(R u109 (R u101 Z2317 101) 109),Z3656⟩,⟨Z652,Z1528,(R (R Z2641 u113 113) u123 123),Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3985,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u26 Z881 26),(R (R Z1763 u97 97) u102 102),(R (R (R (R Z3077 u28 28) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z340 7),Z4097,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1073 u69 69) u117 117),(R Z2142 u58 58),Z3458⟩,⟨Z519,(R u57 (R u26 Z1245 26) 57),(R Z2381 u102 102),Z3713⟩,⟨(R u7 Z710 7),Z1555,(R Z2696 u120 120),Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z932,(R Z1841 u52 52),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z387,Z4128,Z387,Z387⟩,Z1126,(R (R Z2222 u105 105) u123 123),Z3528⟩,⟨Z559,(R (R Z1389 u89 89) u123 123),Z2483,Z3774⟩,⟨Z754,Z1589,(R u56 Z2764 56),Z3923⟩⟩,⟨⟨⟨Z182,Z4045,Z182,Z182⟩,Z970,Z1870,Z3328⟩,⟨⟨Z451,(R Z4150 u48 48),Z451,Z451⟩,(R u71 Z1165 71),Z2255,Z3613⟩,⟨Z597,(R Z1443 u90 90),(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨Z795,Z1633,(R Z2832 u63 63),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3971,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z859 u89 89) u113 113),Z1729,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4071,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1020,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3412⟩,⟨(R Z492 u90 90),Z1210,Z2348,Z3665⟩,⟨Z680,Z1535,Z2675,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3991,(R u65 Z65 65),(R u65 Z65 65)⟩,Z891,Z1788,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z344 7),Z4105,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1100 u30 30),(R Z2165 u105 105),Z3488⟩,⟨Z525,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u109 Z2411 109),Z3721⟩,⟨(R u7 Z722 7),Z1564,(R u37 Z2706 37),Z3906⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,Z943,Z1845,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z396 1),Z4134,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1132 7),Z2227,Z3572⟩,⟨(R Z570 u28 28),(R (R Z1393 u89 89) u123 123),(R Z2487 u128 128),Z3780⟩,⟨Z769,Z1594,(R u56 Z2768 56),Z3927⟩⟩,⟨⟨⟨Z186,Z4050,Z186,Z186⟩,(R (R Z992 u28 28) u52 52),(R u37 Z1906 37),Z3337⟩,⟨⟨Z455,Z4156,Z455,Z455⟩,(R u71 Z1172 71),Z2260,Z3617⟩,⟨Z605,(R Z1468 u30 30),Z2579,Z3829⟩,⟨Z799,Z1653,(R u56 Z2862 56),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3975,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u26 Z869 26),Z1737,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z327 71),Z4077,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1025,Z2117,Z3432⟩,⟨Z499,Z1222,(R u109 Z2356 109),Z3689⟩,⟨Z699,Z1542,Z2682,Z3878⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3997,(R u65 Z70 65),(R u65 Z70 65)⟩,Z903,(R (R Z1817 u97 97) u103 103),Z3166⟩,⟨⟨(R u71 Z364 71),Z4111,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1106,(R Z2193 u59 59),Z3501⟩,⟨Z535,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2418,Z3746⟩,⟨(R u71 Z736 71),Z1580,Z2722,Z3910⟩⟩,⟨⟨⟨Z159,Z4035,Z159,Z159⟩,Z950,Z1858,Z3318⟩,⟨⟨(R u65 Z418 65),(R Z4139 u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1141 7),Z2237,Z3579⟩,⟨Z576,Z1428,(R u57 Z2499 57),Z3786⟩,⟨(R Z780 u48 48),Z1600,Z2773,Z3935⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4056,(R Z269 u5 5),(R Z269 u5 5)⟩,Z997,(R u37 Z1911 37),Z3353⟩,⟨⟨(R u26 Z460 26),Z4165,(R u26 Z460 26),(R u26 Z460 26)⟩,Z1184,Z2265,Z3635⟩,⟨Z628,(R Z1472 u30 30),Z2613,Z3837⟩,⟨Z803,(R Z1657 u128 128),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,Z877,Z1758,(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z334,Z4085,Z334,Z334⟩,Z1050,Z2135,Z3439⟩,⟨Z509,(R Z1234 u120 120),(R u109 Z2365 109),Z3707⟩,⟨Z703,(R Z1551 u90 90),Z2689,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4002,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z917,Z1829,(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4116,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1118,(R (R Z2217 u105 105) u123 123),Z3512⟩,⟨Z546,(R (R Z1365 u28 28) u59 59),Z2462,Z3754⟩,⟨(R u71 Z745 71),Z1584,(R u56 Z2757 56),Z3917⟩⟩,⟨⟨⟨Z164,Z4041,Z164,Z164⟩,Z961,Z1866,Z3323⟩,⟨⟨(R u26 Z443 26),Z4145,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u7 Z1149 7),Z2250,Z3596⟩,⟨Z593,Z1438,Z2547,Z3810⟩,⟨Z788,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z2802 u102 102) u117 117) u120 120),Z3939⟩⟩,⟨⟨⟨Z290,Z4060,Z290,Z290⟩,Z1004,(R u37 (R u7 Z1971 7) 37),Z3375⟩,⟨Z473,Z1193,Z2269,Z3651⟩,⟨(R u109 Z635 109),(R (R Z1496 u89 89) u125 125),(R (R Z2619 u52 52) u59 59),Z3860⟩,⟨Z811,(R u37 (R u1 Z1677 1) 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3966,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z840 65),Z1726,(R u57 Z2927 57)⟩,⟨⟨(R u7 Z306 7),Z4067,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1017,(R u56 Z2030 56),Z3388⟩,⟨(R Z489 u90 90),(R u56 Z1201 56),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3658⟩,⟨Z657,Z1529,(R (R Z2642 u113 113) u123 123),Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u26 Z882 26),Z1765,(R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z341 7),Z4099,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1075 u69 69) u117 117),(R Z2143 u58 58),Z3469⟩,⟨Z520,(R u57 Z1248 57),Z2382,Z3715⟩,⟨(R u7 Z713 7),Z1556,(R Z2698 u120 120),Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z935,(R Z1842 u52 52),Z3257⟩,⟨⟨(R u1 Z389 1),(R Z4130 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1127,Z2223,Z3530⟩,⟨Z564,(R (R Z1390 u89 89) u123 123),(R Z2484 u128 128),Z3775⟩,⟨Z758,Z1590,(R u56 Z2765 56),Z3924⟩⟩,⟨⟨⟨Z183,Z4047,Z183,Z183⟩,Z971,(R u37 Z1873 37),Z3331⟩,⟨⟨(R u26 Z452 26),(R Z4151 u48 48),(R u26 Z452 26),(R u26 Z452 26)⟩,(R u71 Z1167 71),Z2256,Z3614⟩,⟨Z598,(R Z1444 u90 90),(R (R Z2563 u52 52) u58 58),Z3826⟩,⟨Z796,Z1634,Z2850,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3972,(R u65 Z21 65),(R u65 Z21 65)⟩,Z864,Z1732,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z319 71),(R Z4072 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1021,(R u57 Z2067 57),Z3424⟩,⟨Z493,Z1213,Z2349,Z3666⟩,⟨Z684,Z1536,Z2676,Z3875⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3992 u48 48),(R u65 Z67 65),(R u65 Z67 65)⟩,Z894,Z1799,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z361 71),Z4106,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1102 u30 30),Z2170,Z3491⟩,⟨Z526,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R u109 Z2412 109),Z3722⟩,⟨(R u7 Z723 7),Z1565,(R u37 Z2710 37),Z3907⟩⟩,⟨⟨⟨Z155,Z4015,Z155,Z155⟩,Z945,Z1848,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),Z4135,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1135 7),Z2231,Z3574⟩,⟨(R Z571 u28 28),Z1425,(R u57 Z2490 57),Z3782⟩,⟨Z770,Z1595,(R u56 Z2769 56),Z3928⟩⟩,⟨⟨⟨Z187,Z4051,Z187,Z187⟩,(R (R Z994 u28 28) u52 52),(R u37 Z1907 37),Z3339⟩,⟨⟨(R u26 Z456 26),(R Z4157 u63 63),(R u26 Z456 26),(R u26 Z456 26)⟩,(R u71 Z1174 71),Z2261,Z3619⟩,⟨(R (R Z621 u5 5) u45 45),(R Z1469 u30 30),(R u122 Z2581 122),Z3830⟩,⟨Z800,(R Z1654 u128 128),(R u56 Z2863 56),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3977,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u26 Z873 26),Z1752,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z328 71),(R Z4078 u63 63),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1032,Z2124,Z3433⟩,⟨Z500,Z1225,(R u109 Z2358 109),Z3690⟩,⟨Z700,Z1546,Z2683,Z3879⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3998 u63 63),(R u65 Z71 65),(R u65 Z71 65)⟩,Z906,Z1818,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4112,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1108,(R Z2194 u59 59),Z3505⟩,⟨Z538,Z1341,(R u109 Z2420 109),Z3749⟩,⟨(R u71 Z739 71),Z1581,Z2753,Z3913⟩⟩,⟨⟨⟨Z161,Z4036,Z161,Z161⟩,Z952,Z1860,Z3319⟩,⟨⟨(R u65 Z424 65),(R Z4140 u48 48),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1143 7),Z2238,Z3589⟩,⟨Z577,Z1429,(R u57 Z2503 57),Z3789⟩,⟨(R Z782 u48 48),Z1603,Z2778,Z3936⟩⟩,⟨⟨⟨Z284,Z4057,Z284,Z284⟩,Z999,(R u37 Z1913 37),Z3357⟩,⟨⟨Z462,(R Z4166 u63 63),Z462,Z462⟩,Z1187,Z2266,Z3641⟩,⟨(R u109 Z629 109),Z1476,(R (R Z2615 u52 52) u59 59),Z3854⟩,⟨Z804,(R Z1658 u128 128),(R u56 (R Z2882 u52 52) 56),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3982,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u26 Z878 26),(R (R Z1759 u97 97) u102 102),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z336 7),Z4087,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1051,(R Z2138 u58 58),Z3445⟩,⟨Z512,(R u57 (R u26 Z1239 26) 57),Z2367,Z3708⟩,⟨Z704,(R Z1552 u90 90),Z2693,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4003,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z919,Z1831,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4118 u48 48),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R (R Z2219 u105 105) u123 123),Z3515⟩,⟨Z547,Z1373,Z2463,Z3756⟩,⟨(R u71 Z746 71),Z1585,Z2758,Z3919⟩⟩,⟨⟨⟨Z178,Z4042,Z178,Z178⟩,Z964,Z1867,Z3324⟩,⟨⟨Z444,(R Z4146 u63 63),Z444,Z444⟩,(R u71 Z1158 71),Z2251,Z3608⟩,⟨Z594,Z1439,Z2548,Z3820⟩,⟨Z790,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2806,Z3940⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4062,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1006,(R u37 (R u7 Z1973 7) 37),Z3382⟩,⟨Z477,(R u56 Z1195 56),Z2273,Z3652⟩,⟨Z637,(R Z1497 u125 125),Z2626,Z3861⟩,⟨(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3968,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u65 Z843 65),Z1727,(R u57 Z2928 57)⟩,⟨⟨(R u7 Z315 7),Z4068,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1018,(R Z2033 u48 48),Z3390⟩,⟨(R Z490 u90 90),(R u56 Z1202 56),Z2329,Z3661⟩,⟨Z659,Z1530,(R (R Z2644 u113 113) u123 123),Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u26 Z884 26),Z1773,(R u122 Z3092 122)⟩,⟨⟨(R u7 Z342 7),(R Z4101 u63 63),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1076,Z2154,Z3471⟩,⟨Z522,(R u57 Z1251 57),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3716⟩,⟨(R u7 Z714 7),Z1558,(R Z2699 u120 120),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4010 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z938,(R Z1843 u52 52),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z392 1),Z4132,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1128,Z2225,Z3531⟩,⟨(R Z567 u28 28),(R (R Z1391 u89 89) u123 123),(R Z2485 u128 128),Z3776⟩,⟨Z761,Z1591,(R u56 Z2766 56),(R Z3925 u48 48)⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z973,(R u37 Z1880 37),Z3333⟩,⟨⟨Z453,(R (R Z4152 u48 48) u63 63),Z453,Z453⟩,(R u71 Z1169 71),Z2258,Z3615⟩,⟨Z599,(R Z1446 u90 90),(R (R Z2565 u52 52) u58 58),Z3827⟩,⟨Z797,Z1637,(R (R (R Z2855 u103 103) u117 117) u120 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3973 u48 48),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u26 Z866 26),Z1734,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z320 71),Z4073,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1022,(R u57 Z2074 57),Z3425⟩,⟨Z496,Z1219,(R (R Z2351 u45 45) u48 48),Z3668⟩,⟨Z696,Z1540,Z2677,Z3876⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,(R (R Z1813 u97 97) u103 103),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z362 71),(R Z4107 u48 48),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1103,Z2179,Z3495⟩,⟨Z529,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2414,Z3724⟩,⟨(R u7 Z725 7),(R Z1577 u63 63),(R u37 Z2716 37),Z3908⟩⟩,⟨⟨⟨Z157,(R Z4016 u63 63),Z157,Z157⟩,Z947,Z1856,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z410,Z4137,Z410,Z410⟩,(R u7 Z1137 7),Z2232,Z3575⟩,⟨(R Z572 u28 28),Z1426,(R u57 Z2493 57),Z3783⟩,⟨Z772,Z1597,Z2770,Z3933⟩⟩,⟨⟨⟨Z247,Z4053,Z247,Z247⟩,(R (R Z995 u28 28) u52 52),(R u37 Z1908 37),Z3351⟩,⟨⟨(R u26 Z457 26),Z4159,(R u26 Z457 26),(R u26 Z457 26)⟩,(R u71 Z1175 71),Z2262,Z3620⟩,⟨(R (R Z625 u5 5) u45 45),(R Z1470 u30 30),(R Z2590 u113 113),Z3833⟩,⟨Z801,(R Z1655 u128 128),(R u56 Z2875 56),Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3978,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u26 Z875 26),Z1753,(R u122 (R Z2998 u90 90) 122)⟩,⟨⟨(R u71 Z330 71),Z4079,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1046 u5 5),Z2126,Z3434⟩,⟨Z503,(R Z1230 u120 120),(R u109 Z2359 109),Z3691⟩,⟨Z701,(R Z1548 u90 90),Z2687,Z3881⟩⟩,⟨⟨⟨Z87,Z4000,Z87,Z87⟩,Z909,Z1822,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),(R Z4113 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1109,(R Z2195 u59 59),Z3506⟩,⟨Z541,(R (R Z1363 u28 28) u59 59),(R u109 Z2424 109),Z3752⟩,⟨(R u71 Z740 71),Z1582,(R u56 Z2754 56),Z3915⟩⟩,⟨⟨⟨Z162,Z4038,Z162,Z162⟩,Z954,Z1863,Z3321⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4141,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u7 Z1146 7),Z2239,Z3591⟩,⟨Z581,Z1430,Z2511,Z3791⟩,⟨Z785,Z1606,Z2797,(R Z3937 u63 63)⟩⟩,⟨⟨⟨Z285,(R Z4058 u48 48),Z285,Z285⟩,Z1000,(R u37 Z1914 37),Z3359⟩,⟨⟨Z467,(R Z4167 u63 63),Z467,Z467⟩,(R u56 Z1189 56),Z2267,Z3644⟩,⟨Z631,Z1487,(R (R Z2616 u52 52) u59 59),Z3858⟩,⟨Z805,(R u37 (R u1 Z1666 1) 37),(R (R u56 Z2883 56) u64 64),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3983,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u26 Z879 26),(R (R Z1760 u97 97) u102 102),(R (R (R (R Z3075 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4089 u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1054,(R Z2140 u58 58),Z3446⟩,⟨Z514,(R u57 (R u26 Z1242 26) 57),Z2368,Z3710⟩,⟨Z705,Z1553,(R Z2694 u120 120),Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4005,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z922,Z1836,(R u122 Z3201 122)⟩,⟨⟨(R u71 Z370 71),Z4120,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,(R (R Z2220 u105 105) u123 123),Z3521⟩,⟨Z548,Z1384,Z2466,Z3763⟩,⟨(R u71 Z748 71),Z1586,Z2760,Z3921⟩⟩,⟨⟨⟨Z179,(R Z4043 u48 48),Z179,Z179⟩,Z966,Z1868,Z3325⟩,⟨⟨(R u26 Z446 26),(R Z4147 u48 48),(R u26 Z446 26),(R u26 Z446 26)⟩,(R u71 Z1161 71),Z2253,Z3609⟩,⟨Z595,Z1440,Z2551,Z3823⟩,⟨Z791,(R (R Z1630 u30 30) u64 64),(R u56 Z2807 56),Z3941⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4063,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1008,(R u37 (R u7 Z1974 7) 37),Z3384⟩,⟨Z479,(R u56 Z1197 56),(R u109 (R u101 Z2304 101) 109),Z3653⟩,⟨(R u109 Z641 109),(R (R Z1498 u89 89) u125 125),Z2627,Z3862⟩,⟨(R u1 Z817 1),Z1712,(R u57 Z2924 57),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3969,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u65 Z849 65),Z1728,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u7 Z316 7),Z4070,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1019,Z2055,Z3410⟩,⟨(R Z491 u90 90),Z1209,Z2346,Z3663⟩,⟨(R Z673 u30 30),Z1534,(R (R Z2646 u113 113) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,Z887,Z1787,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4103,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1098 u30 30),Z2161,Z3472⟩,⟨Z523,(R u26 Z1296 26),(R u109 Z2409 109),Z3718⟩,⟨(R u7 Z716 7),Z1559,(R u37 Z2703 37),Z3905⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z940,(R Z1844 u52 52),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u1 Z395 1),(R Z4133 u48 48),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1129,Z2226,Z3534⟩,⟨(R Z569 u28 28),(R Z1392 u123 123),(R Z2486 u128 128),Z3778⟩,⟨Z764,Z1592,(R u56 Z2767 56),(R Z3926 u48 48)⟩⟩,⟨⟨⟨Z185,(R Z4049 u63 63),Z185,Z185⟩,Z982,(R (R u37 (R Z1888 u5 5) 37) u45 45),Z3335⟩,⟨⟨(R u26 Z454 26),Z4155,(R u26 Z454 26),(R u26 Z454 26)⟩,(R u71 Z1171 71),Z2259,Z3616⟩,⟨Z602,Z1447,(R (R Z2567 u52 52) u58 58),Z3828⟩,⟨Z798,Z1638,(R (R (R Z2856 u103 103) u117 117) u120 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3974,(R u65 Z25 65),(R u65 Z25 65)⟩,Z868,Z1735,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z321 71),Z4076,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1023,(R u57 Z2080 57),Z3427⟩,⟨Z497,Z1220,(R (R Z2353 u45 45) u48 48),Z3670⟩,⟨Z697,Z1541,Z2681,Z3877⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R u65 Z69 65),(R u65 Z69 65)⟩,Z902,(R (R Z1814 u97 97) u103 103),Z3158⟩,⟨⟨(R u71 Z363 71),Z4108,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1105,(R Z2191 u59 59),Z3500⟩,⟨Z531,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2415,Z3745⟩,⟨(R u71 Z733 71),(R Z1579 u63 63),(R u37 Z2719 37),Z3909⟩⟩,⟨⟨⟨Z158,Z4034,Z158,Z158⟩,Z948,Z1857,Z3317⟩,⟨⟨(R u65 Z415 65),Z4138,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1139 7),Z2233,Z3577⟩,⟨Z574,Z1427,(R u57 Z2497 57),Z3784⟩,⟨Z775,Z1598,Z2771,Z3934⟩⟩,⟨⟨⟨Z267,Z4054,Z267,Z267⟩,(R (R Z996 u28 28) u52 52),(R u37 Z1910 37),Z3352⟩,⟨⟨(R u26 Z459 26),(R Z4161 u63 63),(R u26 Z459 26),(R u26 Z459 26)⟩,Z1182,Z2264,Z3632⟩,⟨Z626,(R Z1471 u30 30),Z2594,Z3835⟩,⟨Z802,(R Z1656 u128 128),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R Z3953 u48 48)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3979 u63 63),Z35,Z35⟩,Z876,Z1754,Z3052⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4081,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R Z1049 u5 5),Z2130,Z3437⟩,⟨Z506,(R Z1231 u120 120),(R u109 Z2362 109),Z3696⟩,⟨Z702,(R Z1549 u90 90),Z2688,Z3895⟩⟩,⟨⟨⟨Z88,Z4001,Z88,Z88⟩,(R Z915 u90 90),Z1825,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4114,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1112,Z2205,Z3509⟩,⟨Z545,(R (R Z1364 u28 28) u59 59),Z2427,Z3753⟩,⟨(R u71 Z742 71),Z1583,(R u56 Z2755 56),Z3916⟩⟩,⟨⟨⟨Z163,Z4039,Z163,Z163⟩,Z958,Z1865,Z3322⟩,⟨⟨Z440,Z4144,Z440,Z440⟩,(R u7 Z1148 7),Z2243,Z3593⟩,⟨Z588,Z1437,Z2541,Z3801⟩,⟨Z787,Z1614,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z3938 u63 63)⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,Z1002,(R u37 (R u7 Z1962 7) 37),Z3372⟩,⟨Z470,(R u56 Z1191 56),Z2268,Z3645⟩,⟨(R u109 Z632 109),(R (R Z1495 u89 89) u125 125),(R (R Z2618 u52 52) u59 59),Z3859⟩,⟨Z806,(R u37 (R u1 Z1672 1) 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3959 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3984,(R u1 Z41 1),(R u1 Z41 1)⟩,Z880,(R (R Z1761 u97 97) u102 102),(R (R (R (R Z3076 u28 28) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z339 7),Z4091,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1072 u69 69) u117 117),(R Z2141 u58 58),Z3449⟩,⟨Z515,(R u57 (R u26 Z1244 26) 57),Z2371,Z3712⟩,⟨(R u7 Z707 7),Z1554,(R Z2695 u120 120),Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4006,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z926,(R Z1839 u52 52),(R u122 Z3202 122)⟩,⟨⟨Z386,Z4126,Z386,Z386⟩,Z1125,(R Z2221 u123 123),Z3525⟩,⟨Z557,(R Z1388 u89 89),(R Z2482 u128 128),Z3773⟩,⟨(R u71 Z751 71),Z1588,Z2762,Z3922⟩⟩,⟨⟨⟨Z181,Z4044,Z181,Z181⟩,Z969,Z1869,Z3327⟩,⟨⟨(R u26 Z450 26),(R Z4148 u48 48),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u71 Z1163 71),Z2254,Z3610⟩,⟨Z596,(R Z1442 u90 90),Z2560,Z3824⟩,⟨Z794,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u56 Z2813 56),Z3943⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4064 u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1010,Z2011,Z3385⟩,⟨Z481,Z1199,(R u109 (R u101 Z2311 101) 109),Z3654⟩,⟨(R u109 Z644 109),(R (R Z1499 u89 89) u125 125),Z2630,Z3863⟩,⟨(R u1 Z819 1),Z1723,(R u57 Z2925 57),Z3964⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
