import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2225677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 360455) (lf 57349) (lf 57349)) (lf 87045020344130017658339344) (lf 1581121) (lf 7181459491)) (node (node (lf 1155085) (lf 105564391079976) (lf 1155085) (lf 1155085)) (lf 22542605918217) (lf 8560262142083443769540) (lf 2105553)) (node (node (lf 10182728842672787832836) (lf 1695811) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 35737416572945) (lf 50583239802900) (lf 69827243663423)) (node (lf 120409073901723) (lf 4501284810151336230954) (lf 51133398294557) (lf 3211559))) (node (node (node (lf 873787397950718084) (lf 14227767303) (lf 873787397950718084) (lf 873787397950718084)) (lf 1335331) (lf 680003) (lf 4353927054535982596134)) (node (node (lf 1302673) (lf 1597484) (lf 1302673) (lf 1302673)) (lf 11879653513) (lf 1794243) (lf 2023651)) (node (node (lf 1237015) (lf 116561655005256) (lf 1237015) (lf 1237015)) (lf 1532083) (lf 531472590289027094) (lf 17249067201)) (node (lf 3394471143134332141580) (lf 35738221912093) (lf 1008927827197329564) (lf 3244351))) (node (node (node (lf 13221601413) (lf 102264782405656) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 97926090784102505085681668) (lf 7047274537)) (node (node (lf 5436088337) (lf 13893025846) (lf 5436088337) (lf 5436088337)) (lf 33538124898341) (lf 1827023) (lf 8523800663)) (node (node (lf 118209782161559) (lf 17046683727) (lf 118209782161559) (lf 118209782161559)) (lf 34638307680295) (lf 119311441666201) (lf 3293443)) (node (lf 6375596059) (lf 35738356244527) (lf 140202833862871) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 102265050841116) (lf 22541666164741) (lf 22541666164741)) (lf 56628003282983) (lf 44535120453701) (lf 61030076833839)) (node (node (lf 5570256915) (lf 12483067962) (lf 5570256915) (lf 5570256915)) (lf 7449600047) (lf 5704933395) (lf 8255266875)) (node (node (lf 17593863929864) (lf 139653412798566) (lf 17593863929864) (lf 17593863929864)) (lf 1581239) (lf 8255168603) (lf 3326223)) (node (lf 18144022470681) (lf 106115691405495) (lf 53332488618016) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 12482723847) (lf 286739) (lf 286739)) (lf 123708011454623) (lf 292768064666468384) (lf 57181383442500)) (node (node (lf 9887797112474236461060) (lf 11274936360) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727649128485) (lf 8560262142083443769480) (lf 1007735)) (node (node (lf 10268876947) (lf 14362001475) (lf 10268876947) (lf 10268876947)) (lf 12953460911) (lf 121510599237843) (lf 572024230804963390)) (node (lf 981886983952621714) (lf 4501284809600976371738) (lf 51132995575837) (lf 3195179))) (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (lf 2886000675) (lf 1728707) (lf 135805189808295)) (node (node (lf 1433759) (lf 14227767340) (lf 1433759) (lf 1433759)) (lf 58827026571307) (lf 5436448781) (lf 2056403)) (node (node (lf 30238650343447) (lf 126457259802696) (lf 30238650343447) (lf 30238650343447)) (lf 12282388643) (lf 118211661586583) (lf 2105569)) (node (lf 121506572230805) (lf 1423172670715166748) (lf 53332690034719) (lf 3195205))) (node (node (node (lf 73735) (lf 109961363914776) (lf 73735) (lf 73735)) (lf 24741763391493) (lf 109964384813188) (lf 57731139051561)) (node (node (lf 10805715081) (lf 12214632502) (lf 10805715081) (lf 10805715081)) (lf 270242368941539364) (lf 53331750395921) (lf 7986667575)) (node (node (lf 6715326495144419672198) (lf 14227898452) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 279253416822489110) (lf 123709622395033) (lf 3211529)) (node (lf 3468267126628559306774) (lf 35738356211743) (lf 8265145767599913156766) (lf 3277139))) (node (node (node (lf 40133852274697) (lf 109961632350236) (lf 40133852274697) (lf 40133852274697)) (lf 88858040197222780681601030) (lf 57729796874249) (lf 13503584176538449985582)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 14430150867) (lf 2056379)) (node (lf 14563942553) (lf 12953510041) (lf 14967087323) (lf 3211543)) (node (lf 53328528793625) (lf 140200686117047) (lf 141302345441441) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 1597447) (lf 1204357) (lf 1204357)) (lf 123705863905425) (lf 35738289045536) (lf 57181383196708)) (node (node (lf 253969) (lf 123156577386536) (lf 253969) (lf 253969)) (lf 468396903785332744) (lf 876621) (lf 1007715)) (node (node (lf 86321931657349) (lf 819267) (lf 86321931657349) (lf 86321931657349)) (lf 864788446912512144) (lf 972894631594852500) (lf 9445881521099734106334)) (node (lf 33537319477269) (lf 9224227824150620029082) (lf 15101305051) (lf 3309873))) (node (node (node (lf 2483200005) (lf 15435874311) (lf 2483200005) (lf 2483200005)) (lf 11476967587) (lf 55530505183301) (lf 9076843046387410583718)) (node (node (lf 1187857) (lf 15435874348) (lf 1187857) (lf 1187857)) (lf 58827831861283) (lf 414375151351136268) (lf 1728691)) (node (node (lf 47832446984211) (lf 14362001487) (lf 47832446984211) (lf 47832446984211)) (lf 1548467) (lf 9076770979996205891734) (lf 3162371)) (node (lf 8117414155484147122316) (lf 1548475) (lf 69825364451415) (lf 3293511))) (node (node (node (lf 1122439) (lf 117657945423896) (lf 1122439) (lf 1122439)) (lf 10773096719422698307588) (lf 98530627489893313900199942) (lf 128108608430249)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 270242368941490188) (lf 15101206729) (lf 16577781975)) (node (node (lf 1253401) (lf 14362116182) (lf 1253401) (lf 1253401)) (lf 531458844581478422) (lf 1008925627905540248) (lf 3195149)) (node (lf 14966595743) (lf 34638576148527) (lf 53332690051153) (lf 3244381))) (node (node (node (lf 79791760533807327459983364) (lf 117658213859356) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 127004935774371) (lf 468418346611163144) (lf 140203773452463)) (node (node (lf 1220629) (lf 116561118134336) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 14430134419) (lf 2105595)) (node (lf 32437539397651) (lf 1384601) (lf 14967070931) (lf 3162395)) (node (lf 53328528777241) (lf 140200551866543) (lf 9445746397715736690848) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 13422878792) (lf 1335431) (lf 1335431)) (lf 8265006124671624773784) (lf 9445602264933595480224) (lf 61029808365639)) (node (node (lf 647199) (lf 12214255660) (lf 647199) (lf 647199)) (lf 11879653543) (lf 876611) (lf 811059)) (node (node (lf 10537312389) (lf 17046683715) (lf 10537312389) (lf 10537312389)) (lf 3691405331) (lf 47834326425623) (lf 9445881518900173848766)) (node (lf 51131384569877) (lf 1548349) (lf 15101305045) (lf 3277117))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 15235080355) (lf 55531042086981) (lf 7047274597)) (node (node (lf 2214731785) (lf 12214362166) (lf 2214731785) (lf 2214731785)) (lf 11678343330) (lf 778319) (lf 974951)) (node (node (lf 84023517546408279781031942) (lf 819279) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1548437) (lf 119311441764553) (lf 3227907)) (node (lf 4228128799) (lf 12953559197) (lf 105785658223678075989245982) (lf 3244363))) (node (node (node (lf 1122313) (lf 139648178307096) (lf 1122313) (lf 1122313)) (lf 1368103) (lf 7896134315035445444742) (lf 7449960491)) (node (node (lf 5570207763) (lf 13893058618) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 1008921229322158224) (lf 2056315)) (node (node (lf 18143619751945) (lf 126458870415456) (lf 18143619751945) (lf 18143619751945)) (lf 12282290327) (lf 6241869907) (lf 3211535)) (node (lf 12819095703) (lf 69823216705567) (lf 53332622934096) (lf 3211615))) (node (node (node (lf 92919001391241) (lf 139648446742556) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 119311039013063) (lf 1958065)) (node (node (lf 15944596496389) (lf 126456722931776) (lf 15944596496389) (lf 15944596496389)) (lf 35737416622121) (lf 51132995624981) (lf 1810621)) (node (lf 10404369013426501148690) (lf 34638710399019) (lf 9224371956933029675162) (lf 3178785)) (node (lf 35736342700049) (lf 7084410014100092207262) (lf 7181475939) (lf 10469212167))))) (node (node (node (node (node (lf 155653) (lf 1105964) (lf 155653) (lf 155653)) (lf 87046200935750735069642768) (lf 35738356260913) (lf 106993846205060452603936802)) (node (node (lf 24740957921293) (lf 11274838056) (lf 24740957921293) (lf 24740957921293)) (lf 26940786663433) (lf 7969930299079227113608) (lf 2105521)) (node (node (lf 10182981044251920580612) (lf 1597519) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 11215841098488869093392) (lf 46734747664404) (lf 69826438225983)) (node (lf 120409073868947) (lf 4501284810151336230938) (lf 53332555767885) (lf 3227943))) (node (node (node (lf 1089541) (lf 14228185172) (lf 1089541) (lf 1089541)) (lf 2617548835) (lf 811075) (lf 4353900032388126785574)) (node (node (lf 1433745) (lf 13422362668) (lf 1433745) (lf 1433745)) (lf 8560081976655523119240) (lf 14631420098) (lf 2023635)) (node (node (lf 17044108140563) (lf 117661166649416) (lf 17044108140563) (lf 17044108140563)) (lf 1466531) (lf 531476438915268630) (lf 17249067233)) (node (lf 3394471141484863324172) (lf 1423172670715281452) (lf 1826911) (lf 3277119))) (node (node (node (lf 13221666949) (lf 105563317338136) (lf 13221666949) (lf 13221666949)) (lf 24741763391523) (lf 97926681079912863791333380) (lf 57731273269289)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (lf 33538393350181) (lf 1958095) (lf 8523800631)) (node (node (lf 118208171532435) (lf 17047347326) (lf 118208171532435) (lf 118208171532435)) (lf 34638307680279) (lf 123709622493385) (lf 3326211)) (node (lf 4228112407) (lf 35738356244511) (lf 140202833862815) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 105563585773596) (lf 40133852209157) (lf 40133852209157)) (lf 56628540153895) (lf 40136939708425) (lf 69826438324271)) (node (node (lf 3025491222364862709779) (lf 126456320278586) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4058562945784431853606) (lf 6107619411) (lf 8255135803)) (node (lf 14563877015) (lf 1499305) (lf 6376087579) (lf 3195157)) (node (lf 35736342749213) (lf 106115691405487) (lf 123709890961617) (lf 3195235)))) (node (node (node (node (lf 548883) (lf 12483354682) (lf 548883) (lf 548883)) (lf 123705863938201) (lf 35738289143856) (lf 57181383442468)) (node (node (lf 9887797121270329483268) (lf 13892911144) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 57727649128457) (lf 8560262142083443753096) (lf 974947)) (node (node (lf 117108257235091) (lf 14362894422) (lf 117108257235091) (lf 117108257235091)) (lf 12953460905) (lf 121510599237781) (lf 572024230268092478)) (node (lf 1286173) (lf 105016045559963) (lf 105180088500219139439820828) (lf 3309867))) (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (lf 3422871587) (lf 1859779) (lf 9076870068535266394310)) (node (node (lf 1695903) (lf 14362001452) (lf 1695903) (lf 1695903)) (lf 32438613270563) (lf 6241755205) (lf 2056371)) (node (node (lf 47830836387863) (lf 139651399532616) (lf 47830836387863) (lf 47830836387863)) (lf 12282388627) (lf 9076798002144061571270) (lf 2105537)) (node (lf 6936696433977169445004) (lf 12953559227) (lf 69825498701911) (lf 3227973))) (node (node (node (lf 188423) (lf 10201194520) (lf 188423) (lf 188423)) (lf 55528357437477) (lf 116561454579844) (lf 7047028777)) (node (node (lf 11879587985) (lf 126456051843126) (lf 11879587985) (lf 11879587985)) (lf 216197523944275980) (lf 53331750363153) (lf 17114783975)) (node (node (lf 7895918115861830975622) (lf 126458065109076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 531458844581576742) (lf 1008925627905638600) (lf 3227913)) (node (lf 10805829787) (lf 69823350956087) (lf 9371954918371161129118) (lf 3293523))) (node (node (node (lf 40134926016521) (lf 10469629980) (lf 40134926016521) (lf 40134926016521)) (lf 88859811084653856798556166) (lf 468418346611163204) (lf 17114718439)) (node (node (lf 14161207443) (lf 109964048269376) (lf 14161207443) (lf 14161207443)) (lf 16040452267) (lf 14698586323) (lf 17114816731)) (node (lf 14563877001) (lf 12282306713) (lf 14832853203) (lf 3227927)) (node (lf 53330676293663) (lf 140200686117039) (lf 9445746397716005191888) (lf 3309935)))) (node (node (node (node (lf 1335429) (lf 1105987) (lf 1335429) (lf 1335429)) (lf 123708011454617) (lf 35738154827808) (lf 1892455)) (node (node (lf 385041) (lf 11275108392) (lf 385041) (lf 385041)) (lf 468400752277372936) (lf 745551) (lf 1007699)) (node (node (lf 10537345173) (lf 1597540) (lf 10537345173) (lf 10537345173)) (lf 1466419) (lf 990909030104334484) (lf 9445881521099734106302)) (node (lf 51129505521685) (lf 9224227824150619963546) (lf 14832853205) (lf 3178813))) (node (node (node (lf 4630683653) (lf 15436144742) (lf 4630683653) (lf 4630683653)) (lf 15235063971) (lf 55531042054213) (lf 9076870068535266164902)) (node (node (lf 1140957193) (lf 17046683692) (lf 1140957193) (lf 1140957193)) (lf 10994736874783114616866) (lf 1695823) (lf 1126035161941164210)) (node (node (lf 47832447049751) (lf 14362992726) (lf 47832447049751) (lf 47832447049751)) (lf 1466533) (lf 9076798002144061472918) (lf 3187075)) (node (lf 8117414157133615890572) (lf 12685107357) (lf 69825364418591) (lf 3342663))) (node (node (node (lf 1237127) (lf 123155503644696) (lf 1237127) (lf 1237127)) (lf 11342749859) (lf 98531217785703672605851654) (lf 15638012073)) (node (node (lf 1543675923) (lf 13087752250) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 123709085524113) (lf 16577781943)) (node (node (lf 18143619768341) (lf 126458199326806) (lf 18143619768341) (lf 18143619768341)) (lf 12819292327) (lf 1008925627771322520) (lf 3244301)) (node (lf 10671579287) (lf 34638576148511) (lf 53332690051105) (lf 3277149))) (node (node (node (lf 79791760605864921497911300) (lf 123155772080156) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 127005338443943) (lf 468418346611146760) (lf 1958121)) (node (node (lf 15944596496403) (lf 117660629778496) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 8043744303020015894674) (lf 2056413)) (node (lf 50031738724379) (lf 12953395353) (lf 16846151899) (lf 3195163)) (node (lf 35736342732817) (lf 140200551866527) (lf 9445746396616225063072) (lf 3219847)))) (node (node (node (node (lf 1335443) (lf 1695751) (lf 1335443) (lf 1335443)) (lf 8265006124671624773776) (lf 1597507) (lf 61029808365607)) (node (node (lf 647215) (lf 12482723884) (lf 647215) (lf 647215)) (lf 11342766217) (lf 876635) (lf 679987)) (node (node (lf 14295474325) (lf 17047249022) (lf 14295474325) (lf 14295474325)) (lf 3959840803) (lf 52232641372183) (lf 9408965512754617893054)) (node (lf 2213753419977885646860) (lf 35738222026797) (lf 123709890928797) (lf 3309885))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 12013887651) (lf 46734412128261) (lf 57731273498697)) (node (node (lf 3288473609) (lf 13087719478) (lf 3288473609) (lf 3288473609)) (lf 12483674283) (lf 909391) (lf 974935)) (node (node (lf 87421443301523) (lf 1695844) (lf 87421443301523) (lf 87421443301523)) (lf 1351829) (lf 119311441764505) (lf 3252619)) (node (lf 6375612447) (lf 1548445) (lf 123710025195735) (lf 3260747))) (node (node (node (lf 13745036271621) (lf 92369446043676) (lf 13745036271621) (lf 13745036271621)) (lf 30239321546787) (lf 8486430125394151096454) (lf 549499634860179498)) (node (node (lf 1812127763) (lf 116560715481146) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 1728595) (lf 8523833451)) (node (node (lf 17593863946260) (lf 139653010145376) (lf 17593863946260) (lf 17593863946260)) (lf 16577388711) (lf 8255152219) (lf 3244303)) (node (lf 14966579351) (lf 69823216672815) (lf 436900847076114464) (lf 3244383))) (node (node (node (lf 110512261177481) (lf 11274649640) (lf 110512261177481) (lf 110512261177481)) (lf 8486285992611741450374) (lf 128107668906183) (lf 17248936145)) (node (node (lf 46731190542357) (lf 139650862661696) (lf 46731190542357) (lf 46731190542357)) (lf 35737416605737) (lf 46734814781461) (lf 140754267373756)) (node (lf 102815008792731) (lf 33539064487979) (lf 1810525) (lf 3211553)) (node (lf 53328528744465) (lf 9371810785588751483038) (lf 6778806307) (lf 10470088732))))) (node (node (node (node (node (lf 286725) (lf 12214255623) (lf 286725) (lf 286725)) (lf 123705863954589) (lf 35738356260897) (lf 15504007331)) (node (node (lf 24740957888517) (lf 13087604776) (lf 24740957888517) (lf 24740957888517)) (lf 57727649128487) (lf 8560226109437932765320) (lf 1712305)) (node (node (lf 10182981046450943836164) (lf 14227767363) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 11215908654132681342992) (lf 414377900465750036) (lf 572024230805094494)) (node (lf 837756402579759250) (lf 4501284810151336165402) (lf 53332555767837) (lf 3309863))) (node (node (node (lf 872488965) (lf 14362001415) (lf 872488965) (lf 872488965)) (lf 2885984291) (lf 1614019) (lf 4353927054535982366758)) (node (node (lf 1302663) (lf 647212) (lf 1302663) (lf 1302663)) (lf 1400875) (lf 5436448837) (lf 2023603)) (node (node (lf 30238247673875) (lf 123158724870216) (lf 30238247673875) (lf 30238247673875)) (lf 1466515) (lf 119311441748167) (lf 17249067201)) (node (lf 3394471143134332092428) (lf 1423172670715281436) (lf 53332690034775) (lf 3350935))) (node (node (node (lf 13221798021) (lf 10201096216) (lf 13221798021) (lf 13221798021)) (lf 55528088969251) (lf 97926681115943859833552900) (lf 7047258185)) (node (node (lf 2951695242168969035784) (lf 117659958689846) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 26941055082509) (lf 1712209) (lf 7986798679)) (node (node (lf 118209782145171) (lf 117661971955796) (lf 118209782145171) (lf 118209782145171)) (lf 30239992635415) (lf 123709622493337) (lf 3350935)) (node (lf 6375596055) (lf 69823350956091) (lf 140202699612375) (lf 3342673))) (node (node (node (lf 40134925950981) (lf 10469531676) (lf 40134925950981) (lf 40134925950981)) (lf 56628540137507) (lf 44535120453641) (lf 69826438291503)) (node (node (lf 10134659219) (lf 139650460008506) (lf 10134659219) (lf 10134659219)) (lf 11879702695) (lf 5839151123) (lf 2089211)) (node (lf 119307280490633) (lf 1499289) (lf 6107586587) (lf 3227925)) (node (lf 53328528793629) (lf 106115691405471) (lf 123709890961569) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 12885426183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863938193) (lf 35738289143840) (lf 468429893160960036)) (node (node (lf 9664831620) (lf 116559507521576) (lf 9664831620) (lf 9664831620)) (lf 216195324652584968) (lf 647245) (lf 974931)) (node (node (lf 10537312403) (lf 15033172035) (lf 10537312403) (lf 10537312403)) (lf 11879653521) (lf 990910679573217476) (lf 572022031244836926)) (node (lf 18143888236565) (lf 7010609527555859234970) (lf 12839366271999406604316) (lf 3178801))) (node (node (node (lf 1409392645) (lf 819207) (lf 1409392645) (lf 1409392645)) (lf 3615787041520735256611) (lf 1613893) (lf 9076870068535266394278)) (node (node (lf 1695919) (lf 15033172012) (lf 1695919) (lf 1695919)) (lf 58826892337187) (lf 5167947789) (lf 1859795)) (node (node (lf 47832447000599) (lf 14227767375) (lf 47832447000599) (lf 47832447000599)) (lf 12550824099) (lf 8191327264458147414166) (lf 17248821441)) (node (lf 8117414157133615939732) (lf 12953559227) (lf 53332690001951) (lf 3211591))) (node (node (node (lf 319495) (lf 13892780056) (lf 319495) (lf 319495)) (lf 55528088969221) (lf 1630279) (lf 15638257865)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 270242368941539340) (lf 12396576851988690042896) (lf 17114783959)) (node (node (lf 7896026205551489900678) (lf 139652204838996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 531458844581576726) (lf 1008925627905638552) (lf 3326217)) (node (lf 10805829783) (lf 69823350956079) (lf 9371950412022486253726) (lf 3178845))) (node (node (node (lf 40134926082057) (lf 13892812828) (lf 40134926082057) (lf 40134926082057)) (lf 88859811120685952419553286) (lf 360328107062231048) (lf 16040911023)) (node (node (lf 14161240211) (lf 12885549120) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 14295916691) (lf 17114816699)) (node (lf 7969714099905612644488) (lf 1581225) (lf 16846135515) (lf 3277079)) (node (lf 18143888220177) (lf 140200686117023) (lf 9445746397716005191840) (lf 3342703)))) (node (node (node (node (lf 1597573) (lf 1597575) (lf 1597573) (lf 1597573)) (lf 123708011454609) (lf 12953575613) (lf 61029942616103)) (node (node (lf 647185) (lf 126455112319016) (lf 647185) (lf 647185)) (lf 468400752277356552) (lf 876623) (lf 1007667)) (node (node (lf 117108525703317) (lf 15435874371) (lf 117108525703317) (lf 117108525703317)) (lf 3959873587) (lf 990910679573102740) (lf 9445881521099733975230)) (node (lf 51129505521677) (lf 9224218816401005428890) (lf 121510733455517) (lf 3195197))) (node (node (node (lf 4630814725) (lf 17046683655) (lf 4630814725) (lf 4630814725)) (lf 11476983971) (lf 46734143692805) (lf 9076870067985174806694)) (node (node (lf 2214731789) (lf 102266795671606) (lf 2214731789) (lf 2214731789)) (lf 10994736881380318609451) (lf 663631) (lf 2023543)) (node (node (lf 84022336846697872777953286) (lf 15033172047) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1466517) (lf 9076798001593970114710) (lf 3195139)) (node (lf 1302559) (lf 12953559197) (lf 105784551419033653416149022) (lf 3162443))) (node (node (node (lf 1368199) (lf 10201366552) (lf 1368199) (lf 1368199)) (lf 11342749829) (lf 98531217821735768159698950) (lf 7449960547)) (node (node (lf 1812111379) (lf 109963645616186) (lf 1812111379) (lf 1812111379)) (lf 3288719399) (lf 14027399313) (lf 16577650871)) (node (node (lf 13745439023113) (lf 139652339056726) (lf 13745439023113) (lf 13745439023113)) (lf 12819292311) (lf 1794139) (lf 3326221)) (node (lf 12819095707) (lf 69823216705591) (lf 53332689952801) (lf 3342685))) (node (node (node (lf 110511187370117) (lf 10469802012) (lf 110511187370117) (lf 110511187370117)) (lf 127005875314855) (lf 114912455614661) (lf 2105583)) (node (node (lf 46730922074131) (lf 123158187999296) (lf 46730922074131) (lf 46730922074131)) (lf 26941189365801) (lf 1744981) (lf 2105565)) (node (lf 10404368998033204142098) (lf 105565331456152) (lf 14967070875) (lf 3244315)) (node (lf 53328528777233) (lf 140200551833775) (lf 1859683) (lf 10200743943)))) (node (node (node (node (lf 1597587) (lf 1105999) (lf 1597587) (lf 1597587)) (lf 8265006124671624741008) (lf 565315) (lf 61029808136231)) (node (node (lf 9961593105864873607174) (lf 12885426220) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15637749927) (lf 12175328519692063703106) (lf 549504032302579762)) (node (node (lf 14295408773) (lf 13422420040) (lf 14295408773) (lf 14295408773)) (lf 3959840787) (lf 531476438915366982) (lf 2105599)) (node (lf 3394345040695296950284) (lf 35738222026781) (lf 15101304989) (lf 3326269))) (node (node (node (lf 13221568645) (lf 10200907800) (lf 13221568645) (lf 13221568645)) (lf 15235113123) (lf 55530505150469) (lf 57731273498665)) (node (node (lf 5435957257) (lf 109963377180726) (lf 5435957257) (lf 5435957257)) (lf 26941055131685) (lf 1712335) (lf 974903)) (node (node (lf 118207768879251) (lf 15435874383) (lf 118207768879251) (lf 118207768879251)) (lf 103366039732372) (lf 123709622509769) (lf 3260675)) (node (lf 2080595991) (lf 1564735) (lf 140202833862875) (lf 3342667))) (node (node (node (lf 22541129293829) (lf 10469343260) (lf 22541129293829) (lf 22541129293829)) (lf 56627600613411) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 4228243495) (lf 5839167571) (lf 8523833435)) (node (node (lf 13745371906056) (lf 15435874404) (lf 13745371906056) (lf 13745371906056)) (lf 16577388695) (lf 6241869851) (lf 3260687)) (node (lf 14966841503) (lf 69823216672799) (lf 53332622934048) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 1384489) (lf 119310502125705) (lf 2105577)) (node (node (lf 46730922074117) (lf 13422362691) (lf 46730922074117) (lf 46730922074117)) (lf 26941055115281) (lf 51132995510293) (lf 2089087)) (node (lf 102814874558611) (lf 34638576050203) (lf 53332555817045) (lf 3277089)) (node (lf 53330676293657) (lf 9371810785588483047582) (lf 7181492323) (lf 11274616839))))) (node (node (node (node (node (lf 286727) (lf 12214919222) (lf 286727) (lf 286727)) (lf 123705863954585) (lf 35738356162593) (lf 126459072495778)) (node (node (lf 42334217805837) (lf 109962437656616) (lf 42334217805837) (lf 42334217805837)) (lf 26940786647049) (lf 8560262138234951729288) (lf 1153052362061512880)) (node (node (lf 86321931657363) (lf 14228676692) (lf 86321931657363) (lf 86321931657363)) (lf 11879702697) (lf 50583239688212) (lf 572024230805094462)) (node (lf 981871590655615122) (lf 4501275802401721630746) (lf 53332555702301) (lf 3326247))) (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (lf 6644080675) (lf 1630403) (lf 128108608643271)) (node (node (lf 1433735) (lf 1695788) (lf 1433735) (lf 1433735)) (lf 32438747504683) (lf 6241787981) (lf 2056419)) (node (node (lf 47830433718291) (lf 13422592072) (lf 47830433718291) (lf 47830433718291)) (lf 12550856883) (lf 122610110881991) (lf 141304358772929)) (node (lf 103914654638235) (lf 1423171021246398492) (lf 69825498701915) (lf 3178821))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (lf 55528357404707) (lf 117111478853765) (lf 7047258153)) (node (node (lf 10805715085) (lf 123157516910646) (lf 10805715085) (lf 10805715085)) (lf 33538124849165) (lf 53331750395977) (lf 7986798647)) (node (node (lf 118209782210711) (lf 123159530176596) (lf 118209782210711) (lf 118209782210711)) (lf 34638307581975) (lf 119311307448473) (lf 3178761)) (node (lf 6375858207) (lf 35738356211759) (lf 122610245099679) (lf 3227987))) (node (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (lf 56628540203047) (lf 44535120437257) (lf 13503516619794991923246)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 11745452199) (lf 102157552558725185994768402) (lf 2056411)) (node (lf 14563877013) (lf 12953510057) (lf 4501428942933745877018) (lf 3277077)) (node (lf 35736342749209) (lf 140200686117051) (lf 123709622460577) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 12886007872) (lf 1106053) (lf 1106053)) (lf 123708011454621) (lf 292768064666468384) (lf 55531914428452)) (node (node (lf 10470137988) (lf 117659019165736) (lf 10470137988) (lf 10470137988)) (lf 468400752277372964) (lf 630851) (lf 974899)) (node (node (lf 14295408787) (lf 15033983072) (lf 14295408787) (lf 14295408787)) (lf 12953460881) (lf 990910679573217428) (lf 140204310388927)) (node (lf 18143888187405) (lf 9224227824150620029098) (lf 12839352759550854397980) (lf 3260721))) (node (node (node (lf 2483134469) (lf 1106020) (lf 2483134469) (lf 2483134469)) (lf 11208532131) (lf 46734412161093) (lf 8781695141208057757862)) (node (node (lf 927837191354318982) (lf 819244) (lf 927837191354318982) (lf 927837191354318982)) (lf 58827831877675) (lf 6241755149) (lf 1859763)) (node (node (lf 30238650327059) (lf 14228774996) (lf 30238650327059) (lf 30238650327059)) (lf 12550824083) (lf 9076798002144061571222) (lf 17248821441)) (node (lf 8117414157133615939724) (lf 12685107357) (lf 69825498701855) (lf 3227975))) (node (node (node (lf 581639) (lf 116558433779736) (lf 581639) (lf 581639)) (lf 55528357404677) (lf 56630687899719) (lf 15638257833)) (node (node (lf 7674638256168252833928) (lf 105565599039546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 270240719472721932) (lf 12396644407632502292496) (lf 17114783927)) (node (node (lf 7896026205551422750854) (lf 123159664394326) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 531454995955236886) (lf 977398781112287384) (lf 3178765)) (node (lf 12819112095) (lf 69823350956063) (lf 1843297) (lf 3195229))) (node (node (node (lf 79790579942186610048679940) (lf 116558702215196) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 88859811120685952352403462) (lf 468414498119122952) (lf 17114718383)) (node (node (lf 7748434236364146507923) (lf 13893107776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 14698602707) (lf 16846119099)) (node (lf 1269787) (lf 1581209) (lf 14832853147) (lf 3326231)) (node (lf 35736342732825) (lf 140200551866551) (lf 9445746397716005126304) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 13422362631) (lf 1204359) (lf 1204359)) (lf 7084274890716363292816) (lf 17248559295) (lf 57731273252903)) (node (node (lf 385055) (lf 139649252048936) (lf 385055) (lf 385055)) (lf 11342766245) (lf 745539) (lf 811091)) (node (node (lf 14295441557) (lf 15436636262) (lf 14295441557) (lf 14295441557)) (lf 3691405347) (lf 1761367) (lf 9445881521099197104318)) (node (lf 51131384602653) (lf 9224227823600260169882) (lf 14832853149) (lf 3244349))) (node (node (node (lf 2508919334607006007301) (lf 17046757502) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12013854883) (lf 55530236715013) (lf 1908841)) (node (node (lf 5435957261) (lf 105565330604086) (lf 5435957261) (lf 5435957261)) (lf 10994736881380318601250) (lf 647239) (lf 1040503)) (node (node (lf 84023517438318590189256710) (lf 15034081376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1548453) (lf 123709622509781) (lf 3219847)) (node (lf 2214846487) (lf 1581245) (lf 105785658228184424664121374) (lf 3195211))) (node (node (node (lf 1630343) (lf 126454038577176) (lf 1630343) (lf 1630343)) (lf 92370051022980) (lf 127008023060679) (lf 8255299691)) (node (node (lf 3422724115) (lf 12482895930) (lf 3422724115) (lf 3422724115)) (lf 4228259887) (lf 15101206673) (lf 1144050110474928310)) (node (node (lf 18143619768329) (lf 15033204832) (lf 18143619768329) (lf 18143619768329)) (lf 16577454263) (lf 6376104027) (lf 3162383)) (node (lf 14966579355) (lf 69823216705583) (lf 53332555735073) (lf 3162463))) (node (node (node (lf 110512261111941) (lf 126454307012636) (lf 110512261111941) (lf 110512261111941)) (lf 127005875298467) (lf 119310502125765) (lf 1958097)) (node (node (lf 46731190509587) (lf 12885721152) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622125) (lf 51132995625029) (lf 2105533)) (node (lf 10404369013426501156891) (lf 1531963) (lf 14698569883) (lf 3277083)) (node (lf 53330676293661) (lf 140200551833759) (lf 6913040483) (lf 10201653272)))) (node (node (node (node (lf 1597603) (lf 1695879) (lf 1597603) (lf 1597603)) (lf 8265006124671490523280) (lf 581699) (lf 4353927054535982596166)) (node (node (lf 1187975) (lf 548908) (lf 1187975) (lf 1187975)) (lf 11342749833) (lf 1794255) (lf 2056439)) (node (node (lf 7822122132367603810436) (lf 13893173320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1499315) (lf 531476438915366934) (lf 17249067233)) (node (lf 3394471143134332141588) (lf 33539064438813) (lf 14832803997) (lf 3211583))) (node (node (node (lf 11074117765) (lf 100065759117336) (lf 11074117765) (lf 11074117765)) (lf 8338730055520019054755) (lf 55531042021381) (lf 7047274569)) (node (node (lf 3288604689) (lf 12214460470) (lf 3288604689) (lf 3288604689)) (lf 33538393350187) (lf 1695943) (lf 8523800679)) (node (node (lf 118208171548823) (lf 15436734566) (lf 118208171548823) (lf 118208171548823)) (lf 1499191) (lf 123709622509721) (lf 3285391)) (node (lf 4228112411) (lf 35738356244535) (lf 123710025195679) (lf 3178833))) (node (node (node (lf 40133315338245) (lf 100066027552796) (lf 40133315338245) (lf 40133315338245)) (lf 30239724216359) (lf 1646665) (lf 69826438324327)) (node (node (lf 5570224147) (lf 123157785346106) (lf 5570224147) (lf 5570224147)) (lf 7449468967) (lf 6107603027) (lf 8523833403)) (node (node (lf 17593863946248) (lf 17046683748) (lf 17593863946248) (lf 17593863946248)) (lf 9076653868811560468630) (lf 6376087635) (lf 3293455)) (node (lf 1318945) (lf 96114251527134608856825886) (lf 53332622835744) (lf 3318163))) (node (node (node (lf 6198790635083801870468) (lf 102265856147496) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663461) (lf 128107668906181) (lf 1908913)) (node (node (lf 46731190509573) (lf 13423370312) (lf 46731190509573) (lf 46731190509573)) (lf 35737416605713) (lf 50583239802948) (lf 69827243663455)) (node (lf 120409073885339) (lf 2287666513556575436826) (lf 53332555816989) (lf 3309861)) (node (lf 53330676293649) (lf 9371806279240076607646) (lf 6913024035) (lf 11275395112))))))
set_option maxRecDepth 524288 in
private def p2225677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2976227862294b707c42f047598eb2027252cc5f70c3d295e17d841294ab075c0c44a5383ee104a528c4dd0a01293e07d8a3894970e745254a4d8d7a23323dcc7b90939292e0f7840c949317dc3044a478ba6056a522c259051d290e0fe815a9483161451d4a3f8c1a1a5c2814a3d8866274a51dc4330a0d28e60f88a3780da05824dec6e51236250c4de4a3584920a52519c39b08151eee3e9873f893a1cfc3dd43d184be0f441a54a3180da0572517c12102b528b63638263069528ae09689549453012c026834e944f18f4131828e944b098c32182909443164c5104a2381ce15bc0c347a38eba1fa43d14a2189d6144a50fc3b70df528760ef840c943713ac2864a198d4e1c4a4fbc6e513ed285e391866b0dca1c4250ac4d10bd521b6436886709450c3e1878309015d1ed626a80ae8e671ccc3da849c941f050422b8530940717dc30549fb8fe61cd24f6c1d50309087e22b89f30d5a18c210cc2190142087a4f2c0bb017210424e3c6550c11269e0eb85750b95260626e851e8e1b11bc05e846a8e171c34344870a92e71b7c1c040918d1e1a54384405d8e52251a02dc6c307aa0d32000c02300ba00043ff8885134e016c41d80bb0172024408989c307760cf41b2887d08221ffc44283bd077e21fc374838f072208c4501409180ba016c000883b06de0174000885b0122220239dc3a110f515764c086fa81230174000855d0172009c012887b0742066a000c05b06e200044f2405f88ae14d2000c05b06e2017c424865300b60dc4011812113da0e643fb8847134e000442789fb023620f419e839b12e621040be89c68003016c1b8802300b2009c01480b90176017c424802b017a27b41cc80950122000c00084f513f60d8c41f883d073621043748a0f142a214c2a68517026e1dac39d85070822177c3ed857d079616e2507c4f513a6283c4284a158b3a284e39486fa93f727ec41c4a118f6e1272507c84710aa27544e6845710ad283622b86d10c61282e1f883f3015d282638f8a078b821b3438a4a0587aa23ea4f1c3bd13c5280e0be8020940304544ffc59f09d2143a4fec3b3072127c61fe839093df16ac38449e987220e540e789ee8ee70ecc37d455d80ba016c3b9883b138601743b9805b13d202ec05c80b10aba22344f88399082527c6011816f10b620ec089859f011a06c23b9c05b06e2008c090816f13d220e43fb8847134e1574427811b138e25cc1dd833c8e6f167c1dc86fa8acb13442a485f28abb27a402d8091004e00ac001800113a604dc3b487370ee605d42b2855d0a090fb61f583ed015d27be17480ae93d3017402d89e91076270c02e89e913de21ea4f4c05b06e227a405d8029004a27c441e49fb874220f24fcc6cb13ef19ac38949f5877e10224f9c4570da214c24f8c3a105a127be1d089ed817602e420949eb8d3e0e424f4c05b13cf0dc44f2c36d1085278e374839093c30fa4367871293bf00844eec425084e121a4edc307015d27661f3839093af13ac28749d58896121a4e9c4dd0a0527462c28506939f1fcc3b947898fe61e224e6c5f70c1d241e48380209397134424449c9904624bc05749c789da03ba469c8d3101600824e2c8fb0e3e23d24e1c36f06e222024e0c30b0d0d26fe0eb8186937b1b9c25149bb85f6228a4dcc3d50e1126de04e849d0eb21fcc3db49b58b36143a4d9c59f0df526c62cc850e935f0f2c20549ad89d214c24d5c58503ee17724d4c6e90d65269e1928323004126960e980e90291268e2d585dc93430bec0f78412933f098c310499d89d214aa085c10b09da143a4cdc09d00e61d5c3f887469333046c19e4983875e0cf24bdc6c70c421a641a747618f661d1604e87450ec104ee09d80ee92f307f4206496b89ae17ba47ec9790cd624a44c189990d461a9435a86cd0d9e1c3c45e89271146247c47f8991110e0db447584a30bee248c4b583b111aa0efc18a86f911fa25ea4b5c91f11fe1bec4b589810ade21a44928391074207dc20683bf11a926664c189790cd619bc38a89990df619dc1cc83b707760ec44518869133622f449389290bee182c1258363110d266e47583bd067e0fe40e785ef132624924ccc91f11fe25ac434899911460e841cf88eb07ce23524ccc8ff123e2604492896b10d219ac49488a3124e26544758991132f0db44434995877a264e0fb840c932317dc4c7c24b0c152636008801b04ad262e11986069313003404e87350fe61d624c3c00d0e731cec39c498589de14d24c1c9790cd625f449449818b22128a4bcc7110d9624a44bc897d8c72249a4bcc8a30e221b2c49486cf117a1c5c1de86cd0d6a1a94351897d12f125fe05080a307f125e6491891f11fe249c25185f70c161824120842d12fe248426e88fd0af61be428080f1067923f62aa891d11fa205c37d857907320ec40b7897911a925fe2c9850d0a26045c2a8497d8e221b3c45e88a30d9624a436689230e2e0ef435a86a3123e23fc48e88fd102e249c25185f70aaa164437d8579073205bc1c588d5062a25e44bdc921069a1824096842d1092045c2894979862a17dc1a5834d0706182c304826502621b841278977887225d6006849d0e721fbc3dc497384a60954010497184620ae24b7c6c912db04b4290496b8b2e128a4b4c1330b5a0f244b3c51f0d360d324b2c5870bc1258e2bf85a50bb9) (ReplayFast.packedGroup 6 0x27be36089ee96271d043d7845296231b1c131863d16192c3e1318b0d8bee188a585c649161310cc51f4adf802a2b7a583c1d503ba15e2582c5a70b5e26da581c06703f60582580ca6b0a692bfe15585ff04592bf6270812501c52bee17e808305a12be64538aeb802a2baa57bc01d0fdd2bd6270850095e7007c00e8015103d2bc636f870707120b6c32c8aef813a1fac3334aed8242016a159c659001a1e2c1594aeb803a007c3ef4ae98d5a14aa573c8ad14670bec5194ae587aa1b0c18a805b15c72b5c1a54ae1803e00744234adf803e007446948a1803e228256ec2af09392b5e12f8ad695b7168c2ee4ad9877a168c38a4ad784b6298a56ac4350a0d2b4e12d824305211d8625b876108a92b46565885d07362182565c39d0742226a54dc24b0529288e361834a9423255c323889093d7074c074814e93b31aa4287491b921a24d44148988922f106c3e7898892271bbc2bc490f8a5a14bc368845a847f08fc350835e91771bbc45d839092171bb44ec49078bf21a72481c6a513d523fe2fd869c91d31ac4289462f8c5e1a8431948bb83061282450c01d10212216212851290cf1b24565402190560082423c7f7108d208e4038884903f203c43348119046241a3fdc82710211fce41987f28fe31fec3f847ef905e1fba3f4c8370fd11f8e3ff87e28fbf200c3ef47d790321f5a40ac6e71445128e40f84a28f9f20743e747a5808e1e92213c057084d106e409841a88bb12fc22e4459897e116222dc4bf08b5115625b845488a712dc2294451896e114222ac41f08a9114e20f845288a3107c22844a3902a128a00fc01f0945005600a84a2803b00742514021921e0082423c8470041221645d802090cf23a40104811921600823f9c91700411fc643380208fdf244c01047e9923600823f1c88500411f7e45080208faf23fc01047cf920600823d2c811004112862508020884f109c010441b88360082214c429004110962128020885710ac01047438f4a1d0a3cec7a50f391e1e3d287868edf1e943b747558f4a1d523a6c7a50e99139e3ef84e6813b1f7c04e400d8fbe00323d8c7df0f611cf63f4873c8ebf1fbc3af47838fde1e0a3b5c7ef0ed51d963f787648f5f1fbc3d746038fe6180a3e5c7f314211cd63f987348f931fcc3e747a98fe61ea23cac7f30f291d8e3f987628ea31fcc3a847578fe21d5a3b8c7f10ee11f1e3f887d68c071f8c30144e78f96139a3afc7c709cd1d6e3e484e6813b1d7c04e47578eae02723a0c75b013900363a0800c8e7b1cf400647438e860032533ca991535298e0258a6292d31b244b4449d897612724eec42314cd27564ee89d494eb18f44c8499b8092266a10fc6d1043d288e2758a74940718e4501405b862a016a137c04d04dd09a60268268826b012c09a426b809a09aa136c04d04d9139e21084e68c07108c3014669897619a2266c4b50999110e20e84428ccf12ec33345b9897216e22dac4b90b6916de25c85b6888b10742224441883a1102039c04900e501c6024807080df01240374455809e1152229c04f08a511460278450899f12d42674139809604e209bc04b026d01fe028807e89b312f426c414b80a6052a0a7c053029d05260298148829b014c0a6427b80aa09ea13cc05504f1172e26085ca89e710a42794449884a11224c5c42b1315181e21586068b9b13042e645c98982172222ec42708b91166213845888b7109c22d42eb85d60ae20d4c1a91445269e26089a6934b014c4d24acf8bee1882566c6d108ae18aa565c4dd025a147a3aec75d013927ee00689fb0ed11cd639a800c9593098c1484ac7886611aa562c6990c151ede268853d0bd51ce60ba800d0e721dd224ec49d0cce1edc3f987e48f1f1e3c3f4877c8adb15b42b487149587014c02a88370d9e0d7a560c64711ed202e46c880a846f08dc3594abf87ce1c5a55ec5b30b6226da55dc4fb09fd2ae62d185d88a6714cc04e4ab78bb2118428e4ab58cba18d23bcc6a50a69080604e82010a671d5c3f887788a5b14b4351853295671b4422b8532956301640b647a387be1e8c04e475d8fd21d7250cc51b0c450e4e3358a1915150e361c986ab0719293635b8a4c955f15b42b78390955b237c47285ab11b92a6e54d84a2889710942254aab8c9a19ac3434aa980b21222553c4dd09fd13ee34b84fb0c192a9609e852e954715ac2b4852a95431ac42974a9f89861304460888b127e1c5c1de8a2c953b1aa438847198e32192c31f88949537109421384808e33221c320892887ef1ffc3258818819f0fd41fb80ae80f301e406747178e321a7c38b4a99898612f43434a978d2613fa54ac4dd0a412a4e090852e9017202c0574a9182fa06b2547c4e30b4a1472398c7f10e6200323d5c7ef0f552a3616a834a8e971fbc3a54a8b8d9619ac3154a898d5210a437d856b09452a1e298853309de172a542c3bf08192a0e289851509d21542540c87914ff0e8445947bd8f7a12721cbc2b9072d29f618a83bf14bd11f6274847c94f714e44ff4a798b3e143a2aec91b1286157253bc4e90a72143a53ac5930af1166e2cd85430a2929ce265847094e31034537c39b116511f6297847d0a6929b628886b1067929ae356863494d310341df88e494cf17f42ff897494cb1a4c2804a63825204944c44a4988662922530c25d0c45297e09686c90699)) (q (ReplayFast.packedGroup 6 0x48c1d4872b119d2e761ee83db0eb12e6e122860a970f043408c88d2875321041d4839907762db644d89a110c10ea64208b87075203c407d80f501fa21840d98b99080203c41128841007e090446b88d11012023444d825701620bec1108b6d130e2cc21d4c72911be0ea45ccc64711c10ea60fe8b9507522e5e17d889a87532d2446b880908220f341e7875911ae234444d88e1049628fc21c83a90c152e5603381f902c12e1e38e88e48247048c5c3872b10852b8642686e715c12e1e5c38b9386f620f25c8c39d13252dc65b885010f9b2ccc3e64b878e3a21625aec28f00520a4a21dc39d14a50de60868119108d048e091837916f21cac5ae837b08752db614a815908210f063e18b6f06f70f14519437981f603c41e086b716c22e1c5b7837900ce2e441bd864716d92e4617e8b5a86f70a54120872b04490de63958ac101fa1adc36f8b630e56203407a837b06f12e3e16c870696bf01b4148437b91ce203444e82f516be23da1bcc0fb01e22dbc43181ad02de06cc040822504821adc36f8b63113a0b2c16888f706f60de45018af0971b15f42ee4b878d6e1b7c5b18b6101ea03ec1e281fd16561c245ba84111466169c17c8b890eb21d744e7876d02ea2e1c320828b15e2057c18a8138970f1b7c5b180fd01ea2e1a5c5c5ff0c452e26025804902bd2e1e44f8801115e2d7e5af875887830f045bd4b6f876e0eec43143c183fa0f0420982fb16dd089619e831f06e9048e112812316062de2091c12316f12df6390872d12b52de638e872912b52dce25384a50a0d1f0e1dd885c87830e6c5b741238ee2048c345868d0a062ccc1e08b7b03d22c643e14b6f8e3a22ca3e1c3c303d2104451b816116e60a1c14585df099a1f0c30587ab08851dc638e89408783048c3468b330d762d245bd877107812c6603081608ee31c7441a43c183fa28dc1e087570eba1efc3ee84cd0b72177a158c42908561aca091cb4917062cdc3b8809903d228dc0ad81610386071409181bd00c2177c2ee8583099a1f0c3e089870f960c6c37082b107111e6e006879a91ff1ef439987430f4e0c6c47f84428ee32dec0fe877107830be41e084108ee307f4571816100c228dc5218b370ee12b8e25a84b90bbd1dc60fe8b4917061d5c3ac875d0e821e9c3df87dd0eda2b8c59987710dc21f2a571c69b09ba138409c83bf15c51dc65a48b830a062ccc3e584cd0886177c2fc85b90d3a049c18d8986844b1adc36f8b63166e2ddc5c18225078a1c243838b7514962dc43b887750cca198c58c85b50fb2273c3e58b330d3613845bc4b338a0212ac2814b19970613744e9850109561f3639f87d30b191dd65b887570eba1f343ee85b509ba274c28084ab0b191dc61e28b7517062ddc59b86df16c607f45b7816100c22b92112c22516061dc2112c2250ee31cac21dc72911e9089635b8b8316ee2cdc36f8b631692089451b815b02c20184572843b07ae1c1c59082db0cc61dc41c4869b06360c74280874316311dc65a48b8301b604e43b489cf0f9605d42c189d1094a178221dcb830dbe2d8c3ac8b8716c61d043d7875d0eda2d2421d813909ba16ac28e869d0e0a1864229443b8eb22e0c00484e116d2140c34e8439075317e43e542258d6e2d245c18b77166e1b7c5b181f1044a0f5c38487070ba6199416d866305b2141c280869b09c22bc41c081750eea1ddc3b8873f0f2610ec25683a9130e090c16542258d6e2d245c18b77166e1b7c5b187590e821ebc112869b062a0c6c18e85010a061cd42c185d3086a10fc3e58b7d0e0a197c59942258d6e2ddc36f8b63166e1d743b68759139e1d5c3c981f116922e0c5c4869709ba13840ba8b8b0272057403087350e562b04112860b11ed2e2e36f8b6307aa28b45784b8996922e0c5b185010d3a160c2e987cb0caa1c125c3c31b063a1cd22b3c4df02e616045b88566970b2dc42da4b83884210742814b8183ce0f0c2064b7f8e5224d25becb370eae1d743d3876d0886000c030813902b92dee395871d11f52de60ba8af096ef1b7c5b383d902b52dd618081f908212dce0f381c502b52dc626f85570a012dbe1e286df16c607f45958a43146e0584208806105f21d743b6813900120c7427080db16d21a742fb8af096bf2d7c39a4b6d8e5623da5b5c4df0afa169c2b342258636090c11283a9070d27ee26e84e113f604e25b2c56316c90f6636f81c507b12da63ab87590f4e1cd427085010a0612ac2214b67837206ec3844b6581b61ce25b1c4bb09721c125afc31b16bd2d8636f85af07b12d7e12285fb09f61a725aec72911592d6e395889c96b3216c1dd86fb16af1b9c5a8c88b16a12d5632e862c956b096455a4b53873621ea5a8c015003e00743f14b4f857a25ca5a6c27f0c192d2e26685de9693137c2be850087b30f643844b4781f61614591819f0bba136c5a2c16f0b4615e25a1c60b051e17d412c862c914300544504b41878a292a59fc3bb0df52cf612c812106bd2cee4778af2967313745914b37809601240ae4b35889a19743154b3388a61472598c3cd079e1d02597c4cd0e661efa596c8d915bd2cae36f83c513dd2ca642e8877132221d2593c1fd03de21ca592c8c1003e005400e8822964703ec2c2850096431b7c4f74b1f93de231258ec4330c192c6e2be8b198b061ef258bc4cb098e2c1258ac24b1079) (ReplayFast.packedGroup 6 0x19c633883eb0e25316612c82a297331e0c3a04b878e3a1b2c4fb429f8c6e0a7c35c86bb0d7a1adc47188dd116a239433588e10c8a191c46a887f08ae09d4317429f8c6e2e6447086450c72191c14f887e95bf1134617429f91c623541cc88d911362b4456f8c0f0dce1bec1b183710e521c7433a8681116a210446f88e5079607f420882c3053e2b3446e8aad18b10a7e1b885f50d5e18143078b87085a0cf45108297053e18bc24584570a992e665cc887f06da233a62cc12d18b21a4c28f4c67811a06aa3dacaab18c21ed2222c02b088931962e08c638e461c42630c66b0d961c440ee871298bf02f405c85de97772eec28e4c5d945a098c34c862098b7119c3044c598d86147c2918bdf0d36113432e834f04b2187431788e29313097c12d898898af1704295852d0d5213c40a481d90e293156191832511a5314e5f5875898a319ac1c98a8b0c6618141768278989f1a6c2904c4d8b8a2b7a4dac11b1369312e0ae8c4981ea03f439a4bb5976a057a623c4a5136d311608a85149887102c2098c07078e07fc4db4c41860207fc2094be18b462f8261fc44f0a4130f61e683cf136d04d60698134987710b43044c3986521b4c13b835e986f19f437d4c358b322fda619c5310a56076c072814898631d5c3a78088984f1b6c6134c2f89ba1472616c091069530ae06e8134985313a42864c278dba26da612c43108d5308e090852c98431a5c30f4c1f8b26143a60ec6dd0e09306e0968a5f0d36147a60cc44d0a45305e34d868d0781305637385930df5304e0fe8410982310cc3084c0f91b2165c56f4be785f62f9a606c1f102b52f962278be497c32f843884c0b8242168c4874c098d62143a603c3c9180b07ac2064c03869e0d2c39e81c30eda04da600c7350f5a11425fec2e717f92ffe197817d07212ff611a82b893b70c344ed4bfb81161d443ac4bf98f5e1ee25fbc50d17eb143c021844897e7018407c816097e31a543834bef89c613944ba4bed8256049c4c44beb862e0c6439a4be988821ea43a44be78496289a5f2c64317ca1a645164be58d8e098c3114be38d5214aa5f0c65d0c3d2f7e36085ab0e092cd6360851d166a1c12177c2ef04f12f76304869709fd2f6e0f78a3697b3217c08c882297af051427889f297ab195434e4bd387aa2c825e8c17316d52f3e04681b2974724d45d14bcd924a115c4a74bcb8bf2263a5e4c3190d392f1e0db81c50bb92f1608c810d10210c7618e8bc389c21a725e0c2df05b20a3a5dfc2d909392ef62fc860887a30c541e84155862a04a40aa4bbb8d2e188a5dcc7b90bf6261a5dbc7f910ca26da5dac34705252ece17c83cd08152ec63268baf8da6181413b862c975b10fc1268a3e97570c545164ba987aa1c1a5d3c3d507112e963318706974720a448689b697370c040fc84128f771eec2c54b7790e6043408c802096db016c4594b59896a12e42ec4b57864a208a5a9c421083a13fa514ca2910092d1e2fd8b9a966f2cdc5c189b695f724e4488882d136d2b863958afa81c7038c570887e96530ef42064af789de1aca570cae1111a20ec57b888115f72d5c50f4af795ee2d045ac4af7912e26f437d83990776216c5a881ef14962d1c1de83bf112221f42de86cf0e292b8641d872b0e521c744408891112e07f41e28b530819017e368805e946b22844c3806114692286121825b051d0f061a58ad7069905561e9834c81c7038c0aa884f07820e641db83bb11e222a44d0886e8877168c38443c182461b9c37d42a78c8e25220aac8db0e3a2534454837b0e5623c2091c92f1141038e09180e31082055415383b71726210a153c6fb031f1b9c426801515c1055642c89bd075221541cc83b70776210c41e883904960bec21d88531466104c16883bd031e06545038a5110a1038e09180e311b205543738ade82ab1bec1cc83b707762db446740e381c6055432382a707820edc5a088f695cb1b9c59d42a78df61b9c3aa41558d6e0a9c07d83c101fa1b7c5b180f10df61aac373833d15f209043aa837b0c22107459d8361164a016c572815513f30bf414a42a7854e0e641db83c1168227e444e4af380ce07b40b049f98d6e2d0436f856717062cdc5bb8b6311ee092c4fc42a78d6e2e0c59b8b770dbe2d8c37d86e70eaa0a9c2b38af904960e7c4fccb0b147e280c3058afb087210fc34c86970bf21f2c47f875902e20f5c57842a78df61b9c3aa82a715f11d5649d801f002a2bda153c6b717062cdc5bb86df16c6092c51f8a030c1610e421f86970bf617e428082a716e21c1438483d507ae199c3f387ed0f061d1413782fd051d0a9e59b857d16061f2c3de87590eaa0bd415380890595038e4de80e301f627e432386fb077621d24fcc0fb137a1bec4fc8b6e95d71aec4c043a9937a1bea071c9bd0df60edc1dd80e30c8e21d447b89bd0c8e1bec1cc81ef08260bec45740e3937a1bec1db8b3717060ea45758b6f11da227447a88f7049628fc3058b0b087210fc34c868b0d221a5c2fc88eb0ace23fc268817101c6049c2f9853d11e52bae1cc89bd13f207bc5258413077a0efc17d8899116622b436787150b7a2be24fcc3bb137a21e43e18a33077a27e459443a9876e0e641d48b6f11de07c45a38af28753173c1dd839903fa0ea417d87c3114e2d1c5754ba180ce0a525cfc1fd08250ea659384128247))) (q (q (ReplayFast.packedGroup 6 0x118c582884d0a3a050449942999276092c31b827d11820a644a188d911160a7448f864d0de10a7649d8c11053a24ba445c6bd049618dc25f84c1098624dc501893f0c9a263c308891f0bea1a643488697086618d4445892f04b224cc1a784e9024214d246cc94311821af412586370de21934368891f1266263c30886910d2e10cc497829d111624da14ec5990539222e2d589ef0a3e14741a3846305211bc64c8893e85333204365829885771b3462b429d897a13042f585ef0a6e15140ef8933197a213214cc8c1157e2a7c18a88d882cb13042618164835302ac14c872b127612f4261868705e6229c1258c3f1276191c0d44299815623bc49d8647114e092c17d8a03127e06a65228c9a82cb0fa438b40ad81a60d3a055c88b03520a6439581650e3a1bc437b89430d6e09641b1894311de127c05680ab11820ff41e5834b06260c541c78b2c853306a414e8299153106a60d488a685431f2c17b82ff0eb106a6150893f02ca127c3aa81a911b20db4477836311822a7446083bf062a0e6c38e82ba99031b9438e8c80953b2364477839b015a02ac26084c3067e0c541df83f90e2e0aee4a1823b8dbe0e0420582bd140506a61d8836d0dd217dc31c8321071e0e5466f80ad01560cf40d483630df61c741fe4165893e02b457c875505760ae45fe823b046208f40b2888b04962a7464d8c3e953b222c125867d153a30fe501893e953b18dc12584bf098618d432686d30da2247c46089330c2210cc49786e9093e0ec419e86fb136603c408b859910da2134606893682cb059449f82a18c9e326a0b2c01b0dd202b405581650cfa194c48f86b9076230dc19e836d03520d8c1b88391118221340a483bd07fa2a744998a5f025a30fa0b2c4bd098627042fb801b0dd212fc05680ab0d7218e4304842d07620cf41b18371118221340a481650722278c1fe871d15322a741508933090a297c096891f187f1a6c61f416581e212f426189c111de02ac0d486fb0d061ca4151893700b207f40b0403982ca00e403f4abf8982130c55f4ce9863204941a74b018da22c02673c597003d1a3e396820f0b3a17ba1a8c1c302b50d261a8868f06913396153888c92db13744b64ce38d321a2c1a54ce181a6262266fc2410c15337637489b2997b04b465e4b1f963e231a539c06b14e5336e0d681b1018e0232511c3d5144533662c98b2499af03f45d64af581ea2bd21d4c59d0751335626d850099a71914638c43318e106be0bf81ae99a323a419e4b5786462d5a667c70905c21c12666c1fb00ce057a665c09d0fd53326377817f0721331e069815e998b1cac59286e70b2e287a552c59716492a462788aa4821304241d7820b1521330e1e583c50dd222d2660c75d0eda04e265fc95f0796232265ec06d02bd19c6365862f0c561a9c30289e10ce209e265dc0710e9a1eca299c533040532e60488a2c9537192454d49d580fe27525aac25916a927c60bf81b08b8f05fc2e285c713e132de0bf891296e32e0c5b849fb884227ea507c6d5141d292607a8a488307005c0c149b189d226c2652c6ed0dd62cb264ec05500ae18ba64dc4bf098618ba47fc41d11fd2da65c18b688eeb12e43ba4b7189722dc2629c04918a531de20e8c9c8d1b1a3463b4b1789722c5a634c6c11935259e3648966931301344c44c178842305a60dc6c9183531763638c5c97db012c5f64abd89722af22b3c6e30acd245e3d28916960b12e45824c218d8a3082628c41d18d12fbe3658c5093ef1c744fb4bd188422fba4fdc04b13f52ede4358bb6941f150450743938d960e4a57fc6e317a12bf618d8afe94930c6457e423f865208fa0c1c6ef030518ee31d8a48990f1c946434c658d9a31925b5c6dd16d51d860278760978b1b546524b7d82362f121bcc11306f127165be89c498ab0c8462a445d80ae117222dc05708b532be4a18015195d314e033806118a532d63a28b1a9967092c4594b1d8bee18ec58e4a79822a29e2606c12d181932c61d886fa995f250c00f801d0fd132262fb863b0c1522ee0ee85710b95060e0c1832f0036004445d8c8907293086610852088f714d423d852e88b3015c22c4cad8d6214aa655c0fb148132a630282710c592c3631d8b0c994f11242894ca589e2051429a4ca3899607fc2f04ca18996177a52ec63b0bee297264fc4cb08e53276218843712e9326e2d589ef0d26147264cc9a70a69325e12982550851074e224851081d303a40e946bf8d7e0f343328706992b07dc41c4c9384a609543f44c918dd20c841d88390991f15ec2c28b3f10bd323622584849917143c286810f0849322617482b8990f0fac3378712990b1b0c5ce87590b5e1c22641c325103d320626184c10e2131fe0fe8a3683a7074c0a54c7d8c5a11ec31a49b18a6e26c263dc5bd0dd61c5201ec03d089531e635b83cb0e11270639589c0986b13a429b8c348c671b4432884570c6531de26d8693087615e257bc6eb0d9a2bda54ec4bf0982130c3668a9d0a6931d61cf8382930b12843fd842700a61b344c24c738946007400f8429084e1fec2e086cd0a6a14ac29f814898e3140c34b8608989b2364626457f8afe169c2ee4bb98bf22ee20a0c1410daa14ec4d646718d9619c2637c19103321782636c57f0b4e1762635c6470c1527de3728c610d9627dc18783eb0f6931a639887a70881) (ReplayFast.packedGroup 6 0x352c30e870a826b16ac6b689ef18d202443498a2d0a3e04d4461471986ca058c0b38da111f2254c4a588cb0a82116c49487191b6625741dd8db9867a09046084db38d4a1ac4190853511c6168c36f8c789b430d946d08db311d615044794db382a236cc2a088c5111e36de32083cb1b6d36ce45e888707961c646db4da186ca058c0b3845f0a96116c6d088b7110223c413183bb053a233c190833d04822c7447b4da186ca05446dd83bb1b421a9419e82411b7e36f26d0c3bb1b660c846e08da09b6736e41e58db29b830f2c1e288b49b7f0f2c65f8b1d118536f63218db711862c744644dbb911a18ec4494db98c8636cc6dbc263145a12cc62e8ce30c460c64048804b0976199420f85af026e1da43b68beb1b6b1d741808b5c9b67230c4648433139a36c6120833c9b430c4c5168da09a73098c69c4daf89e232640774d2789e2349a6d0c6b1064214d46d088b49b5b074c02285109b572bac291844f124136a63298da29b4f007c1584da589b614726d1c4d50911368636f843a9b3f143c6cec5931675366e08a859f0a1e13ac59d4d9998be0a4a2bbc57709e5365e26e8ab7154d36566158d4c9b1713d42748d8b0a1d22ee45d83909b27191c4a849919322255a6c8c2fd084134de5008d369b1f0e8452b4d8d8186177a6c5c8ef10dd2ac614a81df156108d61938234971b169c5c64d899406224a6c3c25304aa00826c2c40d081602fc17b85329b071cd43c0826892fb094c12a881e910b2214494864512b9221631f897c865710a44424145865605126c0c4db0d2610ec29a4d7f8e0e1afc32f8b049afb1a4437f86209ab7356c2054d7b876221fa6bcc2fb115535de37d8d758b2e33e26b9c0c1040135c6205840d060214ca210cc5f05290b9e20f8421121216ac28e40b9817214ca11ac23505cd35be22788689adb012c0278522826b12dc20f84dd0b5627bc38586db0dba199409a8d6b896e10444808d6905f2113c24e413583d607fc613875d16661db409a4d69882224042ef8301165d359e5ac83cf0b56294457585dd026a07fc6b2c76b166108d61af8235071d358e0bf801e9ac3269c2e58d5f8b2e06b26aec2fb08150b9e1af838f05ce09ea6adc2fb115935662d58aea9aaf04845754ca183ea32826aac7d50fda163c24d86669aa705fc59d4d5183c607cc3a047b18f621e126a7c4110e161c2417c86db15dd35362ee89010afa1f2a615c6db17be27bc32a83cf18561a72602c3cf1809352e2d58c2e962712dc5894d49883e31a44844bf98b5627bc6348aa70bb21b6c36e8453094a2fe26a3c871165621826a2c3c51721350e1d08d4185f6294a69fc58514822aec07b80ff048a261a69ec74116620be42084d3b94ae22ca69cc2fb051d14262c985090d66128c00a801f003a10aa69bc8ab1656226a088c11502212aee2198abb147534d621a84fe9a6706cc2cb80149a6307ac2ee4d2f999e12743824111820e04444084bc5815606b20a2c4f1028a03bc4d38bc49a2b181468a4d2d8076011424249ff823627fa695c10f023a0ac2694c2fb1161349e0be80ee9a4b11bc386806e9a33005400f8d189a4716445924d218b8a33e2137c04d04dd347e3b084709a3b1bac2e287109a3714ec5004d19803a211a54fc015153d31162cf8c449a2f008c0384d1584ee18c2689c3bd0cba168c38b4d118b2e32ba687c5bb195d318e3728c629a1b193c685c66b0c5d342635c86bb12a5341e28784770a2534160d681b1039a031c10e4d038c8a2c22680c5970df533fe29e85f099fb31ec67dc015003a007c3fd4cf9803a005400f802099ef192c323892699eb13342ec4cf3894633c600e801f084933be00e801f002a1fca39bc7210e6d33b62c98cae8ce31c9422b866b0c9a19c2675c66b18c9339e372871d0df533763268a8a997b1bb464d47d7803e1f5a65bc76108dd326e19386b29903014c02b853098e719bc0574c57937a26ca61fc9470b3a21ba61ac1c302bd2e66335862c95d307f40af439389d62d421a9c3930cd60d4c3174abf8fc216e2055c0ab19cd2a7e0558c728f6b02ac3da49f7815627da4edc0ab13b500560558014803b02ac00e401f8156007a067c0ab019d282e0558a0a87db02ac1f64a8781562a1a544c0ab15110c3e055830e93d302ac4f440af815602ba54ec8631533165c59d4a238b2e2be24a1c8b70d8e23e249fc0ab155e007400a84a3056124ee2c8886c926f0ecc66e49338a1a010c287492f89de32da48fc8c30b3e217a480c5dd094e177a477c59f0b2621b246cc39b11830efc20548a7885a1212445c04508911dfe3a187b284a300343bf8250909b10b4308481b833206442ee426f973209ba378c1df01c51a3e227851c89871aa429a44c1877e2e4225fcae90c6912f60ff87448967098c1a4449f8e6a2e7460b429d862a288a0d4c5190c45059632f87ca815706a4055893b02ca23bc453824b127619f431b84bf09860bec501893f051e263c12c85f50c6a1b2c36988d8853301b454d4165927606a433e863701562404259849f097a130457c824b053205944a18991127e193448f8c11125e0a743478c350b3221b449985eb0bde15140ef884d00da2a6c0af8bf3168e0bd417e8bec853b092c48f86b7182224bc3698901103612fc26189371796263c30885f50d2e10c431a8259051e0a4417a82fd00da)) (q (ReplayFast.packedGroup 6 0x365443a4ddf86ca201445c88bf1186217c0fb8585135616bc2d588c50a8222f43258ca31a7a34fc4644d919b222f2c4db4ddd84be36fc0ff8d6a82c704540b14ddb808a095a6ecc6910c1504562cf81150a8e05a41dd81b31bae2884289801d003e128c00a84289baf01042244dc9909a288254cca99167d35ce3228c109a4f17746b985d8865f0cbc6934db58242259a693c13d1a4d356e19088dd146622aa54ac1ff1b7d1dfe3bf84529433328c5e3876108de11ac14184c70822309c2ea870892ef073c1fe46ff8e7a1d9c080462d8db21c1a292c4a509fd05ae09a8bf882cf328c5e387590e8237243b58003026d058e0b58a1102a2059c0b58365118e251c0b481630a4a0d944638541129e286444888f50796189c4ac84dd1ab620a448689350c5a1a9419e824112ae309412c825f04b625dc32e862f089a147454a85b10dfe0d1434e8655093a360621c861092ef1c2c38385b10d2a1a4436d834d0c1a04c421f89768c5b231c44888f50796189c4ac84dd1b02237c18a86df053a1c1c34e82590cba17d43164d818796356c67c8d5f82fe357a612c3cb158a0d2a560c5f50c150bbe318862b045e0bba50cc89111ea0f2c313864d12b1189e1318641197212cc6718a188a4b152c49a890d1052224447a8517124a192c4c089590da2062c1e5862715821134292892511ea251c4ab864b0796356c4148935086611bc3868ae711be1b7c1e8805b053a36d463c4ae78642326419e85f504821832560c6d1112223d46ad8d810da224944a38ae712ae10cc27f857b15822cfa573c6d1124a251c4ab843309fe15ec0d689a70a6a1ab433a862a8c4f152c49a890d1052224447a89470a2e2494325898112b21b441e58d5b184a1494313889111ea0f2c64c8ae711bd356e1cc8d5a984b0f2c368892512ae10cc6124db5838a0a0c299841099330c844d44c259b0213fc2bd8c37158306b43548c9893030f2c1318a2d197212cc62e83170632071433281370ed21db46da873482d70d940b58613184a203445b888111e2375c2a588f308be16ac4c08d4b0266114c3d787e71bb20f6c1a38b1318be363456082929b1b02fc6c64dd98b5627bc048870b0db60d2c12f86669baf1504475864b11e223dc44e8dd5849630426e9c89d1b2b10cc1258bcb157618342c1857d0d22338c6d98706984b05ac3098365184a21f444683cb1b2a145c5fc845f0a9536561b28c25111a21f41e587fd110605ac0b1888f0a821b444438d950d5e0c4c3588321069621fc12c86df18f21c1c2d1865d05be14d4316844d0c6e224c21989c71b732c5c2354d95984a223c2a088870776059c44688930c8a36e44494cb584821842612c16b0c260d940a88c250a2e16ac2a5845f196a0f2c1e783cd100a22e445f88c309ba26046a5845316261eb43d981ff0ede365265acc250a2e152c0b58365196936f61a5834d02622622670cce10a0132d622f861317f2230c2d58c790d2a1a4c1a5851d0e160964226865d0c9a18ba5fcc5171a92352c4f784b708a61b6c36e8bf90f5a160c3e54c2586ca30941e583cf079a231440288b9117e230c2a088bd0c9632fc44c82fb04962f2c54d8abb00d632d2612c16b184a0c841b28dbd11b628cc4544dbd86421a9418986af0c2636f4462854b11ba0d2c36f82590e0e197463e4dbd86420c4c2a08dbd1ba328cc17d841103fe07ac67b8a29116a235447088d711a20d2c1258dbb04be36fa6deccf71b86228c44c889b0696371436f828104fe31e46de8472984b05ac1b283bb1849373e5f5834a9b7f31e4048870b0db628a425d8aee984b36fc0b38151184a152c4a2895108be0cf44128931048237366bc8bac9b9710fc3064bad8c8e1044147829503d607fc12f87410e9601c40138bac984b36fc0b481670a8230926e3c43308d611bc2ea85d108220a1c55d4d3399ee228c6e18dc508d611bc2ea82870821309667b833d1a6624846e58949125a241441082410c26095c4548605045e0bec54d8bcb1b8e1044147806b0b4e16bc2ea825f136e1d846124dcb867a00fc0d981ab0ade048a699c33d1a66090467b8257044218141178dc505f61044147829503d607fc026825f1b8e12e42e987591b920194013802b147e249a6e4cb530e6a2fac270834d01a614026e3c6d118f21c2c36c865d0d66149431a4dc599ee22bc40088a5113e228c6e18dbb0c1a1a4463c4d33867a00fc6994dc3915e10cc4514ce196b202442ee834b069a07ac0ff8ce09b7f059c46288c30a8222f446483bb0866192c45f88b9100a1c646d8cdb11b7536f62ea84109b7716bc2d384330c1a2aec34885f90b06174c38387cb08222f0418087588e331c243488db10c1905ae1b287190a2e16ac2a5845f02d6245449e889511f2252c46583cb18f22fe434a86db0dba160c385834b1b67097c24e416b8e3216ac1b2816b116e220447882630c82137465c8981068623dc2fb8c2b8d3a1c0431040ef82fa2ffc35480ee82d71c641b281511b4205ac1908dc1026905ae1b287191b4216ac0a8816b1b660f2c1e783cd100a22e445f88c3188213746b38b310e8a2c6c3b58c2b130105ae28b845d0a9616ac0b5816902ce0d940a883991b660f2c2028dc1100a230c6b3857b03661ba464785df067a131401f844b0cfa12126d9c151026936862d5887d111a0f2c63c86950696) (ReplayFast.packedGroup 6 0x25241908cdf067912fe0b384bf020d25de1fe89770142319a25fc3bb06ca044c1e5815102d616ac4a884bf1ab60cf225fc6470b5612e41e58de11a9209046dd8dcc82d70f2c6a487091972024438586910d261b6c36e834b04be05ac4a88647049a12fc670416b8e161c2436e86db02d612fc6cb4a93814202320b3c10702ce22341dd81130796058c4498d1f0b462a4c19e8241140622545508ab49a5307fc17f84109a3f0f2c38480910db21b7c1a6887f02420c8419e82411406225409a8ab59ae6221a549c6a515252a562fb863d04c612cc50cc1210a5a1134311424d849a372a0b3c10702ce054428b8a950da2184c49689051042044c1e58163077633944a48ab511b60c5436f805b0e1204842d18ab30a5a14bc490844d09b629cc50c4ab58da2184c496890510420f2c190833d0482347c2d18aa1124216bc2d1851707962b141a5834d04be2ad40908ca30a5e136c50cc5af07960d2c12f8ab5143210c45828c27120d347e6ec8708952b36dc4a54a9386261ac4549834c94d70a4c5ae80709377097c55a8b531a69059e1b28151020e145c6db81130796058c1dd816708be26ec53585a309722a54550c45716d62aca54ac5171b6e238c02d8121152a1a945504a958a2e36dc1e58de1152a0cf2535c3cb18f2024438586df06960d3432e88e304b20484368845714d627ca4ddc45f07760f2c6f081510a2e36dc08986e906420cf44dd84b9152a115c09a8b6b8242059254ac24112ba34a45d649bb88be0f2c28b8db701221c2c1a5834d0976097c0908135122a34cc0f58a9482cf0f2c6f08167124e26ec46a8a33114526ee48e83bb02260544190833d048226ec5d6416799ee0eec1b281510a2e36dc08983cb02ce2dac68f85af09720f2c6f08d3506960a741898db111c134d625c825f04b62ad445d4b6b879631e404886df1ba2226a0b3ccf70776145c08983cb02a20c8419e824102ce2dac68fc41f1b8e24425b5c5af048233dc1e58dc509720bec4508411051e174c12f88ba82cf0f2c6f08db718f2024438586910db61b741a5834d09762f0412d81670b06182c488849c956b174c2e8841106020a0c68f48bb9bc2328c0b38759069a2fac34d8d34897f160c24e432f8ed204da177cab5069505963688349069a096434a80910e0e168c32e84be826b2acc4f989a70d6222ea083c36502a2201445c88bf10fa230c42f81070b562cac45a83b30dd2044c190833d048204d41de83cf079a27f40b788c916d6191c6c08d91113104d64618b2b116a0ecc2d581351bca2322083c365118a230c43e885f117e20140b283bd079e0f346e083b30dd2041c0898321067a0e3c4648241054a08c432388230046226417d82950c220b2c21c80b3186105961b288c5118621f40b1811307760cbc6df88cb0da2115c4648de50b460594295833d0d5a19341774de58c8e22e4384870b0dbe1b6c36e88b506420cf438c824108722f0424e4dbf82260d944648dbf116a28cc44c4dbf877635e6190833d195b0904501432f8776044c1b288c5118622fc45c8805117a192c19785a3119236ec6e38241089a059419e432f82261c2436f88b506422324219871882cb1a946564107820e0cba0b1c36502c60594463889110e623d41e58d7897cb164c67c4a4185be36fa0b2c1650a76151c22c816306ca2f9447688e7101a22dc440886311e623ac52083bd07aa233c19088f3116e1ba41d8838f11ee379447c8d9d0df619f433a8bfd0c5d37961318a5c948316ac650896713de02443858a4102660d2c16f8587184d2f960b285470a76058c1b28be51bca222444187fd10fa223c44385ab079607dc63c8695069625a42088ca112020b546134de586ca059429d854702c62f946ee81f71bce16ac1e58c790d261b6c36e8d491bc9379e1e5818d1155379628e8d6b0e1537760fb8d8f11312f9642f885b10ca21c443483cb0b562f944b48c6913de024438586db0dba37741a5416582ca23d44488365118e0f2c0b18db390e635e60c688ac8a970c040f98410831b0bec1d0840a82cb058c2a5888106ca23c44318585116e203447388ed1af20f741ed8db311d6150447985ab09ba2a9c6a585dd0bb2140425281f5031a309c5ce8b1316d605943824db386ca22dc6bc83db07ba23c4431880d11ce23b43258ddf03ea36ca6efc64b11e2218c2c2880d11ce23b42f084cb1b671d0469f88f69af30d9447888630b0a22dc47388ed0e76150447985ab09ba2a9c2ee80910a0200cc0fa81e51b791cee1b288f110c6161445b88e711d6192c39d8a410baa23dc2198abb09fe11cc34d8281069529063848cb901221c2c2ec86db0dba0d2c2638db28e7723c44758d690b0a239c47685dd0bc216bc26588f70866290427f80f70e7535a607f843513a11cee34d89890695152e0b183650a96216c0fb887d07961cec20644bd83d612f2435c24b1575152e0b18ddf07960d940a8886b0a2e16ac2a5845f02d62414496886f03ee34ce1e58c790db61b746b4486b82c6377c1e5886b10e207dc6bc8410952f2a5c383486b9bbe0f2c0a8854110d607dc208830105f20bec6994de1809601341a44d33879607dc57188a91002227c45189ab0c9616bc4c087611a6521ae2a08ddf02a21fe4435886510d2192c4c08de09bc70e646ae87c29bc31504434864b1bbe217443788650796)))) (q (q (q (ReplayFast.packedGroup 6 0xea556c4eb183d2a5e32289c695230b7c6134a798796103252ccbf51851290631c8a5893d7191455d452987960e4c6f08a41140222ec294814f13d529063b6841d154d27ae1e588bb14020d2c29481f7082227ac2f0476d879616ac3b68c2c8a530d2c294834c8dff1a6c18b850109fe10fc37f4a018b5e34c24ddc4110bc20b644dd49eb85aa26ea3b6c3cb072637842d58a910eda25a46a5870b03fe113c52049818b06127438548bb83fe104406185e09057191421983cb0726378436f829d16c231e4383822305be271c45d8b17163611cc4f287448edb0f2c2d58bf91a961c2c048861d0695189e32284330c1114a61c985290a021a4c39d87070eda0b7c3ae45298726034c09b87690eda1d8c3ae810105be00cc54b416583be05921c9c4bb09721c2a177cbb90c1d05961d98d5e82c7094c12a8822829f07dc075c3a1081900ee01d88ad007623d4075889106ca231c1e58163029e0634439414f94f213ac67c40eb8076054449a890d10520d94463889111ea251c083895902c603ac4ab8a11029e253c45683cb1052243417d824b179606342088c251b020a5443981df04be01644f2811302da2af46da414f91ea0f2c4158b6b0da22494219814f11be32642fa88ad049618320a7c6df00b6302c63c40eb80760d94463889111ea0f2c07581131b6503ae01d8151126a24344148365118e224447a810712b2058c4ab8a1102ca22b435486b1118e0f2c0c6837b05de21cc46f80eb029e27ac0ec89fc82cb0f2c0b288ad05df0bec1258ab108210596090852902c9041e1e586410c4e2602077c643089e2eea01dc39306ca03bc440880f116e041c0b18a0111e6045c17783bd07aa233c37483b10642324419e838f13d608c46cf84eb09da10a40c3803b039605b2177c5ab101a239c476862705de259c4f780910e16143c09986db0dba0d2c2bd825f123e1762177c6a309b61ab4313851d01221c2c47c844d05dd280608380ef02c613a408b8d9e8e33302c384439381de041c0b18d9a83cb0e3c0f28394865b181419689a881df2804083816301de1c6444488830ffa223c1c9885b03ee2a462d583cb18f21a5434986db0dba0d2c4b4851d0e16177c16f861d123d0e4e1c98a78923f199c24e87ed09921d1238cc0ef07962804083816302a22a446f0891f0e3229e469b84eb06f62cb248fc11707620c8419e8241123e2ab40fb818d163e319e2878c4589d62be258fc57b134622aa556c87110ea27bc3238dd8923f29e462284eb008a007c12b47199a8e07dc5c8854b11ba235c55689691a9d03be500810702c60d9443e811706ca231459588b507620c8419e88c90e320ef464889eb1bba1ba41c78231100e13d442f891f188a03bc022832a8e33191c4628b2b116a0c842d588b909ea1c2c58f8c690e321b6c36e842d1ad614540fb891e95db2bb42974c4784fe2b125b5c9f308ae2daa500c10709d2058c50081170a1e2c3e2c98b509567164c3aa4aa181460ff2500c365020e058c0a88aa107962a4450081f709d22e440c6840d0732045c288842d11621b44457889b0c8e2b9a500ca01022e362a550ca011bba217a548c3cb0c4e36da50cc64711911cee26e84e1026d07960ea8186826b1bec2cb8122820f058c1b28107116e220409a81e5077a0f541ee83db119e28642d185ab0e0623cc55088f90da22a4447b818b19222c3c47584570e762aca587c647031623c440688e711da377c69f81f50e812a8613186410c4a25ec2268c2294330d9445b81e507aa233c1ed83dd077a23c42c2818b101a239c47685dd0bb207d43ab87450e821efc3d988f70c8e34fc5508c9106ca22dc4d38a1895432a9c21c84cc943323ac4798451161e23e43688ab308ae2a4439dc13f0a5613bc0c341e591e2062c1b288b7101a239c47681e50b4616ac4798a1911f22a8439d4a1984c619042598ce3143107962c28709012217742ec86930db61b741a581f503ca13fc12f8c46826b041c1b28881116e058c4318135077a0f5463388ce959f098c5674c678dd20c846a989fc952b2ee4306413591e20d9445b88e702a223dc32381350b4616ac4798a9511f22a8463341358c8e218c478880d11ce23b438480910d221b6c1a5834d049a097c12d8135026204cc3a18b1b1a4d04d647887090dbe233c1d98091069a048465c88f90db2191c47388f3026a319e6e988ea82d7098c14e410786ca041c0fb816b11121ff443e888d07961614208840d135617841d085af13762ad616a82d917e20d2a4ddc0c3097f02743c8830282d7041c0fb816b1b1e22a20b5c163020e12fc1e581f702a216146f0854b082226ac57185e105f2168c2d785ab0e8a36dc3e2876102d625744dd8aa112a126ee2c281f70a9626ac2f08de115c6104417c87450f8a1d840b5875916a6249c67b89bb1ad2373a0b5c6471b8e05aa25fc3651bb905ae266816788722f72083c16710de216c083836502a212fc43885ab02d512fe0b1810702ce216c43788650796054428b8db710ee21d43238ab50b462a8425f4ab58c8e21dc43283cb18f2024436c86df069a218409083b1026a12fe4348d9510b9059e08383cb06ca059c25f888d111e16ac6d083bb18f222545fc86950db2117c6cb870b069611642bd865d04b21bec33e862e897f059c089810707960eec25f8945165627bc46d869119ca) (ReplayFast.packedGroup 6 0x7f45c4827d031610341c98411036a349c694839b05ee1f042d185af0b5632543838bf91a3e2c125fcc65517f231ae30784fd087e266c0b047c18e121f043488c6a9a4f07f420883930afa160c5c4827d18221c2438385af05b212fc4f2862782c20bbe07e80f509fa227c177446d8dce2be2177c2ef115d06d606881fd08220e4c206849917f615f42c18b8904fa062c08a845f0aa611b4694839b05ee06d42d78c950c4e347e2118c6a8c4f1c1c2d585af0b460e4c4db86550c4e2fe2682c6450c1132563488c6b184d06d62be85830e161c2434886db18d612740da8a0311c131ae20e860f122106d619087090db61b6438583930afa160c24e89b7140606d43aa817f19220e54174836307f911b60fe8411072610342c18b8918221c244f787070b4616bc2e882d9097e27940b0815f09fa0484239846d0c8a113429689509823227c5784bfb81a212645fd81fd171209f415fc8bb03fa10444bc85dd0b5617845008b8d07262bd45a9892f092212945b984ff01fa1a6c34986970e0e0b644dd8741123e266c15f876b130e057c116826502712fee06881fd171212642f084c70bba16ac2d18ca314020e4c13e818b081a27ac2088b53185a0e6c5fcc95111c205143aa449981a207f424c840d08222e345fc8bfb182130b65788b8f971e12fa608cb8d11061ff44448a010bc222ec49784a509fe1a5c307889297f303440fe8499171a10442068bf917f730442d185ab111e2fec43d4c118b06220c385870905b21b6c6c4849c97f3220c3fe8889031617742f085a30b56131c4478bf917f70e6c43f814516a12fe650089bb0e0e2bc636f86db0dba0e9c3ce87bc9577192455d47c195c6177c38484cd0db635343e0492f899a1f043df87cb0eae1b6c5d244ad85f62a6a24cc0d103fa2b8c5c4818b12f2104417d82f9060212b42c18bf917f616bc3ae87450f3229841d381fd17121c1c0fe8ae30b5e02743f58af1093224ba578c70703fa2b8c2d7875d0eee1d043b587590b562e345828d7f0caa0c740ba8af1062a0c6c09c8c4902b52fee57185df099a1f043df87950eae2d841d34bf981a212b40fe841105f625e4571818b17f21744036864b18fe13f42394bf997f21c2436f83a697f31e743848a618db6227c58d44ad83fa104418082f905f625e45c68ae31712062c50085dd0bc21d043ae87570eb216ac3d787990f7e0e9c36f84ad099a11442478491094a283448f8706941b190428384ff18921a5c53044ad83fa12b4208492f9222280c33344ad85f612b237fc31d02c2057c148813901fa2b5a256c8af0c9630421bcc58513a20584015874c828b165c49740d1822a214c0a2883b01a212b441d88450dfe161441c885506f2280c42b83630c9e09c4302883f0eda35cc4288a0d10911bfe07885010d361a4c26e88550e0e21444f58a030cba212442b863304b209d41a5883e81a3045441d80d1095b0f2c0cec363107d034608a883b10a621140b280d10af6161441c88551406215c0ce84ad067a0d8c18986ab107e0d2c37d876d1ae6096433a88510c662122256c25304aa211a0cec1151076214c422832506c620fc3b68d7310a2212436884571b5e2694682416587320eec64a840c81a320ec3fa88451a2e21541298255107a211c0a780d106c620fc37f8528828b0454429814502ca0ef41e583c5079e0f3441f8841063e1ba41d8838f192205bc0738c2d01e21fd442585070a02136c26e88510daa326411e8379108e20e401181f7033a363c2f084ad016e2fea0b2c14501e209f408a885302ca161441c837910aa2c2c4248a0310ae2fe432688510da2115c68a837482cb03c4280869718d621520a2c11510a605941de83c5108232440a28c2d8b0a30b441c414590a60f1442083b1079620fc18f833d10aa347c3fa8d271ace2144698864d08ae05143408d2c9a63280c42b4d27909227ac42a416584fa045442987f5108a212c693822510aa191c0b2857b0b0a20e469988491406215c5fc864d10a2115c698803f1a5a06c40d984d503960872699c4331b761834348870882cb045442a864704fa214c693822515762124501885717f21934428845702ca34c61ba81458da234540a2884682cb34b441e84c5029e0dec2f08d19107205944204d278732102c17d883c9a3f0ef41e288410dd20ec464886fb0ade346268bc83b067a0d8c1898529107d33d63a28b050f8a33d2670c2dd0c411d3628385e102c202f45b98467099a01cc3a687c48ee71ba43b94b6998be057a4e9cb69001204e42d589d31202110a66fc059054504d637483b30269310e62186fa835f165c0d74c43955e1682005c41f0016352c09c49fb940227ec2804c2d82fe3462612c6fb183f165c68c4c0b8e6a1d240394bad93761c1a5b5c6930db62dc2558c6dd0b4e1c22150cc070542310a08ac371156223ec4ad889716d62eb408b811515792dae55888fb12b62dac5d6c87903ee363c4594b6b9562256c1b288cd11f625345d68c07188226f40a881130776257c5b588b30c8e250441a82fb04962304205829511ca0ef41e38321071e2ffc3ab833d04621fa43a38d16975b2ac447d894d12be2a0455888fb12b60d94466815116d60e644a0883511660bec1cd824b11ca2eb41908bf593c62eee0bf8cae96d72ac43238dd511652c7e0358988957b2ab46574ab186e2)) (q (ReplayFast.packedGroup 6 0x5140bf85c713fa0ba41ca45298a021a6c294462788021bf408a87f50c0209040fb8585029e09b468b80f114c9149620086fd022a189c30040e78c02090437e8401022a0f1407388411b82202418f836310fe149407880fb067a0eec43040e78dfa18041e583bd04820c8433181fd0dfe0ec4648833d01ce03c43c5836302c200a43a7858510be358c5ec478b83fa18040b080290e9e161442d817f16a11d3e0fe874c8dff1bf430083cb0cc607f45c4832104820ec419e80f10a4b07f457181fd0a4a0f3c1e683cb078a28dc5218b0302c22cc43ac82870f561dac3ca841313a6092c12283a70b0a27ea331c401022a20fc1b1883b0c4f2c5442a46018dfa100427a800a8ba3012c660408185f20202292c0fd163109b638484b904d913de036864b052909b65008bac81a3097c629400b8016034413682ef87760ec44398b4111bd09b600580d104da07bc45683a11b1e1034156c89107960d8c463426d8016034408a8829121a24d4156826d118e0f2c1ba82b503f2079c17784690e0e1c24254c77505be198c1a5869b16e111a634a869316d60d2c5998a910e150bbe07e80f502a60d341a48695062e1c1c16f891a856b231c1e588731052243449a8411081a0bdc17f839b11be1ba415a80f116ee05840ad82210252298c3ba802b18f21a4c28142b586420cf46c3828384aa05f45ff839505d225da136c31f06c6224414182fb06f60ef41e783cd11be1ba41c782a5056a2e541368405059109b64148363112224d40b0806112ae284451f8439186209b215ac89101fa03d44ab8a11052a019c5a3891a850720a4486893511220bec20881f903ce0ad4177815916d61c1c508828285df22445088294856b1c2438586930db61b7415a815905971f3453242b5851a0a5416f864115dd0ab600588ac85070a545e081590ee9002e00580d107320eec1d882ad0b0a07f4141814f078a370420982fb05dd0a0e0fe8b8905061032156c1fd10c20f14206408187260f040408695190906d61c98c2c82730c943ef408197d60f02005c1b501a207f408a8b89001604e42c18585079a0f3c1e283bd03fa2b8c040840305fe0bec3ab874f0596058415a82ac85970f141de80fd01120ab616586e906420e3c15282ce810316142bd83c5077a07f420982ad010203c45818161016609b4165c2ef1b8102061e283cb077a07f40408dc1053e0d8c5d0887e810302c4374832104da0e3c19e8081016e02cc11885df02be2ff415c85ab024202a410e81b310be21c436a835e855b07f42098ae30afa160c2c283cd079e0f141e583bd16621eac3b582ad02c22cdc15a826d1b820a7c16582ef86c621fa165c15b02c22b8c5e58a3700c2274a15ac02518610ab61e783cd0eae1d3c3ac8745078a0ef407e84f9011209b46e0829f11a21ef46138c490c020d8c34e887f04560a3a136c6e906420e3c15282ca8273002c06881b503fa2e241e783cb16a62bd45718b8d0bba17842d5826d09920bfc05e80b702c2057c09c87690f960ad4624426d83fa177438185ab0bc22b8c57a8b53079a0f3c1e58b310eb21dac3c181391486057c07e8c4905de0bec4cd8467162e119423484ff055a180413642ef83fa2b8c1e783cd0eb22d4c57a85dd0b560f2c598876b0272290c62480fd01f6057c3ab874f0bc20f141de841305de131c254899b05960a94114828f053e1ba4190838e85df2d4c5828089056b0ab4165426d8c3e1a6c136822c801706d41e282b50afa160c2c280d103fa2e241e683cf15c6002c27b82ef0176189a177c0d103fa06d41e283cf079a2e2415a858515c6002c27b85830796104c1d38c110f2e1e743d5876b05de2e0c0ad8161163601a462f80010b5604e406e84e10d3a140c2fc844285df2b8c2c1857d17120bba27bc75d097e1e641d3841280170344005830100ce0a5415fc647115d0a2e37d86e91135002e06881fd056a16140da83c517120f3c1e68ae30eba1e641d384130e8a2984598876b0f5615f42c183cb0016056c0b08b37146e0afc14580610bbe274c2d585f9147e04e427b80dd0d39002e06881fd056a16140da83c517120f3c1e68ae30eba1e641d384130e8a2984598876b0afa160c1e580fd01ea13f400585df0b5604e40af828b113e2a54457400b89f22b8c3a287c50eb215f42c185d1099a0afc382864b02be0a4400589b718921954115869c856b03440fe8b89036a0a0e1e783cb03fa2bd457185dd0bc216ac14180fb02b6058409c80bd1ac90a0e0fe85dd0b56178457a83cf078a0f2c14180bd0186057c2098139074e1e543b4428383fa17742d585e115c62bd45a983cd079e0f141e58b310eba02743ac876b0f321e2c09c83a71486057c2098c49097e0afc1418491094a0ad427f869b0d2e08b215fc7450f8a12fc03684cc836b03440fe8b8d08220e4c5c4840d036a14941d082f705fe0bec43282bf10ea280c37f86db0bf21c2430585af0c8a31aa37fc583160a260215fc2bf13d621d2292c0d103fa2e240da85250b0a2172292c1fd171a0e4c5a985251402178445d80fb13a22dcc0b08467125d14960fe85dd0b5617845008b5311762e342088393081a126438389bb05b234f43ac87af0ed61e54292806d0c962c5c1d386550dfd14961c9875916a624bc24884a5123e1144506449996a61a4c2928af0836b12645fd858301a2) (ReplayFast.packedGroup 6 0x10340c984ce83e702fc3838b6705b20c0a097c3931bc21adc205840d03e6078c55a84be820f1a4461384390c11024e3b68b73001a08ec1b8887c801b1adc5ec85cf0c8e00340978de1169a012444f80930e0e1c2c34a86910dba1b7c1a6834b049a096c1d381c50f2e1e4c4c387c7026216d2049c6b717b200342e7812f0092227c1c98de1020e2d3404986950db61b7c1a5825f0cce1f943ca83a681271adc38485a317b2173c006823b025e012414086b70c8e2d3402483d90726378408384330126271c13f43d99bc2097c1e882f917820d2c5ae83a7048a0c643cd427f8cce1f9c3f287ed0f5e1e5422a83a70e1a016c1ec874480930e4c32386b704960bec1478411052a097c5508048825f1ca444c82fb06f6102c3c588b4801b2f6411d86b70c8e0e4c2e7818d0a9622646f08107001a1c1c38586950d221b741a6834b049a071412f875d0fba16d43008a5c801b129c35b86471bc2152c1c986950d221b6c1a6834b049a097c12d86670fda1fac3a281e3025e1044006827f083a1832253c6b71bc21bfc0c687090b460a0639488a30a9213445fd85ea81271adc32384330e0e271c38483931bc2041c0498aa71b02129c30484730502338a049c3930b6216cc39f8bbf093a1df40498410820f1adc083841f16212d366f083930d6e2ecc2068aa11ae11bfe35b86470a9610cc0c882f90dfe1a543488b4d06951bfe35b864707261c1c38489c70cce1fb43a281c5069a311c1a4423b97b220fc5c98729047620e42ce818f167d08ee5ec86b70dfe2104565883d0dbe0c5411d81c097272f6437f8b9310812dce1b28bf8899f078c0f984330c8a18ec17b8d510ec21d2c2358d25099e03fc5b94a3d92761bea0c9c433147a064c5534191881610440c881970a0d2fee2c88af897f32f6437f8841107a0dec1b1883a8f1f194c343430386061e3c1014bf1802e003c423476d97b22fc43948dc107961db25f8c365078a2f6437f884097b31adc37e8401022a002c4274bcf86960d34133826514c52ee62ef890109992eb64dd86fa974316ac60d4b8d926633cc2864b778d5a181458d4b7180da12b25b5c7290cc52d6600a844896af1b9c091476d87621db25aac0e917fa0d7a5a7c535134a15e21d7c321075e266259ecdd70a25133e3ab87bf099d2cde08e810f00412cce37786b2963f04b458f426d8d8609b238cc6df0e32016a58fcc4f14bd2c6e4998c8a963310dc23748a78602229a58ac04508492c4e0328b1e95e304740878846809f013c026862295df1cec34e41c1862a0a744b9870705be19640e086670f0e1fb2573c3631b812b3e11e86068aef1b0c5f88a5e845303b42bb41b5802a369a084c3b30b3a082c1908113045204240d9833d007e06d2550c1b716ce1a541a6422987660c8408981b3067a06b401f817b15422f3a0e0c3150dbe08a414e41bd838206f4048834c952b0ecc42e4a9187622b9a294c0f90a5118f6363863c8e6f1b9439b4a6196b233d252ec6c91b7914a621b8528923f12ec48f40ef8d8a03ba3a7c7290e9d1bfe39486fe94871b146d5493788462ee209ac93702691a263448d7c8c7b18f45674a0d8d82352a0d7c3b3035d0bbe36282ee93fb013c58949fb80f636a24e9c6c514b9272e3678cbc937716645f249818d9a34724bbc6d31a2924be18f8b568a0b1a5c28248a783e6104a415cbeb069920260f780fb02b50b2e36d86dd0d260b2a05ccb3d02bd012602480b8866b079c19a47d78b3a1bc23e6c01d002a1f5a3e0c6e907620c8433186fb0b22007400a801f04ae047c19e47998dce21b23c5c3990dd2348c37d476d877a37043748c910df615bc592474f8df616443aa46ff8dd20ec437d85911a31198e2ce87728c4f120401ec03d091108a61c0822904d5180620e84230c11171e03682928a5302141278063006d024e04982028933152403e84988a4b162421c84fe89f30e840f982ff081d12a631d89508933194c4e54469883e108c30f42ef89ba1a3a15ac8a70c110ab605482b8836b1f8c3748231071d05961d8889a81cf21ec12982550fbd002e073800b0dfa100408a82ef10a503ae07588ac8017039c0b288910dfa100427a81b5055a002c15a836311be231c1cd8315169e230215ac0e708021bf408a8853036a0ab427a800b0482059444880eb03162434414893506420cf41b180f1118e0ad40f381f908d231e4254870681d721cc59380ea855b039c0b282ac866b07e43ac426d853a2d5438341b581ce22b20b2c60101ce22b4125895681cf039c0b281fd0a4a14a430080e702ca0cd40fe8b8904820cf4189840d036a03ec07a80fd072612645c6826d0b0613e4608869d113e2ee445745298c02039c0b2833503fa2e2407881b583fa10341c98499170606d224cc1fd12f20b0c208426d84da12642f041b583fa10440b089e50a5216142c18af10e1216bc0da452994ca09b219ac16503fa039c19a85258732103219ac60101ce059420086fd022a090413e822501e207f4609828702c10596073860104821bf42008115108a149441d8165066a345c19e83630af60c4c355832506420c8c41f834b0df62104423876d04b2215433e882b0d060a8c03b8848866b100437e811501ce149441d81650c4e20e442280f1066a0d8c41f876d10a214a42e388410dbe1c242e9840d073620f22e3c6e91a32))) (q (q (ReplayFast.packedGroup 6 0x285a0a9c0930e3e0b2c42f86bd0b9e26f40a884af10e2054c632865d10ea17dc31c861f089a0aec29e863b10d112be049871f059605ec0968a5f095e0c54430455d93ba188432c822c80f701ec242454b8e4613442e08cfe89f31f742db42eb80d2018c5e742c986c61ffa0bdc2c9012605ec53f817b012621e4164839905d6159443c831f17e90bae164839909f10b260bd809305920bac1d888e5077e23340f7809302f6152a299c0fb14a10bae16480fb05d6024c26e853316462de2299c093137a0bac37d857b14a113ce279895a859305ec04983bd09ea054443c83bb0aba1bd429982c906c6225c07181df1a750b2618f83bb05911576049817b060726f46888b3e85d70c0c049817b15020c0c049817b05d61bdc27c831f0aba159653788e48abb05ec04982eb0dee2fd227cc17b012613e2181c2eb012605ec2ae81ef1a76225c1b180fb03de05ec04983bd119a0efc4728c9102de0c0c5bc455d82f6024c17586f70a660d8c44b8d3b03fa2de2299c87909f30ef446683bf11ca0c8416442eb812605ec4de84f5077a14cc17588e514de024c0bd853312b607f427c854b9a760d8c44b453382f6024c165887901f626f44aa855d0df2024c0bd8d0f12be1edc669892a89f3024c0bd88cd077e23944de83bd09ea13e4175c32119222eec17544f982f6024c46683bf11ca26f41d8855c89e7164465744cf81760bec4cd44a78e2a282469044978af6339a0f3c4b70972079a22ac8df077e231a1d4c4970df50866367871d075105ee0bd821884f7168c433417b82f61b3c04989bd0a2e0ef427a871d0e2a1c4c2d18b870cde355c18f835f06c609ea1d4c6fb0ada10ea0bdc71d02f508f611e82b882f7024c4de8517077a115425386a507520efc0bd8093137a137427a82eb11be2c8c43042eb8762310a0bdcb3f181e2cfc2cb83bb19220e3c0bd80ab0b920bac38b43a9812626f426e88c716460ea442f44a7812626f41de87150b46219c04989bd118e0ea44d5885e88ab115404982cb137a0ef425383bf025a133c2c886fb0762202443044cf825a0efc59684af876220240c944a78a2e1b2c22e86a30d4a13d40a888071196129c59285910b7a15e44648717113219dc339866f14ea17bc2f5887d0396153c0c280af00f6004464644a78762339c5578b2488ab024c4de83bd0e2a31ec2d18867164910ee251843a87532a9459f427b84f6006c11c86b30ae213ca165c3bb0751086616583bf077a086422a88c4891f1c7c1d44455863e024c56186cf137a1c7438a85a308aa21c424789ab129d123e38e8cfc8433086416543d989be140210cc3bd077e0f641b1831f01262b0c4de8a0906ee13d42008151091e08640718093137a13d438e849794121b342b685a0891f0c7c366845587761c74673856d087700740da42d994120b621ecc093137a282436688c70e3a07f438a8c8f15b50e9e121825d15f905162e28144860716140cf42cb877a0b2c1814351926a0c6e0fe8ae2860723741d8832119ce2abc67d42cb877a0b2c37286cd06061c74626871486070ef419086cd09ea1c741d8871519ce171449f80ab0b410b66366871d1a421c52165c6e50e3e281c46e83b119ce164467d42c9999232ba13fc1b906a10646498819084771c8c38a87130b8631ca0f3c6bb185d07062ba89be8323242441289b681130b34164802f0111054e43c887310ee33ac438410986c6217a05fc9370c19024e0c8810915ce024c6f083631009024e04986b70322042411d8ae70816002c13e840d017e079c2e7827f05ee0e4c19a87c90382054c165848f092e16345a942cb81fa3124415828106c622d2140c31b055625ca0e0c3931706070213fc3931136200436f8b8e84770644084809303de07ce573840c83231adc00583b10322064a0e0c6b705961dd4384410981261adc00584f5021205440e081f310b621fc2ce83c5143a038a0f9c1f3078a0dec20687d710b907ce430889b0b3a1bc452b41c183de2d042098b9710fd064e39486e90df6198c49d419187621ba404986b7001607bc07d840d077a32440b7819f0af6284a097c4af0115024e35b800b0732024c1d08acb0dd21ca45fd86fa82131adc00584f502a21ca43e0409381262b4404986b7001616743948b3f0dce2be41cd8b2c81270e6435b800b0dd2024c3948a3c81271adc5b5800a809300344278107001a22a400689490126213c3b68bd90b9e01241b288c2812700344278093020f0dc44464093801a1db40c688a8801b00340498b7311921db45ec85cf115e064c1cd810711c1024e00688af001a2f643b68b731192024c1d08939105a041c4708191062a1b7c1d086b70816103417b81e31aa21dac02d829d0e0e186c57741078dd20ec43a740938eda0632006cb730eda2f6437e823b001a041c049812f08020e6c1b8885b021221fa049c10701261db45b9800d17b2173c0e086b71bc20e4c205840d017e07cc5508695151a14ca0e0c10701261db45ec85cf032737841c986b7081a2a846c241078eda2dcc006823b020e0e84097c37110f5041e049876d16e60034097876d16e6003411d8bd906e2041a0c8c6b70dbe0702083c7290b9e22243fe88830322221c2a484d1020e18dc205840d05e6077c2b2859114cd041e35b840b081a13e417b81df03c617c4083843a83231ff444484330322) (ReplayFast.packedGroup 6 0x297c42b484d8b32151428a842d06e222543238611049622c22f4c59b11f208ec46588e3077e2e442cd88f90b9e08ec46588e30d7a21dc2f4894b00162584503874c8bd321dc1dd859f0bd2339c4b045e98b3623e411d88cb0b3e17a412087f312ba2f4c4a989ff09d214e428988851099166e395859a8e671b7c4dc459b8b36287c3998a078b2e33ba399c36f10ae0db444a873312b2166c50f887712ba191c4588cef131e164c34b8b231295078609481e102b51bb61f386ed0e4e281a52dc2d50ec11cce39987c78b2233ba399c72d0b36287a221c5850d7a03ec0b0815b13a22d2453285dd14b6119c05e81290056129422187a70f8e1d5c39985b907b62e9224fccd7052a0a3c033825b093d2b2e366871294b7161452d423b86c208ea3cdc72d0b32287a2cdc6e719dd08ee47c859b1296024c42b8adb15962564419871f0dca08ec108879b19dd2bbe1d8833c95b7258447c859b12962b56049800c8b370d8c47c859b022e215c3f98877112a07bc56a459b8b360d9442b459b91f22b2c4ac831f15b621dc1dd833d06c622c4120889505f6257427b8647125221342cd4adb83de0d8c56d4acb86c6225447c8acb0dfa173c35b811510ae0c7c5778877077622c417d837b1826238c1de8cc919dd2bbe56586b711f2173c37e8363112a045442b81fd15a92b9e1e2814e959723e44b0871d06ca2b2a56dc89515ab363c4584acb92c226f442b83630126252c3a78877112a2b2c1cc8d4111612b2e37d88098b2633ba3f9c11b0226252c04988568bd30eec19f88f90bd2215c0898371067a225419088e3077e28cc45845e9877623e4419815101260dd44a58999075e046c539859f0d4a1aac358832516362cfc47487f3088e010422d81b1035606cc27885e90a6a15423dbc80909d220cc5fb87290f6e16ec5554ac389961762539c32304a6266250ec6b90c7e113c50e4a5583f6019c2f080c3052915963b082630ba103be32586bb04c6113c0778565151e18942d686990bfe17f4671834f05c204c453944f18aea295209ec4f1027a14c2539ca73136e1d64263873500ca11c255dca751151070e1a7834b038604da555c44719e12a9e44088f914ea23da552c4a3003e005400e842508521432550caad0a1e2a7e351843a8f331e6454cc8ef0df52a4e1dc859f13661aa43738b590a252a361ea871895031b7c5d44a7f885a367428945278a4e1162537c12d09ba1484433834f14be096c131825f038e27f4229806718961eb2324c64919ae2aec58580f509f9299e07e8ad494bb2a6443145c78c86171a51ec263096618f41a782e118a52876096856d1842344c2914a1789aa1a1a509c6d109d21acc1918b1a941316ac29149f1876a046c0d949bf875e20e24dac1f70742104a4b5c5931a310e0607d8c0c85b70f5c1c082db0e0d24fe5bd8c569277193c484c6cb1731209637486fa901314dc61447ed8f5e04c422985208eff1374575851d02621dfa3ebc51f0a3a04cc4fe47c18e0a1c2c16b8c268f3716f42c8896a8f2f056c0af8027020a036406b869c8f270c84368832d1a56144c58a833c8f17193c54547758d961dd23bec8f7113a092c44047758cd618d23b6c3bf17551bde0d681b30dee00fc549474f8b3e1d361dd8ce68313072c0c447238fe618e43f7470d8ad2144a375c6eb0af11bde27684eb0311159635d844f0c7e188a0dcc1b91869123e274853713690d4625d8ccb0cd10a0e2ca89f0835726940a481cd035508662e28814832709d4686417b8b2610ea0a9c6a30a25024e0c98153012615940c9815301262a040c980931166024c0c9821906c6225c0bd82fb06a2304c4ad42198326024c46686e90642054c1cc817b080222cc1a8895b03fa34a420882fb05ee225c10c833d0506324a10cc919128220d4078821902b605845a48221025a04a4531875d0eae00ac03187dd0f7e141c2dc858316950d4604985cf0ded086608c810d0fd1064e0a9819315a2054c0c9839919ce165c57c839b181d064e0a98399012626f40c9832707de08620c9c15307320d4424781ef03262c9a247c48f06a2054c0bd87230e1a1042391c17b115a217445288990b0a03ec0b08b230a0e22ec0158c170e991c36179839907420b0c439871d19ce15ec43a85e1140627ac2628877155621a2247c093137a054c1cc871f0df616441cc8af90742064a1a8c15306a2024c1cc81fd137a123c38e8d75167d0d46200815106ea054c1cc817b0e1a10441908093137a054c1cc835101e20cf4120825504a6339c2cb87550876007450186cb0fe51c365528ce686a3024c0a98399091e0d440b0815b0252339c2bd85970a0e1d5457c802b0866133e17b84ce89fb160c2be84fd017d1bfe161860a8b6b06c406381ac8b6713bc2e2852e82a7024c0a985b50b66256c0f788790def2de416545738ae61732378c31514bd054e0a981ef0b65152e2c884a284771b3c067823a87e728242e086cd18c60bc467583f3095e0fe42a581d908b614d435884ef08750fce2e08a090a2e0fcc54f859109de15e41c586fa8b6f0bac0b045b583fa16ce0bd840c8b1b13bc2e28b4e82a705ec0a9858d164e10322c6c1530e3a024c4de8b3f0b2e05ec4bc8cf88adb1b2458f44af839e0fe20a9c1530d9e024c38f82cb137a0d8c42d887512761c7c37d87c30496280c43688770b7a)) (q (ReplayFast.packedGroup 6 0x185216ec4530f6209aa0ccc17b00ae015413388330ca2342a068c17b1026207406841538032003c00b802102f61af45f8812d02b2145c2a8854d04fe147c2d1821b07ee1fa41de815310661b2c335871a82a700640078017004205ec35e8bf1025a056428b85510a9a09fc28f85ad0b46086c1fb87e909ea204c40e8047090620bc51e85f7112a054c1a7897b0d2a0c5c18c831517d60b8448b873d0f420cd405d80bd0ece104c0ad85e103321e5a0a9c7ff0bee0ef422f881d05ba266c0fd80bd0bc215ec3298c3b00ae014424281530e2a19ec38d44838c26006400780170e4509fe0bd86bd0032003c00b802102b2086c1fb87e908be04b428b84db0d36139452f834f077a09fc2d6861703f6057c05e85e109061c8c2bd869709b6144c21688b08907120c0ac461785ba05ec409881d008e1d5c3a3861702b6057c013898900e5185e00c800f002e1fa42e9c1fd03e21e8c407427f82f61af434d8a5f025a0d3c16e84e50d2e136c00c800f002e00840ac821b07ee1fa422f85170a46174c30b826304ca1c3413f8917112a05740188033100d2256014802b100f1834417427f9026011c13f81b9004e302a386c1fb16d11a3650180350c11174e1de81591066120e33586cb014a1c6c64e85c908fe1c321fbc45f02f604b42d58ba11412147c1ed83dd0d361a4c1a78bdf0c3a197441989fd193a333432887fe843705ec09680550d4e1a7c36c86e5106e2f7c2d58a090cba147c63e869b001a18741a741598032003c00b8021043605644de80570d52014c34f8531104e05ec05380a5013e2f4c40586ef0945086e2e9801904362fc400780170042029402b805301e20fdc413852d0b4617740f884830fe21b345be8837134e172c28085690d19120e078817b067e015c00c800f00a6005c4d68c3319aa20421fbc0f102f600640078017181a29445be87f082b3201c413800f002e0064010821b17e205ec2e9805700a614b42d185dd03e21fc40fe880f0bb213140f481fb03be02940288813103a0edc6b086cd135a14c440886b109b62bd419e84ff0a020db4120842d006605643ff848313120fdc14847a38e6e1fc23d0c813103a011c3d183df03f61e840ad815f004e261a403c09f014e029440389c9155a128a403c01904362fc40bd800f002e00841c087f10f8e00640078017100e05ea30ac721143d174e0bd86bd0032086c5f8800f002e008430a88270ba603c444a857b02f60064007801713b2204443385ab1379225600c800f002e008410d8bf102f61af430a88270ba603c42bd84a313ae2044403c3810126219c3f8880f0b562cfc39087e88c2b15ec00c800f002e008430a88110126161440787f107722254640869f07f5185602b80530a5a168c0bd80a7014a027c4d68c290da21b34216800d106e269c399880b100e0244384870b06961a4430a88b18c1220ba403c69f0d4a029c00c88068d1b029404f80a702f61af4399880b0d3e1a9400c868d100f0ef41cb45d38af605ec35e80a7014a027c00c800f002e04b4606880702b61fc44e485d30a3e136c5be850e912b029402b80530d461aa454387210df5201e433812d148d0f86323882e84370dbc00c8017001e0f84408802100ae0144029881f043605b407881130fe226ac2c285a314a214b4413421b82f61af400c800f002e207c08a80a7014a027c0ef821b06e21ffc40182fb14ae0e6c37283bb0822202c62a83bd0f6d0f86052809f00a2014c08b837102da0dbc10d859f0a1e1ac400c800f0776095c4cc42c98c8a20ba0bdc80702f60f8436782c9106e006400b800f103e0f141b187ff110b28cc3ef43e185920f823e3c59709450fee39586fa87c305ec1bb8807014e029402a805307c21bf41fd831f06bd0f8600c800f002e207c40383e1100e0d9400c800f002e1fa440f817b100e01540298bf1125e1d3c1af87f1077a292a1f0c81101260d943fb42c986c2201a0bdc807014e029404f880b0f8e014c02a8019002e003c193835f07c2207c05380a5013e1ba41b28bf101262724164817b07621ba44128c370cea3274417880314ea00323e3c80706ae1f1a43bca03105d215e00c800f002e213656a88108cc71cb433148319b1e1f7a3e3c807014a027c05387c71015202655784a28fe7332425147c780321a7c19380a707621ede15c838e8bd31b3c37283e90e421c522cdc5a30e65126639089e08507164c57c423b89d214ec287400d8b3623e40068321076208ec4a5809300922584141895919ce22c46778597155e21dc1f9c3bd029d0a0e2cd88f90476252c049804912c200341d887c6847700341d88809104a08ec394895884770034404859b11f208ec67783f30fe60a0c43b43f389d60ec441286e906420cf45508a21008a262c224871d135214e436b4283801a20241d888250b3623e411d88cb11621c744b083cb029d00fe141817f007e336a006c59b11f208ec46588e30d7a0efc18a893d122a20c42f489590f6e252c049885712ba00344b089bd0e3e0b2c43b83f308ba254c26e87c70df233bc2aa85bd09320d341a58131109a24a46698d73086603fc11184ff177a16244ba484d8a92285224cc6470c8a225424c89288f8f1f1c67347b792ba166c47c823b119616641df8315109a045c42b8a5f12a614dc3db484d8b3623e411d88cb077e0c544d88953109a) (q (ReplayFast.packedGroup 6 0x5c0a987e901a2209c34d831317e2056401081050a72204404982eb1646203c3f883e70fe50416052809f014e05ec073831510160064007801702a61fa406888270d9a0c6418b869917e2056401080571026011c02988190aa613d427485350b46066439e8767020a07c42ee857b0762339a0ccc03100660b244034153814a027c053817b01ce0c544058319062e1a6c34a80d1104e1af400c8bf102b2003c00b802102a6333c38483dd06861c3448b819901fa009c07c803313921fc429c83af10320b242418cb68333029c052809f02ba018c01588190a0614e44e44153814a027c053817b01ce0c5440580d1104e1af400c8bf102b2003c00b802100ae014c2d185af02a6272427485390a6a2064368800d0c7e06641f081fd03e2203c3f883af06da090413f43e182f60c6418b86950032003c00b815b02c20d0c03180690e0e199448b419981a2209c0ac809f014e02940a989c90a72206402b85a300a613a429a86d1001a00640078017004216bc2d3817b01ce0c5440583130d7a2fc407883e1033215ec541842d09062bba1f0c019001e005c07c80330fe2120c1d7419982f60c6418b8695102620740238019001e005c5f5873d0ece04140f885e10996131c48b8b9d12ea198438341538032003c00b80210b5e029404f80a702f6039c18a880b06320c5c34d869506261af45f88813103a011c04982eb101e054c07880fd18920cf4120836d0ffe0f840cc8a55122e2e745e087068333207402384fd105d054e049880f05d614042bd872b1049039e00c800f002e00845f8817b0d7a039c4088093101e05642a9815301a2209c02a819911a6128c2bd83fb053a1b7c54087330cba168c2db86ad09b61a8c63e869d0c3600322dbc05700a614d434f85658e56287a251c093101e209c0bd80530bba17842d184c50a16169c14e86df150219742b2805f094600322b2caf500aa207402386ad09b61a8c63e850109fe1a7400680fd094a2772285c82700ae00640078053002e1fa44de86cd130a14d4358843a8947098c3ff865313810fee00c800f002e1fa41fbc9bd0c29066600c800f002e2fc4073881105d6024c40786e9033215ec1fd41998032003c00b802117e2039c40882eb0126203c0ac855302a6034441385dd0b461cac374832100a6287c1fb805f001a20240bd83bd145a06621fbc4ef09450bae04982dd876e203a073c15302f600640078017014e029404f80e705ba207c1758565014a034441384e90032003c00b802100ae014c1fb8019002e003c40f84e902f6015c029857b0bba168c29a86cd106e200c1e5814f0b3e1fc2175c2dd0032005c007881f01ce034441381590a722064274815302f61af45f8802100ae014c2db82eb0af6142c2ee833d0b461de22dbc17b014e029404f8565873210341df83b110150bae27480a500ae014c30b800d0aca05ec409881d0d4a1b3419e883701e20f2c2db42dd81ce034441381590a7220640a9801917e20edc17585d30cf61a9416e833c8cf713a4052805700a6159230bc4e9014a015c02986d10ac9174e17583b701a2209c27480a500ae014c1fbc3f70acb14d467385ca890709044e6882e87ef0904368887700190bae00c800f002e00840bd8bf1076e034441381590a722064274805700a615ec28585dd0b4614d435286d1067a003412082c906da09fe3ff821b80da2b22073c59301a2209c0ac85391032054c0bd86bd00322fc400780170042029404f8813103a09fc40f821d07ee0d2c206834d08220b54092812904360b240738c7f00da2dd44c48565006611ba073c0a7014a027c00c800f002e039c0a7839b011a1fc40d7880a8437006400b800f103e05ec5f886bd02a6104417980d1104e056429c8819043605ec02a805110262074175806d10661ffc32782a28437006400780d1104e056429c8bf102c203c410d43f782f60cfc02b8019001e005c1e583bf0fd232941e0c6cd0b190cd603684f7144a296c148427f80322fc4068882702b214e440c815304fe0b760788a37033109fe007821b88922a0a0a9c01917e2056400780170042027c0ef81fd03e2203c3f881530aa6128c2ca808d13e1054e00c8bf102a6055c0bd8125001e005c01081fd101e07a40fd80d1104e1af40ac8813103a14e4408836d0ffe0f8410d882f19ae09144c483c114c60b5c149421b82f6204c40e829115ae335c417415380322fc4068817b0d7a05641a6834f077a054c2a9882709d213d40078017003200840f887f103fa203c0ef817b014a015c02a805316fa0edc1b687ff04c620cc36885351ac219ac39287750d4e2b2a0a9c81d0032003c00b802117e207ec0f483bd03e21fc40fe880f03be0344413817b02b2029c052809f102614e44088153101632440b78a490436057407e89890331086e40e817b10260664030898883330db43ff41538772006400b800f02f6016c3f489bd0e422b2c33c841881a305ec35e801917e2056400780170042145c09685510a9a0fdc3f480d101e230340ad87f103fa1cdc40740d18032003c00b817b0d7a00845f881590a2e15441fb87e90a9a04b406885d302bd034600c800f002e00840bd86bd17e204b40ac85170aa2153413f851f0b5a25bc10d83f70fd2117c0a98a5f06921a6418b831901a21ffc0cc82dd0906225448b81fb13ca02f42f0880f0af6) (ReplayFast.packedGroup 6 0x2d9c2ee42b18a7214aa088c6411a71008600784a101b6211c3178021022204bc3f486e5022e06d42608b2d18aa0ec419e837104ad06d60078823125e1b3c1584111801e13d43f888ef02220caa097c00f01b6211c20084a10dfa1adc08a862f1099036e09787e9036a03c406d41b5801e024c40886e509420cac2cf81b5165a31541d881e5067a25c405483f1030e32420dac00f012620444dd88ef0dca06d43fd86cd0562130449741b5812620444dd88ef0c9a1b3c260882281b71f3c0498811025e06d44dd81fd0af617743f48651081a071c3d2841305ae1784061875d0fba1d644e788ef033e056c06d85630b7205e4315864c836b003c04988110fd20544214842b036a0cac1bb8c99139603c431a8b7d0d9a208c01087f1181a1fea097c12f0ca2003c049881106562df432787f08ca3024c40888ef0c9f0e843ef412f801e024c408842908561284097864f065626ec47781fd12f2268c5a083cb0ff62cb441186d51931193e0078093094203c45be87f103de2d040cf840d165a05bc1de8c90825f003c04988110f9e1e94250857b065603c45be87f103de2d04209840d02c22cb416b83bd07960f3c05d8c9110460d8c3ac816f0fc61d440cd8d8f17e604ba326c00f01262044214842b1932234c53e892f05621b943f48b2b168226ec3f8811b065518d60078847012620442e787e909422cb438f8633937618c61d888248c5f173c2a289bb154906d600788d30dca128430a881f012620441958b7d0fe218ac0da892f077e292a315c6cf0d9a208c53e87fa80f7194c26a807a8c53047c068817b00ad186e33783eb0e2d184e3098ace801b1e2c006461794260032303c613154d181649d800c8ba71e4c00645b7921200320c9c193001909b6136800c8b372ddc006459999520032196c32d001908d630982348acf184c684454b99ba0032285c671001913f6309894286a70d4c00644a392ee003202fc05f0019125e507800c891f18cc00644838f6a003222ecacd0019116e5f7800c88af30e40064417970e00321fdcc6100190f864fb800c87572cd4006439197ae0032175cbcd00190b765d8800c85972ebc00642c99686003215dca8b0019087e10f800c84ff27cc006427384e60032138c271001909de13b800c84eb115c006420f8cda00320ccc605001905ee13a800c82db18a400641598d9600320a9c6d10019047e327800c81cf194400640d18da60032053c64d0019029631a800c813f18bc00640578c62003202ac62b0019014e335800c80a3184c30340478c26117200cc61308b5005e30986d6801f027c05380a5008e272406880550fee151408b805100a605b410580170032003c1b887ff00ae077c41887f080ab05ec02b8055104e027c05380a5008e2724068800f14fa202c62a840102f60cfc05380a5003216641d886e9104a1c7c1fe87b680af0154413809f014e029402389c901a205ec00c800f002e203c1b78bf1025a1cb41db85990f36209407389bc80ab027c05380a5008e272406884e90a6e320434f80550f36203a02ac0d1013e029c0528047139214dc2748c810d9a20dc00b848f00ae014c29681c10b4605ec19f840118f20ff436f8c911015011e068805700a613d40a98827008e024c3fb853f0a5a170442b8836808f05ec35e80d102a6209c407801906de2fc40078017008e1fc410783b50332198c37e817b067e029c05280570032003c029801711a60ffc3998a810b461974296853d1032015408f800c80ab015c02a80531601047e0bd872f08320bcc18587ff04c6171a023c0d102a6209c0bd801906de2fc4052809f014e011c405800f18aa1bb441b84f5002e062c08f80fb02b214f440c81e107560cf41b6824105921ffc5798a31024a01b40bd8813103a0cd4148846f086a26220acc3ab031605ec02b8053002e14b42d181c106da1ffc0ac853109b61aa428083910af6105c41241598da2240c00683bd1971011e0a9882701a205ec35e805700a6066439985a3008e14fc296404782f61af4068815303321cb441385cf0032003c00b8bf102b214f440c80470fbd06664138019001e005c3f485c10a15011e1cf80fb0ace05ec0aa83151026207402383d500b62a043998973050204945c286590fb61f644c387cb0b12299a0acc17b067e015c02982bb0a5a166c41b415382a60b740a980930fee05ec00c800f002e0eec1d887f11006234c1df818d06e21ffa0a9c4f50032003c00b8153103e2b5400c8017001e03443f489bd0e3e152c37d415381a205ec00c800f002e054c3f8836f17e204b40ac817b0032003c00b872d05961dcc07341598032003c00b81530f8e1fc20a9c15306de1fda0a9c4dd01a205ec00c800f002e04b407d85010af61cb41fd882501cf016c46940d181ce006400b800f0042054c068881f03ee0dc441887fe82a7003c00b80190fe2034408980e70032003c00b87f102f600640078017103e054c0ac87ff07760cf462a83bf110905661b880d082a703441b88019001e095a082c28f01760a42073c36f01a300640078017004205ec05380a5013e015c0298bf101a2209c07383130d360c5440581530fd21b340828159139213a429a85a30032003c00b83b10332207c0fe84970bb906664858737038105660498501101e15ec1fd4105814a027c053817b01ce0c544058019001e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x64413a852b0b8a1cba2a5c4950926123404d8099012a1ab40f3819104ea152a3cdc79311da1e5c3d08117155a1e6c49886bb0f691e6e274879a8f6b1e4c4768797022e12e425b84b50a3a136c287857b0bb226ea3d0c941092a124c246809b0132025442587a10e3e1dfc07583b1176e235c3c988ed0f63292c3d1c3bd082d1e863c9831b11d91e6e38c85108f2f151c2a1831b10951e4e25c8793096a0edc39587970df615ec2ec47938e560edc3c987978dce1cba3c9c55d0df51e2e2e087108eff18145d6430f815e0c3c369c20f0d0d084e2a482130be515762c8872e801300242ae444383e2110a364c6c90efd1b1e3638bce8c871b0c36945958d921f5a16dc6df05b5086e321821a807f165401f43c3809a360a0dec6c303790e762a183c283c70e740f147798d8a1a3a360c6c1141100ee2a0803a8e671b0c540461b8d861cca302c5430c0917c6392861a8b9f26ec61f45538b9e154a2a6c5cf0a9908762e7821c8b43173c2d045518b9e154226cc5cf09b1172e2e785ca8b93173c2e4400b8be2002a2f7c5ef001517b62f6800a8bd717ac00545f38be6002a108c2110015085610a800a840b08140054207840e002a104c209001516ee2dd800a8b23164400545e58bca002a109c213001514de29b800a8a7f14fc005453d8a7a002a2a4c5490015178e2f1800a8bcf179c00544d789ae002a269c4d300151346268800a8b87170c00545bf8b7e002a2dec5bd001517062e0800a8417082c005420d841a002a2cec59d001515162a2800a8e531ca4005471f8e3e002a393c72700151cb6396800a8a87150c00547758b261cba3b3c4b909761b64372870512811cde56a892c8e5f007c00e80150f9d181635486e7078516d60a9827500ad11f623e884a8aef12dc25a846a893f191456344838c9601b4238445b88b617dc49c447d812624b21c9c3cb0725116e25b84bb0c3d09b61ea826c87ef1c0c2ee435386a6116a1ecc9cd144a118c588433182a609d461941ad8b6a193c0d642eb946a0a4c0338740847306641388604843319740524115990e0fec187848281d70eec62b400b85d635d400588f5115a03ac1b088c681d703ac44881150c82264208ac21901d6224443982eb0af604544a3800b11ea255c508833108be08e44a78a5101f60dbc429433190d6249211cc517112221cc2bd89471052243449a89250472255c50885410496214c07d8501147e2bcc0f08af507b22f2c24f843905ea2e8a175c00b11ea1cac1db873684730bac0a98aa30b4108660758891001623d4395811512b626f410c895714ea11f210cc00b11ea0fdc4ad41158e5e002c47a83b7175a1d9c005c00b115900ee13a813c8017255c08a88c700160d94429400b822a231c005803b10e60e84075889105f62c9c20483bd14ea105a01dc3650e9e214c0498946801703ac448840112b61adc01d800b10a6251c1bd88df076208641d7811b0b3e00fc67c421990e62c9c6c7411588021af41988873074208644ad811510a62c9c53c4219866208e446f80eb1122092c17d86fd144e2de437e83b10dd2209410c847d82b216842b4845580a61c42198c23911be1ba41d884010d7a03ac19f8331022a1bf45bc8d76866310041ba423981d622441df8a3281d70dc44298363118e03ac4a7836d11ea024c4a3823904320ec453e88de847304b435e83cb163e15dc1a4844d0cba096430e811f013d03ae429836d11ea03ac43983310762237c11c86e50ef108e619883b111be0db447a80eb10e6214c5a08363118e0cc41d888df062a22b41b688f508aa0e6442980eb10e608e45938093128e13a435e827d105224d44ad86cd12ae1acc2fa840905fe0bdc0aa834b013a09643c2847d0eea00141278a0304d51dd61a681251236091c305447d8c721914029848f12490cce29c827e8663214c075887306da23d45938093128e0d8c46388ad074229e410c423986da23d4049894706420cc446f8b410433256c5f28ce681d70db447a88530126251c0758b3709d20d8c46386bd0b3e0eec53d8ce70a2624944ad842d1bae255c32283cb036206cc0e5821d0cda032410c83130d560ccc1a58c3718b108661dd88f510a6024c4a38cb5133103ae1b688f510a6024c4a3832304a603ac1dd899881d70c8c1b688f510a6024c4a384e906c6231c10c88df047226a4366895b079603aa11cc3b104a60c8c00d84e90d421a9c0cc8613047226ec412839503ca30dc34189a50aea0a8c29a847d00310866439836d11ea024c4a383771682256c372871d00361b3467c82190b8a1dd23bccb4112b51dd64f687148ee714e461443c393762e320f6c16102ba07b453143298332034419486b283c70f0c0f1840c829305240ecc1d9039a10623b3c72b11e91cde37d872f8dce33e2391c11704751c6e14882c30525185e27481530d65003e00786168e33003c55546ed801e2a3236bc00f1629174e00785d28da7003c38c459b801e166a368c00f16350cae007832a8d97003c695467b801e325a338c00f1915120e007848287c3003c1f0466d801e276a212c00f084910ae007842a8943003c250466b801e277a214c00f0851198e007890e819f003c0674651801e282a1f6c00f07d90c3e007830e8c9f003c4f440af801e02ba326c2e504f118d61258d728c5f11445c5462b916e331442f45638b5e) (ReplayFast.packedGroup 6 0x1f3c055464f929a01241b788f0820f1fa4083458d8ad2048a2b6cb5700b905ce0b988f10fd214ae1b6888c82e70ba44618173128a117c00c89490c7217dc45486ef109e14ac327856d0af6163402e81fd18b61782377c94905d2230c4548be7020d193e482839907760ec443788db03de14a418a83bf13ea0bfc363458d909e0174091855303fa15a4611815e8adb100437489bd11b637043e7839b12f114ae055894d137a1b342c6812285d32524454836106c60d9417488f082e705cc295836111e114ae0b9894911520d8c1b282e9911a2dc442741739292230c0b9888d0a562534174844f08be18e4096856d18421c0c521452b9292230c0b9888d143a0ba21fec24f086e1832174c371109d05ce13189d282e305c40b987b4842b170429541af8c16280c2fa87c0828b054c13a8aa2826b03c40cd40c78412085405740ab96ae02ac59f886e815701245ab8b411962236a046c17f19921bbc04680ab0c9e06ba02ec05d06361bea055c39911520e5405080a308020ae40558b3f018e04d41fe40c78cea0d8c4468c37129229d4165408d91520e6c46d83210dd20e6404680c70c9d02361cc88a90736236c3748321072a0ba41de82b90156004c5e28b3f01e2044c427808d024602840a28363111a0bec609805c828b213c37484010316230c1fe82a7028a07f40ad812d128904d638e8134854f1c7c15347f189a212223f4cabb12911f76131806d0436171c569824905ea0bf424a47db826a236a3ebc13510dd15d62de8122894f1b3425342a78b9e1bea137c2a711e201244a4857507960f341e788a904960bec147829500ce2d1c13741ad8dde05fc0d645758e5223c43e785750dce12323e7c591091915d637d83991aba22a218dc59102450c3e2ba85ca807b1344053853d04ea00f418d42b18e5a0854104830e839b13a40a982750562029c0e647cb8f8e253413e81510776046c075893f0e561ca411281fd116632bc17d803f08260e6c47247c781262dec459809311f626f450f857b12be32bc53a856b0ad2165c2c8887903e2293c07d892b14a22554517805e8f830c7c06886b288ab056422a47bd830e0ab40f2409b82a613a404d47bb88821eac25146158dca18522cdcbe900e5003e2cd800e85d7261c24f4095812a0baa0f6c09503d9110e04a844281df0254077426f812a09ba3dcc0950f811ede04a8b2e8c9302543244009812a0022267c095099d1ed604a8974817f025405f46c7812a1b1a3d0c09518791e5e04a8b12897f025425f42a1812a0a822e8c0950ba11e4e04a8c268eeb025449b44bd812a12f2100c09504011dc604a8d508ecf025463b475d812a32123acc09513111d5e04a8c308e8b02545e84741812a2fb239fc09516611cde04a8b9c8e5f02544db4577812a23fa2aec0950f75152e04a873e8a6302543e5452d812a1ef2269c0950e8912ee04a875c897302543ac409d812a027225bc0950ead12d604a8ad6894702543dc449f812a1d0224ac09514c5124e04a899a891b2cec23ec01d003e0054097445b907a024c44e400b89a60854005431b84ea14f4240423b8a72166c0f3c15304ea2a8c38c41cd89a2150c2dd82750e3212020c8c24b059103362748a58813709d415840998bda03342f54095813602643c988ed012a07342e089410e6e026404a81cd0b76079c0c884e9185210b41ce891d0c7e15da0e6c09916fe079c3c98095032217b42f580cd09a2006429681cd047613a44ff850f022e085a11dc09916fe079c2f584d10475079e3c988ed0132025429f853708f9026e2ae80998132026c1b688ec8137026418d8371109502664448191114a29d449c4095926206440f38191092a124c246809b0132025431c8afa87f726ec2f584d10cee2fdc3518710872717dc31c860883cf1b1422d81918322250438e86e502b2014c3888393092a025404d8099091a124c1dd8bb7076e23b40f385c103ee2b8a0f3c1e7123a06444a0871d0dca0564029871107f6127c42589390c8a128c4968117096a136c34b8c3b144214442e48544896b24c435d84b9096e1472251c4b7096a2b1a24fc1e707260edc4768093125a05440c8894102b21b9438e80530e221be439784eb0b8a16f42a88bf6872706444a086e50726127c3ba86fa893f06443b8439383ce08ee48e84950926123404d8099012a24b457d84b7096a127a0c8c4b9097606441db83b111da235c1e2870a832308ec35b8767032108ee25d831f064222fc39988d683231adc1c9833d16c61a4c36f88d70476079c48e86450d6e1254249848d0136026404a84b9096e12d4235851d08660644496815309d20cb4365439383ce247411d82410c8a1adc6ec8b6284771254249848d0136026404a8afa83cf08ec05381e684771e4c476815901a225041c988be83cf079c11d893109461e4c476854b125a1e5c298884b07260d9445f45318d6e12e425b831b1376369428744a3847624c40f3854b125a1adc3c988ed097212dc08e810f022e04bc425832303320c6c3028da50d6508ee3c988ed03ce152c49687970dfa09d42748531133a076c11d884b0f36047408783310946036a3cdcaad0f36143a11dc11704762ab43cdc5cb1375152e3c988ed09ea2b520f3c79311da1e6c49680931096152c2a081e71261152e3cd892d12821254249848d0136026404a854b03ce)) (q (ReplayFast.packedGroup 6 0x5e433384910cb206a401482930eb200d41248031005e11cc1d181a2805313944e784e302f213743ca87630f521d443cb8029069e1cd408183170a32228422283a3011611ac0d1c1a30bae066a116c3dd07b612dc3c687470e6e0f2c2d589fd0b2a1b04272834714d60196143830504922b4c39a40258d7a16ac00283431ada00b400b83db07ba0f2c2108737096e02743e487470f1a1efc3f58691069e0a441478131060a01944fe859500e230bc5478693004a2f7c33384910cb206a4266826b059d01962d58d6d013a1fac28b82e700ca1cd4386851d0d261a5c5ef822d0cb2199a386c5ab1ada145c173851908ca17642ef820118da161c3c9853117aa1ee2348c00507b60f742d586bd1ada108404e87eb0a2e0b9c0168017068e2bac28f85230d2613942718bdf13fa199c24886590d2110862d5862f08411a4600283db07ba0f2c2d58797052a18bc39b84b70eb21f243c6830503520214167881b006e1184135c5d9032e177a0d4c2010b1e1772016c017000a0f6c1ee83d5079616ac28b86bd025a0b9c6b683430a3e148c386834f0d261394226873713fa12dc04e825917be1e543c687eb0cba027c31b81a900da1d6451880f9006200b433383a5052a19641678304835316ac09686bd0a4611340028343069e096400b851f0d262f7c32e809f07b60f746b6870d013a1e1434b826b044618dc305811f1125005e00285ab0d7a005c09683430a3e148c1a786930c3a2f7a00bc0050b561af400b82630c8208a40d483438d360d0c28f41a983520d3a114c5ab0d2e08a428e41a9835230aa114c6910c322f7a076c3ad109e1cac048c96b1049005e00283cb07aa1bf419f8517002e0ef43ed809110760dbc44040918dd21c6c1908c91071e184c35980ed0452024433d833c8fb721fc1b888408e370ec41db88ce8123045c037c84306da20ea002cba10b56145c35e8de105ce259c4f7870b012204cc09886930dba1b6c32e834b0a3a096416f844d0c3a027c48f86370bb21c6c25b809d0b2a1e4c3a38785095611cc3cb806f000a09aa38dc5ab0d7a27bc36e8de10a2e0b9c38586db12ce04cc048834b05be1a4c28e861d123e176412c865d089a027c31b871b18be11cc255849c8faf02d405b85de8f6303042ec471b8b5627bc38586930db6147422987af0fce199a377c2930e360c12341c5ab1b3218be2d58d8c8bf704b4094849f092a1ebc317458997d620ac1a5812504b61cd2282c0ff087e14141264317930e1dd4122831704b608b2181c95f060607b444b8729123220d42c4894d0bf624ac3e5885906ca346c466895508b203bc0f688970c8e2dec33e86751166027c327c2fb049629122fdc11b03da225c3e588590a8e2af22c4c1ed112e32cc2c0892b06062dec0f688970c8e024c42c8365149a233448c88350cfa19d4501860b0c222d1c65785f50d2e17e421c843f0aaa117425187b50fda25522c0cd7303da32cc44b44498022006c08786d10a26150c22441ed86c616245bc81ed12aa0dc442c836d11f623342c08a7d11c916061b688fb06e221640fe88cd03da25542fd812d0642056c078833d1926060c65741ed8b122de41b88859119a0db447d895f03fa17ec32788e50dd21bbc1de83c706420e3c1b88859119a16242c0894d09d2246433e86830dea22cc6578bfd0306332464985d310f20cf41518a030c7217dc34680f100b2091c0f646ef919a16242c0894d06da23ec1b8885903fa17ec274840d08221bd44598caf0586060c50185d28c9f23341b688fb06e221640fe83bf14e117ee1cc83b114d116261b68581119a0dc447d85890bf618c447245fb90b225341df80eb149621e22c4c58119da25322c0c37110b2024c1b688fa8aeb07dc54245078c8a10cc3048c710c222ef434b85fb006203dc27f87430b02162429644df89fe141c26f84e101fe13ec12387b48adb26ec066426f8c7e113c30f420d841a02ba0b9c597167d041e2de8454815705cc427864f0156041c20b8575077a0edc1dd83b111e221bc5c888da82e709bc055c56d020e05cc4a683b7015623c20b9c6e502e509be137888d020e22a41b688f10dde0eec1d8886f11b62b9c3d8894c8ddf09bc446836d11e207f445487d7020e15d44a6840d0b1b0f2c3ed45758dca339c2c6845484df048c454857505fa0bd413788f1076e15b44a4824b0c8e041c41089050aaa1b9c50f857b0ad2165c22a886f129a07c435b8dd90ac62f2c30885e1094a1cba2bac26f11e20edc2b688a91292092c3238905024615543738a1f0af6165c43781f109ee2f2c3088a550bc212943db452b8f6e1782137c1071152100417d87d7173e09bc4a689bd02e715d422a41078fd2041c29588f0820f1bbc083884f11521f5c3f981fd081a0ef40b984c50bbe168c2e1c6770e2d05ce083884f0fe607f4454888d0fae252435c8639081a170c0b989210ca617dc343865d140618841208259054601641b1815f068e230a3f9c6ef0dfa041c427888d137a05cc49084d100ba048c37c83b10b7a17ac46d853d128a29f43edc3631185170e377888d020e213c0b9892111520bcc336830b11e21f5c20981df03fa07bc26885c30b9e17ba3ebc39b07421f5c46d46ef820e213c44683631186253445486ef06da23c40fe83cb029e1034437839b0fb51bbe4a686ef06da23c2377c4010157) (ReplayFast.packedGroup 6 0xc0400c8141107a0be429b821485f31d3c42e81ef05f203c41a9ca3706c621ea17cc5170e9e217417c8337047d0be60f7831f067e0d8c19e887b073228e403688a714a61034079815f03720be42e84301863e1b3c35985f504690b8e18f86b50d161ae435d88ab09d208d619483850d96142445785130c8a30ea00dc3a51152006c35b86b90d7622cc45586e509d214e41c2401b913a0e94454836506c620f418f801b06760cdc23682350d461b3c36a8357116622ac210889b071e08c40ca81fd134615ec6ed8512846b0e94454801b046a08cc18f8c450d6508d61d288a900360cec1b18af91bb628820cac9bb0a861b440ca8514803722741d288a906ca0d8c18f8465003608d42a182e30602226c6a288b3188a0c7c37286cb0e3a08d414186b30a26341c028847f06a50c0637483b10d960892171c3a5115222741b2883d06c621ec00d82350a7222ac2a1831f08ca07bc22f889f01a21b3c32088b30b560b8c12e85ff0d0618844b189010bbe197c3db4235863e08d414186d0846b1a8c35484ed08521b2c223833d0df2145200dc89d074a22a41b2883d063e119411a85390382006c459823f06720bae5568af8847f0a0c67341c184ee066405385b480371b54274801b03160c7c5a0889b0dd20ec44d48613072a0e3c0e083550a5d08d6110889d074a22a41b2883d063e1194455823f046a09dc0cc828911662d0444d8c45065908d618f83a51152119444e836506c621ec41e8453074a22a444e836506c60c7c23282e3116621ec41e889f046a07bc44f880107320ec419c889b06b6294c17c83010e82056c5c080f305d50d6e4dd854318cd08d637281ef03160894078815b15e604843a082f9046a2b44209423587de08d2171c87b0c8220f444e81ef113e0d6c1ae8b4108a6226c3a083b105c6056a232c85d0f862662229c1ef17e511162d185ab1376150c39484d10bd50d763328261079a1afc344870a86b72e6c5ca839905c703c4112423f844222741d288a906ca0d8c43d883d113e1a7c06886cf06ba0d5c1ad88b3047e0a94210889b07620ebc112885d01e22bcc17181ef17e61d040ad42e38cca098417c83cd05c510865a08b2b10ba173c3948b3e8207039c08143a586ca116a1d1c42d13990e362c88af8870b0a0c19486d086f709d413f837b13390dfe0c58a95023600fc57c437b83b6172a18bcaf9060b164c2758bf685e3164c50d42cf89ba16ac1d542bf95aa22a215bc53713590ace29b800e84bf194c12f429f8e3e1bea146c5bd0b2217ba144c5b700a6029c143c4590149060631b86410b6d05e62a28179030109ae3948bac83031b5c0c0425f80fa15243f8425b86fe1a541c2422d93762ab455242298a6e13a43668214844f084410380ae840313b421441f5812613d402489bc83471b3429f84a70e2202640d185ec83531c4438a81a3819e194417884ae832f0bfc17b849e832b13b422384288207066413885b481db17bc2f684d10a9d01162a184d10be5008e0118839025a016c430800507621ba402288630e5a03b437d4045804620e4096805b10c2001404985cf0e522092011c02306e2216a011c36f10c60f2c0a880050d7a09f40818de3004621741bd886106421ba40228257003608c40f280490a8a2ab2022c151008a01242a28181937614520bcc5451376042a011c3cb1bc61fe44328179067a0c4c1908325069a0d2c430812f026604c412f825b0dbe28cc30d8733004616c439c82b3174d05e6191833d10ba0e646ae410382a2045c02440ed8b2221b2060c181071902d605a845317be1eb436d8530816b1c0434e8229016902de4df884e816b1954229806f8f5e128a01ac01d003e1ef2016c3ad002f20945578754800b00141e5802d002e00a2017c02509ba13fc55b85948053270c03740258f62177200bc02d002e00141ed83dd07aa0f2c2d586bd1ada0094323864b00521cdc25b809d13fa16543e487bf0fd630bc547869317be199c2488659035213342ec85df032e065401782cf115d00be144802e8053009432586bd0a2e0b9c0168017000a0f6c1ea83cb0b5618bc62f802917be1a4c36e86db0a3e14741a38453051a1eb43c485311202132405a85d90b0602da014c6bd0b56317c31780250c96191c31b8005068600b400b865d0e0200d414680c109c600a2060c51d0d3a114c11386550c061eb2014c5ab18be18bc35e8005002e18dc32e8035051a0f6c1ea83cb09ba00a424889010cce02d43f28789016f0afc0178243056d00a626e85ab0c5e1af400280170e02145c17383d5079634bc32c8029016e00ba01ac259068e306404f402f8c8e0afc166829f11ee0dbc076402989ba16ac3178647000a0f541e585df020607d405a87d50f3a0e9416688ae804b00942d586bd1ada145c173802d002e00141ed83dd07aa0f2c014868318be0d1c12d8aeb0a3e148c34984e509c62f7c01787ad0fca114c3338ca11586327c2488d55006a1d0a017cc5f139e1e543e4873502f200d41248031005e0e8c64f84530f5e1f9c3338491020603042ee819b0b1d040e2ec85df03ea163a014c5ab068635b428b82e707b60f741ea83cb0e6e12dc3c6822d0052147c28e8131068e01945ae82930e6a119411385d90bbe1a7410085870f2500a604e87eb096e1e343e48795139e127c2d5869309ba13942718bdf00ca))) (q (q (ReplayFast.packedGroup 6 0xe64017889d0036226444f880106de1dfc16a883c83d300bc5ad4189824209fa005c53d0b82129c00583ec811700bc44e872b011504060f483dd020102ce18a83d50dbe0e0c5a2861a811722bc06188a903120824145885d01f60b8c22f802f113a227c400808b0c8e0a0a045c58503e203ec4e88439087e05840d28af5164602cc04586970ea6182c3a58987048a01ca171cdc313a10a2e511802f113a11b450f4209915200bc44e83b7113e200439688af0412228c6b9824119a6141c078885d067a16743558a1e841300bc44e88af0e5a006c44c88a908be0b8c145812d04110a2e017889d0e5a0e34017889d076e006c44c861516da0a2a171c02f113a0944141c36d10f5094600d88990c82227c4008cd70c7a0adc32e812d10ce12cc2d183bd0e061c5c4594209807a22aa0c4c83d027300bc1b7889c8187030c09c8251031226ec268802f113a1cb402285eb041208fc2b98a1e831304e4268802f113a1cb412881890bd616ec57c4189937604e6128845f005e227400d8899113e20040c488ab05060dbc41e813910ba0b561b6887b019a22bc15fc1f117e60ada066c4e90a16033215bc6470d7a098c31e8b1119d211443d685890e6a2fac1708245069e04142fd4283805e0edc44e418980362264002823f116504e609c84f50312266211fc02f047e2272128c02f113a006c44c85430a7222ac00288b3047f0edc11f41c989d203361988aad019906f6396877e82731ac409c81a3888e047428840cd82a6074a061c2830199020627485370a1d014632b8bd480670f241a6402f806613d4049804911661c74457840108b600bc44d86e90036226435e83b1064218c41b8857b10f62be432385970b2215bc2b4885d13c60e5422a81f70c2617dc13185dd15ee188c1a4851b115500ce00d8899115200cc394871d116600144558051022e14ec1754051915200cc394802f1136006c44c871d11660f2c028885d03ee1af444f8801107a104455a81010186020425f40c383ee104420689e5018631bc0b04101825206f42d781c881030f2c229808081a713b433d4033805e226c3748af90b2632c2017c01b1132068c260885d005e00cc41e859f01a60b8c45540d38236167c53d80cd84a2228a019c11b0776167c27a80cc805f006c44c81a30982217401783bf062a1af440088a901260d341a582d5006615ec024874d116500ce04988bb178e127c3b2876b0e7613fc280803301a604020d1c38d03461aa40fa86e7115209441ce88a28347068c45982bf0e52068c459801b11320efc2008bad062e0e64451840d03be01120d1c71f0dca22bc57c85bd034622a412883fb0a86228a0d1c45500362264200845b0346011c31d88a30eda097c43d429f8cee1c42017c01b11320efc1bb88c108220e64568802f09ea046c2cf82f904a2228c2a182b6805f006c44c83bf062a100435e88011152024c22d81f506e221ec15f88b3053e07ac0ff83d1069a1db424f876b005e339c38e84550af62ae2017c73b0bae1754017850101a604da14fc59d053d0be62cf84f5003622641df88c108220e640fe811b107a033606688a30a8e0ade0c482b70679062645480510236167c55685150a1e111c2768cdb03121bda15bca6d06460c9422387de83af075c187425185f2226c1d8828b04a222ac15b8ce711650ade00d8899000a1ca2128c2f911360c8400d80cd115e0ec422f84e90602094415b8af88603144c445833c84a313a400d8899019a20f41d886e90c8a227c40080f102360474087885d0fbe174c0f88a39044217dc644815b0d1a049412842f980362264066883d0d7a22bc22f889f1002055417188ab09d20be4459829d0e66186c3768537062e0c04216851301e2046c42e836d147221ea180c2df0c8a2a5c58b847308d601a41804317819a20f400d88990d7a22bc17188ab09d2117c3768537053a1ccc16f861b07aa0554322889f10022274525885d0f86046c289842d1bae2a5c0d981b1162e072c10e846b01620c0630e876085f3006c44c8615113a0efc52587c319cd0b8e00d8899025a29f402d88b30c2a227215bc4eb0a6e16ec33189a5122504e61918138819b0334455845f0036226415b8399047e0b8a15bc0cd1156117c00d8899056e0014459871d0c2a339c318889d0f8615d444d42e39166001415bc545062d033622f853b019903d636682b6806303d405f4027804e00c414840ad863202b2135c6bd0c82267a11ac3191785006e1b0801a8467192c5af41d389d214e41bd41658e5a2eb2063c7250be2031c2f7414b8a6e30a20a0c61f0c460b7c13440e9829603a4054839680a30dfc1d7401b88da0e944548c45113a0e94454801b11460b8c0a088b300a2034436a863f1156113c1b2883d0842226c1d8836310f601b42378471094a22bc40085f713a610dc137825d0cbe1d1434785ab04d501460e9831f074a22a4359889d0036050445988a3046a0144078811b10ba07bc1a94051913a0e94454831f00a208cc232833d1682059211ac31f0d6617d419483850d96142445785130c8a10b43068a910482226c5a084648283228c18f86cf0d6617d411a814103a70d9441e4141914605043a7885d02a208542a882f900260d8c0e9887b01e228e217cc6cf063e1b2c1754215863e1b3c35989bb0e3e2eb402880130672329a0a0c6cf1146) (ReplayFast.packedGroup 6 0x17dc32286b9009e031417f82f709a61f8403581f71b1e09dc58689d30c42118416a85df0e0616e2062c9b500d5030e062887c812f118430f406b8c8a01ac17b80970496098414740978d72191413b842d0866088c03582f70bee091420881fd012e10dc20e804f04a2102c1cc80c306d603141338349069603745f5832e8187213c41c859f018503161b8883e80d709dc2fb86450d72013c035861f0c42118423184ad01be1e0415b8a03048e09a40f5828b058e104406282cb097107ae15b8413180e0bfc25c40df8d72191413b85f700d6187c23184ad08c218841118437086210cc20e804f041a0b8c3c287830f0e037c34e822b0e6a0374136852d050607ac0ff849e85070a0c2f0426d8bee09b206fc5f705ba139c29880df04db196c50182c1057a2ba413642e38d7219142fb804f04ee10742198431044601ac30f8461041a118c2568621086e0b4434e82dd0a62196c50182c1057a2e7c136420d8f92083429886db0b1e17842ec81eb097a2afa16ec55f0ab21762168c22b17d609a2106c5610ab61762044c5a7183901ae13b8437086210742fb86450d72013c044824b17960bec1478a9b0c3a01ac233820d0bbe07ac1a8872f0eae1b74384840505a1022635c864504ee088c21985f7009e022424d82d503d607fc0fe83510b4e1b743848405080e09b216ac277050e1044145840c850f1ae43228287093617dc02782d50f060b741a887030e020f2c2ee85df0ab2118434e8b0d0456050216ec6b90c8a17dc2d482cb0bba177c2ad855908c21a741158b0c85ab1f9c39f8668850f328c26582838aae177a044c6b90c8a09dc20e8431086617dc027808905160a1c298854b0fca0adc3e986690822163c141428784ee10cc11186b90c8a10c4044828b086e17dc027865f1406091c16382870f021f6415b8411059612e42dc82d48597071c1e485df08c2050215bc1eb03fe12e2143c65f083a013c3e487350b1e328c143840503d612f424f87e10f0616e416e85d8850f177420881c709a62afa044c6b90c8a17dc0278277083a10cc21882870cb2197c11184371406091c16587510f92163c651808905c607ac15b85dc85c7328c027841d0e6a197c269849f0fc21e0c2dc85dd0bb2101c16ec46102822fac41580df00a10b2e35c804f0f021f6416585b909721f5c17f81ff05ab132c62f80c485971ae40f58c07028211842ef82b7838e1032143c5310a960a1c3f287d305fe19a42c78a010e5d088e35c864513a617dc227861f05be2a3c13b84310866107402782cb17961ae432285f7009e09dc20e84330862113c30f8a8f13a60b7c1658a03048e10dc111828b05aa16b415b87c90e6a163c2728ca300a20c640e242b785be1e0425c8269194607fc2c784110fa20d0415b898685ab113c35c87790a46139439a83c312d20d1c69484b8859714c42a5852d0fca1f4c25e86690b1e0fdc634428b8586280a111c64513a617dc13b84370862107414582ff0542088c50142a18d72113c30f82df151e013c0e28969054212e439a8beb056f139402841c58d72113c30f82df009e05041e1878509ca027429081c50d1d0a2e35c864513a617dc227861f05be2a3c13b8437086210cc20e804f050e196450182cd048e0a2c1e184e500a20374290428b92d2104c0ff8756850f14c42a5852d0fca1f4c25e86690b1e103c141cca30f4109de2fb8d0484db09441b18371107e26bc0754251911e20ec42d8d1b111903ae427885910721c74075424585c23382106c5f7009e2c3430f82df160a19a41a887e50b5214c2102c6cf0d9a23120f4c39f0dbe31d41408170837b08141064165833209dc06882dd050d01061dd81bd008207a40b288ea83d306f42cf81e91366046c11f41e983d21ca211fc6a90dce1c6428941e98e5607a2104c859000a21420f4c1bd0b3e046c00d8ae503d222dc18f83631332181c4c68c370cea2cec16586d7144107a62cf811b14ee23cc002893e808301040dec8f103571cac0554189860a2cea020c3bb08be01040b2c72b02362a4a045c6e911c1010608d804114422cea020c11b0116167c22f8165111626646048323064a0cac020822502d206ca0b2c11b0b3e117c0b2899912fa13b4180416582360d8c45b837114e6167c22f86af0d4a1ac46048321064a233c19580410aa206cc0d881ab03960874278853512fe006420b811f060604e636f826c8117022c57287291365030e08d851311d213b433d89988117167c0b286e7003e007400a811b0655006e141885d0036030c4548139107a03ec1718208805f1694364401b831222ac0458399005e227400d889906de20f40f4823f116600140de423f831222ac017889d06de20f411f81e9805e227400d88991152082400288b30e420a2c1c0885c83130a0c00d88990312150441e8539115214f428b845f113e200442e858501f607c40f488b3088604040ad8161164627442ee85e1024200ac26d869b0b4602f402f82b709260f6c36341e9831214e44548541107a217407d801b113214f40458399005e227444f87210dca0ea445783bd07da0f9c058889b13a20c5421f86c707c106260c4887b005e0db444e418983d20914454828310ba04e441e88af01f6117c128820903e22c8c0ad84db03110a0e0f4828a848b07a40458399048a11b44d9424590ba07a428b845f0116)) (q (ReplayFast.packedGroup 6 0x12c13186410d7a0cfc62e897b0c7a1894090812d089a25440168093197e03d44a4402d8412012c31e872904c6190462e83bd04d623dc10f829d005a2382025c2630c821af46748c5d12f611a41358625009604b409485ff04320b5c11e822f08a108f63d687b30e6a134c0138b02845f098c4bd87dd0035087e13186410d7a1a642fb895f19c60d3c31283bd024204b42268951094e1b342e084c28433171c5ae8c008427134c3e240dd81ba2152104c63d10a9067668c818f0aca1cac10488410ad2063c0ce80d708aa2162104c56f0ad60edc0c78321155e32641ca83e30479067642a8401003605ae53a8028827b168450f40d7822a02cc37e8091107e08240c7872b027a035c0b584ef0b4105ae05986fd012220fc104872b01ae16842b48aed0166154c048883f07aa1b7c37e82090d86016c38381210cba11ec02f853502d611e44e0883a822b1cac08a4193853a1c1c12c8218830700fc421413d87723092048c09106c2210a08ac96b01ad02461b1883b007e216404888390036350c059409187760242075c5bb0bd902ce39480c510b202cc421813d01af063c50f40c5827a1b9439486fb1a3216f407580c710861ca42f586e510aa031441f86cf01ae1c544248543109e0d8c08a40eb9a3216f4372872909ae19dc38887170d9e0fb441f8843018b00fc42c8183018a03ac1d881928307060c1dd83b11072064e26088408307215468c803f10b21c7420087f5108a0eec41c85071092060c26881df0519060e00d83b103062102062cd19109e13ac42a86f90e3a1b9435e85bd08aa0fec40a85f70a860314424826f07760ec4224865d13da1c5a0c1c84307362a1208ac83b022a060c1dd8838822b190401f8859019e02c41de83990fea0eec41c801b13260bec38f811510aa092c2fb8409051e0a54126826100e21d2c3b841838732060c6a0801a830700fc42c86e50e3e064c22a413d8b22346208ac85501af035c0c1819d022a210a06bc19d10861b940c186cf003634642de85910e2a1c4459f83ef0cba19dc56885ef03be035c227813c833b1b940c185e90932197468c85c510a2113c09e8854832716f468c418388be1b9422a818308b221540c986451076006c68c824b0ae206ba0c1c053130234620bdc71f0b82115205bc0a708b9024660f8ce6807f0124059803f012221041e280b702f620e42cf811b1642103442881df09d229ec59e81b282f7024442083c5172202ca05bc0b30dfa0eec10988388123006c1d880490122100405983b106421ba401f80490dea19d433e8855091a060c05b811b107207dc0a78a570796067441d40b789d60cf45508a210602090423b86d7140608bc04f403f809213d4200839900360e6c1d08841107202dc08d803f091902ce0c78855009226ec35b8401043e1ca45d6839900361234275863110821b7c1e28a331076047c13483050a6e11640598707107e19740bd809e84d301244dd87290c62210436f8401091a13ac10f854309a21b442f583290b4631e441f421f8c7217dc02484010e522eb4304848d085a0ce4510421390b207dc1cc840d078a0ec4420413f8a8626ec653413d8d72290208ac0510035030633082a90cb501d61f280c0805b1cac190802c809b098c13e86370c8e013467b807512be0014268811511ee0ac409e85910ea904f6002872d09a2084c02285ef10aa09ec6724115809a191c03a895f000a33dc13e813d0c0a0134323807512be0cfc65f8285000a1ca408a413d95aa339208ac4010f9e045203accf70c8e0a1431b826304b216dc353807511ee1c7420b8455077a1d542b481158df60e64205407582b21c9408a404d84c6096402686470c6e33dc42a8951054215040a985b5013e04f410f8199041e1fbc09f80751b4602ba026c25904c60cfc02681510c8e09a413e8cf711ee25440498ce5039a14e40e442a18c8e33dc13a8950809b096413186470c6e013467b891112a2054c2da86a70d5e1cac50f843b0b2e21d42c98591088602aa143cc1f1071084e26882128507007c00a801d084d09b6049885484d3192c31b892712a209d4029809e84a30664215422b90a2024c4a242238b3a21b2106c4d10e3e17aa05ac5ab17be022438586950d2602d428e4205862a0f544b941ff937630a436685c10e3e267423a85ea83d71b142278be105dd0716067871481c3092c00d40df85f6006a012c025199e298206eca75003503662fb80d700d6295c4e9864508260bfc50182470c02071206bc63b00a2295c20680d7128a03644aa83c511ba1ca431940d9877a014438f86e501b208141df88dd07622eb206cc71f0e2a16f467d40d7877a014406b871f0dca129a06bc05108be037406b805108be036417488c281bb223406cc5370ad9035e1e581ec818b213c29b885080d719141fe405180d601440a740978bee191435c804f093e1e0c26987e10e5e280c123826913a6188432f85b880a3031417b806b074207dc35c86451b1e09dc21b8431083a17dc04b80dd180e071c0df85df08c22c3430f8a03048e0b1413483c303361e0406b80d900a214c204bc6b90c8a17dc1418287012d03762fb86450d72013c13b841d086e031417b82ff093e1e0c25c806b03ee363c06e82d109a61f841d084310e5e280c12382c504d2261c15083cb0b72177c230861f00a20364070819a81bb) (q (ReplayFast.packedGroup 6 0x182c304868d048e10b42558195029615742c5845f10e21f446b7826f0f06261c0a0865709ca2f220dbc01b10ea02042fb863910c601c4028860b0c12093c0cac4ab08821eac3e8858e82cb09041d14137845214dc0ff8018820b1554436408190c601c4437808103320c8c082885b06c6047c11c885f149a21e414783cb00461664438865d0c5a185a082c01b01020c8c0cc807110de218c0db826d026e1ba443c861710e2008c42f87c102ca19d454440818036218c040885b036e020442d82fb00e221bc06d826d064204dc19e8879048204141de8411032a20e41b2817910be0014147887109d214ec6d68aad06f50416038886f01b6020442d826d06420cf4120813710f20bec0828c9104f610440ca883906ca05e442f800503ae21c4274853b013636b20cac07110de036c27b81fd032a21a213dc08110b609b4648813710f20c8417d807110de036c1e5885f01a20d9441c84f710d206540eb809b16a909b64308ad11aba0ef41e2841710f106de43183991aba0ef41d8841710c20f1443c408180e221bc06d837106c620e442f81b7073201c443783b1010221820dbc36310be0dc441c807110de036c0db832110c22b44040c3bf14fa21c44bc8080836f0d8c42f807110de036c19e8255040201c443788ef19ce21e4011887114ee0c02040c5cf0101036e08b810f023a036c578407d89d20cca01dc0e700fa040c01d866a80e301c442f826d00e20adc42f4071836e01c427a827b10ea191c147829310f22b5443183ad0e562a2464c801b0bea263a149c071036e04de37483b1026d0a3e0ac815310f2008c438402f805e1ed213dc27b01260b1c42d427b84f6218a0dbc1b716de024c41c8861051e217c1df83711bc6216a147c1b7056e2dba101c6e1120d06de0db886310c2080c43c801b051e217c43a86b710ca016c14e827b05260dbc41c42938496191c0aa8125012a335c3ac428f836e09b61b08862840701c43728136836f01c427a81f515aa21e409bc71d08aa09b467340ef877a0412038c2a110c6024c41c83710542218c04980710562217a038c2a110c6216c43287f9051e037c131864116ba0a4c5168beb0ef61da43a483190966024c20889e5036e080c03880ef026d0a3e150886304c6190415e8403051e038443a42bd8542218c0fa86b909ea1fe456a8879057a0b04603871d0596216c0168c410cba0b441de83c715961c5c1a888710b46195c32a84dd06861a72168c0df08150b2e150886301260b1e1b8883885830a8443184f515aa21e4049883910ea21b431d85910b7a21a42a4820c857b217c1508863056f024c158c36510710aa603d80ae854321d400d836d050b29d442d427b86da216a136c56910d909ae135894d0f8e07b444b426b84d60c0c43c81f103de27144de88fb1376287a135c01b04d6257a079c12701e6056a135c1ed112e1f1c4a6830310f2092c3238611085a2fcc135892b195e13ac3738a2105e206bc0788539119a28ac0ad426b83da225c1258647012a2464036823302be12b425a88fb06c2233206ec3b901ba1d52099c4ad003500ce099803284bb099412e887c84d321240498920847b007c11e40f789c203dc2804261916e230c049883e849307ec4a440fd887e03f451f42438b26005211ec01d002a08be06d88468437045c57841eb8bee07aa0fdc26d11ed0576096815c837316c41d541ad8642260a0bac5010d2e263a0abc5970359042e366878a820b1ba41c7409580ce27e2030c6bd04c61904674802d021602541488105178201842fd84b3069e2fac0ab409584c633a412482430e6a1eb404a8ce30692188c0968450812b090c1318ce904921cd41708157069e04a424a82fd0129055e170879f0f5a024c34c83150c4611444338703038e0f7a085c26300da086c3ee85c715a6092425982fd05ea261c0dc849e80171c9c0ac85c10a7a09d45f1800a81bb1b9c680409d8a7613a4614810b12661092032c6bd04c60c5451683d3067e28a414e83d10eda019400d82630c8209f404e877d051d02760168641045e2f2c47b406586de098c14e806510b209843e5887880cb037413086bd0c82098c135823d062a28b41e983bd067e28a41a7829d07a21db4016865d19d209ec38b85a302ea07ec0ab809d09720a4c148879100c905d613183d3062a177c4808269013a12dc25c83510f221efc4e7849b0dc21964266817500da1bbc1c3427b84c60a743b68b7a84d7107c211862284d3019c6c68bb484c30c5451683bd0d7a098c1a7829d0eda00b432e82611086081c09686e511e62dec565426184c208f418a8a2d077a00b432e87210e2e168c06e81f10bba15ec30a426184c60a743b6885916f60edc4de86fb195e164c3e380aa847b0c5451683bd0d7a098c1a7829d0eda00b432e823d04c209a439689bd09e6287a134c29d138a1c5c2de85c1062a1af41a780b3025a33ea130c3bd1086081c09689c50dca129c479423d862a28b411e836f040d08f61318315145a0ef414e876d005a19744e287170b7a0dbc59d422f85fa0d4210fc839025a21c210cc117010108261cd801a840f0efc50240f589a2152439489bb022e01142f58aad040e1732025c5910b7a0832016c64118ba18f4016833f009632fc1b788f68097190462e83bd0c7a00b41b788f7077e238438e801787620c8400b402d8412) (ReplayFast.packedGroup 6 0x9bc05788eb01920ad2019c6e50e52115401980a3032a04f42f781df042206f403188f1167606340a5406380460314372872908aa23dc31c85f70d72239c05883bd09ea03ec0db83ef04c2056c0b0812d018e23cc32e853d0c4223ac1a280630d8d06de372872908aa25fc0d3c01b06c6181a0cac03301461b943948455032a024c05985490a7e084447e85ef051a167409b863f034e25fc36781eb0ea9069e00e801f0dca0c841d882b903c906560198729032a1514108831b0bdd065601986e50e52115411e814b015606365d6838b1029052e372897f0156150c275821480671b94394803301562eb44dd85450bde073c10b81a70082205411e40338dca1ca422a814b012602cc2a488fd00661644067c63b0ea900ce372872908aa052c04980b30a7e159c2a488fd019e19441de86fd0bde077c0d484af04161c3c1698023018e006c1d084dd0c76232441688e1062a1de4019840905fe1d5425d855509f1052e0678651077a1b9439488e7101a233c45b831511ee04f42f781a90d461b3467388f31676297c37580b3034e1524011850711d504f62c88b3a818f1ca4372810b018e248c0a5813c818f13d426887290dca042c09b814b018e083447985490455052e2de87290dca042c67d413d8e521b9408584a908a904de2c88cfa820f046c01140ff8b6a223a000c13d1af603ac000888d01fe052c083818d107604dc525418d822e08b2083c001111a03fc083887d029626ec449818d110e065408b8515085a09da0cac001111a03fc083887d0296224c00d818d110e03ac1cc883b03de03620c6c31f1376181419c8aa0829703ac07f8001111a151441d81ef0a86221c083801b0732224c06c8545107607bc206813796820ef420b8034820f03fc000888d020e14dc2a2888f14fa20ea083c001111a03fc116811710760efc18a89bb01d62d0452f8035137a223c09b82b281ff03fc01a80eb0732006c4498107110e01441f98416820f1b940fb87fd08be294c17f82f70e3a078c260814f09a621f41de87c50d9e1c542d18bb881ff3514075400181d604f400083b110fe024c41d84f515aa00d444786cd06ca21f435e8315077e13041a6853f024216cc5a840018002006a075c3bb0045000600084f5020d00063fe88830776008c0008887006f141c4494001876221fc07586e30dc21a541dd802309ea04f456a80350e3e07d426e86bb012620ec3fe888311260d9443e83bf00660d341a581310296099c12e85250e5e1ed4041800101fe10fc12780368297117c0a540eb876221fc27a813d15aa00d438f81f509ba1aec049883b01d6117c449836510fa0c5434e85f70297029c07240eb877603ac011413d876e2202083c88d07320edc1d883bb110221fc0118ad5006a07dc542887d0d9e16140fa871d17222b642ee41058742006a075c88711261ff4441850681cb221c00d8b5102e6008c08280eb01ca0e8401a83e11101041627a859115c2220456a8107006903ae0c5888701ca00d41f08417132a2202072c4f5110e2b544408ae1076e03ac09e85690ad60d8443e8005111e054c13a8aa300be15040828149064a2634072833c820b09d4184867908ba027c0cc827881d71bcc57040979a0623aa038c59101d500ee2a08153007500d60388097020a00d4495858112bd04161b288cd129a045c08288e50606008c26089bb0a8a26f46048aa0820b25340f688970dd20ec40828303004605060fb81099b1e006a082cb79175900d601a807191f609ac1b78858806b006c4af81ed112e0bec038894d012621641b288cd11b223944de832107620c0c0118d8f136a06340ef85490e5213441de89e30be62abc01a407180e2025e135885880e301c42a3811705d501c60f6889706ca233417d824b144e0c0c01189b5039a03d2011c02308022dbc011872b00e21e6443740818ca6285a011c10510f20424040872902961ae4038886f00461c2436c86df175a0ec443040238102041443c81950cca04240a081df10c621d400d872900e2173c437804510d221942d181bb0bda17bc29b8545098a21c441c802304ee113c2d881f90862120c04b4195821205040ef8875020a21e4040872900e2173c437804510d2052c2fb86b90e1609bc2d188710a6e17b20a0c863028210440a5c10510f2218c1e5885f10ea006c040836305090506038886310ea041443c801b0212173c040828b081a0f14394863110c10426431810510f2006c43a80810bee18e443287f900a2050441c81fd14ea182c346824702120a2c17b82ff180a12e42498735198e0582084c863010221d400d810510f2050441c8a7510b607f420883cb0211050643a808110c6006c1b8885b17ce0d9442f410580e221bc4778875010217dc31c886302821824216807110de006c02888690ee6006c43a808114ea216c084814110c6006c43a808100a221a42fb86390c16093c3048a75020a01c4437814b0a8e20e410f81fd02be178425280bd0b35052e43a80810bee18e4304842d00e221bc178886c8283006c43a80810bee18e4431807110de173c37282a7026e05044388a750c1221a442d842d0a860ec428a836310c2045c42f8a7d1071050643a808100e221bc22f8019045221c400d8a7510b60d8c42f871f143a0b1a082c105036e15ec00d8875010217dc31c86b900e221bc43287f914ea))))) (q (q (q (ReplayFast.packedGroup 6 0x29c04d827504fe168c09085df02be131455440178082005c005404188020e641d0839b00462384020832103f6044c063401785f62304470833f081626d465f80230dfa0ecc38e8c57002e23dc17d8249022606b4120840b02221e8a00bc72107ce005a020c94902360e64020839b11c20c84063c1570ea903160d98022813b083c176809e8133084c2664043801600d43238911105a010c47b827d0132027467283611192001422180230e56037204ec0350132054413e80430c8e23dc32589270c820d84464800512a214e406640998086191c47b807186de2152031c5970045010e32586410c8e010c4938035008f0c7c200804704fa002c23e84eb0dce164c19486d101b6151c5108091088e07f44578257067a0e6452b404d89d61b9c3e04045864e2cca021c043006a191c46480050015010e01a86470c82192c2008043143201346c98153008e249c2748539039a0dec0a2829d11c20724196809c8087191c4a886410c8e192c20080d1006a011c49384e9001614e4199809b0382074c1c881470f360bc402184a080671a8c35686df032500661ea864280171ca400c85910dce287c00580350e52006402280330b2216ec37384ef0af205cc011806300e214dc29e804701562b5407d808e80c7054401186fb0396018c10b80470156026456a80fb0a7a023e66988ea806701140a880190dce1ca42c8817300461bec00580350d6e1554063804701562b5438d88f30dbe03142d180ed03be00cc1b1808f04c100ce26e880d01f600043be86470a062b1410180f30065031602280c70e5200642c8800b006a02ac56a86e70df61c6c47980c5116e137436f880d02e6008c07d80470d6e155428f812706c600043be8647147e10e421f8775158a1a72065c1af116d031e02287290032164437386fb02e6008c318801b0016031c2a1833913ad031e01a80c711ee2d0447040c7806a0e6406381ef08260bec0f98000818f13ac373871b11e623ac32280c5116e06bc059c3630ef9011600c8591001602cc02284eb0a8a086407a8bf6808b02cc394800b006a011c02480ab06e2006437387290b221bec00d804500021df46b988eb09a215242f9822714ea029c36940a985560abc3da4045801600d439480190b221b9c054801b0df61a142f985ef0b7e19b40008045018e02ca022c7290032164437386fb01521a142f785bf0cda00042f983990cfe19e40b980230c62006c17980cb008a149c67b89a10c0e1df4522809e8197054407140a98e5200642c886e70df6032c00580350e5200642c886e702e6033c05980a9042e072c0e88579102a13bc0558ad50e3623cc062810b86c622da067c0190e52164433f86850cf2006c005803502a2089c18382e50002033c2f585a30b76042c08b89d682171adc02480ab11e6042c56f8626821723cc26e845911d61a3c04f40cf82a2031e2a28549008e0124055863511d502a606583bb062202a410b40c5840e1bc2047c12d040e0c541a6404b87ae1cba00cc00b006a0064246404791ee2b544a440198eaa0db400c864716a100f631c8641112500ce2198439087e15da010c5f90c150066006800b006a1adc1b780b3002a007c00e801906c22c943aa87a50836006c1258ac50042048c6b98a6f0f9a00f467d4021803a007c00a8429137619c42a18537027e1f3467d80f100da057200cc755003629d4006c36d16a1002e39486e5001a287c00d800d0b221d5400c80c50b22007c00a801d0f4a106c4dd831b044615ec372836d008e2d44299863500c204dc00587cc80330dbc006c0190dca1ca400686b9004204f459d85bd07f608342f585ed013223c447584c50066170a023c01f002a00740da4021801a1ae4023801b003229d4025808f003e005400e87cd004218ec408408f8dca1ca42de8305015618ec47e404b8096007c00a801d047a2d44213825e808f006437287290eaa16f42c883fb041a17ac2f680990b86252449384c50067011c328808f0351003600d86e50e52056422a817b0b7a2cec3aa801f002a0074215842705760a2400686370065006600c85c10b7a006c59d8755003e005400e823d0856109c2a485450f9a048c32280cf02b2003414480338c9e2d4200cc6e50e52115401984c509ae13442f180470032151429f88fd0ace170c32880ab053e023e1de87290dca1154351870f19ce031c00d83990c762324416891111c20c5431f844f019e1554375816f069a0d2c12d846b026209941578435085e1ed2023c6cf0389006639486e50066178c2f380190cba042c388871701da1a8c023857900f308f459d40198e521b9401985e308aa134400c807911ee2cec47584fd0bee09bc1e088f280f31b9439484550066134400c85e3047a0f04019823d0e521b942f185e701da205427586770e2e011e0ea8bad167e018a019c6e50e5200cc16c87150e2e1a8c32e866f008e01e4057808f0bca089c0e585790479023e372872908aa159c2f7828d026e08f42a488fd04de17dc3aa40798dca00cc16c87290e2a1c5c023865d0d9e11540a585ef051a167400a8b25047a00b45a8830d011e01e20a5c0a10dca00cc16c87290e2a1c5c023866f0d4617940de822719ce031411e80930dd602ac031c3b108920612023c66f0cba1a8c372872908aa011c2b3813d11ee23cc2f785f70c722cec33986eb0396) (ReplayFast.packedGroup 6 0x95422382a3067a0964189832111d20d2c45a8a4b11dd00f6129833c8007002c01e805f00ae00fc22f804909ea1adc20081fd1712000c28b85ab13460b9c2ef89010af6123400d855509d6010c083858f044a144c3e98241085a152c2fc860e808726d40a7862f05ee0f3c04c400380ae100400186e700f1000e02b803d00921004001800f111e191c00d848d049613ac0d78374801f14e4007814500f9000e01e805f00ae0124001803f03fa10044478043195a0892021c109020d000e01f81fd08be100429c84e900aa03c4083816102b6006c4da814f05fe0bdc1e783cb0ba2000c267403d80be015c01f80491126002c023803d12a214e427481a300ce022c0214067878a062a021c893007e315402180df1825010e4708049077a0f2c1c78613011900f64498057007e002c023803d06ba07f44168049088a00142ef890111920c7c00d82fb18260f3c021404783fa01240208951000a011c464405f80ae00fc00d80eb000207bc6c740578092151c08b8aad08f9015611281650a21010e0fe84130732019a01dc53900820e8c288403981e22f6c08340179192005c47b401f9652052a00ec0390e5600440298111137a00d400e85690df50076395801100a604444de8147027a049c00a8283003a007c1288055014a047c13c40398022044439589bd00a610540a34011876e004201bc47508f20bc2009caa302fd004601b80a708be002c395809b00761b9c008844d04ea006c00986a102da1bec2bd806301560db41b780e5141a2544428804301f605d2009c36d003600dc008827500761b9c395809b014e117c0558a1f06de0674072857b00c603ec52889510c8e05d2008c03b0e561b9c00886fb0af603440a9809b006e029c005836f0a9a189c26a8677013e0db402b801313a9004601d86e7013600dc053872b0df615ec031856b0ad200e4008807500ae01ec1ac805e80f7002c3958369012207c437d857b0a9a01ea02bc0370e56029c00582790c9a027410784190d0e077c02b4075833208da008c03900761cac37386fb0ad215ac04d8037014e002c1b38273002214d403a80af13f60dcc2a640758e561b9c5fe86fb00c615ec005807506e60a6c2a68489098a17840f880d7108101ee3138057898a1782008c30b0022015c0ec80ae80af02841b9814c80230c2c5518541002100e601d872b0dce1bec2b4856b013600dc053800b013e083c33c86770c4e00e41b383730a9a017c008c1490022050c22582a880730d8401d86e7006e1cac04d80a7013e19dc31386fb0ade015c3578199041e0ae41ca86790ad215ac005803906de052429a854c807300442258485007202840648159083100e600880af00fe00e409d403b803e007400a80370e56029c2148251084e10940708153016e16d4107836104f201ec185803b015e052429a81dd03a21062070c09b006e029c0058cfb000a2c941b486290a9a120424384d500fd026e01b800b0e56305404380e1003a005400f820104a201f467d80050f82336203ec07d02ae026a070c72b006e1bcc043cc15014e1bec38c86a70d521a7c36c850d0506015429c865d19f6111407140378e5600dc1db8c15006e006c00587550f9a007400a801f010e0cac0788107043607c451b800c810f1adc20d87a504a2080447786f30f82336400287fb0c2e0c4c62a839f07aa1ccc30d820505b62ac41578b17093a01c62c38087086212c201bc72b015601c40c8818d0dce1cac0ca800b0b0a2d4c1b687fd006d01c60c8818d0e56002c05581970b0a064c07d872b015601c407089ea832f1b9c395819580c6287a0c9c00b0e5602ac2c28a4f147601c20c8c18d0dce249c490819106da221c67b872b0036287c2bd8174832324840c68997102e249c37385550e5633dc00d8a1f049615ec03184fb01ee141430585250ee90636395801b01561d543e684330c8a1844125800c81ff07f44bc86ff0821010e31b804301fd062e104897881131b7c1c48b650e11012e32386b700420254473880d16c2192447580a7059e23cc22e865d0112012c38341878b46048402f415783b6055a086c119021a207a0c2c44d04ea25b447941818cda1e3a0bfc18b0b4105f60c5818682f7062c0c240238362008a08cc119004505ce1da8022821b043401141138226008a0b8c17f004505760be802282b31bf41ff41578dfa172a01ac7110069052e38a8034828f1c4c01a413f87e200d209ec3eb006904de1fa80348263171401a412787d200d2029c0530069048e38e803482371c8401a411182b200d2004c6cd0069001e003800881eb1b740dc40ed8c960cd2071c6b70e09037620e87ba818317f406040cf8a72079a040c30d0101010e0c0804280932b5402440cd809223c2063c987032d02364a888c911c213a436a8c9a80bb067c0d2808502e1012602480350e3a02aa024c00b018e236c06683b300922234200832100ba0dc401f8979011a1232066c0230036053c02ec0490b1a2232024c0c711b61ba41d8805d01be031c46d832107621bf40218049129220840fe8c13079a0f3c1e588c3019e019c07080cc819f0ec405586fd00861ba42f085df0af616ac61b8945003619d436a8a750321019e0338241067a03c463f8b950131019e27b829500ce0262066c4a50c2101162778044818f08241e2800b12f20122020c53909d2)) (q (ReplayFast.packedGroup 6 0x18e40f888e704fa0d8c59c89d1116e10e421f816103c203dc2808b490d3600e439a8531048e099400340398e921f6403985b9017a176a01bc061006e002c00b803f003626f401e8123137a00fc00d800f077a00e201ec05104d213d401e40378016005c01f801b0012117c4de837100ba033401e8123137a194c0888053001e166401a808101b60774057805f0302027401b85c8807b0e840fb85f70c721ae45018413081a093c16282f705fe01fc2bd8587009e1824220842d0f4e00f425b80f1037e066a03fc6b90c7217dc1d081f7081a280c123824f058a06840d2804f0c0206fc06a80c680bb048c4de83a103ee024c2c288450fea10341de800f0c72017203dc8e90a26034c19e40798bee280c3048241085a334201fc061137a048c01f806300f101861b8800880bf13a429c80b70476144201eca2111d22a7c289402d807a320c19e40098012002c00b801b00be048c000802c80bf22043fe8883137a033400081230df615ec5a880630ad2017431c806080bb0e840fb8a5305ee0bfc2838bdd007210e44d585e1038e0262016cc1516a100264de800b002e00b400d8009012607f417d8d43019a104c477839900f5002600480cd16f6092c32389bd167629d456284eb0222014c0078035077a04c44798a5f019500be60a8b3a80132dec473880d0496191c0a889bd005e03ec59c8585147e23cc21c800900be0e6438d802100ba014c01a813100f101760f883a700b9017e5bd89bd0df62cec53a856900bd01f6323824b01f628fc21c8585149e07c45798b49004214aa016c00b005a006c6a180170036092c01682fb137a01f44778123007d01f632389bd019a048c01f857b00c627ac50187cd0222029c02982c8801f0444007402d908600b406681170efa005c3238dc9167500b600b800b108600bc44e877d005a01de1b288b6805b161432388e7101a141c28280f70c8e29d40168610805f26f45bd8a5c805b10e43238bcb11d6239c406898f168e17d401788f3005a02da036c06d017208ca033c64700da019c0af406580a6047c34340618222017a01fc0eb0df5005e00d801711ee1cac00e8911105a00fc449807711920194470863106de21543aa80610b26252203bc01706c223da01fc01706da23da016c65d005a014a00fc6bd025a0d3a00bc401003e092400b801a803f007c4a8807710aa000c559803f119229f44708075824618c201fc36300e9007e001801f02621d5200fc003001200fc03b885503de006c1d089bd0246007a03ac03f00ee21540f7801b0742295c449401786e2005a01fc401007e01d403e80eb067901f6200807704920cdc00189bd11de01ee09186fa80ef0dc4200801b002f224c1b28016807f006c200831f007e005c449403f807e0dc442a40758226041c12440278c82098c056802700ea114431186990bfe300a03ac7ad0f662fac3b781c2804b158c012407183e2268a033c06d024a04a4096829101da2c643ac405f80a600d2021c4c700e100fe01f815106460c9411784010126090c066403f807e000c091403f82a20c8c192822f0802024c06680db11d2111c358893306421aac37d800301d600fc35886ab0016154403c8131160e05ec40a403f8d561a940a58079001604c42a8400f80a6051a001c003001e010c024810701d623bc200803f0642017c180403f809223bc200800b007e2354590818b12461c8c0c140578d561aa4180403f880200fc0c5818301d60124477840100ae017e275848c80af041c289850f1bae05a40624055938e36e43b086190c1100fe024810711de2384468864500aa00fc4bc81fd0822015c46e84e90a2610b444d82c30c21015e0fe86b7156216ac4f78c6912021c2c36d844f177d01561b28723116a001446e4043801e006c01cc14f0015003e001804908020ef41e5800f0086015445e887d1b821ba41d88321071e00e419e8375046205040bc405580860f2c1de804906ca00fc0f7805501e2036c00d83a114ae221c44980d902b6048422b405580860ef402a831f07621ba41c78c9100920cf4118898d0dae2884156817c80ab010c1e2887f0036363c0fb800a8073045c01c803e80870f141de804900860d9401f805511aa21fc470806d026501560758107063e0cf41b288ef0dd232441c7815d04620c045fe86a309d203a41af4043877a10046e08c9102e21232007c3cb077a012400780eb06c6370402b8c90801f09f41e583bd00060d8c45e8dc11192201445c80c307620c8464881ef02de006c1d0841305fe002c2bf800f04820b1409a833c801f1914010861108621e82001c00306c6000c007800b009201542fb863900860dc401f805f01fe006a02fc399077a0f2c6e084031922015c4da801a808709f422f8c0500860ef41e58dc11922030c1d8816f03fa104c02b8d7901e205840cd801b010a133a02bc321020e05740b1833c808710044bc804280ab002c02488c9000a2544023837111920f2c01f810512f1011e477810714ed003e005804906c61004007804386e2060a007c45f080207f45c48047077a0f2c6618dc11922003c00d88c50b56177c480848d008605c2023c1fd01ce1044179804701e2036c19d816104e2337a023c1fd081a0e6420882f301ce1adc023803d025e0804192801b067a053c14b88ef1a0e021c33a809e807b0c8c01e404780ee) (ReplayFast.packedGroup 5 0x8447580a7158200c44678c9909b600cc4798d5901ea02d40958bc10e5d00ce0688045167500c600380170dbe012a011c151067e0dd400380170202001447980eb101a239c0a88031019a041c477804709d201ec475842d1bae191401180c503960874058803302a62a44467861b0e660a7416f8054806701e400b4031800e001447980eb0072054c08f8031048200cc19e86af064204e44674033800e0014479801701e20434081808e806300e40038017000a23cc40686b700a600cc475864513d610cc00480fd161215f4018403381d6061454e8033119e0c84412833d052e19d4247403387aa186c02d8033030d014e078810d0206025a01cc007002e0404075880d11ce1adc2fb8639001200e40288241048e093c19e8321119e0f54558803c80a3280c00b4039802e001c31c80090bee0404075880d11ce1adc078810d169208841918039049e00f446786e9007e1b6c32f8707077a0e3c152800c807f152c3da877702ee292201ec6df062a0f5418e805b0152022201cc0070d6e005c01080fd0a961ed43bb8a49046a1b7c0bb4035806a00e4395818f050e287a01cc36f006b001c001818306ca18ac002803511e500de1ea83d10e662ac424e4027963a2c440138451169201ba01ac037019a005c1b888810c8e1df4501860b0c2218d42fa842d006a23aa01bc8ef0e4500d60538275016e150433b8480805f001c00b858515fe093407b87b4803f19640f4400f8496098c5888a27139a0f64148845105fa00ac65d400d8cbe196a004c58302cd001e00d8009003a001a004c0070016005c53a811b137a0d8450f857b001a003c0f8836d11061ff443e8b510aaa164c50180ab048e093c07d8b39195607840b08af50011003e2008028801b046c4de8a1f00c60032004c7350071001e0058037000e002400f8053022226f4091800f006a0774336806509b22cec05183630ad201d41fc401f806e005c00d803f000e23ac030800b0012210c65580cd03e2007c2a88188803f210c091802f021619142fb8a03048e13a438d85290d72239c18a801f01e205840ad8069092a0914363401f8bee29fc3044007806e00240308843000e014c08889bd0246003c0408035077a07740578137027e0bb445b88cf091e0c5452f88f2800f00241b18037003600fc22f80611086002c0048123000e0334017871b073209f445b801f11e60ce401e401f8d72005c31c8155062a17dc0f888e7101a04b43788c0d003e03cc0af824501f209942498731010602ec3d380510b0e11041c9405183e206841be82cc807b367453b4007801200dc00b801b007e117c0308843001603ec2c2880d0d72))) (q (q (ReplayFast.packedGroup 4 0x18e40074015802a00040038003019a060c3be888100a201dc00b8647022e001c00288f309d21c8c29d81530a2210b40678a910032233a00ac0070006279a009c61b062a081439985a705b62b72004c31507aa081400f8732800300040068585002e2d4c03e80088003000400384f50092005c0b5801c8003001c27a804911ce003400b8001002601f44404013801a000413e800981f607c41bc4001800e13d402480170d6e0034473880d0a0e23ac2c2818300020dc43be88810c8e00245e584df085a0d9445b8005004e23cc0538275006e15040a98013119e120434088248003001c27a8049002e1adc00688e7101a141c475858507321c6c36f837100021df43238aff001203dc2828bcb017e1dd405480250aee00bc10285ab09b60e9c45b849711e50036010800d02e61cac055810711de2a6411f8056801b00840038011004205cc00b800d00a20904125836d067a2b84192832300c600543f1400d802e18e400386b70bee00d40278009004205cc00180f102322e0c5a48a030496091c12783610c56040401e8c55007e1b6c32f800d06da1c1c15280ef10fd008601a80070006005c011862b0166008406683631102191c0288ac1009a2cea010c007000600d4011862b0166203447386b7002e069c06883631102191c0048649012a) (ReplayFast.packedGroup 3 0xc02009c39f002500561cc80130e35002600381f1002e15fc00288f3101a239c06685f7002a006400e88eb00d6010c00488cf06420cf4120805080130e7c004401d89d214e401d81a3048200b200cc00703e2005c2bf800511e6203447380cd01e2043c08e815b02c2207c092805904420e4c0158735003223ac3b380690db603043ae4019885a117c3298539091631442628964802b005c2fb880d11ce001c35b83990e361b7c18a83d500b6081434e8281024a0abc3af875b0726128c21e873c801f000400a801d0032001c0078010803b0454427401980020edc39580ab182a0da4592400f800e000c00b80050052)) (q (ReplayFast.packedGroup 2 0x2efc1de8b050e15004e00381f1002e15fc3238bf3101a033422f804111e601c4079858701ba02fa002c007002e203447381f1000a019c47982bf008223aa004c36d000e000c08580070006239c00080cd001a003c0f886b7002e001447984e90012054c02088eb0086005400988cf06421ba41968d9d0d96) (q (ReplayFast.packedGroup 1 0x165878ae080070024006800f03e2001c0018001002e0334473880d0efa22043238095179615fc00288b7063e29d4068801311d60a64021806d05ea) (ReplayFast.packedGroup 0 0xd800b0002001c0048003035600140088a75002d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2225677 : (runProg 6 (evenMask 217) (s2225677,get4 s2225677 0) p2225677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h26 h28 h44 h58 h60 h64 h90 h92 h118 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u120 (R u118 Z2781 118) 120) 126)
  have u114 := (R u126 (R u120 (R u118 Z2790 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2793 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2794 118) 120) 126)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have good : Claims4 f s2225677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3901 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,Z779,Z1606,(R u57 Z2506 57)⟩,⟨⟨Z247,Z3984,Z247,Z247⟩,Z973,Z1865,(R u120 (R u118 Z2899 118) 120)⟩,⟨⟨(R Z461 u26 26),Z4082,(R Z461 u26 26),(R Z461 u26 26)⟩,Z1199,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3226⟩,⟨Z641,(R Z1469 u157 157),Z2336,Z3500⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3921,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z811,(R u37 (R u1 Z1677 1) 37),(R Z2616 u179 179)⟩,⟨⟨(R u71 Z320 71),(R Z4004 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1013 92),(R u101 Z1898 101),(R u121 Z2936 121)⟩,⟨⟨Z493,Z4105,Z493,Z493⟩,(R u121 (R u90 Z1268 90) 121),(R (R Z2194 u44 44) u171 171),(R u126 Z3294 126)⟩,⟨(R Z676 u142 142),Z1514,(R Z2377 u102 102),Z3609⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3944,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,Z1734,(R u60 Z2656 60)⟩,⟨⟨(R u7 Z343 7),Z4040,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1081,(R u101 (R u71 Z1999 71) 101),(R u57 Z3011 57)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,Z1352,Z2258,Z3325⟩,⟨(R u7 Z720 7),Z1555,Z2414,Z3690⟩⟩,⟨⟨⟨Z155,Z3964,Z155,Z155⟩,Z924,Z1819,Z2819⟩,⟨⟨(R u1 Z405 1),(R Z4059 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4161,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R u92 (R u90 Z1421 90) 92),(R u37 Z2290 37),Z3390⟩,⟨Z759,Z1580,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3907,(R u1 Z15 1),(R u1 Z15 1)⟩,Z794,(R (R Z1627 u28 28) u160 160),(R (R (R Z2562 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z269 u5 5),Z3988,(R Z269 u5 5),(R Z269 u5 5)⟩,Z983,Z1869,(R u57 Z2919 57)⟩,⟨⟨(R u90 Z469 90),Z4087,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u120 Z1217 120),Z2144,(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z651 u69 69),(R Z1473 u157 157),Z2347,Z3519⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),Z2640⟩,⟨⟨(R u71 Z330 71),(R Z4008 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1027,(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨Z499,Z4109,Z499,Z499⟩,(R u121 Z1276 121),Z2211,(R u126 (R u120 Z3304 120) 126)⟩,⟨Z685,(R (R Z1526 u26 26) u62 62),Z2386,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3948,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z876,(R (R Z1761 u102 102) u114 114),Z2663⟩,⟨⟨(R u71 Z365 71),(R Z4044 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1098 u54 54) u150 150),Z2026,(R u57 Z3015 57)⟩,⟨⟨Z540,(R Z4134 u114 114),Z540,Z540⟩,(R (R Z1362 u28 28) u155 155),Z2267,Z3352⟩,⟨(R Z728 u143 143),Z1559,Z2430,Z3703⟩⟩,⟨⟨⟨Z159,Z3968,Z159,Z159⟩,Z938,Z1837,(R Z2830 u56 56)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1169 71),(R u121 Z2093 121),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R u92 Z591 92),(R u92 Z1426 92),(R u101 Z2304 101),Z3424⟩,⟨Z765,Z1586,Z2480,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z802,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2567 u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z304 7),Z3992,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z994 u28 28) u148 148),(R u37 Z1876 37),(R u57 Z2923 57)⟩,⟨⟨Z477,(R Z4091 u114 114),Z477,Z477⟩,(R Z1229 u86 86),(R Z2167 u122 122),Z3258⟩,⟨Z664,Z1496,(R u126 Z2358 126),Z3550⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3929,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u65 Z843 65),Z1724,Z2644⟩,⟨⟨Z334,(R Z4012 u86 86),Z334,Z334⟩,Z1041,(R (R Z1931 u54 54) u166 166),(R u121 Z2944 121)⟩,⟨⟨Z509,Z4116,Z509,Z509⟩,(R u92 (R u90 Z1315 90) 92),Z2220,Z3317⟩,⟨Z703,(R u126 (R u90 Z1533 90) 126),Z2394,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3952,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z885 u26 26),Z1787,Z2683⟩,⟨⟨Z387,Z4051,Z387,Z387⟩,(R (R Z1102 u54 54) u150 150),(R u120 Z2054 120),(R u121 Z3039 121)⟩,⟨⟨Z546,(R Z4141 u114 114),Z546,Z546⟩,(R (R Z1366 u28 28) u155 155),(R Z2274 u124 124),Z3373⟩,⟨(R u71 Z740 71),Z1564,Z2437,Z3745⟩⟩,⟨⟨⟨Z163,Z3972,Z163,Z163⟩,Z947,(R (R Z1843 u44 44) u164 164),Z2850⟩,⟨⟨Z440,Z4070,Z440,Z440⟩,(R u71 Z1175 71),(R u121 Z2106 121),(R u126 (R u118 Z3186 118) 126)⟩,⟨Z605,(R u92 (R u90 Z1434 90) 92),(R u101 Z2313 101),Z3441⟩,⟨Z771,Z1594,Z2486,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3916,(R u65 Z26 65),(R u65 Z26 65)⟩,Z807,Z1656,Z2606⟩,⟨⟨(R u7 Z315 7),(R Z4000 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u92 Z1001 92),(R u37 Z1883 37),(R u57 Z2927 57)⟩,⟨⟨(R u90 Z483 90),Z4101,(R u90 Z483 90),(R u90 Z483 90)⟩,(R u57 Z1251 57),Z2185,Z3262⟩,⟨Z671,Z1500,(R u126 Z2367 126),Z3602⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u65 Z853 65),Z1729,(R u60 Z2649 60)⟩,⟨⟨(R u7 Z339 7),Z4036,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R (R Z1072 u69 69) u86 86) u117 117),(R u37 (R u7 Z1973 7) 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z519,(R Z4120 u114 114),Z519,Z519⟩,(R u92 (R u90 Z1326 90) 92),Z2251,Z3321⟩,⟨(R u7 Z713 7),(R u126 Z1542 126),Z2408,Z3665⟩⟩,⟨⟨⟨Z141,Z3959,Z141,Z141⟩,Z917,Z1813,(R u37 Z2716 37)⟩,⟨⟨(R u1 Z396 1),Z4055,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1139 7),(R Z2059 u102 102),Z3105⟩,⟨⟨Z557,Z4148,Z557,Z557⟩,(R u92 Z1375 92),(R u37 Z2281 37),Z3384⟩,⟨(R u71 Z748 71),Z1569,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3752⟩⟩,⟨⟨⟨Z184,Z3979,Z184,Z184⟩,Z964,Z1849,(R u120 (R u118 Z2889 118) 120)⟩,⟨⟨Z451,Z4074,Z451,Z451⟩,Z1187,Z2124,(R u126 (R u118 Z3204 118) 126)⟩,⟨(R Z625 u5 5),Z1449,Z2325,Z3469⟩,⟨Z775,Z1600,(R u57 Z2493 57),Z3897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3902 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,Z780,Z1608,Z2511⟩,⟨⟨Z261,Z3985,Z261,Z261⟩,Z976,Z1866,(R u120 (R u118 Z2900 118) 120)⟩,⟨⟨(R Z464 u26 26),Z4083,(R Z464 u26 26),(R Z464 u26 26)⟩,(R Z1205 u56 56),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3231⟩,⟨Z644,(R Z1470 u157 157),Z2340,Z3501⟩⟩,⟨⟨⟨Z35,Z3922,Z35,Z35⟩,(R u1 Z814 1),(R u37 (R u1 Z1678 1) 37),(R Z2618 u179 179)⟩,⟨⟨(R u71 Z321 71),(R Z4005 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1019,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R u121 Z2937 121)⟩,⟨⟨Z494,Z4106,Z494,Z494⟩,(R u121 (R u90 Z1270 90) 121),(R (R Z2195 u44 44) u171 171),(R u120 Z3298 120)⟩,⟨(R Z677 u142 142),(R (R Z1522 u26 26) u62 62),Z2382,Z3610⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3945,(R u65 Z70 65),(R u65 Z70 65)⟩,Z865,Z1735,Z2657⟩,⟨⟨(R u7 Z344 7),Z4041,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1087,(R u101 (R u71 Z2000 71) 101),(R u57 Z3012 57)⟩,⟨⟨Z532,Z4131,Z532,Z532⟩,Z1353,Z2260,Z3327⟩,⟨(R u7 Z722 7),Z1556,Z2418,Z3691⟩⟩,⟨⟨⟨Z156,Z3965,Z156,Z156⟩,Z926,Z1822,Z2821⟩,⟨⟨(R Z410 u137 137),Z4060,(R Z410 u137 137),(R Z410 u137 137)⟩,(R Z1151 u151 151),(R u57 Z2076 57),(R u57 Z3124 57)⟩,⟨(R u92 Z582 92),(R u92 (R u90 Z1422 90) 92),(R u37 Z2291 37),Z3413⟩,⟨Z761,Z1581,Z2472,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3908,(R u1 Z16 1),(R u1 Z16 1)⟩,Z797,(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2563 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z270 u5 5),Z3989,(R Z270 u5 5),(R Z270 u5 5)⟩,Z989,Z1870,(R u57 Z2920 57)⟩,⟨⟨Z470,Z4088,Z470,Z470⟩,(R u120 Z1226 120),Z2156,(R (R Z3235 u64 64) u191 191)⟩,⟨Z652,Z1476,Z2351,Z3524⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u1 Z825 1),(R u101 (R u65 Z1704 65) 101),Z2641⟩,⟨⟨(R u71 Z331 71),(R Z4009 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1028,(R u37 Z1910 37),(R u121 Z2941 121)⟩,⟨⟨Z500,Z4113,Z500,Z500⟩,(R u121 Z1277 121),Z2217,(R u126 (R u120 Z3305 120) 126)⟩,⟨Z699,(R u90 Z1527 90),Z2388,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3949,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z877,(R (R Z1763 u102 102) u114 114),(R u60 Z2667 60)⟩,⟨⟨(R u71 Z368 71),Z4045,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1099 u54 54) u150 150),Z2029,(R u121 Z3036 121)⟩,⟨⟨Z541,Z4135,Z541,Z541⟩,(R (R Z1363 u28 28) u155 155),(R Z2270 u124 124),Z3353⟩,⟨(R u71 Z733 71),Z1560,Z2432,Z3704⟩⟩,⟨⟨⟨Z160,Z3969,Z160,Z160⟩,Z940,(R (R Z1839 u44 44) u164 164),(R u120 Z2837 120)⟩,⟨⟨(R u65 Z428 65),Z4067,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R u92 Z592 92),(R u92 Z1428 92),(R u101 Z2307 101),Z3425⟩,⟨Z768,Z1588,Z2482,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z803,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594⟩,⟨⟨(R u7 Z305 7),(R Z3993 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z995 u28 28) u148 148),(R u37 Z1879 37),(R u57 Z2924 57)⟩,⟨⟨(R u90 Z478 90),(R Z4092 u114 114),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1235,(R Z2168 u122 122),Z3259⟩,⟨Z665,Z1497,(R u126 Z2361 126),Z3598⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3930,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u65 Z847 65),Z1726,Z2645⟩,⟨⟨(R u7 Z335 7),(R Z4016 u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1046 u5 5),Z1958,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z512,Z4117,Z512,Z512⟩,(R u92 (R u90 Z1316 90) 92),Z2221,Z3318⟩,⟨Z704,(R u126 Z1536 126),Z2401,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3953,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u90 Z892 90),Z1788,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z389 1),Z4052,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1129,Z2055,(R u121 Z3040 121)⟩,⟨⟨Z547,Z4142,Z547,Z547⟩,(R u92 Z1372 92),(R Z2275 u124 124),Z3375⟩,⟨(R u71 Z742 71),Z1565,Z2439,Z3746⟩⟩,⟨⟨⟨Z164,Z3973,Z164,Z164⟩,Z950,(R (R Z1844 u44 44) u164 164),(R u120 (R u118 Z2886 118) 120)⟩,⟨⟨Z441,Z4071,Z441,Z441⟩,Z1182,Z2112,(R u126 (R u118 Z3192 118) 126)⟩,⟨Z609,(R u92 Z1437 92),(R u101 Z2316 101),Z3443⟩,⟨Z772,Z1595,Z2487,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,Z808,Z1659,Z2607⟩,⟨⟨(R u7 Z316 7),(R Z4001 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u92 Z1004 92),(R u37 Z1885 37),(R u57 Z2928 57)⟩,⟨⟨(R u90 Z485 90),Z4102,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u57 Z1253 57),Z2188,Z3263⟩,⟨(R Z673 u142 142),Z1502,Z2368,Z3603⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z854 65),Z1730,Z2650⟩,⟨⟨(R u7 Z340 7),Z4037,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1073 u69 69) u86 86) u117 117),(R u37 (R u7 Z1974 7) 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z520,(R Z4121 u114 114),Z520,Z520⟩,(R u92 (R u90 Z1328 90) 92),Z2253,Z3322⟩,⟨(R u7 Z714 7),(R u126 (R u90 Z1545 90) 126),Z2409,Z3666⟩⟩,⟨⟨⟨Z152,Z3960,Z152,Z152⟩,Z919,Z1814,(R (R Z2722 u54 54) u181 181)⟩,⟨⟨(R u1 Z398 1),Z4056,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),Z2064,(R u57 Z3116 57)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4152,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,(R u92 Z1376 92),(R u37 Z2284 37),Z3385⟩,⟨(R u71 Z749 71),Z1571,(R (R Z2457 u44 44) u176 176),Z3753⟩⟩,⟨⟨⟨Z186,(R Z3980 u86 86),Z186,Z186⟩,Z966,Z1852,(R u120 Z2893 120)⟩,⟨⟨Z453,Z4078,Z453,Z453⟩,Z1193,Z2126,(R u126 (R Z3207 u122 122) 126)⟩,⟨Z628,Z1452,Z2329,Z3470⟩,⟨Z776,Z1603,(R u57 Z2497 57),Z3898⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3905,(R u1 Z6 1),(R u1 Z6 1)⟩,Z788,Z1609,(R u121 Z2529 121)⟩,⟨⟨Z264,Z3986,Z264,Z264⟩,Z977,Z1867,(R u120 (R u118 Z2901 118) 120)⟩,⟨⟨(R Z465 u26 26),Z4085,(R Z465 u26 26),(R Z465 u26 26)⟩,(R Z1206 u56 56),(R (R Z2142 u58 58) u170 170),(R (R Z3232 u64 64) u191 191)⟩,⟨(R Z646 u69 69),(R Z1471 u157 157),Z2342,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3923,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u1 Z817 1),(R u101 (R u65 Z1692 65) 101),(R Z2619 u179 179)⟩,⟨⟨(R u71 Z327 71),(R Z4006 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1023,(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨Z496,Z4107,Z496,Z496⟩,(R u121 (R u90 Z1271 90) 121),Z2198,(R u120 Z3299 120)⟩,⟨(R Z678 u142 142),(R (R Z1523 u26 26) u62 62),Z2383,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3946,(R u65 Z71 65),(R u65 Z71 65)⟩,Z868,Z1737,(R u60 Z2661 60)⟩,⟨⟨(R Z360 u136 136),Z4042,(R Z360 u136 136),(R Z360 u136 136)⟩,Z1088,Z2011,(R u57 Z3013 57)⟩,⟨⟨Z535,Z4132,Z535,Z535⟩,Z1355,Z2262,Z3328⟩,⟨(R u7 Z723 7),Z1557,Z2420,Z3696⟩⟩,⟨⟨⟨Z157,Z3966,Z157,Z157⟩,Z932,Z1825,Z2824⟩,⟨⟨(R u65 Z415 65),Z4064,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1161 71),(R u57 Z2080 57),(R u126 (R u121 Z3132 121) 126)⟩,⟨Z587,(R u92 (R u90 Z1423 90) 92),(R u37 Z2294 37),Z3415⟩,⟨Z762,Z1582,Z2474,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z799,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R (R (R Z296 u69 69) u86 86) u102 102),Z3990,(R (R (R Z296 u69 69) u86 86) u102 102),(R (R (R Z296 u69 69) u86 86) u102 102)⟩,(R (R Z991 u28 28) u148 148),(R u37 Z1873 37),(R u57 Z2921 57)⟩,⟨⟨(R u90 Z472 90),Z4089,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u120 Z1227 120),(R Z2164 u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨Z653,Z1494,(R Z2353 u62 62),Z3545⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3927 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z833 u145 145),Z1712,Z2642⟩,⟨⟨(R u71 Z332 71),(R Z4010 u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1030,(R u37 Z1912 37),(R u121 Z2942 121)⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,(R u121 Z1279 121),Z2218,(R u126 Z3306 126)⟩,⟨Z701,(R u126 Z1530 126),Z2389,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3950,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z880,Z1765,(R u120 Z2679 120)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1100 u54 54) u150 150),(R Z2034 u56 56),(R u121 Z3037 121)⟩,⟨⟨Z544,Z4139,Z544,Z544⟩,(R (R Z1364 u28 28) u155 155),(R Z2272 u124 124),Z3359⟩,⟨(R u71 Z736 71),Z1562,Z2434,Z3742⟩⟩,⟨⟨⟨Z161,Z3970,Z161,Z161⟩,Z942,(R (R Z1840 u44 44) u164 164),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z431 65),Z4068,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1172 71),(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨Z594,(R u92 (R u90 Z1431 90) 92),(R u101 Z2310 101),Z3427⟩,⟨Z769,Z1589,Z2484,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z804,(R u92 Z1633 92),Z2601⟩,⟨⟨(R u7 Z306 7),Z3994,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z996 u28 28) u148 148),(R u37 Z1880 37),(R u57 Z2925 57)⟩,⟨⟨Z479,Z4093,Z479,Z479⟩,(R u57 Z1248 57),(R Z2169 u122 122),Z3260⟩,⟨Z667,Z1498,Z2362,Z3599⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3937,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u65 Z849 65),Z1727,Z2646⟩,⟨⟨(R u7 Z336 7),Z4034,(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1047 u5 5),(R u37 (R u7 Z1962 7) 37),Z2999⟩,⟨⟨Z514,Z4118,Z514,Z514⟩,(R u92 (R u90 Z1317 90) 92),Z2222,Z3319⟩,⟨Z705,(R u90 Z1538 90),Z2404,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3954 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u90 Z904 90),Z1791,(R u37 Z2712 37)⟩,⟨⟨(R u1 Z392 1),Z4053,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1135 7),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨⟨Z548,Z4146,Z548,Z548⟩,(R u92 Z1373 92),Z2276,Z3380⟩,⟨(R u71 Z745 71),Z1566,Z2444,Z3749⟩⟩,⟨⟨⟨Z182,(R Z3974 u114 114),Z182,Z182⟩,Z952,Z1845,(R u120 (R u118 Z2887 118) 120)⟩,⟨⟨Z444,Z4072,Z444,Z444⟩,Z1183,Z2117,(R u126 (R u118 Z3198 118) 126)⟩,⟨(R Z621 u5 5),(R (R u92 Z1445 92) u124 124),(R u101 Z2317 101),Z3445⟩,⟨Z773,Z1597,Z2488,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3919,(R u65 Z32 65),(R u65 Z32 65)⟩,Z809,(R u37 (R u1 Z1666 1) 37),Z2613⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4002 u86 86),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1005 92),(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u90 Z486 90),Z4103,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u57 Z1254 57),(R (R Z2191 u44 44) u171 171),(R u126 (R u120 Z3292 120) 126)⟩,⟨(R Z674 u142 142),Z1503,(R u126 Z2371 126),Z3604⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3941 u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z856 65),Z1731,Z2651⟩,⟨⟨(R u7 Z341 7),Z4038,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1077,(R u101 (R u71 Z1988 71) 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z523,Z4122,Z523,Z523⟩,(R (R u90 Z1339 90) u122 122),Z2254,Z3323⟩,⟨(R u7 Z716 7),Z1553,Z2411,Z3670⟩⟩,⟨⟨⟨Z153,(R Z3961 u86 86),Z153,Z153⟩,Z921,Z1817,Z2806⟩,⟨⟨(R u1 Z401 1),Z4057,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R u57 Z3117 57)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z4153 u114 114),(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,(R u92 Z1377 92),(R u37 Z2285 37),Z3386⟩,⟨(R u71 Z751 71),Z1572,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3754⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,Z970,Z1853,(R u120 (R u118 Z2896 118) 120)⟩,⟨⟨Z455,Z4079,Z455,Z455⟩,Z1194,Z2135,Z3211⟩,⟨Z631,Z1461,Z2330,Z3472⟩,⟨Z777,Z1604,(R u57 Z2499 57),Z3899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3906,(R u1 Z10 1),(R u1 Z10 1)⟩,Z791,Z1614,(R (R Z2537 u114 114) u117 117)⟩,⟨⟨Z267,Z3987,Z267,Z267⟩,Z982,Z1868,(R u120 Z2910 120)⟩,⟨⟨Z467,Z4086,Z467,Z467⟩,(R u120 Z1215 120),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3233 u64 64) u191 191)⟩,⟨(R Z647 u69 69),(R Z1472 u157 157),Z2344,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u1 Z821 1),(R u101 (R u65 Z1698 65) 101),Z2623⟩,⟨⟨(R u71 Z328 71),(R Z4007 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1025,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨Z497,(R Z4108 u114 114),Z497,Z497⟩,(R u121 Z1274 121),Z2201,Z3300⟩,⟨Z681,(R (R Z1525 u26 26) u62 62),Z2385,Z3632⟩⟩,⟨⟨⟨Z88,Z3947,Z88,Z88⟩,Z871,Z1753,(R u60 Z2662 60)⟩,⟨⟨(R u71 Z362 71),Z4043,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1093,Z2022,(R u57 Z3014 57)⟩,⟨⟨Z538,Z4133,Z538,Z538⟩,Z1358,Z2264,Z3351⟩,⟨(R u7 Z725 7),Z1558,Z2421,Z3701⟩⟩,⟨⟨⟨Z158,Z3967,Z158,Z158⟩,Z935,Z1831,(R Z2829 u56 56)⟩,⟨⟨(R u65 Z418 65),Z4065,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1167 71),Z2086,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R u92 Z588 92),(R u92 Z1425 92),(R Z2299 u173 173),Z3417⟩,⟨Z764,Z1583,Z2479,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z800,(R (R Z1630 u64 64) u160 160),(R (R (R Z2566 u54 54) u58 58) u178 178)⟩,⟨⟨(R (R (R Z298 u69 69) u86 86) u102 102),Z3991,(R (R (R Z298 u69 69) u86 86) u102 102),(R (R (R Z298 u69 69) u86 86) u102 102)⟩,(R (R Z992 u28 28) u148 148),(R u37 Z1874 37),(R u57 Z2922 57)⟩,⟨⟨(R u90 Z476 90),Z4090,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u120 Z1228 120),(R Z2166 u122 122),Z3255⟩,⟨Z663,Z1495,(R Z2354 u62 62),Z3548⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3928 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z840 65),Z1723,Z2643⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4011 u86 86) u114 114),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1032,(R u37 Z1914 37),(R u121 Z2943 121)⟩,⟨⟨Z505,Z4115,Z505,Z505⟩,(R u121 Z1280 121),Z2219,(R u120 Z3310 120)⟩,⟨Z702,(R u90 Z1532 90),Z2392,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3951,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z883,Z1773,(R u120 Z2680 120)⟩,⟨⟨Z386,Z4050,Z386,Z386⟩,(R (R Z1101 u54 54) u150 150),(R Z2035 u56 56),(R u121 Z3038 121)⟩,⟨⟨Z545,Z4140,Z545,Z545⟩,(R (R Z1365 u28 28) u155 155),(R Z2273 u124 124),Z3372⟩,⟨(R u71 Z739 71),Z1563,Z2435,Z3743⟩⟩,⟨⟨⟨Z162,Z3971,Z162,Z162⟩,Z943,(R (R Z1842 u44 44) u164 164),(R u120 Z2841 120)⟩,⟨⟨Z436,Z4069,Z436,Z436⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨Z599,(R u92 (R u90 Z1432 90) 92),(R u101 Z2311 101),Z3430⟩,⟨Z770,Z1592,Z2485,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3915,(R u65 Z25 65),(R u65 Z25 65)⟩,Z805,(R u92 Z1639 92),Z2604⟩,⟨⟨(R u7 Z314 7),Z3998,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u92 Z998 92),(R u37 Z1882 37),(R u57 Z2926 57)⟩,⟨⟨(R u90 Z482 90),Z4094,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u57 Z1250 57),Z2170,Z3261⟩,⟨Z668,Z1499,(R u126 Z2365 126),Z3601⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3938,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u65 Z851 65),Z1728,Z2647⟩,⟨⟨(R u7 Z338 7),Z4035,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1049 u5 5),(R u37 (R u7 Z1971 7) 37),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z515,Z4119,Z515,Z515⟩,(R u92 (R u90 Z1325 90) 92),Z2250,Z3320⟩,⟨(R u7 Z710 7),(R u126 (R u90 Z1539 90) 126),Z2406,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z913 u86 86) u114 114),Z1799,(R u37 Z2714 37)⟩,⟨⟨(R u1 Z395 1),Z4054,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1137 7),(R u120 Z2057 120),(R Z3050 u124 124)⟩,⟨⟨Z551,(R Z4147 u114 114),Z551,Z551⟩,(R u92 Z1374 92),(R u37 Z2278 37),Z3382⟩,⟨(R u71 Z746 71),Z1568,Z2450,Z3750⟩⟩,⟨⟨⟨Z183,Z3975,Z183,Z183⟩,Z958,Z1846,(R u120 (R u118 Z2888 118) 120)⟩,⟨⟨Z447,(R Z4073 u114 114),Z447,Z447⟩,Z1184,Z2122,(R u126 (R u118 Z3199 118) 126)⟩,⟨(R Z623 u5 5),Z1447,(R u101 Z2320 101),Z3446⟩,⟨Z774,Z1598,(R u57 Z2490 57),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3920,(R u65 Z33 65),(R u65 Z33 65)⟩,Z810,(R u37 (R u1 Z1672 1) 37),(R Z2615 u179 179)⟩,⟨⟨(R u71 Z319 71),(R Z4003 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 Z1010 92),(R u101 Z1895 101),(R u121 Z2935 121)⟩,⟨⟨Z488,Z4104,Z488,Z488⟩,(R u121 (R u90 Z1265 90) 121),(R (R Z2193 u44 44) u171 171),(R u126 Z3293 126)⟩,⟨(R Z675 u142 142),Z1508,(R u126 Z2374 126),Z3608⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3943,(R u65 Z67 65),(R u65 Z67 65)⟩,Z859,Z1732,(R u60 Z2655 60)⟩,⟨⟨(R u7 Z342 7),Z4039,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1078,(R u101 (R u71 Z1997 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z526,Z4123,Z526,Z526⟩,Z1341,Z2256,Z3324⟩,⟨(R u7 Z719 7),Z1554,Z2412,Z3689⟩⟩,⟨⟨⟨Z154,Z3963,Z154,Z154⟩,Z922,Z1818,Z2817⟩,⟨⟨(R u1 Z402 1),Z4058,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R Z4157 u114 114),(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1393,(R u37 Z2287 37),Z3388⟩,⟨Z758,Z1577,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3756⟩⟩,⟨⟨⟨Z188,Z3983,Z188,Z188⟩,Z971,Z1858,(R u120 (R u118 Z2898 118) 120)⟩,⟨⟨Z458,Z4080,Z458,Z458⟩,Z1196,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3225⟩,⟨Z635,(R Z1468 u157 157),Z2333,Z3495⟩,⟨Z778,Z1605,(R u57 Z2503 57),Z3900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2225677 ok2225677)
