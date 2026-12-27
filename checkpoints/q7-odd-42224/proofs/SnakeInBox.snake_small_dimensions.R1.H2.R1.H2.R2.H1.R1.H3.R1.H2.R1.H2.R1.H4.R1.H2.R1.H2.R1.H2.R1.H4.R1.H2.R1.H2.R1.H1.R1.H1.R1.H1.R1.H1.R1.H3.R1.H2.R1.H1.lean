import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15033171975) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56627600613411) (lf 14027432133) (lf 140203907735727)) (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 103367511432038939215151174) (lf 1153061709118554334)) (node (node (lf 100615985504407) (lf 15033172035) (lf 100615985504407) (lf 100615985504407)) (lf 1414164371814629402) (lf 140202833862875) (lf 3309867)) (node (lf 10671579287) (lf 46734412128261) (lf 1071984270166769830) (lf 3490145))) (node (node (node (lf 4630618117) (lf 102264782405656) (lf 4630618117) (lf 4630618117)) (lf 8486285992611741450374) (lf 1958095) (lf 974899)) (node (node (lf 11879456905) (lf 17047060606) (lf 11879456905) (lf 11879456905)) (lf 106114751783081) (lf 53332287332425) (lf 3162371)) (node (node (lf 31337759285257) (lf 125357748158536) (lf 31337759285257) (lf 31337759285257)) (lf 35738356244511) (lf 141302345490653) (lf 3350935)) (node (lf 53330676293649) (lf 56630687899719) (lf 128108608430249) (lf 3211631))) (node (node (node (lf 1237127) (lf 100066027552796) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 5839167571) (lf 7986798647)) (node (node (lf 46731190509587) (lf 105565599039546) (lf 46731190509587) (lf 46731190509587)) (lf 1499315) (lf 53332555817045) (lf 3178765)) (node (node (lf 87971199090824) (lf 1966287) (lf 87971199090824) (lf 87971199090824)) (lf 140200551866543) (lf 15772459235) (lf 3539273)) (node (lf 2885984291) (lf 99135754527527676485861384) (lf 7449976939) (lf 3441021))) (node (node (node (lf 110512261177481) (lf 11544100904) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 12544182333624451366932) (lf 25502253148)) (node (node (lf 10537312389) (lf 109964048269376) (lf 10537312389) (lf 10537312389)) (lf 93696104730989123407757334) (lf 123709890863261) (lf 3424537)) (node (node (lf 10805813403) (lf 139652339056726) (lf 10805813403) (lf 10805813403)) (lf 141300197744817) (lf 1062977070778040484) (lf 3408215)) (node (lf 125905424130211) (lf 1695949) (lf 132507057873069) (lf 11275395112)))) (node (node (node (node (lf 1597573) (lf 15435874311) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 15906480325) (lf 132507192107241)) (node (node (lf 1433759) (lf 1409091) (lf 1433759) (lf 1433759)) (lf 12819243183) (lf 103367511432038389123694614) (lf 1148555359906676926)) (node (node (lf 118209782145171) (lf 15436636262) (lf 118209782145171) (lf 118209782145171)) (lf 16845889723) (lf 140202699612375) (lf 3244337)) (node (lf 14966841503) (lf 117111747322053) (lf 57731273498665) (lf 3391845))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (lf 31338833174565) (lf 12396576851988690042896) (lf 1666396739890462770)) (node (node (lf 7674638256168252833928) (lf 13087719478) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030833321) (lf 12691792317210438565960) (lf 3227907)) (node (node (lf 84628054252196339615170568) (lf 139651399532616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 69823350956087) (lf 141302345375905) (lf 3506497)) (node (lf 106113677910169) (lf 7896134315035445444742) (lf 136904835899593) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 13087506460) (lf 22541666164741) (lf 22541666164741)) (lf 1044931881915957412) (lf 5839151123) (lf 2097401)) (node (node (lf 46731190509573) (lf 12482895930) (lf 46731190509573) (lf 46731190509573)) (lf 12550856883) (lf 6510321749) (lf 3211535)) (node (node (lf 50031738724379) (lf 17047347326) (lf 50031738724379) (lf 50031738724379)) (lf 7084410014100092207262) (lf 15772442787) (lf 3260747)) (node (lf 12013838499) (lf 128106595147913) (lf 7449960491) (lf 3359103))) (node (node (node (lf 7379454317793767399558) (lf 11274838056) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1053944579064422562) (lf 117112149942421) (lf 1720444884563640414)) (node (node (lf 1237015) (lf 117660629778496) (lf 1237015) (lf 1237015)) (lf 104465887019174) (lf 53332690034775) (lf 3277083)) (node (node (lf 1302559) (lf 16644833376) (lf 1302559) (lf 1302559)) (lf 581699) (lf 1892455) (lf 3539287)) (node (lf 11611218085) (lf 1794255) (lf 132507057627309) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 2031623) (lf 1597587) (lf 1597587)) (lf 127004935774371) (lf 1695823) (lf 9445818464107210014928)) (node (node (lf 5435957261) (lf 1695916) (lf 5435957261) (lf 5435957261)) (lf 16040452263) (lf 122060220711062) (lf 141304358904033)) (node (node (lf 7896026205551422750854) (lf 2031811) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550774941) (lf 9371950412022486253726) (lf 3473719)) (node (lf 35736342749209) (lf 125907571875973) (lf 136904835916005) (lf 3539301))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (lf 57728186064937) (lf 132505178579089) (lf 1859795)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (lf 132503030800529) (lf 6376087579) (lf 3326211)) (node (node (lf 84122774184073) (lf 14362992726) (lf 84122774184073) (lf 84122774184073)) (lf 69823216705591) (lf 9445746397716005126304) (lf 3227973)) (node (lf 123705863938193) (lf 44535120453701) (lf 136905372803241) (lf 3539315))) (node (node (node (lf 40134926082057) (lf 116558702215196) (lf 40134926082057) (lf 40134926082057)) (lf 1044931881915941000) (lf 14698602707) (lf 17114816699)) (node (node (lf 10537312403) (lf 123157785346106) (lf 10537312403) (lf 10537312403)) (lf 1466533) (lf 6241820749) (lf 3326223)) (node (node (lf 981886983952621714) (lf 16107864148) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806208975238511067168) (lf 13134568226422340206660) (lf 3342673)) (node (lf 15235113123) (lf 1044945627757707400) (lf 16040943787) (lf 3473791))) (node (node (node (lf 112709673787525) (lf 13892911144) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 117112082825364) (lf 141304358985951)) (node (node (lf 47830836387863) (lf 16107700288) (lf 47830836387863) (lf 47830836387863)) (lf 855784546461073558) (lf 53332690001951) (lf 3178785)) (node (node (lf 2080595991) (lf 16644866148) (lf 2080595991) (lf 2080595991)) (lf 1728707) (lf 108203214755541699262988326) (lf 3211615)) (node (lf 125905424130181) (lf 1925339) (lf 1957999) (lf 12886007872)))) (node (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (lf 100617059360931) (lf 909391) (lf 9445818464106941382832)) (node (node (lf 5436219409) (lf 15302230116) (lf 5436219409) (lf 5436219409)) (lf 35737416572945) (lf 48934106603545) (lf 141303419248833)) (node (node (lf 18143619768329) (lf 13893173320) (lf 18143619768329) (lf 18143619768329)) (lf 105565599924380) (lf 12986944728738600517664) (lf 3309881)) (node (lf 35736342732817) (lf 7822338331541218279556) (lf 132506789404873) (lf 3457383))) (node (node (node (lf 188423) (lf 16644243480) (lf 188423) (lf 188423)) (lf 89464347826477860678565896) (lf 132506252353681) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405347) (lf 16846151899) (lf 3514795)) (node (node (lf 720660063086346376) (lf 15302516836) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200686117047) (lf 7181475939) (lf 3375433)) (node (lf 8265006124671624773784) (lf 99135754527527676485877828) (lf 9150666052579048063144) (lf 3219847))) (node (node (node (lf 110511187370117) (lf 126454307012636) (lf 110511187370117) (lf 110511187370117)) (lf 58827831861283) (lf 46734814781461) (lf 25502253148)) (node (node (lf 117108525703317) (lf 16644522042) (lf 117108525703317) (lf 117108525703317)) (lf 93694038668630720082395158) (lf 123709890978005) (lf 3277079)) (node (node (lf 10478164982626875818004) (lf 125358687682646) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 11806208975238511067168) (lf 13134568226422339960868) (lf 3473749)) (node (lf 55528088969221) (lf 745551) (lf 7315742821) (lf 10201653272))) (node (node (node (lf 647185) (lf 125355600674856) (lf 647185) (lf 647185)) (lf 3288719399) (lf 52232775721031) (lf 140204578824415)) (node (node (lf 84023517438318590189256710) (lf 13423370312) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35737953443865) (lf 69825364418591) (lf 3424553)) (node (node (lf 6375596055) (lf 139653412798566) (lf 6375596055) (lf 6375596055)) (lf 55530505183301) (lf 128108608413863) (lf 3375457)) (node (lf 15369281669) (lf 6241787981) (lf 13503584176538449985582) (lf 1695751))))) (node (node (node (node (node (lf 1106053) (lf 15033491552) (lf 1106053) (lf 1106053)) (lf 30239724216359) (lf 14832771277) (lf 140203773485287)) (node (node (lf 1433745) (lf 12215222326) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 103367511432038939215151126) (lf 1153061709118554302)) (node (node (lf 118208171548823) (lf 15033983072) (lf 118208171548823) (lf 118208171548823)) (lf 1414164371814563866) (lf 140202833862871) (lf 3326251)) (node (lf 12819095707) (lf 55531042021381) (lf 1071983720075411622) (lf 3514795))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (lf 8486322024707295297670) (lf 1712209) (lf 811091)) (node (node (lf 14026940553) (lf 102266795671606) (lf 14026940553) (lf 14026940553)) (lf 132503030849705) (lf 53332287332377) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 126457259802696) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 69823350956091) (lf 141302345490593) (lf 3375425)) (node (lf 87046200935750735069642768) (lf 98530627489893313900199942) (lf 136905372803301) (lf 3285391))) (node (node (node (lf 1368199) (lf 102265050841116) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 6107603027) (lf 7986667575)) (node (node (lf 15944596496389) (lf 12482797626) (lf 15944596496389) (lf 15944596496389)) (lf 1532083) (lf 6510321755) (lf 3195149)) (node (node (lf 1269787) (lf 2031695) (lf 1269787) (lf 1269787)) (lf 140200551866527) (lf 15369789603) (lf 3162443)) (node (lf 3422904355) (lf 128106595147973) (lf 7315742819) (lf 3473789))) (node (node (node (lf 110512261243017) (lf 100066832859176) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 12544200348022960848916) (lf 2089087)) (node (node (lf 14295474325) (lf 12885549120) (lf 14295474325) (lf 14295474325)) (lf 93696104730988573316399126) (lf 121510330736797) (lf 3473689)) (node (node (lf 14832345243) (lf 125359358771296) (lf 14832345243) (lf 14832345243)) (lf 17248559265) (lf 1044961022799544484) (lf 3424599)) (node (lf 11611185315) (lf 1679555) (lf 130307900350637) (lf 1409031)))) (node (node (node (node (lf 1204359) (lf 15436144742) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 13758931085) (lf 141303419363565)) (node (node (lf 927837191354318982) (lf 1597612) (lf 927837191354318982) (lf 927837191354318982)) (lf 11745452199) (lf 122060220809414) (lf 141304358969585)) (node (node (lf 118209782210711) (lf 1966147) (lf 118209782210711) (lf 118209782210711)) (lf 9224227823600260169882) (lf 140202699579551) (lf 3359031)) (node (lf 1318945) (lf 112713432342661) (lf 57731273269289) (lf 3424613))) (node (node (node (lf 11074084997) (lf 10201194520) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 12691792317210438467608) (lf 3252619)) (node (node (lf 84628054252200188107210760) (lf 14227767375) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 69823350956079) (lf 1153045214564942032) (lf 3522881)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 136904835899561) (lf 3359091))) (node (node (node (lf 40133852209157) (lf 109961632350236) (lf 40133852209157) (lf 40133852209157)) (lf 8560081976655523119240) (lf 14430150867) (lf 2040040)) (node (node (lf 10182728842672787832836) (lf 13893058618) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12282388643) (lf 53332555767837) (lf 3244303)) (node (node (lf 10404368998033204142098) (lf 117661971955796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9371810785588751483038) (lf 8634112179769926238370) (lf 3293515)) (node (lf 15235063971) (lf 128106595131529) (lf 16040960235) (lf 3383707))) (node (node (node (lf 1155085) (lf 13087604776) (lf 1155085) (lf 1155085)) (lf 11879686315) (lf 121510330671253) (lf 1720444884563640382)) (node (node (lf 30238247673875) (lf 123158187999296) (lf 30238247673875) (lf 30238247673875)) (lf 104465887019158) (lf 69825498701915) (lf 3326235)) (node (node (lf 2214846491) (lf 139653010145376) (lf 2214846491) (lf 2214846491)) (lf 680003) (lf 56631493189671) (lf 3211609)) (node (lf 95119098552453) (lf 1925327) (lf 130307497500845) (lf 12482723847)))) (node (node (node (node (lf 1597603) (lf 2031751) (lf 1597603) (lf 1597603)) (lf 100617059377319) (lf 663631) (lf 9445818464107210014896)) (node (node (lf 3288473609) (lf 14228488276) (lf 3288473609) (lf 3288473609)) (lf 16040583343) (lf 999917328870719638) (lf 141303956250849)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 1581229) (lf 1843297) (lf 3506487)) (node (lf 53330676293663) (lf 125908377247941) (lf 128108608659657) (lf 3359079))) (node (node (node (lf 13221666949) (lf 125354526933016) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678582308) (lf 132506252353737) (lf 1859763)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 14967087323) (lf 3350935)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 69823216705567) (lf 1153045214564843680) (lf 3211591)) (node (lf 106113677861009) (lf 57729796874311) (lf 132506789159081) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 117658213859356) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1400875) (lf 14430134419) (lf 16846250171)) (node (node (lf 14295408787) (lf 125356808634426) (lf 14295408787) (lf 14295408787)) (lf 1351829) (lf 6241820701) (lf 3277077)) (node (node (lf 1286173) (lf 16644735060) (lf 1286173) (lf 1286173)) (lf 1441187619047669808) (lf 13134568226422340206628) (lf 3375445)) (node (lf 8338730055520019054755) (lf 1044949476249747592) (lf 15772442795) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 116559507521576) (lf 112710479126669) (lf 112710479126669)) (lf 15906218149) (lf 990909030104334484) (lf 141304358985919)) (node (node (lf 47832447000599) (lf 16644571200) (lf 47832447000599) (lf 47832447000599)) (lf 35737953558569) (lf 69825498701855) (lf 3178789)) (node (node (lf 4228112411) (lf 139653278580836) (lf 4228112411) (lf 4228112411)) (lf 1859779) (lf 108203214782563847118569510) (lf 3277151)) (node (lf 11611185285) (lf 1053962173398220994) (lf 69826438324327) (lf 1597575)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 127005875298467) (lf 1712335) (lf 9445818463007429755056)) (node (node (lf 9731940489) (lf 15436447846) (lf 9731940489) (lf 9731940489)) (lf 1369121227842846736) (lf 53332287348809) (lf 1157564758855778496)) (node (node (lf 31338296188951) (lf 116561655005256) (lf 31338296188951) (lf 31338296188951)) (lf 1564735) (lf 12986944728738600452128) (lf 3359035)) (node (lf 53330676293661) (lf 8412634141899923931268) (lf 132506789404841) (lf 3506535))) (node (node (node (lf 319495) (lf 139648178307096) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 8265082710607389065360) (lf 8523800663)) (node (node (lf 1220629) (lf 16107618358) (lf 1220629) (lf 1220629)) (lf 3691405331) (lf 14698569883) (lf 3547567)) (node (node (lf 87971199107220) (lf 15435874383) (lf 87971199107220) (lf 87971199107220)) (lf 105015911309487) (lf 6778806307) (lf 3424585)) (node (lf 8265006124671624773776) (lf 99135164195684672269221896) (lf 8855486620552901755048) (lf 3375485))) (node (node (node (lf 110512261111941) (lf 16107405340) (lf 110512261111941) (lf 110512261111941)) (lf 1342130966160039970) (lf 51132995510293) (lf 3113068)) (node (node (lf 10268876933) (lf 139650460008506) (lf 10268876933) (lf 10268876933)) (lf 93696104730989123407855654) (lf 121510733455517) (lf 3326231)) (node (node (lf 10478164982626875817996) (lf 126458199326806) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 1441187618644951072) (lf 125909316706469) (lf 3490133)) (node (lf 10773348921001831055364) (lf 876623) (lf 7315693645) (lf 10469212167))) (node (node (node (lf 647199) (lf 126455112319016) (lf 647199) (lf 647199)) (lf 4228259887) (lf 52232775720983) (lf 140204578824383)) (node (node (lf 84023517546408279781031942) (lf 1695811) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1405154423445192728) (lf 105784551419033653416149022) (lf 3457321)) (node (node (lf 10805829783) (lf 2031856) (lf 10805829783) (lf 10805829783)) (lf 55531042054213) (lf 1071984270166999238) (lf 3408225)) (node (lf 8412490009117514285188) (lf 7315529805) (lf 132507192090855) (lf 1695879))))) (node (node (node (node (node (lf 1204357) (lf 15301640199) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 1302663) (lf 12483657786) (lf 1302663) (lf 1302663)) (lf 91277957943850287122169894) (lf 103367511405016791359471638) (lf 1153061709118423230)) (node (node (lf 118209782161559) (lf 15301640259) (lf 118209782161559) (lf 118209782161559)) (lf 1414162721943142426) (lf 123710025162911) (lf 3506479)) (node (lf 12819095703) (lf 97926090784102505085681668) (lf 1908841) (lf 3539297))) (node (node (node (lf 4630683653) (lf 10201096216) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 53331750395977) (lf 811059)) (node (node (lf 11879587985) (lf 105565330604086) (lf 11879587985) (lf 11879587985)) (lf 106114751766697) (lf 48933972287513) (lf 3195139)) (node (node (lf 84628054144109948558278664) (lf 16107765832) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738356211759) (lf 123709890896033) (lf 3408193)) (node (lf 88521357631641) (lf 98531217821735768159698950) (lf 132506789388489) (lf 3309935))) (node (node (node (lf 1630343) (lf 105563585773596) (lf 1630343) (lf 1630343)) (lf 128104447385737) (lf 5704933395) (lf 17181909224)) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (lf 1466531) (lf 6241869909) (lf 3244301)) (node (node (lf 32437673631771) (lf 2031823) (lf 32437673631771) (lf 32437673631771)) (lf 140200551833775) (lf 15772475619) (lf 3195211)) (node (lf 11208532131) (lf 110514274869385) (lf 7315742763) (lf 3506557))) (node (node (node (lf 7379382255801213173892) (lf 102265856147496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837765199746654370) (lf 12544200349672429617172) (lf 69826975096895)) (node (node (lf 14295408773) (lf 13893107776) (lf 14295408773) (lf 14295408773)) (lf 105015642742935) (lf 1008927827197264028) (lf 3490073)) (node (node (lf 14832378013) (lf 126458870415456) (lf 14832378013) (lf 14832378013)) (lf 1153027620231053472) (lf 1062975421309026468) (lf 3473751)) (node (lf 125905692565667) (lf 1794253) (lf 132507057823949) (lf 1409159)))) (node (node (node (node (lf 1335431) (lf 1966087) (lf 1335431) (lf 1335431)) (lf 88859811120685952352403462) (lf 15906611405) (lf 141303419363561)) (node (node (lf 1187857) (lf 13423181896) (lf 1187857) (lf 1187857)) (lf 12819226795) (lf 122060220809366) (lf 141304358969569)) (node (node (lf 6715326495144419672198) (lf 1966275) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1532077) (lf 8265145767599913156766) (lf 3408183)) (node (lf 18144022470681) (lf 125908377215173) (lf 57731139051561) (lf 3457381))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 31339370061863) (lf 123709085556937) (lf 2056403)) (node (node (lf 1812111379) (lf 12214460470) (lf 1812111379) (lf 1812111379)) (lf 132503030833297) (lf 1794139) (lf 3260675)) (node (node (lf 84628054252200188107194376) (lf 14228774996) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 69823350956063) (lf 1013431976714698912) (lf 3547567)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 128108474212521) (lf 3391859))) (node (node (node (lf 40133852274697) (lf 10469629980) (lf 40133852274697) (lf 40133852274697)) (lf 1044928033423917192) (lf 14698586323) (lf 17114816747)) (node (node (lf 10268876947) (lf 116560715481146) (lf 10268876947) (lf 10268876947)) (lf 12282388627) (lf 6510321741) (lf 3260687)) (node (node (lf 10404369013426501148690) (lf 123159530176596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581121) (lf 1876069) (lf 3342667)) (node (lf 11476983971) (lf 1044949476249747652) (lf 16040943843) (lf 3408255))) (node (node (node (lf 42333143932933) (lf 109962437656616) (lf 42333143932933) (lf 42333143932933)) (lf 11879686309) (lf 120960574963908) (lf 1720444884563509310)) (node (node (lf 47830433718291) (lf 125357211287616) (lf 47830433718291) (lf 47830433718291)) (lf 100617260679318) (lf 53332690034719) (lf 3391773)) (node (node (lf 4228128799) (lf 126459138850916) (lf 4228128799) (lf 4228128799)) (lf 1614019) (lf 108203214782563847118798918) (lf 3227993)) (node (lf 11342749829) (lf 1794243) (lf 1080994218402152620) (lf 12483354682)))) (node (node (node (node (lf 873787397950718084) (lf 17046683655) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005338443943) (lf 647239) (lf 8892402629997261095088)) (node (node (lf 5435957257) (lf 14362706006) (lf 5435957257) (lf 5435957257)) (lf 1450033) (lf 53332287348821) (lf 141303956250817)) (node (node (lf 18143619768341) (lf 17047249022) (lf 18143619768341) (lf 18143619768341)) (lf 1581213) (lf 53332690018337) (lf 3522871)) (node (lf 35736342732825) (lf 117111747289221) (lf 128108608659625) (lf 3408231))) (node (node (node (lf 13221798021) (lf 126454038577176) (lf 13221798021) (lf 13221798021)) (lf 89464347826474012186542088) (lf 123709085524113) (lf 1728691)) (node (node (lf 14161207443) (lf 123157516910646) (lf 14161207443) (lf 14161207443)) (lf 1466419) (lf 16846135515) (lf 3449251)) (node (node (lf 88520954912905) (lf 15034081376) (lf 88520954912905) (lf 88520954912905)) (lf 106115691372719) (lf 1153045214430625952) (lf 3227975)) (node (lf 123705863905425) (lf 44535120437257) (lf 136904835670185) (lf 3449251))) (node (node (node (lf 92918464454789) (lf 123155772080156) (lf 92918464454789) (lf 92918464454789)) (lf 32438747488291) (lf 8043744303020015894674) (lf 16846119099)) (node (node (lf 86321931657349) (lf 126456320278586) (lf 86321931657349) (lf 86321931657349)) (lf 11946721428) (lf 6241755165) (lf 3211543)) (node (node (lf 51129505521691) (lf 139652204838996) (lf 51129505521691) (lf 51129505521691)) (lf 1441187619047669792) (lf 13134550210374361710628) (lf 3391829)) (node (lf 1351717) (lf 1044949476249731208) (lf 9224444023324234498218) (lf 3539327))) (node (node (node (lf 112711552868493) (lf 117659019165736) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 120960574849172) (lf 141304358887615)) (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 69825364451415) (lf 3227943)) (node (node (lf 6375596059) (lf 16108011622) (lf 6375596059) (lf 6375596059)) (lf 1613893) (lf 108203214782563297027211302) (lf 3318163)) (node (lf 15369347237) (lf 1679437) (lf 69826438291503) (lf 13422362631)))) (node (node (node (node (lf 1409392645) (lf 11543969816) (lf 1409392645) (lf 1409392645)) (lf 127005875364007) (lf 1695943) (lf 974947)) (node (node (lf 10805715085) (lf 1966252) (lf 10805715085) (lf 10805715085)) (lf 97318524526761) (lf 53332287348761) (lf 1157564758318907584)) (node (node (lf 48930482233367) (lf 117661166649416) (lf 48930482233367) (lf 48930482233367)) (lf 35738356244535) (lf 12986944728738332016672) (lf 3391803)) (node (lf 35736342700049) (lf 8412670172895966150788) (lf 136904835915977) (lf 3539303))) (node (node (node (lf 581639) (lf 92369446043676) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 8855446076609906966672) (lf 8523800631)) (node (node (lf 15944596496403) (lf 16644489270) (lf 15944596496403) (lf 15944596496403)) (lf 3959840803) (lf 9224371956933029675162) (lf 3383707)) (node (node (lf 84122707067016) (lf 15436734566) (lf 84122707067016) (lf 84122707067016)) (lf 105015911309471) (lf 6913024035) (lf 3457353)) (node (lf 8265006124671490523280) (lf 99135754527523827993837576) (lf 9150634525732254580904) (lf 3391869))) (node (node (node (lf 92919001391241) (lf 16644276252) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 12544200349672429731908) (lf 3113052)) (node (node (lf 117108257235077) (lf 12885450816) (lf 117108257235077) (lf 117108257235077)) (lf 93696104730989123407855638) (lf 123709890928845) (lf 3375385)) (node (node (lf 10478164980977407000588) (lf 16107880534) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 12953575601) (lf 128108474179749) (lf 3539285)) (node (lf 95119098552483) (lf 876635) (lf 1639370194860933196) (lf 10470088732))) (node (node (node (lf 647215) (lf 16107503656) (lf 647215) (lf 647215)) (lf 7449485359) (lf 52232641470487) (lf 140204578693311)) (node (node (lf 100615582834835) (lf 14228676692) (lf 100615582834835) (lf 100615582834835)) (lf 1531963) (lf 105785658223678075989245982) (lf 3522857)) (node (node (lf 12819112095) (lf 17047617662) (lf 12819112095) (lf 12819112095)) (lf 55530236715013) (lf 1071984270166999206) (lf 3440993)) (node (lf 1368103) (lf 5167947789) (lf 140203907735787) (lf 14228185172))))) (node (node (node (node (node (lf 1335429) (lf 15301927012) (lf 1335429) (lf 1335429)) (lf 56628003266595) (lf 14832738501) (lf 9372026984762365821102)) (node (node (lf 1433735) (lf 12886310976) (lf 1433735) (lf 1433735)) (lf 11879702695) (lf 103367511432038939215052822) (lf 1153061708313116862)) (node (node (lf 100615985488019) (lf 15435874371) (lf 100615985488019) (lf 100615985488019)) (lf 12819325099) (lf 140202833862815) (lf 3178801)) (node (lf 14966579351) (lf 97926681079912863791333380) (lf 57731273498697) (lf 3375461))) (node (node (node (lf 4630814725) (lf 13087473688) (lf 4630814725) (lf 4630814725)) (lf 26940786663461) (lf 53331750363153) (lf 679987)) (node (node (lf 14027071633) (lf 12214362166) (lf 14027071633) (lf 14027071633)) (lf 97318390276241) (lf 53332287234073) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 16644636744) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738356211743) (lf 141302345474209) (lf 3440961)) (node (lf 123705863954589) (lf 127008023060679) (lf 132506789388457) (lf 3342703))) (node (node (node (lf 1122313) (lf 10469531676) (lf 1122313) (lf 1122313)) (lf 792726454291169416) (lf 6107619411) (lf 17181909224)) (node (node (lf 46730922074117) (lf 109963645616186) (lf 46730922074117) (lf 46730922074117)) (lf 1466515) (lf 6241869853) (lf 3162383)) (node (node (lf 32437539397651) (lf 17046683727) (lf 32437539397651) (lf 32437539397651)) (lf 140200551833759) (lf 15504007331) (lf 3244363)) (node (lf 11476967587) (lf 114912455614601) (lf 7449960547) (lf 3539325))) (node (node (node (lf 7379454313395251101828) (lf 105564391079976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053937981860438178) (lf 121510330785941) (lf 69826438225983)) (node (node (lf 7822122132367603810436) (lf 116561118134336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855784546461073558) (lf 1826911) (lf 3522841)) (node (node (lf 8117288054694580748428) (lf 16107962464) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 565315) (lf 1062977070777794724) (lf 3490135)) (node (lf 15369281699) (lf 1925325) (lf 132507057823917) (lf 12214255623)))) (node (node (node (node (lf 1335443) (lf 1966215) (lf 1335443) (lf 1335443)) (lf 100616656707747) (lf 8707854109071898083468) (lf 141303419347177)) (node (node (lf 3288473613) (lf 1409103) (lf 3288473613) (lf 3288473613)) (lf 12819226791) (lf 118211594469526) (lf 141304358969537)) (node (node (lf 7895918115861830975622) (lf 2031683) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1532061) (lf 9371954918371161129118) (lf 3424567)) (node (lf 35736342749213) (lf 117111478853765) (lf 132506789404901) (lf 3506533))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (lf 31339370061861) (lf 132506252353741) (lf 2056371)) (node (node (lf 1812127763) (lf 13893025846) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 6376104027) (lf 3285391)) (node (node (lf 88520954929301) (lf 14362001487) (lf 88520954929301) (lf 88520954929301)) (lf 34638576148527) (lf 1153045214564941984) (lf 3178821)) (node (lf 123705863938201) (lf 1646665) (lf 136905372803273) (lf 3424627))) (node (node (node (lf 40134926016521) (lf 13892812828) (lf 40134926016521) (lf 40134926016521)) (lf 1044931881915957384) (lf 14295916691) (lf 17114816731)) (node (node (lf 117108257235091) (lf 117660227125306) (lf 117108257235091) (lf 117108257235091)) (lf 12550824099) (lf 6510321693) (lf 3293455)) (node (node (lf 87421711769747) (lf 126458065109076) (lf 87421711769747) (lf 87421711769747)) (lf 35738356228129) (lf 59930162274341) (lf 3178833)) (node (lf 15235080355) (lf 936859236700815496) (lf 16846282987) (lf 3441023))) (node (node (node (lf 1207006482650996740) (lf 11274936360) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11879686285) (lf 120960574963860) (lf 1720444884026638398)) (node (node (lf 30238650343447) (lf 126456722931776) (lf 30238650343447) (lf 30238650343447)) (lf 104465886920854) (lf 69825498701911) (lf 3522845)) (node (node (lf 6375612447) (lf 16107995236) (lf 6375612447) (lf 6375612447)) (lf 1630403) (lf 108203214782563847118798886) (lf 3277149)) (node (lf 15369314469) (lf 1925315) (lf 1080994217999302828) (lf 12885426183)))) (node (node (node (node (lf 1089541) (lf 17046757502) (lf 1089541) (lf 1089541)) (lf 127005875314855) (lf 778319) (lf 9445818464107209818288)) (node (node (lf 5436088337) (lf 15033794656) (lf 5436088337) (lf 5436088337)) (lf 35737416622121) (lf 48934106603593) (lf 141303956119745)) (node (node (lf 31337759301653) (lf 13422420040) (lf 31337759301653) (lf 31337759301653)) (lf 1417373) (lf 12986944728738600517712) (lf 3211577)) (node (lf 53328528777241) (lf 125908377182341) (lf 136905372803303) (lf 3424615))) (node (node (node (lf 73735) (lf 16107372568) (lf 73735) (lf 73735)) (lf 89464347826477860678582280) (lf 132505178546321) (lf 137454121795762)) (node (node (lf 14161240211) (lf 125356540198966) (lf 14161240211) (lf 14161240211)) (lf 3959873587) (lf 14967070931) (lf 3482023)) (node (node (lf 720660063086346376) (lf 15301640271) (lf 720660063086346376) (lf 720660063086346376)) (lf 106115691372703) (lf 6913040483) (lf 3342663)) (node (lf 7084274890716363292816) (lf 48933703852041) (lf 9150666052579048063176) (lf 3187075))) (node (node (node (lf 92919001325701) (lf 125354795368476) (lf 92919001325701) (lf 92919001325701)) (lf 58827831894059) (lf 1744981) (lf 1144052309766652090)) (node (node (lf 10537345173) (lf 16107651130) (lf 10537345173) (lf 10537345173)) (lf 1499191) (lf 105180088500219139439820828) (lf 3227927)) (node (node (lf 51129237069845) (lf 123159664394326) (lf 51129237069845) (lf 51129237069845)) (lf 1441187619047604256) (lf 13134568224772871192612) (lf 3424597)) (node (lf 55528088969251) (lf 647245) (lf 1941613) (lf 10200743943))) (node (node (node (lf 918820095555379332) (lf 123156577386536) (lf 918820095555379332) (lf 918820095555379332)) (lf 3288719403) (lf 1761367) (lf 141304358756543)) (node (node (lf 84022336846697872777953286) (lf 13422362691) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772715033) (lf 52232909938719) (lf 3375401)) (node (node (lf 4228112407) (lf 16644882534) (lf 4228112407) (lf 4228112407)) (lf 46734412161093) (lf 131407277777063) (lf 3342687)) (node (lf 125905692565637) (lf 5436448837) (lf 13503516619794991923246) (lf 13422878792)))) (node (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (lf 6715398561535624495238) (lf 1827023) (lf 974931)) (node (node (lf 10805715081) (lf 2031788) (lf 10805715081) (lf 10805715081)) (lf 132503030849709) (lf 48934106505241) (lf 1157561459784024256)) (node (node (lf 31338296188949) (lf 123158724870216) (lf 31338296188949) (lf 31338296188949)) (lf 35738356244527) (lf 12986944727638820388896) (lf 3522875)) (node (lf 53330676293657) (lf 1630279) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 1122439) (lf 11544002588) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 1728595) (lf 7986798679)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 3959840787) (lf 1810525) (lf 3178761)) (node (node (lf 87971199107208) (lf 1966159) (lf 87971199107208) (lf 87971199107208)) (lf 140200551866551) (lf 15504023779) (lf 3490121)) (node (lf 1335331) (lf 99135754527527676485877768) (lf 1925227) (lf 3416479))) (node (node (node (lf 110511187435657) (lf 139648446742556) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 12544200349672429731860) (lf 25502253148)) (node (node (lf 14295441557) (lf 13087801408) (lf 14295441557) (lf 14295441557)) (lf 93696104703966975552176150) (lf 123709890928797) (lf 3408153)) (node (node (lf 10478164982626875768844) (lf 16644751446) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 17248559295) (lf 1062977070778040516) (lf 3359063)) (node (lf 11342749859) (lf 12175328519692063703106) (lf 132507057873125) (lf 11274616839))) (node (node (node (lf 9961593105864873607174) (lf 16644374568) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7449468971) (lf 52232641372183) (lf 140203773386943)) (node (node (lf 118207768879251) (lf 14362001475) (lf 118207768879251) (lf 118207768879251)) (lf 1414164371814629418) (lf 123710025195735) (lf 3195179)) (node (node (lf 14966595743) (lf 17047683198) (lf 14966595743) (lf 14966595743)) (lf 55531042086981) (lf 1044962122311188646) (lf 3473761)) (node (lf 30239321546787) (lf 7315628109) (lf 140203907735783) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fe2ff857a8f030ee424087638ebe1ce235ac519026b1ad43b140f5891e1244228850e80d305fc0bd8aaf125201a409a896b035620ec24f84a501e904d6250849b01eb25544df896080d3205c557813502fa05ec0bf809f00d203d43c0806700562ac43218961091a271631a82d48f0301a407a897f02fa05ec32582430b3e0bbc385c9790c8222fa353c9610c8622fa034c817155e25fc04f88f5035201a41b1899312f904d604f8029026a019207acaaf02f605fc04f818b008e205c07a896b035620ec032802900560b5415a863505820b0c45f88db05ea0c74246896101e62a3c4f1812a81eb0d34557809f0316205c28980f5107601940dc8029005600b416a863505820b0c0b288bf11b611cc17a831d12aa13244d040f5955e24a40bd817f02d2027c0c58817022604d40d2885f138a22040338017005600b440a8913128e2a7c16a8955056a18d416082c30996123445f88db12c20bcc18e83550e461ca43e587830e161e0416d82dd0a3e080c07a86a7084e01fa4e2c13512fe205c48a80570c9609144e24ab3899e1972557caaf12fd1d363a683de9563271c45f46bd8d7a2a3a557c64b0b5e25f2556c30d11b52aae1a68aa98c9619242d7869c954f04ac529835a954b109c1df49fb85da0bac14789fa95470b9c11e82d495432a6451dca3b0cb92a7e16a863508e10f2e01683cb00c92a763128a9b8cbe1e342a94a998992117a4cbc2f5063a0adc1a88997151d2a5e07780eb0d8927be1bd89ee952b197c549ca3b08bd2a4610789da951f03cc32182dc951b0e842b84a6f832e147a4fec6930c911f0e32c878d8f861e3237dc6970c911b9e2538a6e8dcb27f437246e18f6a1b8235dc6bb0dcd1b26364807e8d6f1adc37d4a8b83c62282544c21705d12a1e4c882388df31ed437c499193221be2542c9910e752a0e08482ec8e8f1d1c1ef4a81832a0d524f7c5370aa11eae29b84410c7e11844f787530f961eaa53fc105091d29f62da864a94f7128c0cf812682a302cc0a84a79899629d62508a7494ef0dec4fa4a7586f61192539c10505d529be0cb8a6e94e31294537c051025929b609982468edf083c174474987261592357c76f07be1abc3a44a6b83fa15c2197c203065e0b6a533c28b039a09a20a8c18102a1294e4c886e083e3294c0f88a6694d30b041764a67849a15842b18409005a0e624d5c1ab1355299608282ec94c7190410282da94c30c7432d899d06a50d7e1af83070631297e2648a5d8cda296e50e865c94b308142c5823493a7067c4e9865a8ebf1f2c3af4a5783660abc1b24a5583e209322c9c53f071a164c2b14a5383e20e5c2b14a5189fe11442454a4f8202022a526c32906a5292e226846c949326543dd4a478546022a522c0dd08e11d0e31586828d471a8c3a183de94870b7416d80f50416082436241bd875a16841d441b9837202040de4a418882120a04ac3bd012a0ee251fc6210cd928f618e865d133a0d5a51dc7c10eaf1ed43ab452982f614a251cc63d06620b7251bc38d0abd28d622184c508c528ce2a1856094631d141ef4343856e0c74180434186820d0c0454a2f8a061a12516c1dd03a528ae0ee8246945318b42464a27889611ba512c4ef0cd9288e19f82ea944316bc3224a1f8cda28764e487ba9437084c0454a1983c2093250bc53f0abd1bb63df86ec942b175c30a4a138a5614d40bf81b6942307a41548250941f0d1c1754a0d8ca20c2a505c3a7091d282622784708a5314a40dd47c38f521f0a503c20f05960bb2502c01514070db41b783d094031e343d4875893ff084c19a82ee93fb1e0c3e24289851227ee0be808a8ddf1aec37749f98542022a3c4c7bf0f1127de226846e873b0f4c1e8840107391ad635a877c93eb110423049f38a0612324e2c9c505a927c62d4864a8dff1ee437f48fd91fa00524f7c4410c51261621983d291f3113c05c47f791f21fdc4c2478b8f6a1e2a4f6c8c50fda00524f5c5ad03de09324f4c9c90ef1279e319856293cb150c2b149e38e161f2c36e49e180fe0f7c36489df8f721d124eec3f109c9276e17482ed030a043a35ec6bd0e15276626f846e93af168c32349d58b22191a4e9c99d06b527463c187808abb157423849cf8a321ef63de87bf0ef52736225848e936b039423847c9936a1f223cbc7b50f2d1c5635d87149397132c0cd851893931f2c3e446bd8d7a1c8c1aa49c785820baa4e2c2c7058a00524e1c181016604324e0c53f0af926fe225848c937b1f3c387c7b50e1d26ee3e789b98f6a1d8a4dbc44d0c6d26d63e587229367112c24549b18c5219743d587cb0f7526be067844f08dd26b6269865c935706d404546bf8f5618a2029c07f00a61b1c3db86be9353028c12546d18e6e1ace03f86b30da1269e26785188eb7179c0fa85608d731ae43ad49a5833e26824d1c99d06a926861aa899f8cba2676392899b8f7e1ef24ccc4390a611e4e3e58792932f1c8c4cac7cb0e15264e2d8864693231ed439346c5800201fc35287b90d911aae0af815900de051c36286a980021aac354498f8f521e32395c6bb0e551d563df8754931b00041ef86a90f661d1a4c5c439056218624c4c64d0c9e0fca0d3c1b1034e022a4c3c317109526160ef81ed0029260e2cd8217049d0fbe1f780148d4f1b2436586a70d561a9436b800103fe03da4c0c38d08d9) (ReplayFast.packedGroup 6 0xa640ce835a968f216c5a2c31711391abe42a8317112d135e35784d682e305c418047b190aa034407087b09687104c20b8516966f0dac1b3845c920b14ec59b4805926e241440289e09683114431b41ff85b607fc16e4b3d967a04aa59fc5430ac908e602481d904712cf6589823696770afc3544b39833e0d5259bc1d70aa508ce0cd8354803708cc00d82368983130428c4037807200dc0954b3587f20fdc23246f386e20dcc31b43878e9a1a8c358872f057a1bcc1c34b338826105c28e4b3187ee147a597c19106420d52596c297063e0d4a595c299033a0d62199c179066505b60b6816f0cd92ca620c84170cd12c9e15e8b22964b13cc1994b2383ae14ec22c86be964317c42be46cf8d9e1f3a58fc5af0c95039e07382d4963b0c6c4e34b1b8846147258cc4430982117a199c3330cd92c5e31d895e8567022404082b2962b0c8c5404b1383fa03a4178491591ca2452454c00911512c4607686a895ff2bfc2474b0f86560cb43564b0d844e0d6a094c6fd0d7604a2585c19f06b52c261918a2482530b0411c823703aa07f416a82ed017603a40944b078b961812582c2e905da0614581c0b1021d2c060cf819510a922be4578013001200443d44aff8216143c2454afd89460314265845e95f70bac1768af9851e088257bc53f0b22158257ac5910c952bce51288b295e319a44dd848095df109c2128a30944b18ec5124aed8b3a192a575c641040a162454b4ae9840a2a5e29b85708397072c31b48df8012237a445c009111528c627584f313c1283602482349207002448149ed888a117a48ac013002200243d1491181c203443d6490d8b9201fc3d285f692130e7c24849038022004c39048fd939219aa46fc013002227b2454c01300221e0a0ffc20303fd222e00980110f5907fe0ff8a028da3105436883a490d70bcc17a881a9093158c2b084090731209e2cb86448ffb18f416d47fb899e066c0ac47f390de21a436247e58c5a11ba3eec4390d22186a3ecc6b30eed180e30185450ba91efe2a086368f730b2419f8a0c8f6f0e2421684dd081d1bce29d86be8d4318b423841db8d421aa437987470bb6076a00ac80f00291ec640187b08f5f1f643d747ad90261eb23d4c7e90f511e8e3f887a28f6b1ff447e479990161e623c1c7dd0f051dd640b87748edb1f843b647218fca1c820dec41d03790fce3fd83f286df01141b747b385262a5a1d6c41d07590ea620e83a8875710741d543a5882a0e921d1c41507450e961b483a487470da41d143f38fe60fca009c01307e5002600483f2802300441f94015921a00523d8c90300291ebe41380148f5b244400a47a9915200523d1c8df00291e6648480148f07212400a4775922a00523b6c86b00291c86445801487db0fb400a436f86de00521b8c37100290f8e1f1801486db0db400a437386e60052358c7210d611c0e39087028dd71c8437546db8e421b6a1efc77507bd01fe3ba807e80031e8c00047678f661db237ac7b30de91b5e3d986d68e6b1ecc39a472d8f7228c2352c7b90d491b0e3dc86c28d8f1edc36346fd8e5a1bf2367c7b50d9d1cee3da873a8d971efc365471d8f7e1c723a5c7830ecd1cfe3c1873e8e7b1ea43cc47058f521cf2314c7b10c511b3e3d786288d971eb431443df8e960f7a142c705050901fe367807e8d8f1b1c03f46ad8d9601fa000c6ad00011ac63588000952f19d42e5860b0c0d290e31f8a428763126c1d84a0380722a5a0f8c00903e11d1620c8744873b280c1ce4053806e014a0dec36f037914a6053852894730adc51c49eb80c627aa106c03b041903de01c80f68bf310642fc4429882610a21c3c367070d17de20c85f689fb105c27e44fb882e13ea1c2c36707090e9601e83a4874700f41d1442b882610aa07dc03901f503e601c80f895c30cfc57043cb807e0f2a573c69314410e661b6839880cf00fc0334065807e019221dc41b087510f620d843c821f0104087411180820442086c0410219088602182208c0b1084302421f8086087a111c0430445143e20f850e88ab0dc422a439b86da0e6a303c4210c0d152e1b9854a8a23107c288450d883e14321d6c36f07590ea61b783a887570dbc1d549c38082270a572c5370add2b8e1d3857a8d9b1b3403f4ae18ca21a224efc4fb07be277c3b846a58d4a00023e5c055048d1c7e396871e8e371f2c38d4289814a0a2256fc54303a52b7608482ea95b7140c219852a8d7f1f2c35f429f855a0a7c045426184c2074a3a2c3df0bee1d143dc87a095b3139c2454ad782160baa56aca930cb92b4e08284909313262404582c905cf010402182e69313232c4c44ad18bce159a567c4f909ea2782566c45908b91bc6378807e8763145c1d884808de31b1c3db86f09597107c20d85328d9b1e8c36647438bfe1d0c4df4ac991a2236c27788ce958f17a430b4ac58b3217fc30c4ac38bfa178430b4a298a0628a43424ac1874e122a22cc62308b2155255fc0ff09192af6220845e94370bac174810114352aee10982e88807101c20183cc866f0cdc19a808a93f30abc4fc45cf8d0e1a14210862f0b9e0ba410b860495730d141a3808a956f041409f4a558882121202dc05b14a92ad629f89be93131fb404548c58ca223144c44ab181d2139c2464aaf888e13a424049e38f821962350c7b70d420002398c7b30e61)) (q (ReplayFast.packedGroup 6 0xf042eb85db03b2075c21188c5046e0a5414c861714621a4c46848c585ee1bdc37c89950e4e0b845958a02864f16bc46384490d160c9c340862d09150c9e4658509064e17842f488de8a1714dc224805101ee228c102864111961fac46188c906360ca446d868b064a1e143ce856f0ae222142f886830d0e23142f48bb7064f139c46587ed0a06142c468829f094e067c58d8616864b0c9c19282f70e2a1bf411a823703b2075c14c8a030d922b1c16f444988922fe44634bed8d16191a224c44915932b244324761955e1d8432e49938d16264a564c64b0b62235a46ac5ab0c9520862cf864a8e27197432d83ff09861d1a224c64910422b244688713119e0ebc07b88a30fda1fac46188c90c9611245f688d311ae165c345869511aa0eac46d88c10c82081419482f308b2197446687bb139a265407482e097db192c2d188d688931324466844b08911c4e38988d517da192a605c65b133a29325e7c299179d2fc634989d68e271c4c46d86490d16235a389cbf1118203dc4518713159327f446b47138652198c17983a108ee2344564849b0e252fc65f886488ec3266c3b04be397c6145a278c4f109d227825fbc73d0eb12e2e05d81d516d903de32480f717ee23425c1c32b065a278207bcb8301ee235a550c441095b132455040f78a2612b423b80f710422e2c34a868b11822b240cf89cf939e1972604c9c90cd9301e1aa8a5302551ef63de865c806300a4018824c980b00b401a824c9807065c4d34c0185260d2a5ffc7c10cb912b607b882111ae1a5446084ad05f221945fec5b10c952fee05d8b6c82430ed40908464895b2fe446388d70d16236c34a88c101ee208434988d1033e233c5c588cb0fda1fac46188c90c962fb42d885a311aa0eac43288d30c722f5c028845901d22334095844b13661b743708aff09ce2724393877d095a19a4336851d16a62d242f9832d084a27825fccb1f11ad2ef65de877a81ef03dc5fbc69311ad2fd64e883b108b903de46587ed0c9603dc0828bed11ae1a2c2d783ab17ad2fce0828a7f092218d433b82ea97e31a5446b40f78c9603dc5f7c8d517db165c46b40f781ee235a5c1c885099e2e0a5f1c135090103de467863f0c961614468811317160b5c3f588c311921a2c2d785b10b46236c56488c710ca234c1d084590a6e233407b857117c612fc2678449108610fc06c848108ea0dd41154be3874218fc32e87bb0ebe2f8c2434449897e133c23780d9108503de3ca879b0f2e266c3a587cf0cb62abc2438481144a17642ed874702ee112436b80f697171fb446b869311a22fac32585af118e0eac24d8b8b119d2fae2cb864a97d3037c0fa8baa97cf139c4d94a9b96da075454d4be5937619b25f1c20511462f860fe80e914d126ee4dd848693cb168c4f24bdf8cb60ca44d14a9f81be2a7a5eec68f0c912f6e5d9848697b3123c2458187016204325ebc491091e03d431a818915ad2f56220848097a71e4c39c4bd18efe0ee25e7c1a106b52f36225846c9797151431b4bc981ba11c4016813c9717129c250882117162332522c38f14892f1e079849d151e189c2414bc58c46155a5e1cba1069108ae2c3853704552f061d0856c977f139c3404bbd8eaa117a115c7610eca1e24382873d0aaa0ef41158570977715b43cb87cf17012ee63aa87609403280422e4bb78742233a548c2c515212ed61d0871297671d2c3cd4bb18b56191a3bfc7050efd2eae16a8a9f058e0b145d54baf8a7e15fa543ca8706b52eb631a846e97570e5c1b6401d803a01ba5d4c327174f064c1aa4ba5818a2a4e2698a9313592e8e18b888697430a3c1488682973f1a3432447338c3e110422285710d4a1ccc1d14267851607341334a478562291a5cec6930c8a165c2d783aa97370dd41e7417382b2057c0b9806f0d861b225ccc43307a92e5e1028a630ae62e5639e8710972711bc019839a97231a8420387e4971f0124061812c949f0cdc17482eb043a293a5c6c4470892263227bc485090e112435484f6971704144e64b8985960b341b644f78e8e13dc3564b8781e203b43624ac785720aec35247138c82162c56386250c46298c3898480958f190410282f30ae21e743cd87150e96298c3138480855b0ab42188ac6970b140c4d947638ec60efa5c1c31710852e0631d84ef0cd12c8e17b8b6688b31284264865d0f821e2c3ab87bb06f6163453a8b7d16ea11742ed85d90c4e187c22284590e9a2c8c0ec86b096c303142698b6113592dfe148821e95a307d45684b7d86f616345bdc5510c4611725bcc5430eb502be18080af0dd70bfc18085c502961bac3a64b7785f203140ca8a7096eb110c2628b7396be1972389c74b0e251ea642080e10f512dc60848453141527d624c89f496df128c2648b610cb12db616082d496d70bdc17c88a496d30b1c16287ac957b126455e418d828a06340ac4b6786620adc51289bd151d2d9626489a496c7266c32e4b618f821d5c2324b5f8f821d5c22e4b4b92662d2a5aec53f0eb505ae190816b06a91b2e07080d10f6914ee15e853b0d9505ae0b5830096b709f43a2432f856e0cba5acc6230ae12d5e2fe864d0d012d563ed884713c12d4e14b832b06a51bfe37f86c896a316645a7c547043615f259dcb3b05fd1e7e15b8a628bbb17741ef879e969b203448589e09697200448089e09693) (q (ReplayFast.packedGroup 6 0x2caa3c3c63f0f0d29261798a48822f127c08b411f8c76047a4fac36713e92f1e24f8c8695df105c57747c38b0e1f0a278c41709e12e5e3218bc68c4b19043124b8780722e1a5c6c641172d2b3e20b8ace9463105c5184aa18c62325a1dbc495154104861db812096ab0dac5c64b4d927e2d324fdc84d16a91fce3ef87f283e3317c4fd405b80b607c2034c09f00d12a460068a90843f1a2c10f4b9d808a2e725a4c2f91691328617b8ca083d70a9c0f549ef8b0e27ba61fc63d187d1b4601e86d09893315c6244ae38b322b8a365c0e30d95180e326860292072244481488b928a222a614c043185106f602281bc875b01141d643ab808a0eaa5fbc1cd044118a638a862888c314dc22083a1092e0dec2b88bf708c11e3e074818b02751e1e24b83a1088214dc2c3837b0aaa1e1c3c7875f0e7e1ae424283bd08c203a402380bb027932be1288287044532b62d1897c9957036c654c1ed05a904466088110994f039416a406980d206ea652c5a312e5292618e8a4899472a2c3ba44498b621122650c2050b160b7a64fc9530896257a64ec5370b0e154a25bc189096e143a5d7c2cd0f591f2e4bb8217175d124e409806100aa0eac24987ac83d707ac3e5405b8b5a016a5d7c595175d276e62f89da875301141d44c9b866e2b5c0454065984201941264c998592084c19d82e8992f11b4237803301620dca64ac6350915324e02a82508f671ecc2bd4c8f97fa323a648c547042215f2647c8bb05ea23c254bc587152d2a460078a908307060c1a5449388a604242494c8d884e068428f4135826a121a546c5870a6e2a32645cc190e25279e4f382d493eb0de41be898c822f0e841bd85870a6e045c2b8418585da061417441178f2a1e6c3aa874b13ea045c52a4c8990b20c5c44d4bbf8be22efa643c641074203cc5ed856c990b010402182ee96f7197c3e087570f162dea5ffcbff0c911f0e26487c313dd2ffe3458bff106d319e6338818938b113c4e28c8383be07b41b84c8185ca124a63fc4e7136620ba63ec47108de0dd425f87c30aa131ee238846f080e0e6a5ffc64b14fa2ffc63d4c5f8082010c1764bff8b3e1a2c40789250756317c2d5868b12de167c4ba868d12ce0b045b68c7d12a213246388bfe98fb203c06980e5002a1dbc5488677136531ee3458663189a0bd445d4c7993d21dea63bc2c701a20b5263ac213068a0ba2639c30d113931c62c3853706f61d5c3c58a750aaa02ec0ea82d498df0924015824e98db0a9c02a81eb04a11dbe165876e8237127408d4c6b842e0bb2634c639065617d43354bbd8336132c5de4c67862e207208dc63b02353196186889698c70c3444a411b89de046a630c30d1125316618b889297730c5c44a46cf818a134c54a411f96120adc367411b8882316408f811b17722a6262fc1e91139317618780f698b70d3c4e74c4b892a312c5b64c59893a132428c87790ef61d7c3aa8a41022e2af2626cc4d11ea1a2c4784c578d261a5c4784bb99772290262ac8e90d2a2572629c5d90bb61d32628c7a30d2a0052627c46f08da034c1b64bbd977a1462626c68f0d2a25f2625c0bb15413126475869512cd311e473869512a13116186888698870c5c4204c418626225a61fc2b706620b8a61ecc3d187e253424e894a987f128c24c8956987b20b44188495105d30ee18688829873207461bc30d01ed1dc620b86a50d521dc427e832305fe0d5c13b808f0d5930d6030825082971b34374814b060130ce0cf82f91839095e3a382570d5930c6280864f0d09292615b8a6314921972617c2cb04360bb2616c067027d30ae09d8029027d30a62bc83aa984f001c1104c2589a62af2611c2cb06dd308612480a10499307e26789ce95070b3454148a98cd618ec44a484f909e22a25ddc03506e12bc61d0863b093613bc5dd862315e1307602884a70259306e146828f03a52d063278b409833176432d42af855e0a8419b808b182f04041774c15898e1972609c101027d30460a0817b02791bd637a86ac981f140c2454c0d84fa09e42b74b5d8b1e2d72571c5fb0a8a2b8a5fcc40b07312ad62c78ab497df140c3488680976f17fc34081890d05236607b88d896b32d642404b2b8c2e1a1c21c85070115189653182050c4a15ba58dca1d0cd52b2614a824e8e0f1b1c383829a93d3266c46fc4c90cb9235e5b186de91a7020c03248cf8be62782442c64914fa192c347859f0756191207bc0f715911d960c3810c81ef221407b831311810b7e32080f3093e0e843b284850c4e188c16f8b950ae11d9632087690eca1c5439e82df0c4a15c210fc597043d2336281848b092218b4229810d030a1a1207bc0f70c95231e22789d8918b067c461c4a3099214623f6c68b14411fae0cf8a2502561aec3ea421f8bfe1d0c4df85810a8e0a3c10f47918c4e12123c2c66d13d21462322c44b136627345ec818708de142e259850e88931a4c322432781c6276207bcbef0b0a112407b88a305ee1fac46188c90c82081446b85af0b46231c46980510a160c9c39587150dfa2cac16d82e1046a08dc15c82bb01de076414b86c4864f161446b85af118e168c469850b0a6e112402885690fda0eac07b88a3040a190417b87eb118623243a087850f221e743ea856f0ae222142f883a1119e0c9c46d866d0bea17cc27389b3119a12941bd89ef0aaa) (ReplayFast.packedGroup 6 0x4dc01580669a0f033406d87ac99ff035c18782d5069600ac67f4d05862e227a60fc19b183d340e68088151226251c440892912aa11644b94d0199fa13bc58487d30e9629044494cff8102019a67ec7ff125e23fc43a891d129611644ac4cfb90ea025c4394bf588821f343e987550e962fd23e4c2330f922c2267cc1ad03e105c60ef81ed0f5902be0b880ae99ef0b540f68c7a99eb192c32485970d3933ce0cf84a309922d9433289ce99e3085c160854703be0a32516c00f145933be06980e50de533b647482f910e92c5e58b897e99d719343278012841b00ec1064a0f8202283a157c217055d1d264a487490f5907de0fb8564835306cc0d4808a99d325f431d895c99cf112c06c814108e200b463d4ce592d618ec4ab4ce3913e17a42f0888a99c3193c2848680831306241a44cdf81fe04f266ec3fd004205ca2f5c5eb0bc6222a33ec1ad01150966345868d12cd095e317862d05d619f4246425587fa008412b86a904aa09644f04a2b83d60a9c51587ac99b713744454cd98c9e0e4a525c5650bd6178c44584d91495335e04587f915ad335662f87f90de928661078a18895b02ec2564cd3810606ea668ccd1092a128448e4cd19296126c48d4ccd80be3332667c05f011533360d6814099971434344470b8e161a9e31c863d117116d647a863d114910f6041843c8a471a9c31e863b1165016e2ca805a848720840828a7d0c9619241d58a7f092218d42918a65048604fa2cfc59f0b6a0eaa664c4bf099e11bc06c885c997f29942bc8a7e99371a4c4134c6f91ea18ec474493d927a18e431d895a984720ec31c883495bb252456e87ac8afb262c3fc41bd8b0606f42be4bef8bca222a5ebc95f0c7e25da5d7c633042e15fc6378b2a8f7f19343df4b718c9e0e4c2b14b2b859a308a1c9c39707262b8e1f98ab98022004c1b64a518a8618da527c3930bd6159a523c5ff17dd288e1648a22945b086c4ed4a1b8bfe166430849f98d7603a409549ab871e11d24c4c651059218da4a4c2cb175d2516226888a808b0104022848e92831804045493586ea24d249ec9790c7e258249cc5ff0af924d625f84749263248c24f895a925b18fc4ae410d8896043424747658eca122a170c44b130109c613882e0923309c44fc48fb84e232fa157c271055d23961388c9a919709c45eb489184e22caa438c271149d213e1388a46801309c4004401184e20042009c27100250cde1388336851309c414447f984e22ae21a0c27106811bd61388a1a8d8b09c44c4429f84e20a7a0f8c27103e103d613880f48d6f09c44d5408b84e2022a0d3c271034d194e0f58a2d0f59135e2ed84d68717085c2d08b71074e29442bf85450a8e222c1c587ac885b11b4019846e88072b8c2cc83a71366100c259888a84c71514329826288431adc11a438b871610b41e6441f939e197433289a2883b0b24176441b92ee16c44ba441186ee11721fcc0ad0d890fae1d0848087d30fe44f0420d8dea08321f0c0df0c962eac2ae81e703f20aae227837084e325044a28421083609c41f088e50d2a185c155889087c325144a089491282251466585b10b2e16bc48c8891127a18e44a28871199224e44a088fb0ff2107420883e907d6107c1f08ccd0d2624d422c892d136624c418683171196213c1918b80999b19244a24ccb8c962512664c941128a331e2d1864a998b0ca46044acb863a08ca4cbc20505b11ff615b87fc84e325144a082711272179c44842719122265c4a085d704e22b2c4a4c94919831a2c3244acb91f61fe420e841b083e108466089350d2618642c285970b5e24f448c85370c720c3418988cb11ca0c8c32d87bb0f8e1f044e4872b0f1631a4336866b13de15442f9892d06f226cc4988acb159e062c661c29906ad330632d87bb0f8227243c5864b083a107c2cb85af127a24644f7892d061a0c4c4d988cb11ca2c244984997928221c45fe89448c4306544cb42e1830a326404542d985c2188416c474984360ba22cec0f309f50f3e1ea83cf0b3a0eb20f2c1e50bd61d2265fc5e3197d2f9643b886d10ea218c43d881b09de0e840798be4997f17ac0094af395e622d265ec87d12de16244ba4cbb92fe25a4552c69112f527b64b9868b12dd013e0278aa48ffb0cc43fe49dd87ce277205fc0bf13d9101630c84050c2532e603f87a4996f177c2b04abf88a62afa65ac0ab01f532ce2c2864a99631b3436c80fa992f25cc19488b698132ce46048722990f1a743244bb59832196c32e85db098627825c0c4cf033613bc24d87849643134c220849715a90d7e3248b9f05a6036c06b80cd0582317c1af830d0de2086c2a3828d830a0ba40e9828d06951bc637983ef07da195a1afc7210436151c174835f03a5068e37881a294070c6c18e86850ca223623cbc5370c7a08142c485710f3a1e5c38a87cf0e6728fc5314325840a190402883250e65043622589b317b2061c63d800502191cce102864100a21c5437e8a6305c2296411b82b903b20a6414b8a028bdf07f4590426384c617842fd85d48763017409b428386d61cca0bbc2f31769045e31f8116812f132432e87bb13922e0424a875f088218ec27787c10eae11743e289d1076228941418a4102ee106401c85190a2e025c1fb86c70e9e10a22f6c5ed07ce17ba1c3c367070d1cce311873283ff0bdc0ff4b2b8d22)))) (q (q (ReplayFast.packedGroup 6 0x1a921e4c4ef09922fd451241ad8be207f42c041a58706155209cc99513921cca07ac3290646228a00dc6cd0532006a06ac1f903ce1eb2043cc7b00db00d4238406980d201b440b82c101be0b544bf83e115522f244504069810e12ec0438cf5010e2aa4036896b12aa021c06a864b0272232c4b0849501ea01a44408979196624a40d280e9027629a405d81fd08c225cc2d18c8682730f241d540f58c9625e406b8b6d01ea2aa464381d512c224a42d1878712e503560438cf500da25ac4aa8087035a258424a806d010e0354554892881ab01b44aa8881010e035409c80bb035a2584324864b12f232cc0d280e907a607f42308ca50d3906b64658aa9075504e6036896b10be132c04386490c9625e46598b6d027a050409c81d501d214a44b08441034a24a42d483cf12e60dd429b8a0081ab01b4043896b11ea192432580d701aa0c3c18b813d0d3a2aa446d80e90b46334468141a58742295457c8973195a192a06ac105027204fc06a81ad034a07c2043c97f00db01b404384bb8c9619242d8869c84e30b041558a190b59021e47982c100da021c01f805700ba0aac25d8d17042e1bd4534818504e203f40458cf11a310aae0318057007e037c16a81df03de0aac63d44bb80da021c02e82c109760334502c0fd137707c409d44bb80da021c03183ab119625a4031805d00ae00fc1608cd112be25dc4dd87ad041e09c2043c2c100da28642d6808712d20b0450c84bb0b5b037c09e82d5195601040ef8c8306da11c2043c5ad00da28640218a41075a25ec04382c10b6628141ce81ed04a1290608281391196281c5204be183de169c16a80db109116b64b4806d0756232c02185ad12f52f56107876f0a860c1e146830703a516b650c82c10b5a2e2e502817104a1286606680fd0279281642782b1020207c460945ad92ee169c2c2897112be13bc49385ad143202ec0668b8b01d204045ed884f14092e2e5348a0703fa11843da4a19982204f442780e901fa2f6c502c1fd048e07543c38d248b5b036c0f68c11027a213c0748be1048d10de0fe81dc849f16c412743d387a604fa127c84f049d10762d9843687a7107466982ee810f018c2d68a1907a60f441c88a05171203f409f80a703e1010e0208043010a021c642841d069526ee49389531a522362036c06d1376200c160864b19ea2aa46438965123e0eac2d188cb12c6255c44b831710aa2e2c4a680df17920b525c5c78717162c824ddc06d0582192c62f864919ea1a742d185af0756232c5ea80df05aa2f24443889509de26ec41f8c1f093622325f0c1fd17b52f2618681f303c631ec22786f09377037c187831701ee0c8c44a84ef16121f4c3e8874b0e7a2f24446889b13762f845464bc992da24841d0849b0902121c21f80e9179231ea5eacbd511ce23bc47688e111d2312c0ea878697ab334467c8cfd09de307c41e885110b2215c4258d1b15f22f5267cccd10582035c187831701ee34040748cf897ab214468d8bd497b72a3424d83a117b526ee277889b111a289424d83a1137510de21b83d2919704144654d2b98be1bca036c06d12d133e667c813a80db01b44794d178582041426088cb185e309e0668a4181b60dba1e3c25303a501b60368977177a257c68583c711b112ee5de895f09de0b044a984bb10ba066c265849514812ef61608105098230bc68344bb8582035c613445589761152036c06d12d12cae26a8b4a879b2d4c68a83551a2e0d6a036c06d11e504e608288cb098204f459583aa80db01b468580df11b215a409c895f078f2c243e6899b113e0cf618b8ab310b908c61c685a5079901b62b48d2b017601b434d895311b20c8c26480970cba257c3dd87c70f82041446589c90e561d5c1d5866d0cd6139c2f8897b091a18d421f82eb05da2a64147851506960d5c0be8295027e0f1c1e4861880db34ac05d895300da257c27784950882035c5de885c80db1324409887f1022243c1648569020a232c20e82eb0a2e0eac0fe821906360cf40df83af0116333c046813f031606b442e8ab30f761f1c3e0879313921cac37787570cda0d541ab815f1a3a08c403683fd0506118a695c9530582309e260809712bd03d608280f51196130409e8b2b80b22caa260c105078b04f404fc13b013e07c209cc105139a112c1d5848d08de11c425983c50a1e05fc09c44b789d613020d2c635165629fa07ac105075629fc07a84910c6a022404081a5096e04e41788c2700cd2f4e5e983bc83bb0774123829d054e022a669c17d19a60d2a694cb0907421f4c3a58bd49a4f213c1284d2583be07b43da4d239a0e0b52690c1e9113d347e06d82d48cfb069433e4d1d8cd631a42f98a3097ef0c6407e8516940328042aa4af986f608aa28bc2c9083a2be4175419389de19744e787610f8a064c0d089d113c2109428b428b85162fda0d1c35306aa0a640d1436b86d20dac47f84ef0901346e42c83a11095333e01f8cce9953151c65483729a330dcc14981bc8dff13bc60f4539861a0d540cd883e860b1c6c35f8301060a14e418f86ff04b5345e14c8b0e9a2b063c0cc86ac974f0cb45d34bd589de2f52689c9c9144a23fa421c8531612210a688c6ad161e0a5c1ac4acd86f61e243aa8acd14e9343e0c98518948314643bc875f13922904686c0e905d60c6c5124d0b861a227a684c08102fa) (q (ReplayFast.packedGroup 6 0x323c43140d181a2038400a46db907a0c4443041ff958e07fa1fbc3f707f61b6a1fec0c505f21b7c37086ed0eaa1c9c0af846506aa2d4c5a48cdc82e70ff40b9496d807e20e2401c85516021b4e26989a08ac3011c12542338e7a1b8a06cc5410ac101a62798a3e807f01a401f881712d623d445f897f100612ec44082f301b22aa467a896107c224a44bc89730da608cc3ce4803807e25fc47a8069117e200c17984bb1101200e01f896b11ea01a445f895511be1f1c119c72b11420c5c42f8233063a2ab23f4cc11109d1e5e06680db0ee900fe01f800112d22ff44b34381870203242314795958e290a375c63305a915e60d6866a8a2b0b1c06682d4807f000401f84bb11e500fe28a800100d200fc25d8579117916b60f78baa8af30ca406f881312be27145128cc914b50dbe1d0859512ed00fe06f844b08e211bc01f840702ca13942598abf0dd60b0c1628c95091a0c641b78103148a06ec1d581eb0af231b2155c0df055616b422780fe8dd70aac2d640ff85aa07bc67b403f81be050409d803f00ae0aac07f8a008beb2e4c5e645158a2a000425d89528a2b17d428a46d59772214a2fac4bb00011456000806911e61b5424a84a1117a257c49383290992018c32e85f50f761f1c4e4872b0cda14541ab829504a216cc4bd46d5844a132432e87c513a213e43dd89c916521f1c39588bd065219ac44f848903360d5c28f827d10221b52244c31710b9068636d87c081f3132432e87c513a213e43e08757166e0ca43dd89c90cd612243e3872b132a16a452681a104fa03e43648627158e2a64012845c8db71e2c3ab8bc508b90d663dd87c70f8a272439589d10cd60d641ab46d9887e122a2fac17105a6337a07cc2db01f20b7227cc4f31a1d0d6628f827d0da906860d083590132147a07cc48901f2117c27c86da81f3122405580f909f31b6436682810cd5122620c84170cdd047e02b8cab04a2091c64a85b3185100060348001116a21dc401811f12d203644ab8cf512ca225c3578be912c623ac2448aa9123d1226179832907421b4c3cb879d0f2a13d427c872b13362d4c2fa865d18322caa08fc00111d621dc03488b5129a047c244856b99ea2592244c8970d5e134c524830d11a10b8e1878854823f25a4000c48919ea047c00084890fe2219c03488a511de081406c88e909de0b8c512853915522382171c331188a230206cc0df01b20b8a29cc7d30fa21d2c39e85388a17289c238838d075626cc24781870a1514e624d858b07422d62244c8f3023f000403486eb0a72218c19480df023e20f426782e310ea296c51242e38896289c2388cf51552101c1d587e909c9047e000853900d2037c43186eb02a60c3c07b8a7510ea0ca451287d30e961f344cd87d50e3e1c5427782b710d221bc32e865b097e1334261846f015e10fc1718489023e33d42b5887a8f1f1eec32e453980021bac034853905e6037c3c7884112da27741798a5c93bb133c52d8af292db112c513847119ea2aa44ee8407075622bc3f4c4b313651e3e0348317110514e6375800100d21fa4572832912da14e439189c9144a02b44294539865208cc42980df144a14e43ea80f70e2a28e43c7835492db01a4572832908962be4391896d015a33d442c4af98466037c5138cf50a7212fc42c8a4901ed2b9642080ad14bb30ec07a47e98dd601a400087e915ca0c3c07b83170652297467a889a95cb00043758a758896011406c4a5f8652292432e85f716351fa63f388a7115a1fa418780f501b22bcc3ea87cd0e56266c1a98ba716a6220c14c8be9176a22da06cc0d9144e2aa41f0816519cd297610289bd09de2252500c2c506d925b64ca81391562265a375c87f00d20f4c37548dd932a272416e87ef956219b2375c8bd0aff0ca4101c3d1015b066c1014001800223c447388670fde2374471857f1552192c47085a308b223b2000c57f00d200044318873065202b42658cfb15661eec3e086490c962aa467a89c90d3a168c436887b075619b443c84e7192a31c2056c0690002218c194887310d221bc2bf883d09920c3c07b82b70cba1eec3e086490c962aa467a871b13921d5c34e85a310da21ec180866d164a21e43e18a75096202b42ed86ea8db7110422280f8800300040cd8a0106520bcc101c3550e4a266c55940018afe044c50082030fb6211c42886db10b6192c55485a31096000442b46db8406297c428420398b228042bf8a5f190e297420b8cc719ea2aa4404890712da1164491400189920bcc19484a100021c343bd8c8d040619643e087570f162df2101c4ef09e613ac20b85d90bb628c43a682030db60b6c16c8acd857603e252fca010652297a000c4a10b1a00024dec7fd137a19b252ec4c914923172520c0d7027528062bf8069116201a445688a70fce192c3248aa90d3a22ac2d18459116d242662d8a5c8aff15fc47948a3921215c2399c20515c915fe2bf887e8dab0264383457f87a201a41e9857f0652254c265819b13410f46682885c873b0e7401a83d0834b07640d246d3840a2a322fac29903320d622d4c03900760b622bfc069117900be017839a88c321fc1e9c8f301970bcc45e400186f61d545668a7508ba075c0ec844500021b4c06541798afe15ec0e28b7e80371e4c4ca8329040a298c09c89970c4a0ae415d81790bea03e436a86d90036) (ReplayFast.packedGroup 6 0x257a114c4530ae608b411486190d8b0b044bd89270b4a227c0fa8b791a45186611682430ad20ebc1d584530ae608b43dd87c70f82272439587570cda19ac63484e70be6243c408887f15a6257c1e8841189a608bc208422992e208a42c4887e845325c412185370f761f1c3e0879313921cac3c5866d0cd631a427385f310fe227c30c895f091220444878229045e1a6e2ed8ace845f066466142299022243c27385370aa2154c1bf8229045e15c41ab839f03322b4c567895e8c3304145698a69073e29aa121c9ad07a108b62b982d708a6005c325822d044a090c53e88d50b3e0bec38b80170c921a4c4ae8441127e242c4b7892507d60dec24b87530f762dd422e8c1909a21cb2116c4530ae608b400b86490d2615a44b789f1124a0eac23c885b09a60fac3c744798c921a4c0d780d714822db407e81e703f200521f5c6490d260b043af89c90cda139c569895d092e0e841f58a55036a03a40f843eb892e0e8452a80e9148204ec42d80bb16410e1e220849707d508b600b864b0ad21924349854d0b760ebc29b8585058221f444e831710b6134c32e87bb0f26272433684e7045a2574532810503fa228a116c0170c921a4c32585850a6e227418b885b09a619743dd89c90cd617cc3e0878b034a31a433687c70e561e4c485893f101a110427a838708f215c4114822d0aa60d5c2ed8199159d0e1e269865d0f821d5c3dd845d15aa0dfc0608387186d15ce2b988388bdf131432e441188822b3c24b84108ae7005c29ec9fd106d13e624b83a114aa2ecc2b944f382e221fa25bc6db10c900ce0fd85bb006a0f3a014c02900662e62229c32311b20fe600b830d113e1924349889c87ab041444a8441020203f4269865d0f821d5c05d80db02622c842318721111a0dd410c83cf086a022a08dc11b03d2077c0f68720823721840f981e30ed9005e00b834d0cc600fc08d88771062198c1a6896914fa2ff448f84a50d5e1a745d88b6106f6258a08dc663069a005c01f883105f2046c44b8377862e200a188c99513921ff42f7866a84ff1c8c4ca871b015e28e20a5c1e7146504862d783d48237005c1918c6511a1025e4e88b32804f0be441c40239222217200bc0170046009c04b40bf913e014e188885c804f075405f40238cc60d34011869b002e025c26484a312120bd445e82c109e6046c4af82f910fe250c408890f033e075416a80bb0cba27a43e087250dbe1dec3e687570a3e11942118b35004e014c1ab8295013225ec1fb8d1d01f3166c20d405385f20c6c191832b05d20bac56b821301d21b14092808d0242014a04bc023069a198c4b64023802e07540118097017f2d94251819f09920c8c194832b065a23641618c7905aa2ccc462851f017613bc4f48ad50e4a1b7c2228b0b14f6026452140978046132400b81d50cc60d3401f87d7104a025c32e87bb1552272441484a101f2207c5b680bb0a7a03dc19180bf0cd9008e264801703aa0d343318023033e128c17a82f902362424376841709e618645b680bb0cba27a456a87c10e4a1b7c3bd87cd088a1d5c1ab851f0cd609f404c8a4311ae048409240238992005c0ea834d0cc600fc3eb8825105619743dd87c515521c6c4e489d110521284646890909f214f407b83230cd602fc05d802305aa0ad417f830104fe07041fc40bf899219743dd89c9064619ac27584a10f8a274464687c10eae1c6c54c84650c4e0ddc17f8d1d04fe17243a240178cc60d3400b803f017e2aa40a582bd903606865fe88368297132432e87c513a220a43e3872b0f76272441588250fae1164419814b0cd617c40d0819b18cd060e1608c5f05aa07e40f386f102122a0c2298183138d068625083570a3e0a5441b8423103a168c2f3861482970c8c063c53d11b102fe25b84c90cc60d3400b82f505f2067c251811b0dda2424160841709e613ac30c865d0f761f1c3e087c50e36272439586bb0eae27443358357166e02fc28f827d0132235c0908a43024a287405d80c5018e03dc16a814b17fa07bc40681a112dd052e3ef87f3057a052a521c0391961186617c832311b20c3430c4a1d91ae048409280c5061e20f45fe885a91af235c53e8a1597fa249246bcaa910d918664308bfd113912de331834d096e198c1a680170c3231e446284ef0646236416183290636235c1868861112a220c56b8c5f05d632643b781090d8a1c8444e81ed00aa16c469348d78946067c19188d905860ca418d84c90cc60d343c2888305d603a4554888d00a2235c09547858646278a30cc663069a2d9425b43f78c32186c2f885d707ee19aa333c5a3116d12de00b803f096e0c8c61c453d861a207225bc03f015a319a1d9c453021212321acc7230e4a27244cd866b0cb217c450a4017807e12dc1ac831b06520c8c1a7883909460be44a1890f102222f446c887f0992046c4e782c10cba257c33387bb0f821f1456b82e90ede32643c9875713a21b140fe821715ba02fc28f808d12ee005c58786a90e6a14f42ba856f07660e8a1acc96d0946067c17c8943102213243c284f306b2197225bc03f096e2806191889f13c70c3446c44b796ca20e21fbca1d0cb106863598751099212dc28f83f713c210a42ec837b034219621fbc5db07ee278a4eec1ed03be00523aac2c105aa07b40ef817115ba04242298a83030702e414781828ddb))) (q (ReplayFast.packedGroup 6 0x25d41338205065224fc4068029002e144c63980f7137a1ff4524899509a605be3918b5306aa05bc0d1401b86521c8c39389950f2604e437c899715d211fc00d42bf8dca049a02dc05b005231cc07b832304cf2d1c126c1950da505a6186830f107d053e4ce89ac80b7016c5b6814f03f207d40f38017069a20dc00a847917ed053e00b830700b60b04331834d008620dc3d98083137603f45b6889d03e6078c00a405b80b6053c4f88924829f21f465e805b01760b0441b80d701b603340a78a6505d20c6c38c802912de216c4ae853709a626b422089a10f761f0435f818f033227243ab8a3f18d219ac23184f50be60dfc5a6414f92ea07f4014880d127e242c4b7885b002a14dc4d681bf0f761f1c3e0889d0f261cac3c5830d079a069407b86a905060afc35f405b80b60b0405d883701ae299438b405b906e0ebc1d5805b0142163c18d8065820a271a02dc0d710b6005c4d687bb07d6198c1a6804306360c8c4e380f7061a0f52014c05b05ea019445e82f910fe005c331897b02d2050c493881303de053c16082d50176169c1a68bd5122221744d684d30f821d5c55e895f0a0a00a41d987ac82870b040f782d50176169c089834d075e1294018820f042e24441d5885d032a26b42698b21174a1f1c3e0895f087e1bbc3ab815908ca050c1ba85670ac62b442f285df0c56099c18c888b061613fc640416980ca016c4bd82f5117a0b0417c887f102605a42cd8217030a213c690824882d3016c03282f5117a0b0417c887f12ee09340b4843703d20b520a7c5b3109e0d6410982488173041c0a780b886b316cc4278c35011505a605d801700ca016c4bd892708660be443f85b305ea22f44a18811102610dc0f482a914220c34124806111b20c5c109832310ba022c0ca89ad09a605a43dd87c706b22724377835718d2057c0478706886f019444f42878ede2b72126c05b00ca25c4114c4a506f606bc44f41178226257c58281fd022d06be18b8b6110b9019602d8017035e2ff453e892500b6005c0d788d5045100c601880648453005c02d81af17fa12944b7837b113a0c5c5b0885a842b326c43e41af85f227f443e41a180c61b6c09e81050759047e10e821b0d6e07ec015814080b7114c114811f03420a1c21b8813002e115c0d7805b049a27aa02dc1ef0b2a14fc42480db00ae016c10a86b702810936031821504221adc6838140835f10dc40980170e92249c2d08063035e21744d687c70e561fa40a080cd1a0e05c4108824c8fd3062c35b8357042a2b223a4c97106f625ec1e884370b36204c41989ad12be1eec4e4866d0cd6139c2f88abf02e2324468387ad00ae1fa412841af835e035c0a04437869a1182143c11f1042005c08f82291936206a0d0c749104220e208fc22908a620740d088251026005c4bd811f03de10dc4938063050e0eb436d443792f6169c22b83af03de0bec31982c516d2158c02b8caf18090a1e2d98063050e093208fc11f124e018c4bd85b31422227a143c251050e213c35b8103027d047e1d783ab102622f44b8897b06f6227c0f482a9062e21744d687bb132a272433684e71066257c2488c95157e03a4081830d023e0b5446c87ad026210dc61f48338882125c3eb4825903a08a422980170892209453e8924904b005c419882511aa005c224896f06f6125c22087d7168d20ce1d783ab0c96106c00b88d5089222ec4b78537113a2d1c18689ad11b21eec15b89c90d7e19b421f8ad8904b11244ae41a1903a068441c481d84520d3423080170c921a4c40dc8bb05e621f23a4c86b103d15ce02e8140860f192c32486930b7508a622985730452028438c8017060e198c1a6804305820b543a489270f66087417680fd1007227c3e5c1f303c61eb23d9c6b7027605040808cce8e93005c64d8aed12490c1e00b8663069a0c1c3a48aed1a0e078c44f4749924e0d7e64d8924860f033406d82c106be2bb468387490436151c183435f86be249a38cc01712ee248c57389748b1f206c4ad40a1875e198c1a680a104860ea42c788d50f95163e1a6866304860b042af897712e2085c1bd82e905da061407e895f092e11044098663069a1f5c401885d19520c3c60081bc8abf192c410841a81431c6440e8977177a14fc40983af0582005c331834d12be0ea4220849710060b5406a80fd14d20bac684821d0d6e0d2c0458137061e028c050885d09a61f5c4bd83750b1e157c3d983f6903b005c5f88af512e9206e05d80d71642216238cc71912ee25c41bd881b177a257a40dc441092e1f5c1e848038176035c590885c8e330ebc16080170cc60d3402186490c961a4c2dd871914ca130465f821b04591c661a68017075e192c32486930b76198c38c895d0882125c3c787f392de216c1bd87d789a62d7c4d6478f86be010c160830f035e29040a080fd0056019c3788083043633fc17447198176035c38bc95d1642216a1afc35f16d9090e16081050982090c5038c2684870b0408284c114fe010c503822d81b603341b84229845a15cc11482430c311b6e2d989848c330b04409892712f6018c2d98a191715090e1148573045a0b0422b83af04860bee0f782d512f6341c2a18be0848708a4112822d0ae60b5c229897105f61c641218943121e15a41d783ab0f761f044e4878b0cda19ac4f784e70be6176c56983df09ea) (q (ReplayFast.packedGroup 6 0xd34063815d013e02844a98977014600045de8b168147198c0b740a18cc627f40008cf50141027e0ae80c7044a198c1a6809f00021a7432489771a2e2c5a04fc15d018e0b0403380a3023e254c06f809f05a9047e1608c5f15ea0f844a740a382ba031c03386630342254416080df09820b5462f82250cc60d344ba8aed0f1e021c19283a90c62113408f831905d206142c1831b0676022c28885f10d6e0504051852d097e19743dd89c9115108b62f685d482bb031c331834d107220d441b8c9b19e9031e0338663069a18e4063803f02ba27f40d0c16f12a506662c485370aaa1e3432e416f82de227a04fc0d501fa027c50c416f8582317c06f82d5064a1f2c0b787b282bb0684331834d0c72031c01f82c100ce05740cc82d503ce07d40fc883f0e42231c44941a182a6031c2b482250582019c1a68c5f02ba066416a81e703ea07e418c851701fa1bcc1b686a10f69066603380c702ba198c1a68639007e15a411282c118be25ec44e8b6d060e07cc0f187b3002a05be0418a0482bb037c4a840c780ce20b441c8c670ad220dc58f83ab13fa20c426786390cba031c3dd8323139219b45128c7e80ff036c0fc82d4807b00f401d857080cf198c03386390c7a01fc41c8b1712ee2ef445e407f80ce18f431d86390cc60d34372804300fe2fac050cc23127a192432586930b5e0eac465407f858220dc4ae822d12e9019e03f88d900b6019c45e894310220bec05083d1056e00a436989ad031e06643dd87c7132a1c6c4e4872b0ffa0bfc3358a4d04f22432050c05b00ce22f417d80a107a1053615b820514c616844ca816e80ff019c17d805b117a0bf402d8943121e20440d08569017e005c28980290da6134c4d6818f03321eec3e387c113921cac37787570cd619b4526827d0d9a01fc36487730dd21e942fb83dd0b8e13ec22089b105762b1c0a680c908c600840ae41a180b625dc05f80a180b6250c487881100521b4c26989ad031e06643dd87c70f8226544e4872b0eae19ac3368c69149a17cc68a86d701421c1c5318acd132d028636484410b520e04567406780b620e417d83f900ce0b0402d897b002e198c1a685690142249c2cc81a114d20ba40c280fd06960a4c5a78d070f5a016416a803517310686409821b043a341c3d9406787f2016c41c82c11286204c40880170a2600a417d8663069a06844af810514e6090c53484c110fe0a3c05d80d701b61adc1a5885d08a604fc28289ad00ce12343e383af087e1cac54983cd0ece12aa0d0c2fb00b60f4402d897710720b044878811002e00a436989ad034206643dd87c70f8221fc4e4872b0eae1e2c335866d18d217cc2088acf0d8a25c429b858906fe176c2a844538582016c082813f0982017c06b83ab10ba2b4c4d684e7143d0bee22983290cc61b9419188d90592199431d831b0cc61bb42dc41a18882186424b861912f6115c54987d7017606841bd82fb12e11b9645e870b17d622ea2dcc2c90b721b94539830f10a51b9618788188b731b941a685b914e633d458b45b98b7220c42508c1e8ddb1b943768a73162e326c67446ed906e326c41c46e5984629cc49e45d38ba607442a544558c7a23f205bc0b708a91afe00480130de508b60828c2f0c9613041168cbe8b73308c41c8aed1051064e24d8192864b07d42dc42f785ee0c920f0c1e10d7d168631e85a08b1f19042c741938c76064a2dcc2d1179116a62d48794806700cc2dc46a78d4e2f92192c58d064910de31e84368db712743f546bf85962f52146c2cb0519189626187608b8718ec5c044f98c7e13e22d0c331137914e631f85388b3b18fc5ed459586461f222c7c5890e65077600681dc8af30b2c51640b9859a02e22bacb6b0dd90e1e31f8386883b018420e440b8c7e2a321d8c1b3076107962a181e480830104550402f881600ba2acc62308c5155e020810b011513fe02d897a844f2c4c09540d181a22db202dc22700b50d4e24b8a7680b7016c112802918e603dc191880d127e20844ba889d062e216c4d684d30f761f1c4d089c90e5606640c78c690e0e0d4a262cb7708ff294c58a44798e821f541de847f0cd910de3b489b90e2a1f3c2bc82d887fb176c2ec8b5a87d71ac462943e983b21aa21d1c23707450f565e98ae887830ca452e43a380a21c8c39c87bb16922cbc5a983c10cba30641f4430b894a0c2a15fc195018a0afc4d6405b80b6089e4fe801680b7016c43e832f044d07fe19480290cb62f7c60587bb0f8206440ce8297132a27243c586b30d9207fc33587a7070607642fb85c70aad0cbe49f880d15da2494252889d062e216c185c19509a60ff45bb422790fa20dc485856900522bd43258aed12de1614492837b113a0c3407b8323014222ec11385db0bb208dc3dd89ad168d08de15b89950e36272419783010cd619b42588744844f196c53087bb0f8226543c587fd044e156209cc31710ad04761878840822b014411b40ef840a0ca401480170a2603bc5a983551692064435987370eee045408e87bb0cb6197426889e10b82170c33587d50fa21c5439e89970c4a15d4079858b074504764ca81390b3a265a08ac4c5088619743dd8995132e047408a8ad481df1c8c3928995139204e44cd89970cd6197407980ef0be6134426289de80b7016c43e4267907a068e18b886080b7016c45d80290652) (ReplayFast.packedGroup 6 0x6c0ca858d00a20be40b6849f045e2a1c01d82970532105c03d83d707b20f6c49f8c1f13fa2d2a117c01b05f2044c0ea816f16da226c07280d30af21c8201dc1950b1a014417c820101d20664095803b08421b8a100c2c1138e0bb418d81fd06aa264411a416d92ba27f43ff892f00a20be41198957045e0662027c01b05f204a408985690c720eac027810d02da23dc3fa88ab123a0ca407989970e1a2654387899b0e461f3c32d8c1916922d4c34d866c82db006c2c485370c720684100816d0daa3284115cc4311050806028858906d20d9c47f88a7093e0f520d0c419082e24bc5e388ac82db05b431c81a119421f9c11541a182da075c0ec81950c720be445987ff06520bdc1028bdf06aa1f1c2ed85d90e4630544ca874705b60aec354416d832a014417c81a1115a229c3f3816d116506861948a5913220d52027c5690756006c17c81290cc6013c492888d062e27f4186884b057a247c46c85951239013e094856907560894331804f060e0af20ccc19505f2301c553812b05321b7c4cd81a10cb5013e00d81290332162431c82f9040208cc12182d90daa1abc1d084ef181209e4155804e85b31624121801b046601440ea863905f2065417d82d915662004480822a85f7006c17c816f112908ae1d0849f03ae076417c819505b2196c60c8c150a9e176c3a38b5504561aa4076848485b31eec3e387930e562c3420541998ad20eac3318201057a0664446891f123a13bc24e8c1f130d0af622589b315fe0f9425985f4833301442c4863905f208cc12181990daa0e84357819f09de2bc43128a871812273c2f984cd04f20a645c182ab86ce08ac1b54279807200ec2ce41ad89de30220ccc589048608cc0d683671202133c0cc4243883224bc57889328467129c24f8956835b06542c485370c720be40d6803d046600da0d6c2f902da06b44ab822f81d22c7405642018ad2089418341ad80a2162417c8195150e04ac60382990dbe1e244cd8c9d0343306460a85db170505b61d0849f00a2162429b82f9032a2a1c14b829902da131c26a81a10dba1bdc5c7812b046a08045c341a18c721e4c4e4856d0be62b3c5c1866c82db065424f805105f2066432e837d0f761f1c3c9872b0d76102c1e6812b04022c42094c129045e04a45fe81ac825305b40d0863d025225344588243112504a631e801b069a04a4138c57519e622d2094c61f025221e44368877094a0dec2648b7282530be40948cf312c504a617c8271025233cc48f412985f218ec31c861f0c3a0144252837b0b1a1f5c13c875d0eb21d5c0948705131e1f0414b8299077a15441b48415074a1b442ec8735065a1c4c1bb42798c3e117426486ae84e3223444b88890fc6223c22c41a1803605b402d8873129a224c12181a1116103ae194819f180e30245ef80eb09d60faa0d0c94d05f2224c19480ad0341019e194819f05f2019c6048bdf150e19ac27583fc84c70ca407986da8487006c48d84a710e60be4028831710a202b460f816f063613bc0f981e3138e33f408487b4845f18e42af41ad80b625420b6c01b13fa05b20d0c31710a1064e079899508aa06b416c416f803606545b6830d0176236423f812c82db254402d89250c3e129444e83170fe505ae2a08cb6829b136466d411f805e0e6c204827481bb03744d540c7806a0db2050c0dd0029013e195858b07422bc402785f3099a064a027c3a115e218942f98b83009e2a145e7409f8a6e18a453140678faa1f34395899b179e2ea45a98bb48037028403380c712a6027c45e863d0652037c409801b10fe16b4331834d007e037c409887f138a11bc25f897102ba050432e818b0a4e14943dd87c713921cac33583570be20a544bd83f70c2e16142cd841b0bae14dc63e401b8142019c06389531026006c4b88be9113d006e063809f069a0f4c050806712a6037c33188bd0c7a00fc4a18811121e227c00d8977023e18d422787cb05a9047e4bd863d0652250c408846f13b212fc26c84dd10ba197444587bb0f8e16fc131871b0e5623645a9822f056e297c0b58cb8803718f4194858900362d4c52683550532062c09d80e9132e1c34387899b0f9e306432d865d0cda05b42ed84af13c1031e050809f018e047c331834d02de053401f416f81be27f443e88d50c9229f4155863508de0574293814082bb018c02b8c7a823f0894050809f0cc60d3408f8001029b33d4385411f8142031c28989fd023e053457a880b17d2226a0a6c9fd01be198c4ba8aed0c9222740ae863508de11c463d85270299057616a815503c607cc005801482ab0c9416a414d805a050208fc0a1018e027c1e0811f113a203c5f4411f8c7215a4112809f197a24fc485880d103622ec4b78c730036081446c83550ffa292415b814d0e1a055438e8300818f019c050809f0cc60d34458863d007e031c08f8872818f22c4331834d0c7a00fc063894f19362542063c8b1044a198c1a6863d007e15a44a88bf115ce0c1a050c09f00ce20b441c82bd0cc60d3429e80a119ea20d2050c53d1062207c1948837103e08142b4864b163e168c41483ab021a20bc51284ef0a71027e033809f018e02844a9827110fd028603380c7013e0d340ae8271014221f20aec663069a21cc410894f0c7200fc08fc44912a1031e04f82bd1071028e07280d30f5d027e11280670cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x21f401d8af50756236402d889d062e07d442d89750646006c17c8a810e46272431c866d124a139c02889b302de127c4ae411f932a1d7c08f4129869a0bd42ba411d80762fc4639405b8076235408e803b0036198c1a6812911b20c8c02d891b129a21cc0cf82f906aa1c8c393899513921b845128c33129602ec0c188b10c7a0adc3fe866b14c625440fe85f1129e168c4e0405b869a016c31e827100b618ec31c861f0cc60d3409c8b650ad504e61a682f919da235c0c18877094a12b2094c12918c2016c30f82fd0cc604e41268b6505c504e61a682f911ae12945d284b682533184331805b0cca04a402d8cf3100224cc48f887706160b8a094c34d05f20d3c46b8877094a13244e7411d8076006c46a8bf10217254402d887d0c720cbc4ba4097965224cc3e9819f012d03d64e489950fde28e201dc1290036044c331834d0076201c08e844b01ea21e425d864b0c92167c4e689b3021a042c2908bcd01d622643b7820f03ba0c341a58083079503d6094811d0896248400d81130cc60be402880f5116e325c086863d027206644b14139973a25ba07ac34d01ea08d208ec11d10f22ff44b7411f8f222a3a08ec9210036014417c8959093e18ec07a8963033e13bc1318c09116e0c6c4e380e902561b843be8899134e04e207ac9fd12dd03ae2168c4e80972abc26186b4808714743bf83be807704a400d81130cc60d3401d8043009604341d58cf5022604341d58b9d104221f2025c043007604a400d8663069a012c07a811b01d633d4498411b8cc6148c43b887510c613bc17a8cc481eb03d4224882112e903d610a887a8097006c02580f510da247448f849d01d503d600d8233023603ae00d80eb01ea0d3464786630a4606b436a40f58652047407a40eb869a323c0ca80eb0b62047c37f88b5065203cc6038897008e284208fc8b312ae0ca4056411b90ee067c08f404b809621b422489248097198c29185870096062c0ca811b089209e442d8635089e038c4ee82d4823721d443e883d093e0e8434980e309be0c9c23a85350a5e10fc1ba842309ce1e02025c34d023e323c22485370b0e068433185230556257445d890b101a012c026849f01e60e841948bdf05be0d542ed85d90412082c08d411f8a6e161c0d086630a461f7c434887510c6127c07983a105ea0ca45ef82df180e0d542ed85d90412082c025804d02371c8c3af84f6808700ec094801b0236010c50a886c8237198c1a6811f046a198c1a6816d10420b04225804510c2055407280d30eda046c2a3821b061a0a320b6c87b089225d208fc44b0cc615a431c83ab057a047c4fe819504f1047e1d589b309ce27340848663057a112c1a682c10c9227f4183852113ba03fc5e6842d009e1dbc107831b0cda1f543958357052a2274186811f03a20a32021c03b0252006c02181130cc605b441087e1058215e4430815501ca034c3b6416d8226198c43d880b15220b0444d815501ca034c3cc40438036044c331834d0ad2010c0b68b4717fa099a0b6c01b046603ac0b686ff17fa21d20b6cbfd10ed03ae4b386ff12b9010e1608043060e27f4548804f00cf271407f404f81ca034c00a403b80360be4027803b124623dc03388ab065218f4492888d1936247c0cf8b3917be1c8c2ed85d9046e278a033c1290cc60d34033835f0469019e00d891d06be247c24e86ff0486212a01dc04f00360be4094811300a2163401d8067089604340b680eb04560ca431e86af0333129c0c8c19f18122ac460340eb8b1a0be40ca8191065218f45ef80ad06aa176c2ec8801120224cc075419180a222b445387e7116a129c12f8c1e82db112c5ce827905f2065445d890b127e2034194863d17be0d542ed85d901d71c8c3928727139223744cd86f90cd60ae415d8c1516b61d3411c86b080cf014417c86630752148c0b681990466064403381d903ae03ac0e982630d5d074e45a888309de0c3407a8c08832323fc45382631201019e028858d0cc6148c0e980670b2e08cc17c82d904560ca407982630326301c21b88010e461eec0c8819d16a6196c60c85db16962b3c223848280cf22ec4b3890b127e203403341d3901224ec483896500ce22e20ccc16d1912326c5a3416d8b1a014417c81950556074c64d823302da0bdc0ec81d7033203ae3318523116624bc3ff80eb12ad05b60b688fe85ef0b640ccc6ff100222d4079893303310b663318523116624bc3ff806712ad074e48381d2855722ec4ae832901e6127c60341d39262202449d895b117203cc0cc403b803604a401d81d30252112c331834d046a19243498279864e216a0e9c58d00a20be4331819503a5097e558819883a7112c0228225069a192411a825f03aa2db406981d284bf0d3411a86490896011411282010212074a11ac2bd045f33d41d541d385821a4c183889d02aa039400a81e30a8e086c0e9825f051900ee0278129007608bc4238317111108be36a801b02260b0411781d516da039406980e3160a1e0c10d8858845f198c1a68043044a006c089822f04861f6c4268234848718ec00d82f9061e236419181ad835a1aba11ac49f0c76163402882f916022154543820109de0a5c14c80e9181204ac19686df13362ed2117c9fd060e216c2bc80e309be27645b68475089e2eea01dc01b0076242c47f89fd093e05b637f89008077) (ReplayFast.packedGroup 6 0x1eb410780310b4e25ea00bc01b002e050c27f404b806e21fc02588d900b6019c44f8489006e0c8c493801b00a20be454087250e4e266c370801b032a112c02180370cba12fc23780bb024603a44e683ab16ba25ea033c03700962364493887f0cc6257c58b889f0912006c24f832300a20be44a18811121e06545408c070e461c9439380ed0e3627244cd86e10cda19ac5c7812d09ea196c32e83ff0b82055c3a683030602070c358405b806e012c46c801b10fe0be44938953098a0f42021c0371286243c00d897100b625a40cf8043117a0bd4194863d015a02fc46c80ef09d63022021c043006e016c4b48663069a012c46c832300ce025c4a980af015a21740718754815f00dc00d81130cc60d3416080690eaa039406980e30f5a04d418c4097803600a45b24067806e012c46c83230086006c493805b12d2129c409866312be2c5c37f83c910ba254c16080e300cd01a6014828712a607b46534043806e016c4b4801b10fe0be444f8043117a0ca4029c0ad0911010e01b8927003621fc02882f900b625a4253819f12e2250c48782d700a623641918043015a2ce460384770e461c94393871b1392266c3708c8b0cb6197461986d70bb6130c05580af00d203ea029c03712e2016c4b4887f124e014c04b801b05f2080a04bc4770592006c43f89431022243c195832d06360b5c028858d05f2129c0cf80970e4a1c9c4cd86e10df22ed414c8b3c812f0cac196805105f2129c0cf8bcf1a222ed436b87c70d7630cc65a812a80a700dc00d805b12d2227c49384a712be1bfc029405b806e25c44a1890f0036144c02588d90646016c4a98155012e22f431e82b702722a3c4af8c9f01ea047209cc3230e1a2654387871d13361c8c3e783011832196c32e8b150cda12c426b4097806e006c4b8804b012e016c4a981130cc60d3409c803712e2025c02d811b92a6006c089811a82ab00dc4b8834d0036044c025809700b6254c17a88bd0cc604e408dc11b113d04e6160844b0eaa0c9c07280d306320a1c3d68135841e06141a588d303b9046e16081e905aa03940698a910f5903be15b832317be0d542ed827e80b700dc4938229003500a64bd82250cc600a431c8b17058225dc63582170b36016c08482a309e6092204bc04b11b20c8c01b8971124e250c408890f003621fc17c8097117a18f415b80ef12a6046c22588dd023b0c9c3918b1510b9046e01b89270096236443f801b12e2227c058804281df18f42c682f9064612941bd80ef03fe2dd42ed85d90745025e01b804b11b20c8c4b8801b05f2227c49380511026198c160809712a602c41aa87250e4e266c370865d097e010c2258bcd085a11bc075839b01760f941f381230cae03a431b89cd0a8e0eaa021c9431022006c331895f162e010a058c1950911010e24f805105f20c8c1aa8c070e461c944e4899b0cda306432e84af08fa14ec0214097806e012c46c801b05f2227c49384c50911016e1128c6b042e166c084855709e63082025c0371a15010e24f80510b1a0be41aa8c070e5603b44fa847880771b1c3a7842a806f198c1a6811d0976047402d803b0036044c331834d006e236419180430252012c22586450756164429f89d50d3a2d7444b819f16721c8c393816d0dc2218c4558c3300a202ec23784bf094e107c0c8404b8252198c1a683a90236012c0aa4043806e198c1a68043045e112c02289cd13662bfc08484b309722f34216836d17122942021c135027100de0898663069a00dc021822f0c89010e01b8663069a0ea4021804b8b2214fc4ea857b02f21a743058af6808704d408980430d4e012c0948c6309de28943ea87d30e2a1d2c5cb8c3a808704d43318523012e0ca4196832b10c622ac45387e7116622d445c8051033e010a01bc663069a00dc67a844b008a0b241d5850b139a26cc57f80b1096619545e6842d0c6e150c1b640378cc60d341d480370592164429f89d50af61a7430585fb142e0e4c32a89b6826b08cc0d0891e806f05bc0cf81a1026a00dc0cc41a18466127448e4135826a0666325830f0b46216a09ac153026905be48f82e304660c3c0ca8135006d055633185230646012c59c8c090e4613bc4ca88b30f3e256a09cc323027221b443b88750b86099a09cc323075205542c8853f0af617c409c82f906461abc59c872313922c245dc884282ab0be41918663127a05540cf8b3918121c9c27786e112b62474619858b00a202ec6038b6d01d2075410041558cc624f448f895712ca259c2c586af0582014417c8323032a2a04603872b01d211e44e3820105da0dd414781d513ca0882025c91f12ae22d46508964808713bc1d0858b0096010c5788425084e233a09cc663032a04e41aa87230e4a27244cd866b1566339201bc13906aa1c8c39287270e52266c37089d1006e3194331893d139219ac33684cf1a262894330851f12b624742e08c6915dd04e61a682f919da21b42e18876826b2c0418d82c9026a319437f8ab310ea24743e3805113f2271a09ac663127a0d3417c8ced05d621b443b887b09de0e8407481351805047601d88d50239047e079811e823b016c01d801b023a236409c815517e221f20aac129064605542c8853f193622ec0b68723162a2d1a0b6c63d062105565f88975075604a445d8925040a32842d08be712b904e608e803b17e2)) (q (ReplayFast.packedGroup 6 0x1a344668b9d117503b64c988ba815f1a4434286830a0e250201bc02911b20c7c190831d006e005c048c8bf12fe02bc4b5819f0946132432e89cf0f821f143ab89d101da2584220809081db25ac2648947102a0d3423b8aa912523234359877709fa2c645ba80bb06f6060c4b940af802e02bc4bf4091974a0242057c0170c921a4c4be409190be0c5c45040378052236418e8321063e0c6c048803701da02bc17c89c701d2192434580fb913a0c5c4b3885b09460afa057c091006e02bc4e380e90c921a2c18b80b58226259c43e885b09462ffc15f40af812200dc1a680fb0632068c4e382c115121dbc05780b5020e31dc31b81ef0a960fc42e68cca81f70d3418c89c70212068c057c15305820b9c3b786f3015e03be0f68b6c81db0c6c18f831d006e04a445688b5033e128c06ac8830032310a01bc113006e1a3434286830a0e035416089c70c8e2c0c08782e916da003c1488577047e088206ac8b3088212645d2822a8123236400b88111286341442e8195018a26b426987c70f821f14377875713a2057c0ac8abd029203544b484a300b6147c27e80910fb10356289808e817f0b04409828719ae07b46494029863600a420b8943017e24cc0cf805a817f005c4a38651006e24bc2208499061e2e9442640af81c21ea417386f2805300a40ca816881270bd409488bc811f32ec517895e80c725744af899310e900a600b811300520be418680399142227c5ff8860805305a401c8725005209ec1ad4029802e0c6c0b48019094612641868028803300640a7835a8073266c4d64019857e00e426980c5135a1f1c3e086bb0dde1d5c096815f08ca024c00c817280b727a43bd88c280a717bc60c89e109a2176c33040378d1a28ba014c8a1112e227444a86510d2228ba00dc5b300c6284200bc0370036005c4b48029117a0bd42bf4029806e227c00b896901da014c01b889f058200a400d801712d2067c4a188110cc60d3417c830d10fe0c5c46c81e910ba2acc16a84cf0f761f1c05d80e501a6272439586ef02be1eb41ab818d011e33c402d89768097100c4bb4017805200dc00b804b071a02bc44f81f51495019e05784330b4a08c451b80670bbe0532057c6310a8205344c0406785c226041d6844f01aa164a025c03712e2005c0148457003602fc44f804b117a0ca4033887f062e21740ca8bdf06aa175c4bd8723086616cc15489c90c2a17c40854067806e22f431e8329113e02fc00b80290a26115c4a1890f00360c3446c82b702722a3c16e8a6312be327c0748a0b12ed012e01b8971113e00a400b804b015e21fa025c037017e00a444f878501de236400b84571286204448783af00360c5c42e8195162a1c8c39287270e3627243c4899b0dc2197460a8c1909aa1d1c1ef874d0e621c04085804b04fa2d6c14c86390a6e162435980670666012406181228097005c01b802908ae227c3c280bf01de236400d831710ba2c5439189c9021617c4392899b0cb6175c32e84bf12f610cc40980fb0c2a09ac13787b7023625dc0258b5101d618b422685d51115046e01b801b162a1c944cd865d09aa243c4a18c19182a0f7c38087470e621c9c37c87890e46272438d802908ae204400b83af0a6e1624634823900cd042e331866b0cde18e431d8b1709ce25dc64f8ac081f700dc00d8b150e4a266c32e84d5121e250c60c8c1507be1c043a387310e4e1be43c4872313921c6c4bd802908ae204400b83af0b0a166411c89770a6e31a403340ef806e342a05fc029006e005c00d82f505f222f443f889f015f07a44bd85b305520b0416a824901ca034c10787ac805300dc4a980ed003602fc01b80ed003602bc01b801b05f200a443f40ed806e280205fc8bd05ea02be12683d080d310b4236838915c5012e318854701d500de01b80170cc62aaa021c433083a284a01bc037002e27c400d801715ce115c289804300962364485893f168e25bc58a87251336306432d8c150bb61cb43a686a30e8e1dac381872f15da29f443e801b162a1c9c37087250f121c8c4e4871b032a25bc406890b0646005c1d78975197a18e463485370cda019c0248b8f0186048c23d84a880cf0e142aa81d704b62cea025c30d002e2b9c44e4043802e006c17c8a7d10f900de00b801b14fa2b9c085403195ea0eaa00bc037002e22f4194863d0086006c17a8031113e019c4a98477193e012c39189c90cd619b4392899b0a9a250c487865b0cba17041ff84af0bb9019e00d824d0911012e00d8b39150225a4193885c806300dc00b88bd0652006c17a8043124e257c1d48031113e012c39180b106a9012e24f863d023e0dbc24f863d023e064c1d089768063006c45e832905ea03cc24f887f00a2301c0ca83d0802f00dc02180170062012c00d8663069a07bc16082d503c2244442e806700d209344a9809781ca034c3d64069806e005c0258029015e254a033c2c103de0b54331834d03c2244442e8813003601a41268953012e019a034c2c1102600a40348953012f0c24677405b98d21c1a00bc043006e249c0258663162e005c08d40318096010c01b892706360c8c46c82c90062016c4a9806783de329c143405b86360c8c46c82c900d2006c25280bf00360afc07482ea806300dc021804b124e198c58b801712a6010c01b804b00360c8c46c82c9022607bc16a80e501a6) (q (ReplayFast.packedGroup 6 0x1c41d540bf81e61d7c083848709ce280a05bca2113ae209c1d5810c815f16ac2cf810c814b17fc3a189bf0b020d043158ba101c101c62ff88130a0633845ab80711115023e28180ed16ae0532039c95f193e303a037c62b16e1019e00c895300ce02944bb81ef0b4e05ac039808f063601ba052cab5148e0ea2037c927003222f403789530ad20eac5c2895f093e0e8408386dd0e4604ac1a88047052a092c5d08222811f0b140a585430bca251431b407390261a0c61880af0bfa0ac45f787dc80df03a4079895f193e27ca035c8fb0ac9018e33a822c80b72e542c7405388a2142424640198032005c029897f05f2220402acbfd12f9014e00c801712fa005c00c897f13fa018c4b540398e720ef200cc0190236044c5ff82f9198221f2010ca5306a9007e0628c248033007c05b805312d2132c037802102160be44a18811032a00641a6869f00aa016c39286df0ef6139c1ab851f013201ac46c833f15c2183401c406b818a26b45d287bb0f8e189c38d86ef05fe063413b8706807303140ca806f05f221fc160801702260bac0748125008e284401c4053803e005c2898cba8043024c085401f802e044c08d82f9012621fc40982c118ea007c252849900de249c4af850319ae0e2c1d98081086a0184279853306b2029404e85cf048e0b9412b86810c0a174458382750071007e08d82f910fe024c1608813016e014c4bd80b70236007c4b484cb02260be40ca80c500aa1dec28f842300321c941ab829500b6139c1a68153037221fc04982c118ea243c4098811002e01cc30d85d70d9e19843138443088a11043dd87c716de257c38d86ef017e335c3fd815f067e05d4035802111b202a43b881bf092501ce43f81130b66169c493897106f606bc01c4053842e2a243fc809305820be443f8153002e115c0898ba5088200e44af81e903d62a0c073401f92f6046c04982c110260be443f801f0bfe2a242cd857c803f25dc08d890f1286204c40882f910fe024c05b80c5032a006400b834d09a6007c2eb8053067e1fe446c808d0cbe2a543dd87c70f82189c22184450e361bbc3ab82ff02be063412a846480a7014c2208a9480a7144c039895e803f02dc08d82f909a6243c4a18813102221fc04980c5032a054c00c8017069a045c0478347067e1fe442788d9011a10e43ee86170b0a16cc2d385f1124e25c429b837b08ca2dec3ae87590d72176c2ec86ef131e014c0af818d0aaa051c0a489e1003e076c0e082070509023e409808f05620aa408e86510631045e17c881310fe024c00b834d052a023c3fc87dd16c216cc2d3892706f625c2047c513058231d44098c3105d20bac44881fd01d217c42fe888b085e186c2c285b30b4e08fc493897105aa13e408b8073811e1944039411d8ff202ba08dc0b70217065400c86d280e310bc2ff859b080a1a1c308828900e102de05b82f90226042c5ff8266821702dc17c80170226217418b8038820f190c08f40fb82fa0d22076c69115b503865db8348816f02dc1e840d594c62e5457540d1867e0ba205bc01916ca2e7c35740b59346196a048c2c118bd01c6206853080df128c4b4406380322d9202ac9e912d1014e0ca80c502b10126324897e806f02dc3dc40298a9618da011c3f300221afa00cc0170052006446d831f06420c7404840198092008c02980370c5e0c6c00c89c701d2015466082f901f5015643b887d09921a2c5f689d70cba165c2d788790f8221ec638886c80330124011802911b20c7c4a1896910fe067c25182f9113e0064244404980922e7c4af844109322e941e840498052236418f8321006e014c5cf80230636140c289862f002e0b9c326864f1022250c445897b10fe32ec1fa82f90d0e180451480e90aae023436386c100aa21740ca80c5135a134c3e386bb0dde048c0af804900dd01560d384e11331008e01b862f0636014c22b811315121dbc17482eb01d2008c02a8c3d00e22ffc15f806305aa08fc3254071875a07f422b897712be25a41db84c90176197416a87bb047e08f40f7839d0f2625c4205892680ab18bc17580e918ea1dbc326864f0aae042402a406381761ec44f486df14f5015611282e7069a044c02a8993016a2774068405595ae0894445897b050e13cc427843100e2015416a80a901c206e2011c31b00a600dc00b8029069a0894011849900c601ce289862f05ce2e7c65d807280472e7c289862f05d231d43b782e70c9a193c445897b197610bc039895f08822e94011885d05aa13840d3823f047614c433c840480e725ec327864d11161dbc3178c7504d20bac54482250a062b5c2ab810900e60a1c343884f09e6054c03880bf0632182413a40738c5e0bac63a876f0c9a193c2818b9f15ae155c445849312f621744278439036201cc05440538052236418e88bd063a014c45a84a3033e22b4049831f01a9014e01b864d063a193c4578321063e044c07681071166110424c8ba510821384029818b033a1264431868d0a260fd43f388ad117600ec5738b9d085e22ac10f853100a222e4273858b07421d8c1c340538932218c346851307ea1f9c456809311762b9c5ce842f1156087c02888b90b160e84085865d0cb6175c029835b0e4e1b8439d8a7108b60ef2029c7e7114e22b414a82990c36014c333410b80a21f1c3e0872b0e762d2401d83be820f) (ReplayFast.packedGroup 6 0xc14f408b8006022a0c1cbf30c9105f608481230ac505ee001837100321ed400b83e306da0fb462784710d9613943ba800307c60fb41f78b9f111505e63b2848e81c315a407040d98ad2174a061c0c301b100d601a80d882eb24e406c41738ad22c1a0b7ca8901b105b661780d882d70abc06c41698af203620b3c56917ad058e50b80d882c3286c06c415f837a03620abc569051505565ae80d882a32bb406c414f976e03620a6c21f01b1052e43880d882872d4406c413d969e036209cca0b01b104d610880d8825b086c06c41298a8e0362093c21701b104962b485ba8247164406c41218ad216f208fc59901b104762b48604823715a411141178b06036208ac57b01b104462ff80d8821b15a42a5410b8a8a0362084c53f01b1041e2b483ac81ff15a42db40f58ad20eaa006c98301b1002e2cb80d88007203c409800d0006002c07a8817002e314432440f59982204a079c31b150103b6009826881d313bc3af89c91a1a120a073c145060101ae226846900d5036606c897681c30b0400780fd15f5036606c88ef0626226a06cc01712f233044ba402197fe0082062c8fb167d01ae318844f00d60dc2061c59b175e2a2205fc39703f21bac2b240af985630b2048c3a101a9001663d8471000a0242052c38f07122ae2042c6310a9201a2024c021009100e601c8648807f162c08a40399892000441188870072239c18b801f803e211201ccc5711e21a2c0008823010a02dc2da88a5110e3134624830d1182029415b833111d219142258071073e219c01c803f01c6211455980f50f7500fe1cf844b007e31ec47683a701aa23ba01cc44b0662039401f847111da0dd41c788e101ea129c028858d0071021662b88f10d1600044118c49189a2e8c422801f11ce065c2678085163e238425389cf09de02ba05bcc8f16d6219a057c23511d102964528b671646323c433403f8fe22eac0f381f90f46113c2ae864a800300044fe88f08003000447380df007d0246016802e80030004042c64b0b4623c2000c08514fa2bb4477809100021fb4478400191ea18e4000409195ce23c2042c8e10122021401fc03f0cc63134324403f807e31bc2da82c10981024647680bb01ae211404288eb14f21d5c3e08ab2810b315c32440478bb2196200fc4d31476031425184d308ca2d8c57e801f11e60dd40cb84a30ef6269c27384d30a3e108c36f80c5010a03a40928047076a238409088f0810b23a421f848c80cf0adc38f871505b60bfc0fe83c680c7005c4aa8019107500d62cd893880670a8c5d08246805f044409e4029863a1e7a011c0e3004611d41608c5f01c60b54011802f03ce156c063844f005100be07182c105aa00d418b830f18be008c5138033005e0e6c1f28401014a02440b081fb015e003c033817b021e0d1433e40339a0a038c16082d5006a0c5c53e81fb07120b0462f80e305aa003c03381c501860d1c3fc82ed08963334087402988e61efc66c863680470b0427184db005218b4011844f089618c40b28317061e137c07180331a0a2db43248067038e079c3458062806701b444f80ef05822db4324864b005607e434581410bda276c0198603043a0992019c033087a0882036c2c11a5500a618b84e309b60b04071808500da00140078011016e0b540fd80bf073629f4014406d8582240c32686370a9203640368b6c81b30b0462f8372810b0c5c27184db05821efc481402981c611c40b1831709c6136c26f83150582030c043803518be02141b681fb002223e463a864d0212022c31b83ad0052107434f85cd0d01030e67581ca817f038c50440b982f6043a042c08501720db205bc64d17950246071809102ca271423740b18c9e12f2014c50d09720fc401440af98be23e417681c507c50296160816702a20c5c17582ed18be1fe40e281fb047608f40544067838a07241744043883232e42fc4021808621f46608020809b1a2c05b40458bc60362021c0210086039c089806713260114548804f0099011653e844b0c92192c022859f01c226ca033c0210086039c03388d9014a2e7c4c98317160222ec18e82b706aa1c8c4ca8a8f12b90296089807194fa02bc3254067861a039a026c1e916d9010e00c8873004200644c98950804321fc073802101ce02c402180e7009a0d54392899b154a0cf44b4404d917a041c0734043808621fc07380218032254c16081e9062e0b5442e80bb01ca034c0ca87ad041e281c3b7818501d20c6c0ee80470042048a021c97b01ce21fc0338971117a01c424480ff01ce21fc00c8953055212240a9834d022601342198ac3158a05341d68042809b039c43f82a9091206540f4895f117a204c1a689270752013405f89770bfe262c05240bf893e03cc32183a10b0e02fc16f86dd03fa1584095404d893e039c43f8489032a03cc321890f102216142cd841b05be0e841058209017e1b74093812b018602f4026830d0d522364384829b0c41019e00c895303d203b408580b100cd01c643f807101cd042e315864f0c9a17ac1c9856480e30064038897a81ff03fc4b44107863a278a038c8bd00e225a424480ff93c602b618e80ac81db0aa40f48b5d0bce169c2b38613149e052c30d838d0c02088c4d4843a81cf227c039868b1139038633886770ede023e1608cef01fd01ce324889e80e311dc4a98073011e)))) (q (q (ReplayFast.packedGroup 6 0x2be134801712fe0b04040810103e202bc050c34d0c9619242d782390499009626584950882066c46f808f076e307c3e28025018213a44e88b310415023e5af88de805700ac3d6407587ce102403a81b28057036c077400d818629f4006808f019a1fda006c00d020a0282006c0a102020ebc04781d5001a00ac07481b1035204bc10980c311aa071c043895d12de1e1c4a8402b811e00ac02e82450332192c4a4819081d3023c16981408187023c05080fd02e102864ff81a9027e023c11e805d03320bba047c0a1018604fc07480a1011e0174120818a818703a4109808f018503a604781a103820d7460b40c382020b9452b808a81430694061408f824e084c107808f01421a3c68340a1824e083c109808f0f2e049c1078213011e02841048d0681430034093820f0426023c16081a90276052c31f8d0701760d3434a80a1188e125422081cb01d21d4a0a5c34d18aa257a09dc10503a206e2047c1a90306023c09d412785820574123805d03320bbc09882d4801b049c0b5800d048e01740a5400d82d60034093814b01060b040b780cd03be07b45328339034606b4303815e82970b040a541a1848e030c02e818a8327029407a40fb889e0682067c6810d0a065c0c9829301f5028606780a0846308a41184271845218420d2c2a10351032606483830ab206920ecc1d9141906e60cc8abb037109be18e82b70d79015602a897e845708ac5cd4137858a0b52066c0cd01fa04da135c22103ad09a61608a0e84cf051c0a4820a84cb07a409380f90552092202dc5f100b5098e0c6861684bf19244a94257843e1a12057c081015d09560a380bd02b1093e126834d0c92192c2d18238849b1924125c21112f90836220849708bd002e005820c8417002c4c6403b801600ea103c00b1485081600583048407002c22c4201801627820ffc00b0bb9058e005872c8233002c3a6411580161aca03ec00b0d9101ee00586ac80f3169c5bc402d843e122a005c9430016080c324400b849a245c005892b099212843de8b428017093c48b894304960f6c1ec83d700fa01ec03c8255005a24bc1d4849b04ae20ac0058647040a04640ff886f04021634402810902c604520ffc9430abe23542c389368233105c20a82550496093c48b802d125e126c4a182571056002c323820b090e081420983bf00a204644378b330abe07fc3bc400b84ae20ac125824f122e00b4497849b04aa250c103886f0402002a12bc24b049e245c016892f093609544a18417082a104c06f864b03861614002843f0f0224d45f1400581be00140438b6c805b093c48b894304960f6c1ec83d700fa01ec03c844b04ae129c41580df0c92192c0e18a2708e231ec0438207005a2db468f886f028222b4161816506c623244fd88e304b70bcc05642579286112c127891704961054209825701be192c51384710b0a12fc1ba8bd11685095e4a1882b04ae21bc103864a84af250c12a824f122e0144659824f122e250c20a8413077e08143244255928624fc12a86391982251a12ac9430016192c4a1400b801624fa127c943049b2c7c49f424b8496080e4a1820904b2080a125c6491285090e10e821b0465029e11a80a7046507fe31f8417082a07fa11fc21f15a5058e2538162813f190404f40218226008211cc5130d3906ee28981ba846f144c27241358a6604d211ac52f026908ce2958134846314d409a41b5836a04d20d5c1ab026908be26c8134845b10e409a422b886a04d2114c4330269088e28381348443140409a421f8a0604d210ec42f0269086e26e8134842f1a4409a42158d3204d2108c6930269082634b8134840b081409a841708321ce439d89c90efa19a41048b3282c7014420a8413077624fc1ba860b02c5082e10281350ebe26e43bc87cf16662ca4104c19f128e1a3c47142078b6224fa102c9430d1a1a5c101c947002e238a100c417082a104c028858b077e1ce40ffc75f0f2612043118415083215b204cc51f0a32026427841fb884a133428f41f9854e0a7404540c38352084c53689fe801b030c00641eb81fa288a0edc05d19a906ce5338274826b076c4b44035825204d401a4183836615ca09bc2c113fe0ec40d48199154604da018c0310305079e16480d083c3044434140af820202ba0edc1db03bb096432441db92d6005c62088ea80430894010407f858201fa0ebc1110d01074e0e782e883a3017409f41b18c6a06a40d983350321063e190818f06a9030e061805d0331062e0cc836482bb0d8460b81c0811f040404540718896249432586490abe23542cf89b3036201c4478801712fa1a3412c8509094e20dc06f8a2702ba11c463d8141072a0594272407181ea26cc22584e703621924478801712fa09643388677011e01c406f8a2702ba12fc0a0818b139d023e3b7808e836326cc37d81d117ba061c15e850f036212cc06f8a2683a3192c2cf89cc83972a64624406b889618da001c00300d5029600180a4818f000c063408f8006023a075c00301d5072600189c4838f000c127416b800605aa0d4c003035107160018cee8387000c1f041c1800624620dec0030de106e600188e48363000c442414b8006052a0d7c0030de506b60018372834f000c1f641a380060fba0d0c00306e1067600183e28333000c19b419780061fe20c9c0030681064600186f4831b) (q (ReplayFast.packedGroup 6 0x2c14076804d91b220dc07788ba808b18c42374005800a0b040a88045009a045c03280fb05a6021a026c2c102ee2db407280d3024e0084096816905d201ac3398648808b04ec022400582be00140278648800b03dc02680050c6a03aa010c17b0f5d001602681710042037c0e18a2702ee05bc002402182be00840ba404582120112026c17502be0b1403281770043008440f80ad17fe21aa010c04d03020082022c17d024601141c9806f136d008601080ff11760ea40a6418182a603ba026c093009a02b445d417582be05d41628065004a21040bb8819033e024c07688d904de214c026885a82ef037c16a417582ea05dc06f80a282ef2eb40ba8c67004a0b544d781170f0505d60b880eb0042112c1d4814d168d05c607586350c5a03ec0e289aa82d7013c237415f83ba05aa078c58b02bd00ee0788379007505be08b80fa82d7192410882090095031e03280c680eb018c473402380ea008a0b2c263004501e603c80228007000c011415582aa008a022c0450045006e00d802282c7079401140e196f2008a068c18d0045026e12e8022812b09d4011407f8bc2008a038c5e9004501b6139802280cb078c011404784da008a01bc2a9004500c60f48022804b0c5c011401592f6011c0808b4512a225ec03888f1012a006441b82c110b6005403f89f1124a00c44ae802511b2034432881eb00da026c0e68036804b0bf418c8b2103ea2fea00ac8f110b6066c4bd8019106e0b04264803d10fa242c406896f00460c3446c8ab304061f1c3e089250dde1d5c3c581510b12038406480650bb2176c01284c10176036c3fd8015037e099a012c03d10fa162455987c10f161eec485880d12ba24b41db8b27004901962648ab30f821e2c01e887d0eae242c4068203124a05442c480c90a6e1f1c3778a9b120a154405d837f076e1aac4ae808d032e019204ac03d10fa22ec1798071168a216c047c0ad01ed01c64bd81dd12f6011e080804a807b25ec08088f10096008441b8a7d007a2544038864b0b56037c0e48004807b157c080804b0c9209644788a7d124a128426480f5007a23544b7837b16c61dec5a389cb09ce1b64047403d8202012c324825912ba1254220892d0992242c492803d12de16ac023845f08ba02ec1ba81ef13cd011e3248101009609642648a3a807b0e8424a844109920dec2c3845d0ea61d643ab875f0f261c144c787c1070e02541dc89ef008e0fec01e407194fa01c20afc497074205dc5df8b8c82bb0ab40114159842e087c0eb414b8bce008a09cc823002e20ec6608836818b0314011404b92fa005c01c4041825218c409c804b0081050e00b813f820223ca09dc1f50045013e027802282671d6c0114127825206b208bc1f300450406189802281ef2364076c30d0045031618980ed022e013c00b823910be278c00b80551102031441d80a104b622fa062c4bf00c3005c02a888105f2197405687c7117e1aec5b68b1f01761b9c494404f822e005c07684bf0d160c3407b80c5062e04040cf82f9101a242c42d806113da197405687c711761cac37786fd05822db45e78b2f16722cb405d804f063601f40ac864b037e0ba40a3858503fa07643524061861a03dc25f812711762db4235846700c2013a093c99f1595040618b80c501da045c18680f70d1620dc42d80df16da096c45d40c5824e0402030c0610c9e0312093c0ed022e1a2c0108317106e29f40e1855f01be2a7c07a81c9080e001411b85091365045e189803881ff005c45f87ed117503b60fa81e303e60c5c16982d101da113c07f8237080e11c2086c88102031a2c43e40ff81da113c1f884b501fd0006000882281ff18dc086815118f503be0cf82f504de02b442940ed833a069c11b40e983ee008a02ec19705d1010e316805c807b14dc01e8a970ada0a0451885f900861e842768162818704a409681430185003e00788bc81b3133c53740b3871e26d204dc543059e18da039cccf156d01861658a5080bb085c12b402b842e0782011c073113a227c34586951142005c443400f80560174007800d107221fc4798017003225fc4a982c1004631d405981e7030a0ba4030808b01d22db40698b05012e112c18c809b0f7e150c56f81e5168203b204dc2470136092407f80d90ca618dc5a0826101da19ec33982ac81b303642a482750bd2183c3048ce1111503a6059806111e621fc00688390032254c0f784f305a607b42278c7a816721fc006883911e60b0400c8953041e025c16a81e910fe003441c88f30032254c00b897f0046003c0f784f3089e0c645118989016603643dc406190fe003441c88f3002e25fc1608c750032254c011805d03ce06140458061048e07a418c40dd830212f202ec87f00ba0a9444f405d801a20e443f88f30032254c02e820f0476025c5b6405d90fe0b040c281f9113d00ae189889e801f21fc4bd8265113d003644f887f001e00ac43f800d11e6005c4bf82cd19aa017450c400f801a23cc00b897f0596076c00782cb041e28ac66a40cd82ea044408f80c38752045a050c881018625540508649049e25cc4948913102a080c12540c3849e0b0406f84c116da030407e80c3019a050402c8ca2819b0b04127864901be13045b680c101fa030c1a68a8b02661dd406380dd079e059429440c3800a228431681f303c606ba060c2c10789) (ReplayFast.packedGroup 6 0x31ec5c8822f001100f619080e6806f0004408403584360012019c221008900c61178004805f000441c402d8002243a015c00112a500a60288c1d025602ac1034025842e0112011c21f0089006e022897b197601a4671401392f602040228cbb045a059430d8121022100364bd8007827e00a40328025007a00bc06f895301760b140038971001a22f4408890f069a005c022801310fe006c01a892701ea03b446c82b7006e008c4af821f005a124431881030086306c1a4402386f6125c3d540138052009401e802f01be254c0038971001a03b41a683d3002e011445e88d9056e0c74009806f005604a4088802300d233ac671821d02ca088c0d581348057027c06a843f005500be0148065026d00ae220839f005500a60038971001a22f4018801b10fe040402a88f308c20114019806f045200bc076806d008e236430b816100b600a2017c00d1a0e00c402585150f5a0164017404b806200cc1148d07014601bc0808055008a087c0258abf019e200c31782d4806704044798031003621fc006802501da028401e4031827e249c683800712e200341a68033006221fc230804f01ea009401e80f7002e011445e82b7063a01ac04f8091087e00aa027c00d009e015e012803c809f03b4026c017008a044446c806b00de01a4671804d0c9a0b544458047043a185a026c017008a01bc0348ce302220d34011814f0216059410e888a806300cc683803105a900de2c385370c820dec269819b11be12843e18b75147a1eec3e285d90bb61c6c3c989d102320d0c6068c8d028a0452019c017008a0d34683800712e2003431982b50c5e18d45b482c3022e009401e804d006e015c123825101f2046c0418089006632ec0dd8140809b22f446c831d002e01141a6892710fe1184035806f004603d4048802b805a257a011c02b02b2053c5e180cc800f003445e8025027603b40aa814b007a145446c82b7000e341c3d682d5017e0404319862f0c6a254c02a88f302660214022831d0b4e249c07a887f08c201ac037802d01e2257a003c00d117a03b446c82b702aa1904012803d029604ec2a6890f000e0b1403c854301c22cfc08082d510fe16941ba88f308c202ec06f831d0052254c1cc80670e1a134c1fa875d0f8e1c7451a865f05fe17140ff400d801a0b0411280ad01be341c06d80651a16013c4b881010a8601544798045015e01344bd8133029603442d2856507322fe4200802314d204c409780a8809f040402780ad01ae341c01e80df12a6134c006822500aa23cc02280af011a26b400685890582341c02681b50106035c01e81bf01be254c05d88110f761f043c987570f16032405881fd01820ebc02f80730506041c11584628183249c07a820d047e257a058c0df12a602ec1608a6514d2257c083813108820d4c231822b124d0236058897a809f02b468380df12a602ec027816d020a0edc4af404f820200342c482c1015a035c683804f075e342c46c803d01be254c26981bf01760894408890f00aa23cc02280af0336237c02683b70f761f1c3e0808d12be1e4c37787570f16299406481fd0d560a0c1bf8462809f02b406f8953124e013c3ab87c101ae2acc01e40b1825205b40968105019902b65b6880301fa0302051c05f036a0502050c8d900d722f406580ac808301040354087893a300a042c39101d101d611789f680df000410a8055197501a6327826a80c700044794061803223ca02ec00100ab005c4794053800221fa027c0bb01ae29e401e404d8116086402e404b842e04d2022c00112fd00f6000885c80730b14528401f81be034c072817b0145005610e8164802702b445e40118b162f02002c01300210006324800502be00040258063002a040400f8074802b0004002804b00c60112000c005022600e40808001002e005402a40398072044c00281010002005400b80a1117d00e601e8101000200e4025c005002901160808000807b001401e81010226005403a403d8032057c080801e802b1a2c00a4039802e057c02a888105e603b401288d9015a217a00fc025003d00160028101007100160af8017000a0154076802511b2217c01e88bf014220ec0228065099e0d34030804a808b001400b80ed11b2009442f803d117e0b040af804516da192404380c501d5011607280d3037900f60af801700aa096c44040058c92001416282c70c6a00f401080e502be013c5d6403d82be037c0b58648800b057c324804f000a037c0bb89af018e11d2002c649004a1a2c01e815f0c92013c345804500a60014026844b00d10136324868b02be013441b849d12b901361a680050c921a2c0268085089e021c5b680e513b618b40e28219016201bc09c40b193b6055c33a811d02e60bac1f3810f01020acc03b809480df1a2c00b806f021a057c0cf82f910b6273c55984e70f8e1a2439580f2810f045c03280fa810b0114029815f0c92013c345800500d318dc326806880df057c267885a80d301a4325846d07260492026c04501da057c324804f000a0134029844b144e2f3431b8bd90c9a064a026c6490d1601340af40118022002401040538c9e26da022c6490c5600140af804f008a034c06f81c500de2f3402981d30c9619dc4d983c301e9014e318817901ea02142848053138602c2037c62b02be013c02281c5039e037c071868b02be))) (q (ReplayFast.packedGroup 5 0x1cac4e88b2f165a2d2408a87510852147c28d849d09ce0ecc4af400b85f2067c4e9865b016a0a5c14c87c70f820c8403d86fd0f1624142a986a90a6e002c0ec400982020024112800d0002003a006c00d00c6002411282d7002220e40238cbb009100260298063001a0024013801180d21922004c04d007a0022002c055009e0012004c04d00ae018c006802f032a00dc03880a9000222f44bd802312be004c29b80090be2017c00f8589124e006c008829705321e743cd86bb0e7e005200fc229004a007a00ac051093e0e84042812b00760efa004c0090029006e000804d12f6006c0328067011608b4004805f00b2007e1218031046500260338065011608b401080330011006e000804d12f6008c4af802f032a001c00a85f100be006c3ce86bb0dfa007c4938025048601e402a8004804b00cc01a8024803f014424f8227007d006e0b3895f12f601340178007002215bc49381fd04520bc400d80d3160602e40358134803701d400280a5043611d200ac07300da0154027806b00960054002401380ae0034038804d00c600044bd80230036016c04480c3003e010c032806701a2004c045404380e201cc0278042809b01a465d403d85ae018c00680a900ae01c40178007006e0004076897b11b2008c18e82b712be2a3c310870d0e220a5414b82990e3a1cf417f803d04a604543d3807f0b1e016c026801b01ca0b4c0448617012a004c10e807680ff17242fc407180c600ac037c01900c300340174025846208a40bf808300660274010805f01460294038840e8047008c046844b048600940518055045e024411a80a701050096027805f00c1008603f815d01450026012806d00aa013c032816500e2028a003c0ab097e0b0404982c311b2000445e831d134a001c037897a800f0b0c00082c1002e02ac08982c5058e00841a68019005618bc319822f043600244bd800700be1754039808101360622055c113058a0b1c0108019005618d421640a9800225c2030c0230101001e0258001028612d4259806f0102001c2e5860b081a0404051822f04be0004030802e800f00040034047808e20e2012c0250101028e0028914813f0154027888a8123061c06e408d8896008c2464089823e09c2042c3a1093e0ef203fc07f02c9020e0a981b680ef054c03b40458d120112040c681008901e6342804480e71a0c022406d8d0e0112035c223008901a612c804480cf0d140224065868e011202fc5fd0089016e088804480b319fc02240558c9e0112027c64d008900a62538028802318fc0084049802e0122025c00119c5011e0498046801b00040064047816e23ca021c62d0fca) (q (ReplayFast.packedGroup 3 0x1f1439586bb0f1627445408b0b1692063c596831b0026249c00a800b0b0a162402d813d001a0fd400280450082139c043895e801b249c01b8ab30f8e1cac5a482f9165a063c08a87510f8a27442678019001a10a40bd80d9093a327c059401580fa1b0c55987c70dde133c2ec85db040205240ad801d0ff5002e0cf84cf15661f1c377825505f21cac59680371692063c03d87c10f1600b448283e915661f043c5890505f21f1c395818f16921eec2678037005a154c0058a9d0c3a188c0a38204802701f4267858d094e07ec60e8029171e02f404c86a50bb22412008c00101da0282006c81105f2067c32e87c70f8a) (ReplayFast.packedGroup 2 0x800312a6040403788f280070004030810111e6001c002805d02760b5404b80e50006058c04f8038800b001400b810100c50016080806300c200240028001044a003c02b82f5011d0016029806100c6015c00c802b00120be40cf80a9006e00b40038113000225ec00882d701da236455987c70f82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h22 h56 h58 h60 h61 h62 h64 h90 h92 h94 h108 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3925,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z921,(R u101 Z1932 101),Z2841⟩,⟨⟨(R u71 Z320 71),Z3998,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1148 7),Z2191,(R Z3258 u123 123)⟩,⟨⟨Z525,Z4089,Z525,Z525⟩,(R (R Z1470 u30 30) u61 61),Z2411,Z3524⟩,⟨(R u71 Z742 71),Z1730,(R Z2645 u123 123),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3944,(R u1 Z42 1),(R u1 Z42 1)⟩,Z966,(R u101 (R u71 Z2000 71) 101),(R u57 Z2922 57)⟩,⟨⟨(R u71 Z366 71),(R Z4016 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1213,Z2234,Z3317⟩,⟨⟨Z560,Z4108,Z560,Z560⟩,Z1556,Z2464,Z3613⟩,⟨Z778,Z1773,Z2683,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3963,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R u57 Z2067 57),(R u57 Z3014 57)⟩,⟨⟨Z447,Z4050,Z447,Z447⟩,(R u121 (R u90 Z1265 90) 121),Z2330,Z3372⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4125 u56 56),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1594,(R u121 Z2519 121),Z3660⟩,⟨(R u1 Z817 1),Z1844,(R u37 Z2703 37),Z3876⟩⟩,⟨⟨⟨Z186,(R Z3980 u22 22),Z186,Z186⟩,Z1056,(R Z2141 u58 58),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u90 Z483 90),Z4067,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1366,Z2370,Z3434⟩,⟨⟨(R u94 Z681 94),Z4146,(R u94 Z681 94),(R u94 Z681 94)⟩,Z1641,(R Z2589 u122 122),Z3718⟩,⟨Z894,(R u101 Z1889 101),Z2783,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3929,(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u101 Z1937 101),Z2886⟩,⟨⟨(R u71 Z330 71),(R Z4003 u22 22),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1163 71),Z2196,(R Z3263 u123 123)⟩,⟨⟨Z535,Z4094,Z535,Z535⟩,(R u94 Z1477 94),Z2420,Z3547⟩,⟨(R u71 Z751 71),Z1749,Z2651,Z3776⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3948,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R Z2034 u56 56),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z386,Z4037,Z386,Z386⟩,Z1221,(R Z2244 u60 60),Z3321⟩,⟨⟨Z570,Z4113,Z570,Z570⟩,Z1560,Z2481,Z3618⟩,⟨Z790,Z1813,Z2687,Z3830⟩⟩,⟨⟨⟨Z155,Z3967,Z155,Z155⟩,(R Z1018 u92 92),(R u57 Z2080 57),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z458,Z4054,Z458,Z458⟩,(R u121 Z1274 121),(R u62 Z2341 62),Z3384⟩,⟨⟨Z609,Z4131,Z609,Z609⟩,Z1600,(R u121 Z2532 121),Z3666⟩,⟨(R u65 Z845 65),Z1854,(R u37 Z2716 37),Z3880⟩⟩,⟨⟨⟨Z192,Z3985,Z192,Z192⟩,(R Z1075 u69 69),Z2152,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z493,Z4071,Z493,Z493⟩,(R (R Z1389 u92 92) u123 123),Z2383,Z3446⟩,⟨⟨Z705,(R Z4150 u60 60),Z705,Z705⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3724⟩,⟨(R u90 Z901 90),(R u101 Z1895 101),Z2795,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3933 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,Z947,Z1958,Z2906⟩,⟨⟨(R u7 Z338 7),(R Z4007 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1174 71),(R (R Z2221 u108 108) u123 123),Z3298⟩,⟨⟨Z545,(R Z4098 u60 60),Z545,Z545⟩,(R u94 Z1534 94),Z2434,Z3577⟩,⟨Z764,Z1754,Z2675,Z3783⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,Z988,Z2053,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z415 65),Z4041,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1227,(R u37 Z2291 37),Z3327⟩,⟨⟨Z574,Z4117,Z574,Z574⟩,Z1566,Z2485,Z3635⟩,⟨Z799,Z1819,Z2691,Z3841⟩⟩,⟨⟨⟨Z161,Z3971,Z161,Z161⟩,(R Z1022 u92 92),(R u121 Z2102 121),(R u121 Z3144 121)⟩,⟨⟨(R u90 Z472 90),Z4058,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u94 (R u90 Z1319 90) 94),(R u62 Z2346 62),Z3390⟩,⟨⟨(R Z651 u69 69),(R Z4136 u56 56),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1627 u30 30),(R Z2562 u58 58),Z3696⟩,⟨(R u65 Z856 65),(R Z1868 u108 108),(R u101 Z2742 101),Z3884⟩⟩,⟨⟨⟨Z286,Z3989,Z286,Z286⟩,(R u94 Z1117 94),(R (R Z2167 u108 108) u122 122),Z3240⟩,⟨⟨Z500,(R Z4075 u56 56),Z500,Z500⟩,(R Z1393 u123 123),Z2389,Z3469⟩,⟨⟨(R u7 Z716 7),(R Z4155 u60 60),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2618,Z3752⟩,⟨Z906,(R u101 Z1901 101),Z2806,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3939,(R u1 Z36 1),(R u1 Z36 1)⟩,Z954,(R u37 (R u7 Z1974 7) 37),Z2910⟩,⟨⟨(R u7 Z344 7),(R Z4011 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1199,Z2227,Z3310⟩,⟨⟨Z551,Z4104,Z551,Z551⟩,(R (R u94 Z1550 94) u126 126),(R Z2458 u64 64),Z3586⟩,⟨Z772,Z1760,Z2679,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3957 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z996,Z2057,(R u57 Z3010 57)⟩,⟨⟨Z436,Z4045,Z436,Z436⟩,(R u57 Z1250 57),(R u101 Z2316 101),Z3337⟩,⟨⟨(R Z594 u108 108),Z4121,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1586,(R u57 Z2493 57),Z3652⟩,⟨Z807,Z1839,Z2695,Z3868⟩⟩,⟨⟨⟨Z182,Z3975,Z182,Z182⟩,Z1041,Z2126,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z479,(R Z4062 u60 60),Z479,Z479⟩,Z1362,Z2356,Z3427⟩,⟨⟨(R Z675 u30 30),Z4141,(R Z675 u30 30),(R Z675 u30 30)⟩,(R Z1631 u64 64),(R Z2567 u58 58),Z3712⟩,⟨Z880,(R u37 Z1879 37),(R u62 Z2758 62),Z3896⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3993,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u7 Z1135 7),Z2175,Z3251⟩,⟨⟨Z515,Z4080,Z515,Z515⟩,Z1411,Z2401,Z3510⟩,⟨⟨(R u7 Z723 7),Z4161,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1724,Z2630,Z3758⟩,⟨(R u90 Z910 90),(R u37 Z1907 37),(R Z2830 u56 56),Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3926,(R u65 Z19 65),(R u65 Z19 65)⟩,Z922,(R u101 Z1933 101),Z2843⟩,⟨⟨(R u71 Z321 71),(R Z4000 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1149 7),Z2193,(R Z3259 u123 123)⟩,⟨⟨Z526,Z4090,Z526,Z526⟩,(R (R Z1471 u30 30) u61 61),Z2414,Z3525⟩,⟨(R u71 Z745 71),Z1732,(R Z2646 u123 123),Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3945,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,Z2011,(R u57 Z2926 57)⟩,⟨⟨(R u71 Z367 71),Z4034,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1215,Z2236,Z3318⟩,⟨⟨Z567,Z4109,Z567,Z567⟩,Z1557,Z2471,Z3614⟩,⟨Z780,Z1787,Z2684,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3964,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1006,(R u57 Z2070 57),(R u57 Z3015 57)⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,(R u121 (R u90 Z1268 90) 121),(R u62 Z2332 62),Z3373⟩,⟨⟨Z599,(R Z4126 u60 60),Z599,Z599⟩,Z1595,(R u121 Z2523 121),Z3661⟩,⟨(R u1 Z828 1),Z1847,(R u37 Z2706 37),Z3877⟩⟩,⟨⟨⟨Z187,Z3982,Z187,Z187⟩,Z1058,(R Z2142 u58 58),Z3211⟩,⟨⟨(R u90 Z485 90),Z4068,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1367,Z2373,Z3436⟩,⟨⟨(R u94 Z688 94),Z4147,(R u94 Z688 94),(R u94 Z688 94)⟩,(R u94 Z1648 94),(R Z2591 u122 122),Z3719⟩,⟨(R u90 Z895 90),(R u101 Z1890 101),Z2786,(R Z3901 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,Z935,(R u101 Z1938 101),Z2887⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4004 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1167 71),(R (R Z2217 u108 108) u123 123),Z3295⟩,⟨⟨Z538,(R Z4095 u56 56),Z538,Z538⟩,Z1499,Z2427,Z3572⟩,⟨Z758,Z1751,Z2657,Z3778⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3949,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,(R Z2035 u56 56),(R u121 Z2939 121)⟩,⟨⟨(R u1 Z389 1),Z4038,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1223,(R Z2248 u60 60),Z3322⟩,⟨⟨Z571,Z4114,Z571,Z571⟩,Z1562,(R Z2482 u108 108),Z3619⟩,⟨Z791,Z1814,Z2688,Z3833⟩⟩,⟨⟨⟨Z156,Z3968,Z156,Z156⟩,Z1019,(R u121 Z2093 121),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨(R Z461 u26 26),Z4055,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u121 Z1276 121),Z2342,Z3385⟩,⟨⟨(R Z621 u5 5),Z4132,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1603,Z2537,Z3668⟩,⟨(R u65 Z847 65),Z1860,(R u101 Z2729 101),Z3881⟩⟩,⟨⟨⟨Z247,Z3986,Z247,Z247⟩,(R u94 Z1104 94),Z2161,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z496,Z4072,Z496,Z496⟩,(R (R Z1390 u92 92) u123 123),Z2385,Z3449⟩,⟨⟨(R u7 Z707 7),Z4152,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1677 1) 37),Z2610,Z3726⟩,⟨Z902,(R u101 Z1896 101),Z2798,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3934 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,Z948,(R u37 (R u7 Z1962 7) 37),Z2907⟩,⟨⟨(R u7 Z340 7),(R Z4008 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1175 71),(R Z2222 u123 123),Z3307⟩,⟨⟨Z546,Z4101,Z546,Z546⟩,(R u94 (R u90 Z1537 90) 94),Z2435,Z3578⟩,⟨Z768,Z1755,Z2676,Z3784⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3954,(R u65 Z70 65),(R u65 Z70 65)⟩,Z992,Z2054,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z424 65),Z4042,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1233,(R u101 Z2304 101),Z3328⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,Z1569,(R Z2486 u108 108),Z3644⟩,⟨Z801,Z1824,Z2692,Z3854⟩⟩,⟨⟨⟨Z164,Z3972,Z164,Z164⟩,Z1023,(R u121 Z2106 121),(R u121 Z3149 121)⟩,⟨⟨(R u90 Z476 90),Z4059,(R u90 Z476 90),(R u90 Z476 90)⟩,(R u94 (R u90 Z1331 90) 94),(R u62 Z2348 62),Z3417⟩,⟨⟨Z652,(R Z4137 u60 60),Z652,Z652⟩,(R (R Z1628 u30 30) u64 64),(R Z2563 u58 58),Z3707⟩,⟨Z859,(R Z1869 u108 108),(R u101 Z2745 101),Z3885⟩⟩,⟨⟨⟨Z288,Z3990,Z288,Z288⟩,(R u94 Z1120 94),(R Z2168 u122 122),Z3241⟩,⟨⟨Z503,(R Z4076 u60 60),Z503,Z503⟩,Z1399,Z2392,Z3488⟩,⟨⟨(R u7 Z719 7),Z4157,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2619,Z3754⟩,⟨(R u90 Z907 90),(R u101 (R Z1904 u69 69) 101),Z2817,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3940,(R u1 Z38 1),(R u1 Z38 1)⟩,Z958,(R u101 (R u71 Z1988 71) 101),Z2911⟩,⟨⟨(R u71 Z361 71),(R Z4012 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1205 u22 22) u56 56),Z2228,(R Z3313 u126 126)⟩,⟨⟨Z552,Z4105,Z552,Z552⟩,Z1553,(R Z2459 u64 64),Z3589⟩,⟨Z774,Z1761,Z2680,Z3791⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3959,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,Z2059,(R u57 Z3011 57)⟩,⟨⟨Z440,(R Z4046 u56 56),Z440,Z440⟩,(R u57 Z1251 57),(R u101 Z2320 101),Z3339⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4122,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1590,(R u57 Z2497 57),Z3654⟩,⟨Z808,Z1840,Z2696,Z3873⟩⟩,⟨⟨⟨Z183,(R Z3976 u56 56),Z183,Z183⟩,(R (R Z1046 u5 5) u22 22),Z2135,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨(R u90 Z480 90),Z4064,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1363,Z2362,Z3430⟩,⟨⟨(R Z676 u30 30),Z4142,(R Z676 u30 30),(R Z676 u30 30)⟩,(R (R Z1632 u30 30) u64 64),Z2577,Z3713⟩,⟨(R Z887 u22 22),(R u37 Z1880 37),(R u62 Z2770 62),Z3897⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3994,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u7 Z1137 7),Z2177,Z3252⟩,⟨⟨Z519,Z4082,Z519,Z519⟩,(R (R Z1418 u26 26) u60 60),Z2404,Z3512⟩,⟨⟨(R u71 Z736 71),(R (R Z4162 u56 56) u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1726,(R Z2641 u123 123),Z3759⟩,⟨Z913,(R u37 Z1908 37),Z2833,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3927,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,(R u101 Z1934 101),Z2855⟩,⟨⟨(R u71 Z327 71),(R Z4001 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1151,Z2194,(R Z3260 u123 123)⟩,⟨⟨Z529,Z4091,Z529,Z529⟩,(R (R Z1472 u30 30) u61 61),Z2415,Z3542⟩,⟨(R u71 Z748 71),Z1734,Z2647,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3946,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,Z2022,(R u57 Z2927 57)⟩,⟨⟨(R u71 Z368 71),Z4035,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1219,Z2238,Z3319⟩,⟨⟨Z568,(R Z4110 u56 56),Z568,Z568⟩,Z1558,Z2476,Z3615⟩,⟨Z785,Z1791,Z2685,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3965,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1012,(R u57 Z2074 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z453,Z4052,Z453,Z453⟩,(R u121 (R u90 Z1270 90) 121),(R u62 Z2335 62),Z3375⟩,⟨⟨Z602,(R Z4127 u60 60),Z602,Z602⟩,Z1597,(R u121 Z2525 121),Z3663⟩,⟨(R u65 Z840 65),Z1848,(R u37 Z2710 37),Z3878⟩⟩,⟨⟨⟨Z189,Z3983,Z189,Z189⟩,(R Z1070 u69 69),(R Z2143 u58 58),Z3230⟩,⟨⟨(R u90 Z486 90),Z4069,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1384,(R Z2379 u126 126),Z3437⟩,⟨⟨(R u94 Z694 94),Z4148,(R u94 Z694 94),(R u94 Z694 94)⟩,(R Z1657 u92 92),(R Z2592 u122 122),Z3721⟩,⟨Z897,(R u101 Z1891 101),Z2791,(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3931 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z943,(R u101 Z1939 101),Z2890⟩,⟨⟨Z334,(R Z4005 u22 22),Z334,Z334⟩,(R u71 Z1169 71),(R (R Z2219 u108 108) u123 123),Z3296⟩,⟨⟨Z540,(R Z4096 u56 56),Z540,Z540⟩,(R u94 (R u90 Z1531 90) 94),Z2430,Z3574⟩,⟨Z759,Z1752,Z2663,Z3780⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z975,Z2048,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z392 1),Z4039,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1224,Z2276,Z3323⟩,⟨⟨Z572,Z4115,Z572,Z572⟩,Z1563,(R Z2483 u108 108),Z3620⟩,⟨Z795,Z1817,Z2689,Z3835⟩⟩,⟨⟨⟨Z159,Z3969,Z159,Z159⟩,(R Z1020 u92 92),(R u121 Z2096 121),(R u121 Z3142 121)⟩,⟨⟨(R u90 Z469 90),Z4056,(R u90 Z469 90),(R u90 Z469 90)⟩,(R u121 Z1277 121),(R u62 Z2343 62),Z3386⟩,⟨⟨(R Z625 u5 5),Z4133,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1606,Z2541,Z3670⟩,⟨(R u65 Z849 65),(R Z1865 u108 108),(R u101 Z2738 101),Z3882⟩⟩,⟨⟨⟨Z265,Z3987,Z265,Z265⟩,(R u94 Z1113 94),(R (R Z2164 u108 108) u122 122),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z497,Z4073,Z497,Z497⟩,(R (R Z1391 u92 92) u123 123),Z2386,Z3452⟩,⟨⟨(R u7 Z713 7),Z4153,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2615,Z3727⟩,⟨(R u90 Z904 90),(R u101 Z1898 101),(R Z2801 u126 126),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3937,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z950,(R u37 (R u7 Z1971 7) 37),Z2908⟩,⟨⟨(R u7 Z341 7),(R Z4009 u22 22),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1182,Z2224,Z3308⟩,⟨⟨Z547,Z4102,Z547,Z547⟩,(R u94 (R u90 Z1538 90) 94),Z2442,Z3579⟩,⟨Z770,Z1756,Z2677,Z3786⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3955,(R u65 Z71 65),(R u65 Z71 65)⟩,Z994,Z2055,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z428 65),Z4043,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1235,(R u101 Z2310 101),Z3333⟩,⟨⟨Z583,Z4119,Z583,Z583⟩,Z1584,(R Z2487 u108 108),Z3645⟩,⟨Z802,Z1831,Z2693,Z3861⟩⟩,⟨⟨⟨Z179,Z3973,Z179,Z179⟩,Z1034,Z2112,(R u121 Z3150 121)⟩,⟨⟨Z477,Z4060,Z477,Z477⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),(R u62 Z2349 62),Z3424⟩,⟨⟨Z656,Z4139,Z656,Z656⟩,(R (R Z1629 u30 30) u64 64),(R Z2565 u58 58),Z3708⟩,⟨Z864,(R Z1870 u108 108),Z2748,Z3886⟩⟩,⟨⟨⟨Z289,Z3991,Z289,Z289⟩,Z1125,(R (R Z2169 u108 108) u122 122),Z3246⟩,⟨⟨Z509,Z4078,Z509,Z509⟩,Z1400,Z2394,Z3501⟩,⟨⟨(R u7 Z720 7),(R Z4158 u56 56),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1712,Z2620,Z3756⟩,⟨(R u90 Z908 90),Z1905,Z2824,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z3941 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,Z961,(R u101 (R u71 Z1997 71) 101),(R u57 Z2920 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4013 u22 22) u56 56),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1209,Z2230,(R Z3314 u126 126)⟩,⟨⟨Z553,Z4106,Z553,Z553⟩,Z1554,(R Z2460 u64 64),Z3591⟩,⟨Z775,Z1763,Z2681,Z3792⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3960,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,Z2061,(R u57 Z3012 57)⟩,⟨⟨Z441,(R Z4047 u60 60),Z441,Z441⟩,(R u57 Z1253 57),Z2325,Z3341⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4123,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1591,(R u57 Z2503 57),Z3656⟩,⟨Z810,Z1842,Z2697,Z3874⟩⟩,⟨⟨⟨Z184,(R Z3977 u60 60),Z184,Z184⟩,Z1053,(R Z2138 u58 58),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z481,Z4065,Z481,Z481⟩,Z1364,Z2366,Z3432⟩,⟨⟨(R Z677 u30 30),(R Z4143 u56 56),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u94 Z1634 94),Z2583,Z3715⟩,⟨Z891,(R u37 Z1885 37),(R (R Z2776 u22 22) u56 56),Z3898⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z3995 u56 56),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u7 Z1139 7),Z2183,Z3253⟩,⟨⟨Z522,Z4086,Z522,Z522⟩,Z1447,Z2408,Z3515⟩,⟨⟨(R u71 Z739 71),(R Z4164 u56 56),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1728,(R Z2642 u123 123),Z3760⟩,⟨Z917,(R u37 Z1912 37),Z2834,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3928,(R u65 Z22 65),(R u65 Z22 65)⟩,Z930,(R u101 Z1936 101),Z2856⟩,⟨⟨(R u71 Z328 71),(R Z4002 u22 22),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1161 71),Z2195,(R Z3262 u123 123)⟩,⟨⟨Z531,Z4093,Z531,Z531⟩,(R u94 Z1475 94),Z2418,Z3545⟩,⟨(R u71 Z749 71),Z1735,Z2650,Z3775⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3947,(R u1 Z45 1),(R u1 Z45 1)⟩,Z971,Z2029,(R u57 Z2928 57)⟩,⟨⟨(R u71 Z369 71),Z4036,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1220,Z2241,Z3320⟩,⟨⟨Z569,(R Z4111 u60 60),Z569,Z569⟩,Z1559,Z2477,Z3616⟩,⟨Z788,Z1799,Z2686,Z3825⟩⟩,⟨⟨⟨Z141,Z3966,Z141,Z141⟩,(R Z1017 u92 92),(R u57 Z2076 57),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z455,Z4053,Z455,Z455⟩,(R u121 (R u90 Z1271 90) 121),(R u62 Z2339 62),Z3382⟩,⟨⟨Z605,Z4130,Z605,Z605⟩,Z1598,(R u121 Z2529 121),Z3665⟩,⟨(R u65 Z843 65),Z1851,(R u37 Z2712 37),Z3879⟩⟩,⟨⟨⟨Z190,Z3984,Z190,Z190⟩,(R Z1072 u69 69),Z2150,Z3231⟩,⟨⟨Z488,Z4070,Z488,Z488⟩,(R Z1388 u92 92),Z2382,Z3439⟩,⟨⟨Z700,(R Z4149 u56 56),Z700,Z700⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3722⟩,⟨(R u90 Z899 90),(R u101 Z1892 101),Z2792,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3932 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,Z945,Z1957,Z2896⟩,⟨⟨(R u7 Z337 7),(R Z4006 u22 22),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z1172 71),(R (R Z2220 u108 108) u123 123),Z3297⟩,⟨⟨Z541,(R Z4097 u60 60),Z541,Z541⟩,(R u94 (R u90 Z1532 90) 94),Z2432,Z3575⟩,⟨Z761,Z1753,Z2674,Z3782⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,Z2051,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z398 1),Z4040,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1225,(R u37 Z2278 37),Z3324⟩,⟨⟨Z573,Z4116,Z573,Z573⟩,Z1564,(R Z2484 u108 108),Z3632⟩,⟨Z797,Z1818,Z2690,Z3837⟩⟩,⟨⟨⟨Z160,Z3970,Z160,Z160⟩,(R Z1021 u92 92),(R u121 Z2100 121),(R u121 Z3143 121)⟩,⟨⟨Z470,Z4057,Z470,Z470⟩,(R u121 Z1279 121),(R u62 Z2345 62),Z3388⟩,⟨⟨Z626,Z4135,Z626,Z626⟩,Z1612,Z2560,Z3689⟩,⟨(R u65 Z853 65),(R Z1866 u108 108),(R u101 Z2740 101),Z3883⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3988,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u94 Z1116 94),(R (R Z2166 u108 108) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z499,Z4074,Z499,Z499⟩,(R (R Z1392 u92 92) u123 123),Z2388,Z3458⟩,⟨⟨(R u7 Z714 7),(R Z4154 u56 56),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2616,Z3746⟩,⟨(R u90 Z905 90),(R u101 Z1899 101),(R Z2805 u126 126),Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z952,(R u37 (R u7 Z1973 7) 37),Z2909⟩,⟨⟨(R u7 Z343 7),(R Z4010 u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1187,Z2225,Z3309⟩,⟨⟨Z549,Z4103,Z549,Z549⟩,(R u94 (R u90 Z1543 90) 94),(R Z2456 u64 64),Z3582⟩,⟨Z771,Z1758,Z2678,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3956 u56 56),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z995,Z2056,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R u65 Z431 65),Z4044,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u57 Z1248 57),(R u101 Z2313 101),Z3335⟩,⟨⟨(R Z593 u92 92),Z4120,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1585,(R u57 Z2490 57),Z3651⟩,⟨Z805,Z1836,Z2694,Z3866⟩⟩,⟨⟨⟨Z181,Z3974,Z181,Z181⟩,Z1038,Z2117,(R Z3155 u126 126)⟩,⟨⟨(R u90 Z478 90),(R Z4061 u56 56),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1341,Z2351,Z3425⟩,⟨⟨Z659,Z4140,Z659,Z659⟩,(R (R Z1630 u30 30) u64 64),(R Z2566 u58 58),Z3710⟩,⟨Z868,(R u37 Z1873 37),Z2753,Z3895⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3992,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1132 7),Z2170,Z3247⟩,⟨⟨Z514,Z4079,Z514,Z514⟩,Z1402,Z2395,Z3508⟩,⟨⟨(R u7 Z722 7),(R Z4159 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1723,Z2627,Z3757⟩,⟨Z909,(R u37 Z1906 37),(R Z2829 u56 56),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3943,(R u1 Z41 1),(R u1 Z41 1)⟩,Z964,(R u101 (R u71 Z1999 71) 101),(R u57 Z2921 57)⟩,⟨⟨(R u71 Z365 71),(R (R Z4014 u22 22) u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1212,Z2232,(R Z3316 u126 126)⟩,⟨⟨Z558,Z4107,Z558,Z558⟩,Z1555,(R Z2461 u64 64),Z3596⟩,⟨Z777,Z1765,Z2682,Z3816⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3961 u22 22),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,Z2064,(R u57 Z3013 57)⟩,⟨⟨Z444,Z4049,Z444,Z444⟩,(R u57 Z1254 57),Z2329,Z3351⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4124 u56 56),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1592,(R u121 Z2516 121),Z3658⟩,⟨Z811,Z1843,Z2700,Z3875⟩⟩,⟨⟨⟨Z185,Z3979,Z185,Z185⟩,Z1054,(R Z2140 u58 58),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62)⟩,⟨⟨(R u90 Z482 90),Z4066,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1365,Z2368,Z3433⟩,⟨⟨(R Z678 u30 30),(R Z4144 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1636 94),(R Z2588 u122 122),Z3716⟩,⟨(R u90 Z892 90),(R u37 (R Z1888 u5 5) 37),Z2780,Z3899⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3996 u60 60),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1145 7),Z2188,Z3257⟩,⟨⟨Z523,Z4087,Z523,Z523⟩,(R (R Z1469 u30 30) u61 61),Z2409,Z3519⟩,⟨⟨(R u71 Z740 71),(R Z4166 u60 60),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1729,(R Z2644 u123 123),Z3761⟩,⟨Z919,(R u37 Z1913 37),Z2837,Z3923⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
